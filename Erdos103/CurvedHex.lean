module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Bridge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Erdős Problem 103 — General Lubachevsky–Graham Curved Hexagonal `S_k` Family (`∀ k ≥ 1`)

Self-contained, purely conceptual `sorry`-free formalization (zero coordinate tables, no
coordinate-level `decide` — only tiny scalar arithmetic checks on `k < 3` and `k = 5`) of the
Lubachevsky–Graham (1997) curved hexagonal permutation family for **every** integer `k ≥ 1`
(`n_k = 1 + 3 * k * (k + 1)`):

For each `k ≥ 1` and each permutation `π : Fin k ≃ ZMod k` of the `k` residue classes modulo `k`,
define `curvedHex π : Finset Plane` as `{0}` together with the `6 * r` window sums
`∑_{j ∈ [m, m+k), j mod k ∈ S_r} unitDir (j * π / (3k))` for `1 ≤ r ≤ k` and `m ∈ ℤ / 6kℤ`,
where `S_r = {π 0, ..., π (r - 1)} ⊆ ZMod k`.

Main theorems:
1. `curvedHex_card`: `(curvedHex π).card = 1 + 3 * k * (k + 1)`.
2. `curvedHex_isSeparated`: `IsSeparated' 1 (curvedHex π : Set Plane)`, proved via a closed
   `120° - 60°/k` cone bisector projection lemma (which simultaneously isolates single-term sums
   as the unique unit-distance pairs).
3. `curvedHex_diam`: `Metric.diam (curvedHex π : Set Plane) = diamK k` (`= 1 / Real.sin (Real.pi / (6 * k))`),
   attained exclusively by the `3 * k` antipodal pairs of the outer regular `6k`-gon (`r = k`).
4. `minDiam_curvedHex_le`: `minDiam (1 + 3 * k * (k + 1)) ≤ 1 / Real.sin (Real.pi / (6 * k))`.
5. `curvedHex_congruent_iff`: `Congruent (curvedHex π) (curvedHex π') ↔ DihedralEquiv π π'`.
6. `exists_curvedHex_family` & `curvedHex_h_lower_bound`: Unconditionally for every `k ≥ 1`,
   there exist at least `max 1 (Nat.factorial (k - 1) / 2)` pairwise incongruent (modulo full
   `E(2)`) unit-separated `(1 + 3 * k * (k + 1))`-point sets attaining exact diameter
   `1 / Real.sin (Real.pi / (6 * k))`, implying
   `(max 1 (Nat.factorial (k - 1) / 2) : ℕ∞) ≤ Erdos103.h (1 + 3 * k * (k + 1))`
   whenever `minDiam (1 + 3 * k * (k + 1)) = 1 / Real.sin (Real.pi / (6 * k))`.
   *Vacuity caveat:* The optimality hypothesis is **false at `k = 6`** (`n = 127`, where
   90-digit Krawczyk certification yields `D(127)² ≤ 130.7855 < csc²(π/36) ≈ 131.6461`),
   **false at `k = 7`** (`n = 169`, where 50-digit numerical verification yields
   `D(169)² ≤ 175.8139 < csc²(π/42) ≈ 179.0643`, audited independently in Cycle 11), and
   **provably false for every `k ≥ 8`** (`minDiam_curvedHex_lt_of_eight_le` below, via
   rational-center `A₂` disk cuts at `k = 8, 9` and `Bridge.pi_div_four_mul_minDiam_sq_le` for
   `k ≥ 10`). Thus the conditional `h`-lower bound is plausibly non-vacuous only for `k ≤ 5`,
   and non-trivial (`> 1`) at `k = 4` (`n = 61`, `3 ≤ h 61`) and `k = 5` (`n = 91`, `12 ≤ h 91`).
7. `minDiam_curvedHex_lt_of_ten_le`, `minDiam_curvedHex_lt_of_eight_le`, and
   `not_isMinimiser_curvedHex_of_eight_le`: Formal refutation of global optimality of the
   `6k`-gon family for every `k ≥ 8`.
8. Explicit `k = 5` (`n = 91`) corollaries `minDiam_91_le` and `twelve_le_h_91_of_minDiam_eq`:
   `minDiam 91 ≤ 1 / Real.sin (Real.pi / 30)` and
   `minDiam 91 = 1 / Real.sin (Real.pi / 30) → (12 : ℕ∞) ≤ Erdos103.h 91`.

Reference: B. D. Lubachevsky & R. L. Graham, *Curved Hexagonal Packings of Equal Disks in a
Circle*, Discrete & Computational Geometry 18 (1997), 179–194.
-/

open scoped BigOperators ENNReal Classical

@[expose] public section

namespace Erdos103

namespace CurvedHex

/-! ### 1. Unit Direction Vectors, Difference Identity, and Closed-Cone Projection -/

/-- Unit vector in `Plane` at angle `θ`. -/
noncomputable def unitDir (θ : ℝ) : Plane :=
  !₂[Real.cos θ, Real.sin θ]

lemma norm_unitDir (θ : ℝ) : ‖unitDir θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [unitDir, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq, Real.sqrt_one]

lemma inner_unitDir (θ₁ θ₂ : ℝ) :
    inner ℝ (unitDir θ₁) (unitDir θ₂) = Real.cos (θ₁ - θ₂) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [unitDir, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial]
  rw [Real.cos_sub]
  ring

lemma unitDir_add_two_pi (θ : ℝ) : unitDir (θ + 2 * Real.pi) = unitDir θ := by
  ext i; fin_cases i <;> simp [unitDir, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma unitDir_add_int_two_pi (θ : ℝ) (z : ℤ) :
    unitDir (θ + (z : ℝ) * (2 * Real.pi)) = unitDir θ := by
  ext i; fin_cases i <;> simp [unitDir, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

lemma unitDir_add_pi (θ : ℝ) : unitDir (θ + Real.pi) = -unitDir θ := by
  ext i; fin_cases i <;> simp [unitDir, Real.cos_add_pi, Real.sin_add_pi]

/-- Universal chord-difference identity:
`unitDir (θ + φ) - unitDir θ = (2 * sin (φ / 2)) • unitDir (θ + φ / 2 + π / 2)`. -/
lemma unitDir_sub_unitDir (θ φ : ℝ) :
    unitDir (θ + φ) - unitDir θ =
      (2 * Real.sin (φ / 2)) • unitDir (θ + φ / 2 + Real.pi / 2) := by
  ext i; fin_cases i
  · change Real.cos (θ + φ) - Real.cos θ =
        (2 * Real.sin (φ / 2)) * Real.cos (θ + φ / 2 + Real.pi / 2)
    rw [Real.cos_add_pi_div_two]
    have h1 : θ + φ = (θ + φ / 2) + φ / 2 := by ring
    have h2 : θ = (θ + φ / 2) - φ / 2 := by ring
    conv_lhs => rw [h1]; arg 2; rw [h2]
    rw [Real.cos_add, Real.cos_sub]
    ring
  · change Real.sin (θ + φ) - Real.sin θ =
        (2 * Real.sin (φ / 2)) * Real.sin (θ + φ / 2 + Real.pi / 2)
    rw [Real.sin_add_pi_div_two]
    have h1 : θ + φ = (θ + φ / 2) + φ / 2 := by ring
    have h2 : θ = (θ + φ / 2) - φ / 2 := by ring
    conv_lhs => rw [h1]; arg 2; rw [h2]
    rw [Real.sin_add, Real.sin_sub]
    ring

/-- **Closed-Cone Midpoint Projection Lemma:**
If a finite sum `w = ∑ i ∈ T, α i • unitDir (θ i)` has all coefficients `α i ≥ 1` and
all angles `θ i` inside a closed arc `[θ_mid - δ, θ_mid + δ]` with `0 ≤ δ < π / 3`, then:
- `T.Nonempty → 1 ≤ ‖w‖`, and
- `2 ≤ T.card → 1 < ‖w‖` strictly. -/
lemma norm_sum_cone_bounds {ι : Type*} {T : Finset ι} {α θ : ι → ℝ} {θ_mid δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδlt : δ < Real.pi / 3)
    (hα : ∀ i ∈ T, (1 : ℝ) ≤ α i)
    (hθ : ∀ i ∈ T, θ_mid - δ ≤ θ i ∧ θ i ≤ θ_mid + δ) :
    (T.Nonempty → (1 : ℝ) ≤ ‖∑ i ∈ T, α i • unitDir (θ i)‖) ∧
    (2 ≤ T.card → (1 : ℝ) < ‖∑ i ∈ T, α i • unitDir (θ i)‖) := by
  have hcos_gt : (1 / 2 : ℝ) < Real.cos δ := by
    rw [← Real.cos_pi_div_three]
    exact Real.strictAntiOn_cos ⟨hδ0, by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hδlt
  have hinner_term : ∀ i ∈ T,
      Real.cos δ ≤ inner ℝ (α i • unitDir (θ i)) (unitDir θ_mid) := by
    intro i hi
    rw [real_inner_smul_left, inner_unitDir]
    have habs : |θ i - θ_mid| ≤ δ := abs_le.2 ⟨by linarith [(hθ i hi).1], by linarith [(hθ i hi).2]⟩
    have hcos_ge : Real.cos δ ≤ Real.cos (θ i - θ_mid) := by
      rw [← Real.cos_abs (θ i - θ_mid)]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
        ⟨hδ0, by linarith [Real.pi_pos]⟩ habs
    have hcos_nn : 0 ≤ Real.cos δ := by linarith
    nlinarith [hα i hi, hcos_ge, hcos_nn]
  have hge_card : (T.card : ℝ) * Real.cos δ ≤ ‖∑ i ∈ T, α i • unitDir (θ i)‖ := by
    have hcs : inner ℝ (∑ i ∈ T, α i • unitDir (θ i)) (unitDir θ_mid) ≤
        ‖∑ i ∈ T, α i • unitDir (θ i)‖ := by
      have h := real_inner_le_norm (∑ i ∈ T, α i • unitDir (θ i)) (unitDir θ_mid)
      rwa [norm_unitDir, mul_one] at h
    have hsum : (T.card : ℝ) * Real.cos δ ≤
        inner ℝ (∑ i ∈ T, α i • unitDir (θ i)) (unitDir θ_mid) := by
      rw [sum_inner]
      calc (T.card : ℝ) * Real.cos δ
          = ∑ _i ∈ T, Real.cos δ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ T, inner ℝ (α i • unitDir (θ i)) (unitDir θ_mid) :=
            Finset.sum_le_sum hinner_term
    exact hsum.trans hcs
  have hgt_two : 2 ≤ T.card → (1 : ℝ) < ‖∑ i ∈ T, α i • unitDir (θ i)‖ := by
    intro h2
    have h2R : (2 : ℝ) ≤ (T.card : ℝ) := by exact_mod_cast h2
    nlinarith
  refine ⟨fun hne => ?_, hgt_two⟩
  by_cases h1 : T.card = 1
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h1
    simp only [Finset.sum_singleton, norm_smul, Real.norm_eq_abs, norm_unitDir, mul_one]
    have hαi := hα i (Finset.mem_singleton_self i)
    rw [abs_of_nonneg (by linarith)]
    exact hαi
  · have h2 : 2 ≤ T.card := by
      have hpos : 0 < T.card := Finset.card_pos.2 hne
      omega
    exact (hgt_two h2).le

/-! ### 2. `6k`-th Root Unit Vectors, Planar Symmetries, and Window Points -/

/-- Angular step `h_k = π / (3k)` (`60° / k`). -/
noncomputable def step (k : ℕ) : ℝ := Real.pi / (3 * (k : ℝ))

/-- The `m`-th `6k`-th root of unity vector `u_m = unitDir (m * π / (3k))`. -/
noncomputable def uVec (k : ℕ) (m : ℤ) : Plane :=
  unitDir ((m : ℝ) * step k)

/-- Circumradius of the regular unit-side `6k`-gon: `R_k = 1 / (2 sin(π / (6k)))`. -/
noncomputable def radiusK (k : ℕ) : ℝ :=
  1 / (2 * Real.sin (Real.pi / (6 * (k : ℝ))))

/-- Diameter of the regular unit-side `6k`-gon: `D_k = 1 / sin(π / (6k))`. -/
noncomputable def diamK (k : ℕ) : ℝ :=
  1 / Real.sin (Real.pi / (6 * (k : ℝ)))

lemma step_pos {k : ℕ} (hk : 1 ≤ k) : 0 < step k := by
  unfold step
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  exact div_pos Real.pi_pos (by positivity)

lemma k_mul_step {k : ℕ} (hk : 1 ≤ k) : (k : ℝ) * step k = Real.pi / 3 := by
  unfold step
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  field_simp

lemma sin_pi_div_6k_pos {k : ℕ} (hk : 1 ≤ k) : 0 < Real.sin (Real.pi / (6 * (k : ℝ))) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    positivity
  · have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h6 : (6 : ℝ) ≤ 6 * (k : ℝ) := by linarith
    have hlt : Real.pi / (6 * (k : ℝ)) ≤ Real.pi / 6 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) h6
    linarith [Real.pi_pos]

lemma diamK_eq_two_mul_radiusK (k : ℕ) : diamK k = 2 * radiusK k := by
  unfold diamK radiusK; ring

lemma radiusK_pos {k : ℕ} (hk : 1 ≤ k) : 0 < radiusK k := by
  unfold radiusK; exact div_pos one_pos (mul_pos two_pos (sin_pi_div_6k_pos hk))

lemma diamK_pos {k : ℕ} (hk : 1 ≤ k) : 0 < diamK k := by
  rw [diamK_eq_two_mul_radiusK]; linarith [radiusK_pos hk]

lemma uVec_add_mul_6k {k : ℕ} (hk : 1 ≤ k) (m z : ℤ) :
    uVec k (m + z * (6 * (k : ℤ))) = uVec k m := by
  unfold uVec step
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have harg : (((m + z * (6 * (k : ℤ)) : ℤ) : ℝ) * (Real.pi / (3 * (k : ℝ)))) =
      (m : ℝ) * (Real.pi / (3 * (k : ℝ))) + (z : ℝ) * (2 * Real.pi) := by
    push_cast; field_simp; ring
  rw [harg, unitDir_add_int_two_pi]

lemma uVec_add_6k {k : ℕ} (hk : 1 ≤ k) (m : ℤ) : uVec k (m + 6 * (k : ℤ)) = uVec k m := by
  simpa using uVec_add_mul_6k hk m 1

lemma uVec_add_3k {k : ℕ} (hk : 1 ≤ k) (m : ℤ) : uVec k (m + 3 * (k : ℤ)) = -uVec k m := by
  unfold uVec step
  have hkR : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have harg : (((m + 3 * (k : ℤ) : ℤ) : ℝ) * (Real.pi / (3 * (k : ℝ)))) =
      (m : ℝ) * (Real.pi / (3 * (k : ℝ))) + Real.pi := by
    push_cast; field_simp
  rw [harg, unitDir_add_pi]

lemma uVec_eq_iff_mod {k : ℕ} (hk : 1 ≤ k) {a b : ℤ} :
    uVec k a = uVec k b ↔ (6 * (k : ℤ)) ∣ (a - b) := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  constructor
  · intro heq
    have hcos : Real.cos (((a - b : ℤ) : ℝ) * step k) = 1 := by
      have h1 : inner ℝ (uVec k a) (uVec k b) = 1 := by
        rw [heq, real_inner_self_eq_norm_sq, uVec, norm_unitDir, one_pow]
      rw [uVec, uVec, inner_unitDir] at h1
      have hsub : (a : ℝ) * step k - (b : ℝ) * step k = ((a - b : ℤ) : ℝ) * step k := by
        push_cast; ring
      rwa [hsub] at h1
    rw [Real.cos_eq_one_iff] at hcos
    rcases hcos with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    unfold step at hz
    have hpi : 0 < Real.pi := Real.pi_pos
    have hR : ((a - b : ℤ) : ℝ) = ((6 * (k : ℤ) * z : ℤ) : ℝ) := by
      have h1 : ((a - b : ℤ) : ℝ) * Real.pi = (z : ℝ) * (2 * Real.pi) * (3 * (k : ℝ)) := by
        have h2 : ((a - b : ℤ) : ℝ) * Real.pi / (3 * (k : ℝ)) = (z : ℝ) * (2 * Real.pi) := by
          rw [mul_div_assoc]; exact hz.symm
        exact (div_eq_iff (by positivity : (3 * (k : ℝ)) ≠ 0)).1 h2
      push_cast at h1 ⊢
      nlinarith
    exact_mod_cast hR
  · rintro ⟨z, hz⟩
    have ha : a = b + z * (6 * (k : ℤ)) := by linarith
    rw [ha, uVec_add_mul_6k hk]

/-- Rotation by `s * step k` as a planar linear isometry equivalence. -/
noncomputable def rotStep (k : ℕ) (s : ℤ) : Plane ≃ₗᵢ[ℝ] Plane :=
  let θ : ℝ := (s : ℝ) * step k
  { toFun := fun v => !₂[Real.cos θ * v 0 - Real.sin θ * v 1,
                         Real.sin θ * v 0 + Real.cos θ * v 1]
    map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring
    invFun := fun v => !₂[Real.cos θ * v 0 + Real.sin θ * v 1,
                          -Real.sin θ * v 0 + Real.cos θ * v 1]
    left_inv := fun v => by
      ext i; fin_cases i
      · change Real.cos θ * (Real.cos θ * v 0 - Real.sin θ * v 1) +
            Real.sin θ * (Real.sin θ * v 0 + Real.cos θ * v 1) = v 0
        linear_combination (v 0) * Real.cos_sq_add_sin_sq θ
      · change -Real.sin θ * (Real.cos θ * v 0 - Real.sin θ * v 1) +
            Real.cos θ * (Real.sin θ * v 0 + Real.cos θ * v 1) = v 1
        linear_combination (v 1) * Real.cos_sq_add_sin_sq θ
    right_inv := fun v => by
      ext i; fin_cases i
      · change Real.cos θ * (Real.cos θ * v 0 + Real.sin θ * v 1) -
            Real.sin θ * (-Real.sin θ * v 0 + Real.cos θ * v 1) = v 0
        linear_combination (v 0) * Real.cos_sq_add_sin_sq θ
      · change Real.sin θ * (Real.cos θ * v 0 + Real.sin θ * v 1) +
            Real.cos θ * (-Real.sin θ * v 0 + Real.cos θ * v 1) = v 1
        linear_combination (v 1) * Real.cos_sq_add_sin_sq θ
    norm_map' := fun v => by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      change (Real.cos θ * v 0 - Real.sin θ * v 1) ^ 2 +
          (Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2
      linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq θ }

lemma rotStep_unitDir (k : ℕ) (s : ℤ) (φ : ℝ) :
    rotStep k s (unitDir φ) = unitDir (φ + (s : ℝ) * step k) := by
  ext i; fin_cases i
  · change Real.cos ((s : ℝ) * step k) * Real.cos φ - Real.sin ((s : ℝ) * step k) * Real.sin φ =
        Real.cos (φ + (s : ℝ) * step k)
    rw [Real.cos_add]; ring
  · change Real.sin ((s : ℝ) * step k) * Real.cos φ + Real.cos ((s : ℝ) * step k) * Real.sin φ =
        Real.sin (φ + (s : ℝ) * step k)
    rw [Real.sin_add]; ring

lemma rotStep_uVec (k : ℕ) (s m : ℤ) : rotStep k s (uVec k m) = uVec k (m + s) := by
  unfold uVec
  rw [rotStep_unitDir]
  congr 1; push_cast; ring

/-- Reflection across the line at half-angle `α / 2` (`unitDir θ ↦ unitDir (α - θ)`). -/
noncomputable def reflAngle (α : ℝ) : Plane ≃ₗᵢ[ℝ] Plane :=
  { toFun := fun v => !₂[Real.cos α * v 0 + Real.sin α * v 1,
                         Real.sin α * v 0 - Real.cos α * v 1]
    map_add' := fun u v => by ext i; fin_cases i <;> simp <;> ring
    map_smul' := fun c v => by ext i; fin_cases i <;> simp <;> ring
    invFun := fun v => !₂[Real.cos α * v 0 + Real.sin α * v 1,
                          Real.sin α * v 0 - Real.cos α * v 1]
    left_inv := fun v => by
      ext i; fin_cases i
      · change Real.cos α * (Real.cos α * v 0 + Real.sin α * v 1) +
            Real.sin α * (Real.sin α * v 0 - Real.cos α * v 1) = v 0
        linear_combination (v 0) * Real.cos_sq_add_sin_sq α
      · change Real.sin α * (Real.cos α * v 0 + Real.sin α * v 1) -
            Real.cos α * (Real.sin α * v 0 - Real.cos α * v 1) = v 1
        linear_combination (v 1) * Real.cos_sq_add_sin_sq α
    right_inv := fun v => by
      ext i; fin_cases i
      · change Real.cos α * (Real.cos α * v 0 + Real.sin α * v 1) +
            Real.sin α * (Real.sin α * v 0 - Real.cos α * v 1) = v 0
        linear_combination (v 0) * Real.cos_sq_add_sin_sq α
      · change Real.sin α * (Real.cos α * v 0 + Real.sin α * v 1) -
            Real.cos α * (Real.sin α * v 0 - Real.cos α * v 1) = v 1
        linear_combination (v 1) * Real.cos_sq_add_sin_sq α
    norm_map' := fun v => by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      change (Real.cos α * v 0 + Real.sin α * v 1) ^ 2 +
          (Real.sin α * v 0 - Real.cos α * v 1) ^ 2 = v 0 ^ 2 + v 1 ^ 2
      linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq α }

lemma reflAngle_unitDir (α φ : ℝ) : reflAngle α (unitDir φ) = unitDir (α - φ) := by
  ext i; fin_cases i
  · change Real.cos α * Real.cos φ + Real.sin α * Real.sin φ = Real.cos (α - φ)
    rw [Real.cos_sub]
  · change Real.sin α * Real.cos φ - Real.cos α * Real.sin φ = Real.sin (α - φ)
    rw [Real.sin_sub]

/-- Dihedral shift action on a layer permutation `π : Fin k ≃ ZMod k`. -/
def shiftPerm {k : ℕ} (s : ZMod k) (π : Fin k ≃ ZMod k) : Fin k ≃ ZMod k :=
  π.trans (Equiv.addRight s)

/-- Dihedral negation action on a layer permutation `π : Fin k ≃ ZMod k`. -/
def negPerm {k : ℕ} (π : Fin k ≃ ZMod k) : Fin k ≃ ZMod k :=
  π.trans (Equiv.neg (ZMod k))

/-- Given `π : Fin k ≃ ZMod k`, layer `r ≤ k`, and window start `m : ℤ`, `winPt π r m` is the
sum of `uVec k (m + j)` over all `j ∈ Finset.range k` whose residue `(m + j : ZMod k)` lies in
the `r`-th prefix `S_r = {π i | i.1 < r}`. -/
noncomputable def winPt {k : ℕ} (π : Fin k ≃ ZMod k) (r : ℕ) (m : ℤ) : Plane :=
  ∑ j ∈ (Finset.range k).filter (fun (j : ℕ) => (π.symm ((m + (j : ℤ) : ℤ) : ZMod k)).1 < r),
    uVec k (m + (j : ℤ))

/-- Unique representative in `[m, m + k - 1]` congruent to `t (mod k)`. -/
def winRep (k : ℕ) (m : ℤ) (t : ℕ) : ℤ :=
  m + (((t : ℤ) - m) % (k : ℤ))

lemma winRep_mod {k : ℕ} (_hk : 1 ≤ k) (m : ℤ) (t : ℕ) :
    ((winRep k m t : ℤ) : ZMod k) = (t : ZMod k) := by
  unfold winRep
  have hdiv : (k : ℤ) ∣ (m + (((t : ℤ) - m) % (k : ℤ)) - (t : ℤ)) := by
    refine ⟨-(((t : ℤ) - m) / (k : ℤ)), ?_⟩
    linarith [Int.mul_ediv_add_emod ((t : ℤ) - m) (k : ℤ)]
  have hcast : ((m + (((t : ℤ) - m) % (k : ℤ)) - (t : ℤ) : ℤ) : ZMod k) = 0 := by
    rwa [ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [Int.cast_sub, Int.cast_natCast] at hcast
  exact sub_eq_zero.1 hcast

lemma winRep_zero {k : ℕ} {t : ℕ} (ht : t < k) : winRep k 0 t = (t : ℤ) := by
  unfold winRep
  simp only [zero_add, sub_zero]
  exact Int.emod_eq_of_lt (by omega) (by exact_mod_cast ht)

lemma winRep_eq_explicit {k : ℕ} (_hk : 1 ≤ k) {q ρ t : ℕ} (hρ : ρ < k) (ht : t < k) :
    winRep k ((q : ℤ) * (k : ℤ) + (ρ : ℤ)) t =
      if ρ ≤ t then (q : ℤ) * (k : ℤ) + (t : ℤ) else ((q : ℤ) + 1) * (k : ℤ) + (t : ℤ) := by
  unfold winRep
  split_ifs with hle
  · have hmod : ((t : ℤ) - ((q : ℤ) * (k : ℤ) + (ρ : ℤ))) % (k : ℤ) = (t : ℤ) - (ρ : ℤ) := by
      have h1 : (t : ℤ) - ((q : ℤ) * (k : ℤ) + (ρ : ℤ)) =
          ((t : ℤ) - (ρ : ℤ)) + (-q : ℤ) * (k : ℤ) := by ring
      rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod]; ring
  · have hmod : ((t : ℤ) - ((q : ℤ) * (k : ℤ) + (ρ : ℤ))) % (k : ℤ) =
        (k : ℤ) + (t : ℤ) - (ρ : ℤ) := by
      have h1 : (t : ℤ) - ((q : ℤ) * (k : ℤ) + (ρ : ℤ)) =
          ((k : ℤ) + (t : ℤ) - (ρ : ℤ)) + (-(q : ℤ) - 1) * (k : ℤ) := by ring
      rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hmod]; ring

/-- Residue-indexed form of `winPt`. -/
lemma winPt_eq_sum_residues {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k) (r : ℕ) (m : ℤ) :
    winPt π r m =
      ∑ t ∈ (Finset.range k).filter (fun (t : ℕ) => (π.symm (t : ZMod k)).1 < r),
        uVec k (winRep k m t) := by
  unfold winPt
  have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast (by omega : 0 < k)
  refine Finset.sum_bij
    (fun j _ => ((m + (j : ℤ)) % (k : ℤ)).toNat)
    (fun j hj => ?_)
    (fun j₁ hj₁ j₂ hj₂ heq => ?_)
    (fun t ht => ?_)
    (fun j hj => ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    have hnn : 0 ≤ (m + (j : ℤ)) % (k : ℤ) := Int.emod_nonneg _ (ne_of_gt hkZ)
    have hlt : (m + (j : ℤ)) % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos _ hkZ
    refine ⟨by omega, ?_⟩
    have hcast : ((((m + (j : ℤ)) % (k : ℤ)).toNat : ℕ) : ZMod k) = ((m + (j : ℤ) : ℤ) : ZMod k) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn]
      have hdiv : (k : ℤ) ∣ ((m + (j : ℤ)) % (k : ℤ) - (m + (j : ℤ))) := by
        refine ⟨-((m + (j : ℤ)) / (k : ℤ)), ?_⟩
        linarith [Int.mul_ediv_add_emod (m + (j : ℤ)) (k : ℤ)]
      have hz : (((m + (j : ℤ)) % (k : ℤ) - (m + (j : ℤ)) : ℤ) : ZMod k) = 0 := by
        rwa [ZMod.intCast_zmod_eq_zero_iff_dvd]
      rw [Int.cast_sub] at hz
      exact sub_eq_zero.1 hz
    rw [hcast]
    exact hj.2
  · simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    have hnn₁ : 0 ≤ (m + (j₁ : ℤ)) % (k : ℤ) := Int.emod_nonneg _ (ne_of_gt hkZ)
    have hnn₂ : 0 ≤ (m + (j₂ : ℤ)) % (k : ℤ) := Int.emod_nonneg _ (ne_of_gt hkZ)
    have hmod : (m + (j₁ : ℤ)) % (k : ℤ) = (m + (j₂ : ℤ)) % (k : ℤ) := by omega
    have hsub : ((j₁ : ℤ) - (j₂ : ℤ)) % (k : ℤ) = 0 := by
      have h1 : (m + (j₁ : ℤ)) - (m + (j₂ : ℤ)) = (j₁ : ℤ) - (j₂ : ℤ) := by ring
      rw [← h1, Int.sub_emod, hmod, sub_self, Int.zero_emod]
    have hdvd : (k : ℤ) ∣ ((j₁ : ℤ) - (j₂ : ℤ)) := Int.dvd_of_emod_eq_zero hsub
    rcases hdvd with ⟨q, hq⟩
    have hj₁Z : (j₁ : ℤ) < (k : ℤ) := by exact_mod_cast hj₁.1
    have hj₂Z : (j₂ : ℤ) < (k : ℤ) := by exact_mod_cast hj₂.1
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    omega
  · simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
    let jZ : ℤ := ((t : ℤ) - m) % (k : ℤ)
    have hjnn : 0 ≤ jZ := Int.emod_nonneg _ (ne_of_gt hkZ)
    have hjlt : jZ < (k : ℤ) := Int.emod_lt_of_pos _ hkZ
    refine ⟨jZ.toNat, ⟨by omega, ?_⟩, ?_⟩
    · have heqZ : ((m + (jZ.toNat : ℤ) : ℤ) : ZMod k) = (t : ZMod k) := by
        have h1 : m + (jZ.toNat : ℤ) = winRep k m t := by
          unfold winRep; dsimp [jZ]; omega
        rw [h1, winRep_mod hk]
      rw [heqZ]; exact ht.2
    · have h1 : (m + (jZ.toNat : ℤ)) % (k : ℤ) = (t : ℤ) := by
        have h2 : m + (jZ.toNat : ℤ) = winRep k m t := by
          unfold winRep; dsimp [jZ]; omega
        rw [h2]
        have hdiv : (k : ℤ) ∣ (winRep k m t - (t : ℤ)) := by
          have hz : ((winRep k m t - (t : ℤ) : ℤ) : ZMod k) = 0 := by
            push_cast; rw [winRep_mod hk, sub_self]
          exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hz
        rcases hdiv with ⟨q, hq⟩
        have h3 : winRep k m t = (t : ℤ) + q * (k : ℤ) := by linarith
        rw [h3, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hj
    congr 1
    unfold winRep
    have hnn : 0 ≤ (m + (j : ℤ)) % (k : ℤ) := Int.emod_nonneg _ (ne_of_gt hkZ)
    have hmod : (((((m + (j : ℤ)) % (k : ℤ)).toNat : ℕ) : ℤ) - m) % (k : ℤ) = (j : ℤ) := by
      rw [Int.toNat_of_nonneg hnn]
      have h1 : ((m + (j : ℤ)) % (k : ℤ) - m) % (k : ℤ) = (j : ℤ) % (k : ℤ) := by
        rw [Int.sub_emod, Int.emod_emod, ← Int.sub_emod, add_sub_cancel_left]
      rw [h1, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hj.1)]
    rw [hmod]

lemma winPt_zero_layer {k : ℕ} (π : Fin k ≃ ZMod k) (m : ℤ) : winPt π 0 m = 0 := by
  unfold winPt; simp

lemma winPt_add_6k {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k) (r : ℕ) (m : ℤ) :
    winPt π r (m + 6 * (k : ℤ)) = winPt π r m := by
  unfold winPt
  have hcast : ∀ j : ℕ, ((m + 6 * (k : ℤ) + (j : ℤ) : ℤ) : ZMod k) = ((m + (j : ℤ) : ℤ) : ZMod k) := by
    intro j
    have h1 : m + 6 * (k : ℤ) + (j : ℤ) = (m + (j : ℤ)) + 6 * (k : ℤ) := by ring
    rw [h1]; push_cast; simp
  simp_rw [hcast]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : m + 6 * (k : ℤ) + (j : ℤ) = (m + (j : ℤ)) + 6 * (k : ℤ) := by ring
  rw [h1, uVec_add_6k hk]

lemma winPt_add_mul_6k {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k) (r : ℕ) (m z : ℤ) :
    winPt π r (m + z * (6 * (k : ℤ))) = winPt π r m := by
  unfold winPt
  have hcast : ∀ j : ℕ,
      ((m + z * (6 * (k : ℤ)) + (j : ℤ) : ℤ) : ZMod k) = ((m + (j : ℤ) : ℤ) : ZMod k) := by
    intro j
    have h1 : m + z * (6 * (k : ℤ)) + (j : ℤ) = (m + (j : ℤ)) + (6 * z) * (k : ℤ) := by ring
    rw [h1]; push_cast; simp
  simp_rw [hcast]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : m + z * (6 * (k : ℤ)) + (j : ℤ) = (m + (j : ℤ)) + z * (6 * (k : ℤ)) := by ring
  rw [h1, uVec_add_mul_6k hk]

lemma rotStep_winPt {k : ℕ} (π : Fin k ≃ ZMod k) (r : ℕ) (m s : ℤ) :
    rotStep k s (winPt π r m) = winPt (shiftPerm (s : ZMod k) π) r (m + s) := by
  unfold winPt shiftPerm
  rw [map_sum]
  have hfilt : ∀ j : ℕ,
      ((π.trans (Equiv.addRight (s : ZMod k))).symm ((m + s + (j : ℤ) : ℤ) : ZMod k)).1 =
        (π.symm ((m + (j : ℤ) : ℤ) : ZMod k)).1 := by
    intro j
    simp only [Equiv.symm_trans_apply, Equiv.addRight_symm, Equiv.coe_addRight]
    congr 2; push_cast; ring
  simp_rw [hfilt]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [rotStep_uVec]
  congr 1; ring

lemma reflAngle_winPt {k : ℕ} (_hk : 1 ≤ k) (π : Fin k ≃ ZMod k) (r : ℕ) (m : ℤ) :
    reflAngle ((k : ℝ) * step k) (winPt π r m) = winPt (negPerm π) r (1 - m) := by
  unfold winPt negPerm
  rw [map_sum]
  refine Finset.sum_bij (fun j _ => k - 1 - j) (fun j hj => ?_) (fun j₁ hj₁ j₂ hj₂ h => ?_)
    (fun j' hj' => ?_) (fun j hj => ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    refine ⟨by omega, ?_⟩
    simp only [Equiv.symm_trans_apply, Equiv.neg_symm, Equiv.neg_apply]
    have hcast : -((1 - m + ((k - 1 - j : ℕ) : ℤ) : ℤ) : ZMod k) = ((m + (j : ℤ) : ℤ) : ZMod k) := by
      have h1 : (1 - m + ((k - 1 - j : ℕ) : ℤ)) = (k : ℤ) - (m + (j : ℤ)) := by omega
      rw [h1]; push_cast; simp
    rw [hcast]
    exact hj.2
  · simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂
    omega
  · simp only [Finset.mem_filter, Finset.mem_range] at hj' ⊢
    refine ⟨k - 1 - j', ⟨by omega, ?_⟩, by omega⟩
    have hcast : ((m + ((k - 1 - j' : ℕ) : ℤ) : ℤ) : ZMod k) = -((1 - m + (j' : ℤ) : ℤ) : ZMod k) := by
      have h1 : m + ((k - 1 - j' : ℕ) : ℤ) = (k : ℤ) - (1 - m + (j' : ℤ)) := by omega
      rw [h1]; push_cast; simp
    rw [hcast]
    simpa only [Equiv.symm_trans_apply, Equiv.neg_symm, Equiv.neg_apply] using hj'.2
  · simp only [Finset.mem_filter, Finset.mem_range] at hj
    unfold uVec
    rw [reflAngle_unitDir]
    congr 1
    have h1 : (k : ℤ) - (m + (j : ℤ)) = 1 - m + ((k - 1 - j : ℕ) : ℤ) := by omega
    have hR : (k : ℝ) - ((m : ℝ) + (j : ℝ)) = 1 - (m : ℝ) + ((k - 1 - j : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast
    rw [← sub_mul, hR]

/-- Layer `r` of `curvedHex π`: all window points at layer `r` (`0 ≤ r ≤ k`). -/
noncomputable def layer {k : ℕ} (π : Fin k ≃ ZMod k) (r : ℕ) : Finset Plane :=
  (Finset.range (6 * k)).image (fun (m : ℕ) => winPt π r (m : ℤ))

/-- The Lubachevsky–Graham `n_k = 1 + 3k(k+1)` curved hexagonal configuration `P_k(π)`. -/
noncomputable def curvedHex {k : ℕ} (π : Fin k ≃ ZMod k) : Finset Plane :=
  (Finset.range (k + 1)).biUnion (fun r => layer π r)

lemma mem_layer_iff {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k) (r : ℕ) (x : Plane) :
    x ∈ layer π r ↔ ∃ m : ℤ, winPt π r m = x := by
  unfold layer
  simp only [Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨m, _, rfl⟩; exact ⟨m, rfl⟩
  · rintro ⟨m, rfl⟩
    set M : ℤ := 6 * (k : ℤ)
    have hMpos : 0 < M := by dsimp [M]; omega
    have hnn : 0 ≤ m % M := Int.emod_nonneg m (ne_of_gt hMpos)
    have hlt : m % M < M := Int.emod_lt_of_pos m hMpos
    have htoNat : ((m % M).toNat : ℤ) = m % M := Int.toNat_of_nonneg hnn
    refine ⟨(m % M).toNat, by omega, ?_⟩
    have hm : m = ((m % M).toNat : ℤ) + (m / M) * M := by
      have h1 := Int.mul_ediv_add_emod m M
      linarith
    conv_rhs => rw [hm]
    exact (winPt_add_mul_6k hk π r _ _).symm

lemma rotStep_image_layer {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k) (r : ℕ) (s : ℤ) :
    (layer π r).image (rotStep k s) = layer (shiftPerm (s : ZMod k) π) r := by
  ext x
  simp only [Finset.mem_image, mem_layer_iff hk]
  constructor
  · rintro ⟨y, ⟨m, rfl⟩, rfl⟩
    exact ⟨m + s, (rotStep_winPt π r m s).symm⟩
  · rintro ⟨m, rfl⟩
    refine ⟨winPt π r (m - s), ⟨m - s, rfl⟩, ?_⟩
    rw [rotStep_winPt, sub_add_cancel]

lemma reflAngle_image_layer {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k) (r : ℕ) :
    (layer π r).image (reflAngle ((k : ℝ) * step k)) = layer (negPerm π) r := by
  ext x
  simp only [Finset.mem_image, mem_layer_iff hk]
  constructor
  · rintro ⟨y, ⟨m, rfl⟩, rfl⟩
    exact ⟨1 - m, (reflAngle_winPt hk π r m).symm⟩
  · rintro ⟨m, rfl⟩
    refine ⟨winPt π r (1 - m), ⟨1 - m, rfl⟩, ?_⟩
    rw [reflAngle_winPt hk, sub_sub_cancel]

lemma rotStep_image_curvedHex {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k) (s : ℤ) :
    (curvedHex π).image (rotStep k s) = curvedHex (shiftPerm (s : ZMod k) π) := by
  ext x
  simp only [curvedHex, Finset.mem_image, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨y, ⟨r, hr, hyr⟩, rfl⟩
    exact ⟨r, hr, rotStep_image_layer hk π r s ▸ Finset.mem_image_of_mem _ hyr⟩
  · rintro ⟨r, hr, hxr⟩
    rw [← rotStep_image_layer hk π r s] at hxr
    rcases Finset.mem_image.1 hxr with ⟨y, hyr, rfl⟩
    exact ⟨y, ⟨r, hr, hyr⟩, rfl⟩

lemma reflAngle_image_curvedHex {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k) :
    (curvedHex π).image (reflAngle ((k : ℝ) * step k)) = curvedHex (negPerm π) := by
  ext x
  simp only [curvedHex, Finset.mem_image, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨y, ⟨r, hr, hyr⟩, rfl⟩
    exact ⟨r, hr, reflAngle_image_layer hk π r ▸ Finset.mem_image_of_mem _ hyr⟩
  · rintro ⟨r, hr, hxr⟩
    rw [← reflAngle_image_layer hk π r] at hxr
    rcases Finset.mem_image.1 hxr with ⟨y, hyr, rfl⟩
    exact ⟨y, ⟨r, hr, hyr⟩, rfl⟩

/-! ### 3. Core `120° - 60°/k` Cone Separation & Unit-Edge Characterization -/

/-- Exact `6k`-gon chord coefficient: `2 * sin (c * π / 6) ≥ 1` for `c ∈ {1, 2, 3, 4, 5}`. -/
private lemma two_mul_sin_c_pi_div_six_ge_one {c : ℕ} (hc1 : 1 ≤ c) (hc5 : c ≤ 5) :
    (1 : ℝ) ≤ 2 * Real.sin ((c : ℝ) * Real.pi / 6) := by
  interval_cases c
  · simp [Real.sin_pi_div_six]
  · rw [show ((2 : ℕ) : ℝ) * Real.pi / 6 = Real.pi / 3 by ring, Real.sin_pi_div_three]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  · rw [show ((3 : ℕ) : ℝ) * Real.pi / 6 = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  · have harg : ((4 : ℕ) : ℝ) * Real.pi / 6 = Real.pi - Real.pi / 3 := by ring
    rw [harg, Real.sin_pi_sub, Real.sin_pi_div_three]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  · have harg : ((5 : ℕ) : ℝ) * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
    rw [harg, Real.sin_pi_sub, Real.sin_pi_div_six]
    norm_num

/-- Chord difference of two `uVec`s separated by `c * k` steps (`1 ≤ c ≤ 5`). -/
private lemma uVec_add_ck_sub {k : ℕ} (hk : 1 ≤ k) (t : ℕ) (c : ℕ) :
    uVec k ((c : ℤ) * (k : ℤ) + (t : ℤ)) - uVec k (t : ℤ) =
      (2 * Real.sin ((c : ℝ) * Real.pi / 6)) •
        unitDir (((t : ℝ) + ((c : ℝ) + 3) * (k : ℝ) / 2) * step k) := by
  unfold uVec
  have hks := k_mul_step hk
  have h1 : (((c : ℤ) * (k : ℤ) + (t : ℤ) : ℤ) : ℝ) * step k =
      (t : ℝ) * step k + (c : ℝ) * (Real.pi / 3) := by
    push_cast; rw [← hks]; ring
  rw [Int.cast_natCast, h1, unitDir_sub_unitDir]
  congr 1
  · congr 2; ring
  · congr 1
    have hpi : Real.pi = 3 * (k : ℝ) * step k := by linarith
    rw [hpi]; ring

/-- Base `m₁ = 0`, `m₂ = q*k + ρ` (`q < 6`, `ρ < k`) version of the `120° - 60°/k` cone theorem. -/
private lemma winPt_cone_zero {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {q ρ : ℕ} (hq : q < 6) (hρ : ρ < k) :
    let S₁ := (Finset.range k).filter (fun (t : ℕ) => (π.symm (t : ZMod k)).1 < r₁)
    let S₂ := (Finset.range k).filter (fun (t : ℕ) => (π.symm (t : ZMod k)).1 < r₂)
    let m₂ : ℤ := (q : ℤ) * (k : ℤ) + (ρ : ℤ)
    let T := S₂.filter (fun (t : ℕ) =>
      if t ∈ S₁ then uVec k (winRep k m₂ t) ≠ uVec k (t : ℤ) else True)
    (T.Nonempty → (1 : ℝ) ≤ ‖winPt π r₂ m₂ - winPt π r₁ 0‖) ∧
    (2 ≤ T.card → (1 : ℝ) < ‖winPt π r₂ m₂ - winPt π r₁ 0‖) ∧
    (T.card = 0 → winPt π r₂ m₂ = winPt π r₁ 0) ∧
    (∀ t, T = {t} →
      winPt π r₂ m₂ - winPt π r₁ 0 =
        if t ∈ S₁ then uVec k (winRep k m₂ t) - uVec k (t : ℤ) else uVec k (winRep k m₂ t)) := by
  intro S₁ S₂ m₂ T
  have hSsub : S₁ ⊆ S₂ := fun t ht => by
    simp only [S₁, S₂, Finset.mem_filter] at ht ⊢
    exact ⟨ht.1, lt_of_lt_of_le ht.2 hr⟩
  have hdiff_sum :
      winPt π r₂ m₂ - winPt π r₁ 0 =
        ∑ t ∈ T, if t ∈ S₁ then uVec k (winRep k m₂ t) - uVec k (t : ℤ) else uVec k (winRep k m₂ t) := by
    rw [winPt_eq_sum_residues hk π r₂ m₂, winPt_eq_sum_residues hk π r₁ 0]
    have h0 : ∑ t ∈ S₁, uVec k (winRep k 0 t) = ∑ t ∈ S₁, uVec k (t : ℤ) :=
      Finset.sum_congr rfl fun t ht => by
        rw [winRep_zero (Finset.mem_range.1 (Finset.mem_filter.1 ht).1)]
    rw [h0]
    have hsplit : ∑ t ∈ S₂, uVec k (winRep k m₂ t) - ∑ t ∈ S₁, uVec k (t : ℤ) =
        ∑ t ∈ S₂, (if t ∈ S₁ then uVec k (winRep k m₂ t) - uVec k (t : ℤ) else uVec k (winRep k m₂ t)) := by
      rw [← Finset.sum_sdiff hSsub]
      rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hSsub]
      have hsdiff : S₂.filter (fun (t : ℕ) => t ∉ S₁) = S₂ \ S₁ := by
        ext t; simp [Finset.mem_sdiff]
      rw [hsdiff, Finset.sum_sub_distrib]
      abel
    rw [hsplit]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun t htS₂ htT => ?_
    simp only [T, Finset.mem_filter, htS₂, true_and] at htT
    split_ifs with htS₁
    · simp only [htS₁, ↓reduceIte, not_not] at htT
      rw [htT, sub_self]
    · simp only [htS₁, ↓reduceIte] at htT
      exact (htT trivial).elim
  have hcard0 : T.card = 0 → winPt π r₂ m₂ = winPt π r₁ 0 := by
    intro h0
    have hTempty : T = ∅ := Finset.card_eq_zero.1 h0
    rw [hTempty, Finset.sum_empty] at hdiff_sum
    exact sub_eq_zero.1 hdiff_sum
  have hsing : ∀ t, T = {t} →
      winPt π r₂ m₂ - winPt π r₁ 0 =
        if t ∈ S₁ then uVec k (winRep k m₂ t) - uVec k (t : ℤ) else uVec k (winRep k m₂ t) := by
    intro t ht
    rw [hdiff_sum, ht, Finset.sum_singleton]
  -- Define amplitude `α t` and closed-arc angle `θ t` for each `t ∈ T`
  let cOf (t : ℕ) : ℕ := if ρ ≤ t then q else q + 1
  let α : ℕ → ℝ := fun t =>
    if t ∈ S₁ then 2 * Real.sin ((cOf t : ℝ) * Real.pi / 6) else 1
  let posOf (t : ℕ) : ℝ :=
    if t ∈ S₁ then (t : ℝ) + ((cOf t : ℝ) + 3) * (k : ℝ) / 2
    else (cOf t : ℝ) * (k : ℝ) + (t : ℝ)
  let θ : ℕ → ℝ := fun t => posOf t * step k
  have hterm_eq : ∀ t ∈ T,
      (if t ∈ S₁ then uVec k (winRep k m₂ t) - uVec k (t : ℤ) else uVec k (winRep k m₂ t)) =
        α t • unitDir (θ t) := by
    intro t htT
    have htS₂ : t ∈ S₂ := (Finset.mem_filter.1 htT).1
    have htlt : t < k := Finset.mem_range.1 (Finset.mem_filter.1 htS₂).1
    have hrep : winRep k m₂ t = (cOf t : ℤ) * (k : ℤ) + (t : ℤ) := by
      dsimp only [m₂, cOf]
      rw [winRep_eq_explicit hk hρ htlt]
      split_ifs <;> push_cast <;> ring
    dsimp only [α, θ, posOf]
    split_ifs with htS₁
    · rw [hrep, uVec_add_ck_sub hk t (cOf t)]
    · rw [hrep, one_smul]; unfold uVec; congr 1; push_cast; ring
  have hcOf_bounds : ∀ t ∈ T, t ∈ S₁ → 1 ≤ cOf t ∧ cOf t ≤ 5 := by
    intro t htT htS₁
    have htS₂ : t ∈ S₂ := (Finset.mem_filter.1 htT).1
    have htlt : t < k := Finset.mem_range.1 (Finset.mem_filter.1 htS₂).1
    have hne : uVec k (winRep k m₂ t) ≠ uVec k (t : ℤ) := by
      have h1 := (Finset.mem_filter.1 htT).2
      simpa only [htS₁, ↓reduceIte] using h1
    have hrep : winRep k m₂ t = (cOf t : ℤ) * (k : ℤ) + (t : ℤ) := by
      dsimp only [m₂, cOf]
      rw [winRep_eq_explicit hk hρ htlt]
      split_ifs <;> push_cast <;> ring
    have hc_ne0 : cOf t ≠ 0 := by
      intro hc0; apply hne; rw [hrep, hc0]; simp
    have hc_ne6 : cOf t ≠ 6 := by
      intro hc6; apply hne; rw [hrep, hc6]
      have h6 : (((6 : ℕ) : ℤ) * (k : ℤ) + (t : ℤ)) = (t : ℤ) + 6 * (k : ℤ) := by
        rw [Nat.cast_ofNat]; ring
      rw [h6, uVec_add_6k hk]
    have hc_le6 : cOf t ≤ 6 := by dsimp [cOf]; split_ifs <;> omega
    omega
  have hα_ge : ∀ t ∈ T, (1 : ℝ) ≤ α t := by
    intro t htT
    dsimp only [α]
    split_ifs with htS₁
    · obtain ⟨h1, h5⟩ := hcOf_bounds t htT htS₁
      exact two_mul_sin_c_pi_div_six_ge_one h1 h5
    · exact le_rfl
  -- Choose the exact closed start position `p₀` depending on `q ∈ {0..5}` so all `posOf t ∈ [p₀, p₀ + 2k - 1]`
  let p₀ : ℝ :=
    match q with
    | 0 => (ρ : ℝ)
    | 1 => (k : ℝ) + (ρ : ℝ)
    | 2 => 2 * (k : ℝ) + (ρ : ℝ)
    | 3 => 3 * (k : ℝ)
    | 4 => if 2 * ρ ≤ k then 7 * (k : ℝ) / 2 + (ρ : ℝ) else 4 * (k : ℝ)
    | _ => 4 * (k : ℝ) + (ρ : ℝ)
  have hpos_bounds : ∀ t ∈ T, p₀ ≤ posOf t ∧ posOf t ≤ p₀ + 2 * (k : ℝ) - 1 := by
    intro t htT
    have htS₂ : t ∈ S₂ := (Finset.mem_filter.1 htT).1
    have htlt : t < k := Finset.mem_range.1 (Finset.mem_filter.1 htS₂).1
    have htR : (t : ℝ) ≤ (k : ℝ) - 1 := by
      have : t + 1 ≤ k := htlt
      have : (t : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have hρR : (ρ : ℝ) ≤ (k : ℝ) - 1 := by
      have : ρ + 1 ≤ k := hρ
      have : (ρ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast this
      linarith
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have hρ0 : (0 : ℝ) ≤ (ρ : ℝ) := Nat.cast_nonneg ρ
    by_cases htS₁ : t ∈ S₁
    · obtain ⟨hc1, hc5⟩ := hcOf_bounds t htT htS₁
      have hpos : posOf t = (t : ℝ) + ((cOf t : ℝ) + 3) * (k : ℝ) / 2 := by
        simp [posOf, htS₁]
      rw [hpos]
      by_cases hle : ρ ≤ t
      · have hleR : (ρ : ℝ) ≤ (t : ℝ) := by exact_mod_cast hle
        have hc : cOf t = q := by simp [cOf, hle]
        rw [hc] at hc1 hc5 ⊢
        interval_cases q <;> dsimp only [p₀] <;> push_cast
        · constructor <;> linarith
        · constructor <;> linarith
        · constructor <;> linarith
        · split_ifs with h2ρ
          · constructor <;> linarith
          · have h2ρR : (k : ℝ) < 2 * (ρ : ℝ) := by exact_mod_cast (by omega : k < 2 * ρ)
            constructor <;> linarith
        · constructor <;> linarith
      · have hltR : (t : ℝ) ≤ (ρ : ℝ) - 1 := by
          have : t + 1 ≤ ρ := by omega
          have : (t : ℝ) + 1 ≤ (ρ : ℝ) := by exact_mod_cast this
          linarith
        have hc : cOf t = q + 1 := by simp [cOf, hle]
        rw [hc] at hc1 hc5 ⊢
        interval_cases q <;> dsimp only [p₀] <;> push_cast
        · constructor <;> linarith
        · constructor <;> linarith
        · constructor <;> linarith
        · constructor <;> linarith
        · split_ifs with h2ρ
          · have h2ρR : 2 * (ρ : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2ρ
            constructor <;> linarith
          · constructor <;> linarith
        · omega
    · have hpos : posOf t = (cOf t : ℝ) * (k : ℝ) + (t : ℝ) := by
        simp [posOf, htS₁]
      rw [hpos]
      by_cases hle : ρ ≤ t
      · have hleR : (ρ : ℝ) ≤ (t : ℝ) := by exact_mod_cast hle
        have hc : cOf t = q := by simp [cOf, hle]
        rw [hc]
        interval_cases q <;> dsimp only [p₀] <;> push_cast
        · constructor <;> linarith
        · constructor <;> linarith
        · constructor <;> linarith
        · constructor <;> linarith
        · split_ifs with h2ρ
          · constructor <;> linarith
          · constructor <;> linarith
        · constructor <;> linarith
      · have hltR : (t : ℝ) ≤ (ρ : ℝ) - 1 := by
          have : t + 1 ≤ ρ := by omega
          have : (t : ℝ) + 1 ≤ (ρ : ℝ) := by exact_mod_cast this
          linarith
        have hc : cOf t = q + 1 := by simp [cOf, hle]
        rw [hc]
        interval_cases q <;> dsimp only [p₀] <;> push_cast
        · constructor <;> linarith
        · constructor <;> linarith
        · constructor <;> linarith
        · constructor <;> linarith
        · split_ifs with h2ρ
          · have h2ρR : 2 * (ρ : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2ρ
            constructor <;> linarith
          · constructor <;> linarith
        · constructor <;> linarith
  -- Apply the 3-line midpoint projection lemma on `[p₀ * step k, (p₀ + 2k - 1) * step k]`!
  set δ : ℝ := (2 * (k : ℝ) - 1) / 2 * step k
  set θ_mid : ℝ := (p₀ + (2 * (k : ℝ) - 1) / 2) * step k
  have hstep := step_pos hk
  have hδ0 : 0 ≤ δ := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [δ]; nlinarith
  have hδlt : δ < Real.pi / 3 := by
    dsimp [δ]
    have hks := k_mul_step hk
    have : (2 * (k : ℝ) - 1) / 2 * step k = (k : ℝ) * step k - step k / 2 := by ring
    linarith
  have hθ_in : ∀ t ∈ T, θ_mid - δ ≤ θ t ∧ θ t ≤ θ_mid + δ := by
    intro t htT
    obtain ⟨hlo, hhi⟩ := hpos_bounds t htT
    dsimp only [θ, θ_mid, δ]
    constructor <;> nlinarith
  have hsum_eq :
      winPt π r₂ m₂ - winPt π r₁ 0 = ∑ t ∈ T, α t • unitDir (θ t) := by
    rw [hdiff_sum]
    exact Finset.sum_congr rfl hterm_eq
  obtain ⟨hge1, hgt1⟩ := norm_sum_cone_bounds hδ0 hδlt hα_ge hθ_in
  rw [← hsum_eq] at hge1 hgt1
  exact ⟨hge1, hgt1, hcard0, hsing⟩

/-- **General `120° - 60°/k` Cone Theorem for Any Two Window Points (`r₁ ≤ r₂`):**
Rotates `(m₁, m₂)` to `(0, (m₂ - m₁) % 6k)` via `rotStep k (-m₁)`. -/
theorem dist_winPt_cone {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k)
    {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (m₁ m₂ : ℤ) :
    let π' := shiftPerm ((-m₁ : ℤ) : ZMod k) π
    let ΔZ := (m₂ - m₁) % (6 * (k : ℤ))
    let S₁ := (Finset.range k).filter (fun (t : ℕ) => (π'.symm (t : ZMod k)).1 < r₁)
    let S₂ := (Finset.range k).filter (fun (t : ℕ) => (π'.symm (t : ZMod k)).1 < r₂)
    let T := S₂.filter (fun (t : ℕ) =>
      if t ∈ S₁ then uVec k (winRep k ΔZ t) ≠ uVec k (t : ℤ) else True)
    (T.Nonempty → (1 : ℝ) ≤ dist (winPt π r₁ m₁) (winPt π r₂ m₂)) ∧
    (2 ≤ T.card → (1 : ℝ) < dist (winPt π r₁ m₁) (winPt π r₂ m₂)) ∧
    (T.card = 0 → winPt π r₁ m₁ = winPt π r₂ m₂) ∧
    (∀ t, T = {t} →
      rotStep k (-m₁) (winPt π r₂ m₂ - winPt π r₁ m₁) =
        if t ∈ S₁ then uVec k (winRep k ΔZ t) - uVec k (t : ℤ) else uVec k (winRep k ΔZ t)) := by
  intro π' ΔZ S₁ S₂ T
  set M : ℤ := 6 * (k : ℤ)
  have hMpos : 0 < M := by dsimp [M]; omega
  have hΔnn : 0 ≤ ΔZ := Int.emod_nonneg _ (ne_of_gt hMpos)
  have hΔlt : ΔZ < M := Int.emod_lt_of_pos _ hMpos
  set Δ : ℕ := ΔZ.toNat
  have hΔeq : (Δ : ℤ) = ΔZ := Int.toNat_of_nonneg hΔnn
  have hΔltN : Δ < 6 * k := by omega
  set q : ℕ := Δ / k
  set ρ : ℕ := Δ % k
  have hq : q < 6 := Nat.div_lt_of_lt_mul (by linarith)
  have hρ : ρ < k := Nat.mod_lt Δ (by omega)
  have hΔ_decomp : (q : ℤ) * (k : ℤ) + (ρ : ℤ) = ΔZ := by
    have h1 : k * q + ρ = Δ := Nat.div_add_mod Δ k
    have h2 : (q : ℤ) * (k : ℤ) + (ρ : ℤ) = ((k * q + ρ : ℕ) : ℤ) := by push_cast; ring
    rw [h2, h1, hΔeq]
  have hrot₁ : rotStep k (-m₁) (winPt π r₁ m₁) = winPt π' r₁ 0 := by
    rw [rotStep_winPt]; simp [π']
  have hrot₂ : rotStep k (-m₁) (winPt π r₂ m₂) = winPt π' r₂ ΔZ := by
    rw [rotStep_winPt]
    have hdiv : m₂ + -m₁ = ΔZ + ((m₂ - m₁) / M) * M := by
      have := Int.mul_ediv_add_emod (m₂ - m₁) M
      dsimp [ΔZ]; linarith
    rw [hdiv]
    exact winPt_add_mul_6k hk π' r₂ ΔZ _
  have hdist_eq : dist (winPt π r₁ m₁) (winPt π r₂ m₂) = ‖winPt π' r₂ ΔZ - winPt π' r₁ 0‖ := by
    rw [dist_comm, dist_eq_norm, ← (rotStep k (-m₁)).norm_map, map_sub, hrot₁, hrot₂]
  have hcone := winPt_cone_zero hk π' hr hq hρ
  rw [hΔ_decomp] at hcone
  refine ⟨fun hne => by rw [hdist_eq]; exact hcone.1 hne,
    fun h2 => by rw [hdist_eq]; exact hcone.2.1 h2,
    fun h0 => ?_,
    fun t ht => ?_⟩
  · have heq := hcone.2.2.1 h0
    rw [← hrot₁, ← hrot₂] at heq
    exact ((rotStep k (-m₁)).injective heq).symm
  · rw [map_sub, hrot₁, hrot₂]
    exact hcone.2.2.2 t ht

/-- **Unit-Separation Corollary:** Distinct points of `curvedHex π` have Euclidean distance `≥ 1`.
(The strict layer-gap bound `> 1` and exact inter-layer unit-edge direction lemma follow below as
`dist_gt_one_of_layer_gap` and `sub_eq_uVec_of_unit_interlayer`.) -/
theorem curvedHex_isSeparated {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k) :
    IsSeparated' 1 (curvedHex π : Set Plane) := by
  have hordered : ∀ (r₁ r₂ : ℕ) (m₁ m₂ : ℤ), r₁ ≤ r₂ →
      winPt π r₁ m₁ ≠ winPt π r₂ m₂ → (1 : ℝ) ≤ dist (winPt π r₁ m₁) (winPt π r₂ m₂) := by
    intro r₁ r₂ m₁ m₂ hr hne
    have hcone := dist_winPt_cone hk π hr m₁ m₂
    by_cases h0 : ((Finset.range k).filter (fun (t : ℕ) => ((shiftPerm ((-m₁ : ℤ) : ZMod k) π).symm (t : ZMod k)).1 < r₂)
        |>.filter (fun (t : ℕ) =>
          if t ∈ (Finset.range k).filter (fun (t : ℕ) => ((shiftPerm ((-m₁ : ℤ) : ZMod k) π).symm (t : ZMod k)).1 < r₁)
          then uVec k (winRep k ((m₂ - m₁) % (6 * (k : ℤ))) t) ≠ uVec k (t : ℤ) else True)).card = 0
    · exact (hne (hcone.2.2.1 h0)).elim
    · exact hcone.1 (Finset.card_pos.1 (Nat.pos_of_ne_zero h0))
  rw [isSeparated'_one_iff_dist]
  intro x hx y hy hxy
  unfold curvedHex at hx hy
  rcases Finset.mem_biUnion.1 (Finset.mem_coe.1 hx) with ⟨r₁, _, hx₁⟩
  rcases Finset.mem_biUnion.1 (Finset.mem_coe.1 hy) with ⟨r₂, _, hy₂⟩
  rcases (mem_layer_iff hk π r₁ x).1 hx₁ with ⟨m₁, rfl⟩
  rcases (mem_layer_iff hk π r₂ y).1 hy₂ with ⟨m₂, rfl⟩
  by_cases hr : r₁ ≤ r₂
  · exact hordered r₁ r₂ m₁ m₂ hr hxy
  · rw [dist_comm]
    exact hordered r₂ r₁ m₂ m₁ (by omega) hxy.symm

lemma layer_disjoint {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k)
    {r₁ r₂ : ℕ} (hr₁ : r₁ ≤ k) (hr₂ : r₂ ≤ k) (hne : r₁ ≠ r₂) :
    Disjoint (layer π r₁) (layer π r₂) := by
  have hlt_disj : ∀ (a b : ℕ) (m₁ m₂ : ℤ), a < b → b ≤ k → winPt π a m₁ ≠ winPt π b m₂ := by
    intro a b m₁ m₂ hlt hb heq
    have hcone := dist_winPt_cone hk π (le_of_lt hlt) m₁ m₂
    set π' := shiftPerm ((-m₁ : ℤ) : ZMod k) π
    set t₀ : ℕ := (π' ⟨a, by omega⟩).val
    have : NeZero k := ⟨by omega⟩
    have ht₀_lt : t₀ < k := ZMod.val_lt _
    have ht₀_cast : (t₀ : ZMod k) = π' ⟨a, by omega⟩ := ZMod.natCast_zmod_val _
    have ht₀_in : t₀ ∈ ((Finset.range k).filter (fun (t : ℕ) => (π'.symm (t : ZMod k)).1 < b)
        |>.filter (fun (t : ℕ) =>
          if t ∈ (Finset.range k).filter (fun (t : ℕ) => (π'.symm (t : ZMod k)).1 < a)
          then uVec k (winRep k ((m₂ - m₁) % (6 * (k : ℤ))) t) ≠ uVec k (t : ℤ) else True)) := by
      simp only [Finset.mem_filter, Finset.mem_range, ht₀_lt, true_and, ht₀_cast,
        Equiv.symm_apply_apply]
      exact ⟨hlt, by simp⟩
    have hge1 := hcone.1 ⟨t₀, ht₀_in⟩
    rw [heq, dist_self] at hge1
    linarith
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases (mem_layer_iff hk π r₁ x).1 hx₁ with ⟨m₁, rfl⟩
  rcases (mem_layer_iff hk π r₂ _).1 hx₂ with ⟨m₂, heq⟩
  by_cases hlt : r₁ < r₂
  · exact hlt_disj r₁ r₂ m₁ m₂ hlt hr₂ heq.symm
  · exact hlt_disj r₂ r₁ m₂ m₁ (by omega) hr₁ heq

lemma dist_gt_one_of_layer_gap {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k)
    {r₁ r₂ : ℕ} (hgap : r₁ + 2 ≤ r₂) (hr₂ : r₂ ≤ k) {x y : Plane}
    (hx : x ∈ layer π r₁) (hy : y ∈ layer π r₂) :
    (1 : ℝ) < dist x y := by
  rcases (mem_layer_iff hk π r₁ x).1 hx with ⟨m₁, rfl⟩
  rcases (mem_layer_iff hk π r₂ y).1 hy with ⟨m₂, rfl⟩
  have hcone := dist_winPt_cone hk π (by omega : r₁ ≤ r₂) m₁ m₂
  set π' := shiftPerm ((-m₁ : ℤ) : ZMod k) π
  have : NeZero k := ⟨by omega⟩
  set t₀ : ℕ := (π' ⟨r₁, by omega⟩).val
  set t₁ : ℕ := (π' ⟨r₁ + 1, by omega⟩).val
  have ht₀_lt : t₀ < k := ZMod.val_lt _
  have ht₁_lt : t₁ < k := ZMod.val_lt _
  have ht₀_cast : (t₀ : ZMod k) = π' ⟨r₁, by omega⟩ := ZMod.natCast_zmod_val _
  have ht₁_cast : (t₁ : ZMod k) = π' ⟨r₁ + 1, by omega⟩ := ZMod.natCast_zmod_val _
  have ht_ne : t₀ ≠ t₁ := by
    intro h
    have h1 : π' ⟨r₁, by omega⟩ = π' ⟨r₁ + 1, by omega⟩ := by rw [← ht₀_cast, ← ht₁_cast, h]
    have h2 := π'.injective h1
    simp at h2
  set T := ((Finset.range k).filter (fun (t : ℕ) => (π'.symm (t : ZMod k)).1 < r₂)
      |>.filter (fun (t : ℕ) =>
        if t ∈ (Finset.range k).filter (fun (t : ℕ) => (π'.symm (t : ZMod k)).1 < r₁)
        then uVec k (winRep k ((m₂ - m₁) % (6 * (k : ℤ))) t) ≠ uVec k (t : ℤ) else True))
  have ht₀_in : t₀ ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_range, ht₀_lt, true_and, ht₀_cast,
      Equiv.symm_apply_apply]
    exact ⟨by omega, by simp⟩
  have ht₁_in : t₁ ∈ T := by
    simp only [T, Finset.mem_filter, Finset.mem_range, ht₁_lt, true_and, ht₁_cast,
      Equiv.symm_apply_apply]
    exact ⟨by omega, by simp⟩
  have h2 : 2 ≤ T.card := by
    have hsub : ({t₀, t₁} : Finset ℕ) ⊆ T := by
      intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption
    have hc : ({t₀, t₁} : Finset ℕ).card = 2 := Finset.card_pair ht_ne
    exact hc ▸ Finset.card_le_card hsub
  exact hcone.2.1 h2

/-- **Exact Inter-Layer Unit-Edge Direction Lemma:**
Any unit-distance pair `x ∈ layer π r`, `y ∈ layer π (r + 1)` (`r < k`) satisfies
`y - x = uVec k b` for some integer `b` with `(b : ZMod k) = π ⟨r, hr⟩`. -/
lemma sub_eq_uVec_of_unit_interlayer {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k)
    {r : ℕ} (hr : r < k) {x y : Plane}
    (hx : x ∈ layer π r) (hy : y ∈ layer π (r + 1)) (hdist : dist x y = 1) :
    ∃ b : ℤ, y - x = uVec k b ∧ (b : ZMod k) = π ⟨r, hr⟩ := by
  rcases (mem_layer_iff hk π r x).1 hx with ⟨m₁, rfl⟩
  rcases (mem_layer_iff hk π (r + 1) y).1 hy with ⟨m₂, rfl⟩
  have hcone := dist_winPt_cone hk π (Nat.le_succ r) m₁ m₂
  set π' := shiftPerm ((-m₁ : ℤ) : ZMod k) π
  set ΔZ := (m₂ - m₁) % (6 * (k : ℤ))
  have : NeZero k := ⟨by omega⟩
  set t₀ : ℕ := (π' ⟨r, hr⟩).val
  have ht₀_lt : t₀ < k := ZMod.val_lt _
  have ht₀_cast : (t₀ : ZMod k) = π' ⟨r, hr⟩ := ZMod.natCast_zmod_val _
  set S₁ := (Finset.range k).filter (fun (t : ℕ) => (π'.symm (t : ZMod k)).1 < r)
  set S₂ := (Finset.range k).filter (fun (t : ℕ) => (π'.symm (t : ZMod k)).1 < r + 1)
  set T := S₂.filter (fun (t : ℕ) => if t ∈ S₁ then uVec k (winRep k ΔZ t) ≠ uVec k (t : ℤ) else True)
  have ht₀_notS₁ : t₀ ∉ S₁ := by
    simp [S₁, ht₀_cast]
  have ht₀_inT : t₀ ∈ T := by
    simp only [T, S₂, Finset.mem_filter, Finset.mem_range, ht₀_lt, true_and, ht₀_cast,
      Equiv.symm_apply_apply, ht₀_notS₁, ↓reduceIte]
    exact ⟨Nat.lt_succ_self r, trivial⟩
  have hcard_le1 : T.card ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ T.card := by omega
    have hlt := hcone.2.1 h2
    linarith
  have hTeq : T = {t₀} := by
    have hpos : 1 ≤ T.card := Finset.card_pos.2 ⟨t₀, ht₀_inT⟩
    have hc1 : T.card = 1 := by omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc1
    have : t₀ ∈ ({a} : Finset ℕ) := ha ▸ ht₀_inT
    rw [Finset.mem_singleton] at this
    subst this; exact ha
  have hrot := hcone.2.2.2 t₀ hTeq
  have ht₀_notS₁' : t₀ ∉ (Finset.range k).filter (fun (t : ℕ) => (π'.symm (t : ZMod k)).1 < r) :=
    ht₀_notS₁
  simp only [ht₀_notS₁', ↓reduceIte] at hrot
  refine ⟨winRep k ΔZ t₀ + m₁, ?_, ?_⟩
  · have hinv : winPt π (r + 1) m₂ - winPt π r m₁ =
        rotStep k m₁ (rotStep k (-m₁) (winPt π (r + 1) m₂ - winPt π r m₁)) := by
      have hcomp : ∀ v : Plane, rotStep k m₁ (rotStep k (-m₁) v) = v := fun v => by
        set θ : ℝ := (m₁ : ℝ) * step k
        have hneg : ((-m₁ : ℤ) : ℝ) * step k = -θ := by dsimp [θ]; push_cast; ring
        ext i; fin_cases i
        · change Real.cos θ * (Real.cos (((-m₁ : ℤ) : ℝ) * step k) * v 0 -
              Real.sin (((-m₁ : ℤ) : ℝ) * step k) * v 1) -
            Real.sin θ * (Real.sin (((-m₁ : ℤ) : ℝ) * step k) * v 0 +
              Real.cos (((-m₁ : ℤ) : ℝ) * step k) * v 1) = v 0
          rw [hneg, Real.cos_neg, Real.sin_neg]
          linear_combination (v 0) * Real.cos_sq_add_sin_sq θ
        · change Real.sin θ * (Real.cos (((-m₁ : ℤ) : ℝ) * step k) * v 0 -
              Real.sin (((-m₁ : ℤ) : ℝ) * step k) * v 1) +
            Real.cos θ * (Real.sin (((-m₁ : ℤ) : ℝ) * step k) * v 0 +
              Real.cos (((-m₁ : ℤ) : ℝ) * step k) * v 1) = v 1
          rw [hneg, Real.cos_neg, Real.sin_neg]
          linear_combination (v 1) * Real.cos_sq_add_sin_sq θ
      exact (hcomp _).symm
    rw [hinv, hrot, rotStep_uVec]
  · push_cast
    rw [winRep_mod hk, ht₀_cast]
    simp only [π', shiftPerm, Equiv.trans_apply, Equiv.coe_addRight]
    push_cast
    ring

/-- Every point of `layer π (r + 1)` (`r < k`) has a unit-distance neighbor in `layer π r`. -/
lemma exists_unit_neighbor_prev_layer {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k)
    {r : ℕ} (hr : r < k) {y : Plane} (hy : y ∈ layer π (r + 1)) :
    ∃ x ∈ layer π r, dist x y = 1 := by
  rcases (mem_layer_iff hk π (r + 1) y).1 hy with ⟨m, rfl⟩
  refine ⟨winPt π r m, (mem_layer_iff hk π r _).2 ⟨m, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, winPt_eq_sum_residues hk π (r + 1) m, winPt_eq_sum_residues hk π r m]
  have : NeZero k := ⟨by omega⟩
  set t₀ : ℕ := (π ⟨r, hr⟩).val
  have ht₀_lt : t₀ < k := ZMod.val_lt _
  have ht₀_cast : (t₀ : ZMod k) = π ⟨r, hr⟩ := ZMod.natCast_zmod_val _
  set S₁ := (Finset.range k).filter (fun (t : ℕ) => (π.symm (t : ZMod k)).1 < r)
  set S₂ := (Finset.range k).filter (fun (t : ℕ) => (π.symm (t : ZMod k)).1 < r + 1)
  have hS₂_eq : S₂ = insert t₀ S₁ := by
    ext t
    simp only [S₂, S₁, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨ht, hlt⟩
      by_cases heq : (π.symm (t : ZMod k)).1 = r
      · left
        have hfin : π.symm (t : ZMod k) = ⟨r, hr⟩ := Fin.ext heq
        have hcast : (t : ZMod k) = π ⟨r, hr⟩ := by rw [← hfin, Equiv.apply_symm_apply]
        have hval : t = (t : ZMod k).val := (ZMod.val_natCast_of_lt ht).symm
        rw [hval, hcast]
      · right; exact ⟨ht, by omega⟩
    · rintro (rfl | ⟨ht, hlt⟩)
      · exact ⟨ht₀_lt, by rw [ht₀_cast, Equiv.symm_apply_apply]; exact Nat.lt_succ_self r⟩
      · exact ⟨ht, Nat.lt_succ_of_lt hlt⟩
  have ht₀_not : t₀ ∉ S₁ := by simp [S₁, ht₀_cast]
  rw [hS₂_eq, Finset.sum_insert ht₀_not, add_sub_cancel_right, uVec, norm_unitDir]

/-! ### 4. Exact Cardinality `(curvedHex π).card = 1 + 3 * k * (k + 1)` -/

lemma layer_zero_eq {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k) : layer π 0 = {0} := by
  ext x
  rw [mem_layer_iff hk, Finset.mem_singleton]
  constructor
  · rintro ⟨m, rfl⟩; exact winPt_zero_layer π m
  · rintro rfl; exact ⟨0, winPt_zero_layer π 0⟩

lemma winPt_succ_of_not_mem {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k) (r : ℕ) (m : ℤ)
    (hnot : ¬ (π.symm (m : ZMod k)).1 < r) :
    winPt π r (m + 1) = winPt π r m := by
  rw [winPt_eq_sum_residues hk, winPt_eq_sum_residues hk]
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht_lt : t < k := Finset.mem_range.1 (Finset.mem_filter.1 ht).1
  have ht_in : (π.symm (t : ZMod k)).1 < r := (Finset.mem_filter.1 ht).2
  have hne : (t : ZMod k) ≠ (m : ZMod k) := fun heq => hnot (heq ▸ ht_in)
  congr 1
  unfold winRep
  have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast (by omega : 0 < k)
  have hmod_ne : ((t : ℤ) - m) % (k : ℤ) ≠ 0 := by
    intro h0
    have hdvd : (k : ℤ) ∣ ((t : ℤ) - m) := Int.dvd_of_emod_eq_zero h0
    have hz : (((t : ℤ) - m : ℤ) : ZMod k) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
    push_cast at hz
    exact hne (sub_eq_zero.1 hz)
  have hnn : 0 ≤ ((t : ℤ) - m) % (k : ℤ) := Int.emod_nonneg _ (ne_of_gt hkZ)
  have hpos : 1 ≤ ((t : ℤ) - m) % (k : ℤ) := by omega
  have hlt : ((t : ℤ) - m) % (k : ℤ) < (k : ℤ) := Int.emod_lt_of_pos _ hkZ
  have hsub : ((t : ℤ) - (m + 1)) % (k : ℤ) = ((t : ℤ) - m) % (k : ℤ) - 1 := by
    have h1 : (t : ℤ) - (m + 1) = ((t : ℤ) - m) - 1 := by ring
    have h2 : (((t : ℤ) - m) - 1) % (k : ℤ) = ((((t : ℤ) - m) % (k : ℤ)) - 1) % (k : ℤ) := by
      rw [Int.sub_emod]
      conv_rhs => rw [Int.sub_emod, Int.emod_emod]
    rw [h1, h2, Int.emod_eq_of_lt (by omega) (by omega)]
  linarith

lemma layer_card {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k) {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    (layer π r).card = 6 * r := by
  set jumps : Finset ℕ := (Finset.range (6 * k)).filter (fun (m : ℕ) => (π.symm (m : ZMod k)).1 < r)
  have hjumps_card : jumps.card = 6 * r := by
    have hbij : jumps.card = ((Finset.range 6) ×ˢ ((Finset.range k).filter (fun (t : ℕ) => (π.symm (t : ZMod k)).1 < r))).card := by
      refine Finset.card_bij (fun m _ => (m / k, m % k)) (fun m hm => ?_)
        (fun m₁ _ m₂ _ heq => ?_) (fun p hp => ?_)
      · simp only [jumps, Finset.mem_filter, Finset.mem_range, Finset.mem_product] at hm ⊢
        refine ⟨Nat.div_lt_of_lt_mul (by linarith), Nat.mod_lt m (by omega), ?_⟩
        have hcast : ((m % k : ℕ) : ZMod k) = (m : ZMod k) := by
          have := Nat.div_add_mod m k
          have h1 : (m : ZMod k) = ((k * (m / k) + m % k : ℕ) : ZMod k) := by rw [this]
          rw [h1]; push_cast; simp
        rw [hcast]; exact hm.2
      · rcases Prod.mk.inj heq with ⟨hd, hm⟩
        have h1 : k * (m₁ / k) + m₁ % k = m₁ := Nat.div_add_mod m₁ k
        have h2 : k * (m₂ / k) + m₂ % k = m₂ := Nat.div_add_mod m₂ k
        rw [hd, hm] at h1
        omega
      · simp only [Finset.mem_product, Finset.mem_range, Finset.mem_filter, jumps] at hp ⊢
        refine ⟨p.1 * k + p.2, ⟨by nlinarith, ?_⟩, ?_⟩
        · have hcast : ((p.1 * k + p.2 : ℕ) : ZMod k) = (p.2 : ZMod k) := by push_cast; simp
          rw [hcast]; exact hp.2.2
        · ext
          · change (p.1 * k + p.2) / k = p.1
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hp.2.1, zero_add]
          · change (p.1 * k + p.2) % k = p.2
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.2.1]
    rw [hbij, Finset.card_product, Finset.card_range]
    have hr_card : ((Finset.range k).filter (fun (t : ℕ) => (π.symm (t : ZMod k)).1 < r)).card = r := by
      have : NeZero k := ⟨by omega⟩
      conv_rhs => rw [← Finset.card_range r]
      refine Finset.card_bij (fun t _ => (π.symm (t : ZMod k)).1) (fun t ht => ?_)
        (fun t₁ ht₁ t₂ ht₂ heq => ?_) (fun i hi => ?_)
      · exact Finset.mem_range.2 (Finset.mem_filter.1 ht).2
      · have h1 := Finset.mem_range.1 (Finset.mem_filter.1 ht₁).1
        have h2 := Finset.mem_range.1 (Finset.mem_filter.1 ht₂).1
        have hfin : π.symm (t₁ : ZMod k) = π.symm (t₂ : ZMod k) := Fin.ext heq
        have hzm := π.symm.injective hfin
        have hv1 : (t₁ : ZMod k).val = t₁ := ZMod.val_natCast_of_lt h1
        have hv2 : (t₂ : ZMod k).val = t₂ := ZMod.val_natCast_of_lt h2
        rw [← hv1, ← hv2, hzm]
      · have hi_lt : i < r := Finset.mem_range.1 hi
        refine ⟨(π ⟨i, by omega⟩).val, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_range, ZMod.val_lt, true_and,
            ZMod.natCast_zmod_val, Equiv.symm_apply_apply]
          exact hi_lt
        · simp only [ZMod.natCast_zmod_val, Equiv.symm_apply_apply]
    rw [hr_card]
  have hlayer_eq : layer π r = jumps.image (fun (m : ℕ) => winPt π r (m : ℤ)) := by
    refine le_antisymm ?_ (Finset.image_subset_image (Finset.filter_subset _ _))
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨m, hm, rfl⟩
    have hm_lt : m < 6 * k := Finset.mem_range.1 hm
    -- Step forward from `m` until hitting the first jump (at most `k` steps since `r ≥ 1`!)
    have : NeZero k := ⟨by omega⟩
    have hex_step : ∃ d < k, (π.symm ((m + d : ℕ) : ZMod k)).1 < r := by
      set target : ZMod k := π ⟨0, by omega⟩
      let d : ℕ := (target - (m : ZMod k)).val
      refine ⟨d, ZMod.val_lt _, ?_⟩
      have hcast : ((m + d : ℕ) : ZMod k) = target := by
        push_cast; dsimp [d]; rw [ZMod.natCast_zmod_val]; ring
      rw [hcast, Equiv.symm_apply_apply]; exact hr1
    set d_min : ℕ := Nat.find hex_step
    have hd_spec := Nat.find_spec hex_step
    have hwin_eq : ∀ j ≤ d_min, winPt π r ((m + j : ℕ) : ℤ) = winPt π r (m : ℤ) := by
      intro j hj
      induction j with
      | zero => simp
      | succ j ih =>
          have hj_lt : j < d_min := by omega
          have hnot : ¬ (π.symm ((m + j : ℕ) : ZMod k)).1 < r := by
            have hmin := Nat.find_min hex_step hj_lt
            intro hlt
            exact hmin ⟨by omega, hlt⟩
          have hstep := winPt_succ_of_not_mem hk π r ((m + j : ℕ) : ℤ) (by simpa using hnot)
          have h1 : (((m + (j + 1) : ℕ) : ℤ)) = ((m + j : ℕ) : ℤ) + 1 := by push_cast; ring
          rw [h1, hstep, ih (by omega)]
    have heq_min := hwin_eq d_min le_rfl
    set m' : ℕ := (m + d_min) % (6 * k)
    have hm'_lt : m' < 6 * k := Nat.mod_lt _ (by omega)
    have hm'_jump : m' ∈ jumps := by
      simp only [jumps, Finset.mem_filter, Finset.mem_range, hm'_lt, true_and]
      have hcast : (m' : ZMod k) = ((m + d_min : ℕ) : ZMod k) := by
        have h1 := Nat.div_add_mod (m + d_min) (6 * k)
        have h2 : ((m + d_min : ℕ) : ZMod k) = (((6 * k) * ((m + d_min) / (6 * k)) + m' : ℕ) : ZMod k) := by
          rw [h1]
        rw [h2]; push_cast; simp
      rw [hcast]; exact hd_spec.2
    refine Finset.mem_image.2 ⟨m', hm'_jump, ?_⟩
    have hm'_win : winPt π r (m' : ℤ) = winPt π r ((m + d_min : ℕ) : ℤ) := by
      have h1 : (6 * k) * ((m + d_min) / (6 * k)) + m' = m + d_min := Nat.div_add_mod (m + d_min) (6 * k)
      have h2 : ((m + d_min : ℕ) : ℤ) = (m' : ℤ) + (((m + d_min) / (6 * k) : ℕ) : ℤ) * (6 * (k : ℤ)) := by
        have : m + d_min = m' + ((m + d_min) / (6 * k)) * (6 * k) := by
          rw [Nat.mul_comm, Nat.add_comm] at h1; exact h1.symm
        exact_mod_cast this
      rw [h2, winPt_add_mul_6k hk]
    rw [hm'_win, heq_min]
  have hinj_lt : ∀ m₁ m₂ : ℕ, m₁ ∈ jumps → m₂ ∈ jumps → m₁ < m₂ →
      winPt π r (m₁ : ℤ) ≠ winPt π r (m₂ : ℤ) := by
    intro m₁ m₂ hm₁ hm₂ hlt heq
    simp only [jumps, Finset.mem_filter, Finset.mem_range] at hm₁ hm₂
    have hcone := dist_winPt_cone hk π (le_refl r) (m₁ : ℤ) (m₂ : ℤ)
    set π' := shiftPerm ((-(m₁ : ℤ) : ℤ) : ZMod k) π
    set ΔZ := ((m₂ : ℤ) - (m₁ : ℤ)) % (6 * (k : ℤ))
    have hΔeq : ΔZ = (m₂ : ℤ) - (m₁ : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    set S := (Finset.range k).filter (fun (t : ℕ) => (π'.symm (t : ZMod k)).1 < r)
    set T := S.filter (fun (t : ℕ) => if t ∈ S then uVec k (winRep k ΔZ t) ≠ uVec k (t : ℤ) else True)
    have hTne : T.Nonempty := by
      by_cases h5 : m₂ ≤ m₁ + 5 * k
      · -- Residue `0` in shifted coordinates (`m₁ mod k`) is in `S` and moves by `0 < rep < 6k`!
        refine ⟨0, ?_⟩
        have h0S : 0 ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range, π', shiftPerm,
            Equiv.symm_trans_apply, Equiv.addRight_symm, Equiv.coe_addRight]
          refine ⟨by omega, ?_⟩
          have : ((0 : ℕ) : ZMod k) + -((-(m₁ : ℤ) : ℤ) : ZMod k) = (m₁ : ZMod k) := by push_cast; ring
          rw [this]; exact hm₁.2
        simp only [T, Finset.mem_filter, h0S, ↓reduceIte, true_and]
        intro hu
        rw [uVec_eq_iff_mod hk] at hu
        have hrep_lo : ΔZ ≤ winRep k ΔZ 0 := by
          unfold winRep
          simp only [Nat.cast_zero]
          have := Int.emod_nonneg (0 - ΔZ) (by omega : (k : ℤ) ≠ 0)
          omega
        have hrep_hi : winRep k ΔZ 0 < ΔZ + (k : ℤ) := by
          unfold winRep
          simp only [Nat.cast_zero]
          have := Int.emod_lt_of_pos (0 - ΔZ) (by omega : (0 : ℤ) < (k : ℤ))
          omega
        rcases hu with ⟨z, hz⟩
        simp only [Nat.cast_zero, sub_zero] at hz
        have : 0 < winRep k ΔZ 0 ∧ winRep k ΔZ 0 < 6 * (k : ℤ) := by omega
        have hz0 : z = 0 := by nlinarith
        rw [hz0, mul_zero] at hz
        omega
      · -- `m₂ > m₁ + 5k`: residue `Δ % k` (`m₂ mod k`) is in `S` and moves by `0 < ΔZ - t < 6k`!
        set t₁ : ℕ := (m₂ - m₁) % k
        have ht₁_lt : t₁ < k := Nat.mod_lt _ (by omega)
        have ht₁S : t₁ ∈ S := by
          simp only [S, Finset.mem_filter, Finset.mem_range, ht₁_lt, true_and, π', shiftPerm,
            Equiv.symm_trans_apply, Equiv.addRight_symm, Equiv.coe_addRight]
          have hcast : (t₁ : ZMod k) + -((-(m₁ : ℤ) : ℤ) : ZMod k) = (m₂ : ZMod k) := by
            have h1 := Nat.div_add_mod (m₂ - m₁) k
            have h2N : m₂ = m₁ + (k * ((m₂ - m₁) / k) + t₁) := by omega
            have h2 : (m₂ : ZMod k) = ((m₁ + (k * ((m₂ - m₁) / k) + t₁) : ℕ) : ZMod k) :=
              congrArg (fun n : ℕ => (n : ZMod k)) h2N
            rw [h2]; push_cast; simp [add_comm]
          rw [hcast]; exact hm₂.2
        refine ⟨t₁, ?_⟩
        simp only [T, Finset.mem_filter, ht₁S, ↓reduceIte, true_and]
        intro hu
        rw [uVec_eq_iff_mod hk] at hu
        have hrep_eq : winRep k ΔZ t₁ = ΔZ := by
          unfold winRep
          have hmod0 : ((t₁ : ℤ) - ΔZ) % (k : ℤ) = 0 := by
            have h1 := Nat.div_add_mod (m₂ - m₁) k
            have h2N : m₂ = m₁ + (k * ((m₂ - m₁) / k) + t₁) := by omega
            have h2Z : (m₂ : ℤ) = ((m₁ + (k * ((m₂ - m₁) / k) + t₁) : ℕ) : ℤ) :=
              congrArg (fun n : ℕ => (n : ℤ)) h2N
            simp only [Nat.cast_add, Nat.cast_mul] at h2Z
            have h2 : (t₁ : ℤ) - ΔZ = -(((m₂ - m₁) / k : ℕ) : ℤ) * (k : ℤ) := by linarith
            rw [h2, Int.mul_emod_left]
          rw [hmod0, add_zero]
        rw [hrep_eq] at hu
        rcases hu with ⟨z, hz⟩
        have h1 : 0 < ΔZ - (t₁ : ℤ) ∧ ΔZ - (t₁ : ℤ) < 6 * (k : ℤ) := by omega
        have hz0 : z = 0 := by nlinarith
        rw [hz0, mul_zero] at hz
        omega
    have hge1 := hcone.1 hTne
    rw [heq, dist_self] at hge1
    linarith
  have hinj : Set.InjOn (fun (m : ℕ) => winPt π r (m : ℤ)) (jumps : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hinj_lt m₁ m₂ hm₁ hm₂ hlt heq
    · exact hinj_lt m₂ m₁ hm₂ hm₁ hgt heq.symm
  rw [hlayer_eq, Finset.card_image_of_injOn hinj, hjumps_card]

/-- Exact cardinality `(curvedHex π).card = 1 + 3 * k * (k + 1)` for every `k ≥ 1`. -/
theorem curvedHex_card {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k) :
    (curvedHex π).card = 1 + 3 * k * (k + 1) := by
  unfold curvedHex
  rw [Finset.card_biUnion]
  · have hsum : ∑ r ∈ Finset.range (k + 1), (layer π r).card =
        1 + ∑ r ∈ Finset.Icc 1 k, 6 * r := by
      rw [Finset.sum_range_succ']
      rw [layer_zero_eq hk π, Finset.card_singleton, add_comm]
      congr 1
      refine Finset.sum_bij (fun i _ => i + 1)
        (fun i hi => Finset.mem_Icc.2 ⟨by omega, by have := Finset.mem_range.1 hi; omega⟩)
        (fun i₁ _ i₂ _ h => by omega)
        (fun r hr => ⟨r - 1, Finset.mem_range.2 (by have := Finset.mem_Icc.1 hr; omega),
          by have := Finset.mem_Icc.1 hr; omega⟩)
        (fun i hi => layer_card hk π (by omega) (by have := Finset.mem_range.1 hi; omega))
    rw [hsum]
    have htri : ∑ r ∈ Finset.Icc 1 k, 6 * r = 3 * k * (k + 1) := by
      clear hsum π hk
      induction k with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
          ring
    rw [htri]
  · intro r₁ hr₁ r₂ hr₂ hne
    exact layer_disjoint hk π (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr₁))
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr₂)) hne

/-! ### 5. Exact Regular `6k`-Gon Diameter `D_k = 1 / sin(π / (6k))` & Antipodal Characterization -/

/-- Exact closed form of every outer-ring (`r = k`) vertex:
`winPt π k m = radiusK k • unitDir ((m + (k - 1) / 2) * step k)` (independent of `π`!). -/
theorem winPt_top_eq {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k) (m : ℤ) :
    winPt π k m = radiusK k • unitDir (((m : ℝ) + ((k : ℝ) - 1) / 2) * step k) := by
  have hfilt : (Finset.range k).filter (fun (j : ℕ) => (π.symm ((m + (j : ℤ) : ℤ) : ZMod k)).1 < k) =
      Finset.range k :=
    Finset.filter_true_of_mem fun _ _ => (π.symm _).2
  have hsum : winPt π k m = ∑ j ∈ Finset.range k, uVec k (m + (j : ℤ)) := by
    unfold winPt; rw [hfilt]
  rw [hsum]
  set s : ℝ := Real.sin (step k / 2)
  have hs_eq : s = Real.sin (Real.pi / (6 * (k : ℝ))) := by
    dsimp [s]; unfold step; congr 1; ring
  have hs_pos : 0 < s := hs_eq ▸ sin_pi_div_6k_pos hk
  have hs_ne : 2 * s ≠ 0 := by positivity
  -- Prove `(2 * s) • ∑_{j=0}^{k-1} uVec k (m + j) = unitDir ((m + (k - 1) / 2) * step k)` via telescoping!
  suffices htele :
      (2 * s) • (∑ j ∈ Finset.range k, uVec k (m + (j : ℤ))) =
        unitDir (((m : ℝ) + ((k : ℝ) - 1) / 2) * step k) by
    have h1 : (2 * s)⁻¹ • ((2 * s) • (∑ j ∈ Finset.range k, uVec k (m + (j : ℤ)))) =
        (2 * s)⁻¹ • unitDir (((m : ℝ) + ((k : ℝ) - 1) / 2) * step k) := congrArg _ htele
    rw [inv_smul_smul₀ hs_ne] at h1
    rw [h1]
    congr 1
    unfold radiusK; rw [← hs_eq, one_div]
  have hstep_sum :
      (2 * s) • (∑ j ∈ Finset.range k, uVec k (m + (j : ℤ))) =
        ∑ j ∈ Finset.range k,
          (unitDir (((m : ℝ) + (j : ℝ) + 1 / 2) * step k - Real.pi / 2) -
           unitDir (((m : ℝ) + (j : ℝ) - 1 / 2) * step k - Real.pi / 2)) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ext i; fin_cases i
    · change (2 * s) * Real.cos (((m + (j : ℤ) : ℤ) : ℝ) * step k) =
          Real.cos (((m : ℝ) + (j : ℝ) + 1 / 2) * step k - Real.pi / 2) -
            Real.cos (((m : ℝ) + (j : ℝ) - 1 / 2) * step k - Real.pi / 2)
      rw [Real.cos_sub_pi_div_two, Real.cos_sub_pi_div_two]
      have hA : ((m : ℝ) + (j : ℝ) + 1 / 2) * step k = ((m : ℝ) + (j : ℝ)) * step k + step k / 2 := by ring
      have hB : ((m : ℝ) + (j : ℝ) - 1 / 2) * step k = ((m : ℝ) + (j : ℝ)) * step k - step k / 2 := by ring
      rw [hA, hB, Real.sin_add, Real.sin_sub]
      dsimp [s]; push_cast; ring
    · change (2 * s) * Real.sin (((m + (j : ℤ) : ℤ) : ℝ) * step k) =
          Real.sin (((m : ℝ) + (j : ℝ) + 1 / 2) * step k - Real.pi / 2) -
            Real.sin (((m : ℝ) + (j : ℝ) - 1 / 2) * step k - Real.pi / 2)
      rw [Real.sin_sub_pi_div_two, Real.sin_sub_pi_div_two]
      have hA : ((m : ℝ) + (j : ℝ) + 1 / 2) * step k = ((m : ℝ) + (j : ℝ)) * step k + step k / 2 := by ring
      have hB : ((m : ℝ) + (j : ℝ) - 1 / 2) * step k = ((m : ℝ) + (j : ℝ)) * step k - step k / 2 := by ring
      rw [hA, hB, Real.cos_add, Real.cos_sub]
      dsimp [s]; push_cast; ring
  rw [hstep_sum]
  -- Telescope `∑_{j=0}^{k-1} (g (j + 1) - g j) = g k - g 0`
  let g : ℕ → Plane := fun j => unitDir (((m : ℝ) + (j : ℝ) - 1 / 2) * step k - Real.pi / 2)
  have hg_eq : ∀ j : ℕ,
      unitDir (((m : ℝ) + (j : ℝ) + 1 / 2) * step k - Real.pi / 2) -
        unitDir (((m : ℝ) + (j : ℝ) - 1 / 2) * step k - Real.pi / 2) = g (j + 1) - g j := by
    intro j; dsimp [g]; congr 2; push_cast; ring
  simp_rw [hg_eq]
  rw [Finset.sum_range_sub g k]
  dsimp [g]
  simp only [Nat.cast_zero, add_zero]
  have hks := k_mul_step hk
  have harg : ((m : ℝ) + (k : ℝ) - 1 / 2) * step k - Real.pi / 2 =
      (((m : ℝ) - 1 / 2) * step k - Real.pi / 2) + Real.pi / 3 := by
    rw [← hks]; ring
  rw [harg, unitDir_sub_unitDir]
  have hsin : 2 * Real.sin (Real.pi / 3 / 2) = 1 := by
    rw [show Real.pi / 3 / 2 = Real.pi / 6 by ring, Real.sin_pi_div_six]; norm_num
  rw [hsin, one_smul]
  congr 1
  rw [← hks]; ring

lemma norm_winPt_top {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k) (m : ℤ) :
    ‖winPt π k m‖ = radiusK k := by
  rw [winPt_top_eq hk, norm_smul, Real.norm_eq_abs, abs_of_pos (radiusK_pos hk), norm_unitDir, mul_one]

/-- Every inner layer (`r < k`) has norm **strictly less** than `radiusK k`! -/
lemma norm_winPt_lt_radiusK {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k)
    {r : ℕ} (hr : r < k) (m : ℤ) :
    ‖winPt π r m‖ < radiusK k := by
  -- Compare `winPt π r m` (sum over `A ⊊ range k`) to `winPt π k m` (sum over `range k`)!
  set A : Finset ℕ := (Finset.range k).filter (fun (j : ℕ) => (π.symm ((m + (j : ℤ) : ℤ) : ZMod k)).1 < r)
  set B : Finset ℕ := (Finset.range k) \ A
  have hAsub : A ⊆ Finset.range k := Finset.filter_subset _ _
  have hsum_top : winPt π k m = winPt π r m + ∑ j ∈ B, uVec k (m + (j : ℤ)) := by
    have hfilt : (Finset.range k).filter (fun (j : ℕ) => (π.symm ((m + (j : ℤ) : ℤ) : ZMod k)).1 < k) =
        Finset.range k :=
      Finset.filter_true_of_mem fun _ _ => (π.symm _).2
    unfold winPt
    rw [hfilt, ← Finset.sum_sdiff hAsub, add_comm]
  have hBne : B.Nonempty := by
    have : NeZero k := ⟨by omega⟩
    let jZ : ℤ := (((π ⟨r, hr⟩).val : ℤ) - m) % (k : ℤ)
    have hkZ : (0 : ℤ) < (k : ℤ) := by exact_mod_cast (by omega : 0 < k)
    have hjnn : 0 ≤ jZ := Int.emod_nonneg _ (ne_of_gt hkZ)
    have hjlt : jZ < (k : ℤ) := Int.emod_lt_of_pos _ hkZ
    have hjtoNat : (jZ.toNat : ℤ) = jZ := Int.toNat_of_nonneg hjnn
    refine ⟨jZ.toNat, Finset.mem_sdiff.2 ⟨Finset.mem_range.2 (by omega), ?_⟩⟩
    simp only [A, Finset.mem_filter, Finset.mem_range, not_and]
    intro _
    have hcast : ((m + (jZ.toNat : ℤ) : ℤ) : ZMod k) = π ⟨r, hr⟩ := by
      have h1 : m + (jZ.toNat : ℤ) = winRep k m (π ⟨r, hr⟩).val := by
        unfold winRep; dsimp [jZ] at hjtoNat ⊢; omega
      rw [h1, winRep_mod hk, ZMod.natCast_zmod_val]
    rw [hcast, Equiv.symm_apply_apply]
    exact Nat.lt_irrefl r
  -- Every pair of indices `i, j ∈ range k` has positive inner product `⟨uVec (m+i), uVec (m+j)⟩ > 0`
  have hinner_pos : ∀ i ∈ Finset.range k, ∀ j ∈ Finset.range k,
      (0 : ℝ) < inner ℝ (uVec k (m + (i : ℤ))) (uVec k (m + (j : ℤ))) := by
    intro i hi j hj
    have hi' : i < k := Finset.mem_range.1 hi
    have hj' : j < k := Finset.mem_range.1 hj
    rw [uVec, uVec, inner_unitDir]
    apply Real.cos_pos_of_mem_Ioo
    have hstep := step_pos hk
    have hks := k_mul_step hk
    have h1 : ((m + (i : ℤ) : ℤ) : ℝ) * step k - ((m + (j : ℤ) : ℤ) : ℝ) * step k =
        ((i : ℝ) - (j : ℝ)) * step k := by push_cast; ring
    rw [h1]
    have hiR : (i : ℝ) < (k : ℝ) := by exact_mod_cast hi'
    have hjR : (j : ℝ) < (k : ℝ) := by exact_mod_cast hj'
    have h0i : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have h0j : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    constructor <;> nlinarith [Real.pi_pos]
  set vA : Plane := winPt π r m
  set vB : Plane := ∑ j ∈ B, uVec k (m + (j : ℤ))
  have hAB_nn : 0 ≤ inner ℝ vA vB := by
    dsimp [vA, vB, winPt]
    rw [sum_inner]
    refine Finset.sum_nonneg fun i hi => ?_
    rw [inner_sum]
    refine Finset.sum_nonneg fun j hj => ?_
    exact (hinner_pos i (hAsub hi) j (Finset.mem_sdiff.1 hj).1).le
  have hB_pos : 0 < ‖vB‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    dsimp [vB]
    rw [sum_inner]
    refine Finset.sum_pos (fun i hi => ?_) hBne
    rw [inner_sum]
    exact Finset.sum_pos (fun j hj => hinner_pos i (Finset.mem_sdiff.1 hi).1 j (Finset.mem_sdiff.1 hj).1) hBne
  have hsq : ‖vA‖ ^ 2 < radiusK k ^ 2 := by
    rw [← norm_winPt_top hk π m, hsum_top, norm_add_sq_real]
    linarith
  nlinarith [norm_nonneg vA, radiusK_pos hk]

lemma norm_le_radiusK_of_mem {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k)
    {x : Plane} (hx : x ∈ curvedHex π) :
    ‖x‖ ≤ radiusK k := by
  unfold curvedHex at hx
  rcases Finset.mem_biUnion.1 hx with ⟨r, hr, hxr⟩
  rcases (mem_layer_iff hk π r x).1 hxr with ⟨m, rfl⟩
  have hrk : r ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
  by_cases htop : r = k
  · subst htop; exact (norm_winPt_top hk π m).le
  · exact (norm_winPt_lt_radiusK hk π (by omega) m).le

lemma norm_eq_radiusK_iff {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k)
    {x : Plane} (hx : x ∈ curvedHex π) :
    ‖x‖ = radiusK k ↔ x ∈ layer π k := by
  constructor
  · intro hnorm
    unfold curvedHex at hx
    rcases Finset.mem_biUnion.1 hx with ⟨r, hr, hxr⟩
    have hrk : r ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
    by_cases htop : r = k
    · subst htop; exact hxr
    · rcases (mem_layer_iff hk π r x).1 hxr with ⟨m, rfl⟩
      exact absurd hnorm (ne_of_lt (norm_winPt_lt_radiusK hk π (by omega) m))
  · intro htop
    rcases (mem_layer_iff hk π k x).1 htop with ⟨m, rfl⟩
    exact norm_winPt_top hk π m

lemma winPt_top_antipodal {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k) (m : ℤ) :
    winPt π k (m + 3 * (k : ℤ)) = -winPt π k m := by
  rw [winPt_top_eq hk, winPt_top_eq hk]
  have hks := k_mul_step hk
  have harg : (((m + 3 * (k : ℤ) : ℤ) : ℝ) + ((k : ℝ) - 1) / 2) * step k =
      ((m : ℝ) + ((k : ℝ) - 1) / 2) * step k + Real.pi := by
    have h3 : (3 * (k : ℝ)) * step k = Real.pi := by linarith
    push_cast; linarith
  rw [harg, unitDir_add_pi, smul_neg]

/-- **Exact Diameter Theorem:** `Metric.diam (curvedHex π) = diamK k`
(`= 1 / Real.sin (Real.pi / (6 * k))`) for all `k ≥ 1`. -/
theorem curvedHex_diam {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k) :
    Metric.diam (curvedHex π : Set Plane) = diamK k := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (diamK_pos hk).le fun x hx y hy => ?_
    have hxn := norm_le_radiusK_of_mem hk π (Finset.mem_coe.1 hx)
    have hyn := norm_le_radiusK_of_mem hk π (Finset.mem_coe.1 hy)
    rw [diamK_eq_two_mul_radiusK, dist_eq_norm]
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 2 * radiusK k := by linarith
  · have hx : winPt π k 0 ∈ curvedHex π :=
      Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k),
        (mem_layer_iff hk π k _).2 ⟨0, rfl⟩⟩
    have hy : winPt π k (3 * (k : ℤ)) ∈ curvedHex π :=
      Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k),
        (mem_layer_iff hk π k _).2 ⟨3 * (k : ℤ), rfl⟩⟩
    have hdist : dist (winPt π k 0) (winPt π k (3 * (k : ℤ))) = diamK k := by
      have hant : winPt π k (3 * (k : ℤ)) = -winPt π k 0 := by
        simpa using winPt_top_antipodal hk π 0
      rw [hant, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_eq_abs,
        abs_of_pos two_pos, norm_winPt_top hk, diamK_eq_two_mul_radiusK]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (curvedHex π).finite_toSet.isBounded
      (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy)

lemma diam_eq_iff_antipodal {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k)
    {x y : Plane} (hx : x ∈ curvedHex π) (hy : y ∈ curvedHex π) :
    dist x y = diamK k ↔ x ∈ layer π k ∧ y = -x := by
  constructor
  · intro hdist
    have hxn := norm_le_radiusK_of_mem hk π hx
    have hyn := norm_le_radiusK_of_mem hk π hy
    rw [diamK_eq_two_mul_radiusK, dist_eq_norm] at hdist
    have htri := norm_sub_le x y
    have hx_eq : ‖x‖ = radiusK k := by linarith
    have hy_eq : ‖y‖ = radiusK k := by linarith
    have hsq : ‖x + y‖ ^ 2 = 0 := by
      have hpar := norm_add_sq_real x y
      have hsub := norm_sub_sq_real x y
      rw [hdist, hx_eq, hy_eq] at hsub
      rw [hx_eq, hy_eq] at hpar
      linarith
    have hxy0 : x + y = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)
    exact ⟨(norm_eq_radiusK_iff hk π hx).1 hx_eq, eq_neg_of_add_eq_zero_right hxy0⟩
  · rintro ⟨hxtop, rfl⟩
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_eq_abs,
      abs_of_pos two_pos, (norm_eq_radiusK_iff hk π hx).2 hxtop, diamK_eq_two_mul_radiusK]

lemma curvedHex_mem_separatedSets {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k) :
    curvedHex π ∈ separatedSets (1 + 3 * k * (k + 1)) :=
  ⟨curvedHex_card hk π, curvedHex_isSeparated hk π⟩

/-- **Unconditional Diameter Upper Bound (`∀ k ≥ 1`):**
`minDiam (1 + 3 * k * (k + 1)) ≤ 1 / sin (π / (6k))`. -/
theorem minDiam_curvedHex_le {k : ℕ} (hk : 1 ≤ k) :
    minDiam (1 + 3 * k * (k + 1)) ≤ 1 / Real.sin (Real.pi / (6 * (k : ℝ))) := by
  have : NeZero k := ⟨by omega⟩
  let π₀ : Fin k ≃ ZMod k := (ZMod.finEquiv k).toEquiv
  change minDiam (1 + 3 * k * (k + 1)) ≤ diamK k
  rw [← curvedHex_diam hk π₀]
  exact minDiam_le_of_mem (curvedHex_mem_separatedSets hk π₀)

/-! ### 6. Exact Dihedral Classification (`Congruent ↔ DihedralEquiv`) & Orbit Count -/

/-- Two layer permutations `π, π' : Fin k ≃ ZMod k` are dihedrally equivalent iff `π'` is obtained
from `π` by a cyclic shift `s ∈ ZMod k` and optional sign flip `ε ∈ Bool`. -/
def DihedralEquiv {k : ℕ} (π π' : Fin k ≃ ZMod k) : Prop :=
  ∃ (s : ZMod k) (ε : Bool), ∀ i : Fin k, π' i = (if ε then π i else -π i) + s

lemma dihedralEquiv_refl {k : ℕ} (π : Fin k ≃ ZMod k) : DihedralEquiv π π :=
  ⟨0, true, fun i => by simp⟩

lemma dihedralEquiv_symm {k : ℕ} {π π' : Fin k ≃ ZMod k} (h : DihedralEquiv π π') :
    DihedralEquiv π' π := by
  rcases h with ⟨s, ε, h⟩
  cases ε
  · refine ⟨s, false, fun i => ?_⟩
    have hi := h i; simp at hi ⊢; rw [hi]; ring
  · refine ⟨-s, true, fun i => ?_⟩
    have hi := h i; simp at hi ⊢; rw [hi]; ring

lemma dihedralEquiv_trans {k : ℕ} {π₁ π₂ π₃ : Fin k ≃ ZMod k}
    (h₁₂ : DihedralEquiv π₁ π₂) (h₂₃ : DihedralEquiv π₂ π₃) :
    DihedralEquiv π₁ π₃ := by
  rcases h₁₂ with ⟨s₁, ε₁, h₁⟩
  rcases h₂₃ with ⟨s₂, ε₂, h₂⟩
  cases ε₁ <;> cases ε₂
  · refine ⟨s₂ - s₁, true, fun i => ?_⟩
    have a := h₁ i; have b := h₂ i; simp at a b ⊢; rw [b, a]; ring
  · refine ⟨s₁ + s₂, false, fun i => ?_⟩
    have a := h₁ i; have b := h₂ i; simp at a b ⊢; rw [b, a]; ring
  · refine ⟨s₂ - s₁, false, fun i => ?_⟩
    have a := h₁ i; have b := h₂ i; simp at a b ⊢; rw [b, a]; ring
  · refine ⟨s₁ + s₂, true, fun i => ?_⟩
    have a := h₁ i; have b := h₂ i; simp at a b ⊢; rw [b, a]; ring

/-- Any two non-collinear unit vectors `unitDir α` and `unitDir (α + h)` (`0 < h < π`) uniquely
determine a planar linear map. -/
private lemma linear_eq_of_eq_on_unitDir_pair {α h : ℝ} (hh0 : 0 < h) (hhpi : h < Real.pi)
    {g₁ g₂ : Plane →ₗ[ℝ] Plane}
    (h0 : g₁ (unitDir α) = g₂ (unitDir α))
    (h1 : g₁ (unitDir (α + h)) = g₂ (unitDir (α + h))) (v : Plane) :
    g₁ v = g₂ v := by
  have hsin : Real.sin h ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hh0 hhpi)
  let c₁ : ℝ := (Real.sin (α + h) * v 0 - Real.cos (α + h) * v 1) / Real.sin h
  let c₂ : ℝ := (-Real.sin α * v 0 + Real.cos α * v 1) / Real.sin h
  have hv : v = c₁ • unitDir α + c₂ • unitDir (α + h) := by
    have hdet : Real.cos α * Real.sin (α + h) - Real.sin α * Real.cos (α + h) = Real.sin h := by
      have : h = (α + h) - α := by ring
      conv_rhs => rw [this, Real.sin_sub]
      ring
    ext i; fin_cases i
    · change v 0 = c₁ * Real.cos α + c₂ * Real.cos (α + h)
      dsimp only [c₁, c₂]
      field_simp [hsin]
      linear_combination -(v 0) * hdet
    · change v 1 = c₁ * Real.sin α + c₂ * Real.sin (α + h)
      dsimp only [c₁, c₂]
      field_simp [hsin]
      linear_combination -(v 1) * hdet
  rw [hv, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h0, h1]

/-- On the regular unit-side `6k`-gon (`r = k`), the only vertices at distance `1` from vertex `m₀`
are `m₀ + 1` and `m₀ - 1` (mod `6k`). -/
private lemma top_unit_neighbor_cases {k : ℕ} (hk : 1 ≤ k) (π : Fin k ≃ ZMod k)
    (m₀ m : ℤ) (hdist : dist (winPt π k m₀) (winPt π k m) = 1) :
    winPt π k m = winPt π k (m₀ + 1) ∨ winPt π k m = winPt π k (m₀ - 1) := by
  set M : ℤ := 6 * (k : ℤ)
  have hMpos : 0 < M := by dsimp [M]; omega
  set dZ : ℤ := (m - m₀) % M
  have hdnn : 0 ≤ dZ := Int.emod_nonneg _ (ne_of_gt hMpos)
  have hdlt : dZ < M := Int.emod_lt_of_pos _ hMpos
  have hm_eq : winPt π k m = winPt π k (m₀ + dZ) := by
    have h1 : m = (m₀ + dZ) + ((m - m₀) / M) * M := by
      have := Int.mul_ediv_add_emod (m - m₀) M; dsimp [dZ]; linarith
    rw [h1, winPt_add_mul_6k hk]
  rw [hm_eq] at hdist ⊢
  -- Compute exact chord distance `dist (winPt k m₀) (winPt k (m₀ + dZ)) = 2 * radiusK k * sin (dZ * π / (6k))`
  have hchord : dist (winPt π k m₀) (winPt π k (m₀ + dZ)) =
      2 * radiusK k * Real.sin ((dZ : ℝ) * Real.pi / (6 * (k : ℝ))) := by
    rw [dist_comm, dist_eq_norm, winPt_top_eq hk, winPt_top_eq hk, ← smul_sub]
    have harg : (((m₀ + dZ : ℤ) : ℝ) + ((k : ℝ) - 1) / 2) * step k =
        ((m₀ : ℝ) + ((k : ℝ) - 1) / 2) * step k + (dZ : ℝ) * step k := by push_cast; ring
    rw [harg, unitDir_sub_unitDir, smul_smul, norm_smul, Real.norm_eq_abs, norm_unitDir, mul_one]
    have hphi : (dZ : ℝ) * step k / 2 = (dZ : ℝ) * Real.pi / (6 * (k : ℝ)) := by unfold step; ring
    rw [hphi]
    have hsin_nn : 0 ≤ Real.sin ((dZ : ℝ) * Real.pi / (6 * (k : ℝ))) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hdR : (0 : ℝ) ≤ (dZ : ℝ) := by exact_mod_cast hdnn
        positivity
      · have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
        have hdR : (dZ : ℝ) ≤ 6 * (k : ℝ) := by exact_mod_cast hdlt.le
        rw [div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
    rw [abs_of_nonneg (by nlinarith [radiusK_pos hk, hsin_nn])]
    ring
  rw [hchord] at hdist
  have hsin_eq : Real.sin ((dZ : ℝ) * Real.pi / (6 * (k : ℝ))) = Real.sin (Real.pi / (6 * (k : ℝ))) := by
    have hs := ne_of_gt (sin_pi_div_6k_pos hk)
    have h2R : 2 * radiusK k = 1 / Real.sin (Real.pi / (6 * (k : ℝ))) := by
      unfold radiusK; field_simp [hs]
    rw [h2R, one_div_mul_eq_div, div_eq_one_iff_eq hs] at hdist
    exact hdist
  have hd_cases : dZ = 1 ∨ dZ = M - 1 := by
    by_contra hnot
    push Not at hnot
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hbase_pos : 0 < Real.pi / (6 * (k : ℝ)) := by positivity
    have hbase_le : Real.pi / (6 * (k : ℝ)) ≤ Real.pi / 6 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
    by_cases hd0 : dZ = 0
    · rw [hd0] at hsin_eq; simp at hsin_eq; linarith [sin_pi_div_6k_pos hk]
    · have h2 : 2 ≤ dZ ∧ dZ ≤ M - 2 := by omega
      have hlo : Real.pi / (6 * (k : ℝ)) < (dZ : ℝ) * Real.pi / (6 * (k : ℝ)) := by
        apply div_lt_div_of_pos_right _ (by positivity)
        have : (2 : ℝ) ≤ (dZ : ℝ) := by exact_mod_cast h2.1
        nlinarith [Real.pi_pos]
      have hhi : (dZ : ℝ) * Real.pi / (6 * (k : ℝ)) < Real.pi - Real.pi / (6 * (k : ℝ)) := by
        have hM2 : (dZ : ℝ) ≤ 6 * (k : ℝ) - 2 := by exact_mod_cast h2.2
        have h1 : (dZ : ℝ) * Real.pi < (6 * (k : ℝ) - 1) * Real.pi := by nlinarith [Real.pi_pos]
        have h2' : Real.pi - Real.pi / (6 * (k : ℝ)) = (6 * (k : ℝ) - 1) * Real.pi / (6 * (k : ℝ)) := by
          field_simp
        rw [h2']
        exact div_lt_div_of_pos_right h1 (by positivity)
      by_cases hhalf : (dZ : ℝ) * Real.pi / (6 * (k : ℝ)) ≤ Real.pi / 2
      · have hgt := Real.strictMonoOn_sin
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], hhalf⟩ hlo
        linarith
      · have hgt_half : Real.pi / 2 ≤ (dZ : ℝ) * Real.pi / (6 * (k : ℝ)) := by linarith
        have hflip_lt : Real.pi / (6 * (k : ℝ)) < Real.pi - (dZ : ℝ) * Real.pi / (6 * (k : ℝ)) := by linarith
        have hflip_le : Real.pi - (dZ : ℝ) * Real.pi / (6 * (k : ℝ)) ≤ Real.pi / 2 := by linarith
        have hgt := Real.strictMonoOn_sin
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], hflip_le⟩ hflip_lt
        rw [Real.sin_pi_sub] at hgt
        linarith
  rcases hd_cases with hd1 | hdM
  · rw [hd1]; exact Or.inl rfl
  · right
    rw [hdM]
    have h1 : m₀ + (M - 1) = (m₀ - 1) + 6 * (k : ℤ) := by dsimp [M]; ring
    rw [h1, winPt_add_6k hk]

/-- **Exact Congruence Classification (`∀ k ≥ 1`):**
`Congruent (curvedHex π) (curvedHex π') ↔ DihedralEquiv π π'`. -/
theorem curvedHex_congruent_iff {k : ℕ} (hk : 1 ≤ k) (π π' : Fin k ≃ ZMod k) :
    Congruent (curvedHex π) (curvedHex π') ↔ DihedralEquiv π π' := by
  constructor
  · rintro ⟨f, hf⟩
    have hf_img : (curvedHex π).image f = curvedHex π' :=
      Finset.coe_injective (by simpa [Finset.coe_image] using hf)
    have hf_mem : ∀ x ∈ curvedHex π, f x ∈ curvedHex π' := fun x hx =>
      hf_img ▸ Finset.mem_image_of_mem f hx
    -- Step 1: `f 0 = 0` (midpoint of antipodal diametral pair!)
    have hf0 : f 0 = 0 := by
      set x₀ : Plane := winPt π k 0
      have hx₀ : x₀ ∈ curvedHex π :=
        Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k),
          (mem_layer_iff hk π k _).2 ⟨0, rfl⟩⟩
      have hneg_mem : -x₀ ∈ curvedHex π := by
        have hant : -x₀ = winPt π k (3 * (k : ℤ)) := by
          simpa [x₀] using (winPt_top_antipodal hk π 0).symm
        rw [hant]
        exact Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k),
          (mem_layer_iff hk π k _).2 ⟨3 * (k : ℤ), rfl⟩⟩
      have hdist_x : dist x₀ (-x₀) = diamK k :=
        (diam_eq_iff_antipodal hk π hx₀ hneg_mem).2
          ⟨(mem_layer_iff hk π k _).2 ⟨0, rfl⟩, rfl⟩
      have hdist_fx : dist (f x₀) (f (-x₀)) = diamK k := by rw [f.dist_eq, hdist_x]
      have hneg_fx : f (-x₀) = -f x₀ :=
        ((diam_eq_iff_antipodal hk π' (hf_mem x₀ hx₀) (hf_mem (-x₀) hneg_mem)).1 hdist_fx).2
      -- Midpoint characterization in `Plane`: `2 * ‖f 0‖²` via `dist (f 0) (f x₀) = dist (f 0) (f (-x₀)) = R_k`!
      have hd1 : dist (f 0) (f x₀) = radiusK k := by
        rw [f.dist_eq, dist_zero_left]; exact norm_winPt_top hk π 0
      have hd2 : dist (f 0) (-f x₀) = radiusK k := by
        rw [← hneg_fx, f.dist_eq, dist_zero_left, norm_neg]; exact norm_winPt_top hk π 0
      have hfx_norm : ‖f x₀‖ = radiusK k :=
        (norm_eq_radiusK_iff hk π' (hf_mem x₀ hx₀)).2
          ((diam_eq_iff_antipodal hk π' (hf_mem x₀ hx₀) (hf_mem (-x₀) hneg_mem)).1 hdist_fx).1
      have hpar : ‖f 0 - f x₀‖ ^ 2 + ‖f 0 + f x₀‖ ^ 2 = 2 * ‖f 0‖ ^ 2 + 2 * ‖f x₀‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_add_sq_real]; ring
      rw [← dist_eq_norm, hd1, show f 0 + f x₀ = f 0 - -f x₀ by abel, ← dist_eq_norm, hd2,
        hfx_norm] at hpar
      have h0sq : ‖f 0‖ ^ 2 = 0 := by linarith
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 h0sq)
    -- Step 2: `f` is a linear isometry equivalence `g : Plane ≃ₗᵢ[ℝ] Plane`!
    let g : Plane ≃ₗᵢ[ℝ] Plane := f.toRealLinearIsometryEquivOfMapZero hf0
    have hg_eq : ∀ v : Plane, g v = f v := fun v =>
      congrFun (f.coe_toRealLinearIsometryEquivOfMapZero hf0) v
    -- Step 3: `g` maps `layer π r` onto `layer π' r` for every `r ≤ k` by induction on `r`!
    have hlayer_pres : ∀ r ≤ k, (layer π r).image g = layer π' r := by
      intro r hr
      induction r using Nat.strong_induction_on with
      | ind r ih =>
          cases r with
          | zero =>
              rw [layer_zero_eq hk π, layer_zero_eq hk π', Finset.image_singleton, hg_eq, hf0]
          | succ r =>
              have hprev_union : ∀ x ∈ curvedHex π,
                  (∃ j ≤ r, x ∈ layer π j) ↔ (∃ j ≤ r, g x ∈ layer π' j) := by
                intro x _
                constructor
                · rintro ⟨j, hj, hxj⟩
                  refine ⟨j, hj, ?_⟩
                  rw [← ih j (by omega) (by omega)]
                  exact Finset.mem_image_of_mem g hxj
                · rintro ⟨j, hj, hgxj⟩
                  rw [← ih j (by omega) (by omega)] at hgxj
                  rcases Finset.mem_image.1 hgxj with ⟨x', hx'j, heq⟩
                  exact ⟨j, hj, g.injective heq ▸ hx'j⟩
              ext y
              simp only [Finset.mem_image]
              constructor
              · rintro ⟨x, hxr, rfl⟩
                have hx_hex : x ∈ curvedHex π :=
                  Finset.mem_biUnion.2 ⟨r + 1, Finset.mem_range.2 (by omega), hxr⟩
                have hgx_hex : g x ∈ curvedHex π' := hf_mem x hx_hex
                unfold curvedHex at hgx_hex
                rcases Finset.mem_biUnion.1 hgx_hex with ⟨r', hr', hgx'⟩
                have hr'k : r' ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr')
                have hr'_gt : r < r' := by
                  by_contra hle
                  have hle' : r' ≤ r := by omega
                  have hback := (hprev_union x hx_hex).2 ⟨r', hle', hgx'⟩
                  rcases hback with ⟨j, hj, hxj⟩
                  exact Finset.disjoint_left.1
                    (layer_disjoint hk π (by omega) (by omega) (by omega : j ≠ r + 1)) hxj hxr
                have hr'_le : r' ≤ r + 1 := by
                  obtain ⟨x₀, hx₀r, hd1⟩ := exists_unit_neighbor_prev_layer hk π (by omega) hxr
                  have hgx₀ : g x₀ ∈ layer π' r := by
                    rw [← ih r (by omega) (by omega)]; exact Finset.mem_image_of_mem g hx₀r
                  by_contra hgt
                  have hgap : r + 2 ≤ r' := by omega
                  have hgt1 := dist_gt_one_of_layer_gap hk π' hgap hr'k hgx₀ hgx'
                  rw [hg_eq, hg_eq, f.dist_eq, hd1] at hgt1
                  linarith
                have hr'_eq : r' = r + 1 := by omega
                rwa [← hr'_eq]
              · intro hy
                have hy_hex : y ∈ curvedHex π' :=
                  Finset.mem_biUnion.2 ⟨r + 1, Finset.mem_range.2 (by omega), hy⟩
                rw [← hf_img] at hy_hex
                rcases Finset.mem_image.1 hy_hex with ⟨x, hx_hex, rfl⟩
                refine ⟨x, ?_, rfl⟩
                unfold curvedHex at hx_hex
                rcases Finset.mem_biUnion.1 hx_hex with ⟨r', hr', hxr'⟩
                have hr'k : r' ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr')
                have hr'_gt : r < r' := by
                  by_contra hle
                  have hle' : r' ≤ r := by omega
                  have hfx := (hprev_union x (Finset.mem_biUnion.2 ⟨r', hr', hxr'⟩)).1 ⟨r', hle', hxr'⟩
                  rcases hfx with ⟨j, hj, hxj⟩
                  exact Finset.disjoint_left.1
                    (layer_disjoint hk π' (by omega) (by omega) (by omega : j ≠ r + 1)) hxj hy
                have hr'_le : r' ≤ r + 1 := by
                  obtain ⟨y₀, hy₀r, hd1⟩ := exists_unit_neighbor_prev_layer hk π' (by omega) hy
                  rw [← ih r (by omega) (by omega)] at hy₀r
                  rcases Finset.mem_image.1 hy₀r with ⟨x₀, hx₀r, rfl⟩
                  by_contra hgt
                  have hgap : r + 2 ≤ r' := by omega
                  have hgt1 := dist_gt_one_of_layer_gap hk π hgap hr'k hx₀r hxr'
                  rw [hg_eq, f.dist_eq] at hd1
                  linarith
                have hr'_eq : r' = r + 1 := by omega
                rwa [← hr'_eq]
    -- Step 4: Determine `g` explicitly on `uVec k j` from its action on `layer π k` (the regular `6k`-gon)!
    have htop_pres := hlayer_pres k le_rfl
    have hg0_mem : g (winPt π k 0) ∈ layer π' k := by
      rw [← htop_pres]
      exact Finset.mem_image_of_mem g ((mem_layer_iff hk π k _).2 ⟨0, rfl⟩)
    have hg1_mem : g (winPt π k 1) ∈ layer π' k := by
      rw [← htop_pres]
      exact Finset.mem_image_of_mem g ((mem_layer_iff hk π k _).2 ⟨1, rfl⟩)
    rcases (mem_layer_iff hk π' k _).1 hg0_mem with ⟨m₀, hm₀⟩
    rcases (mem_layer_iff hk π' k _).1 hg1_mem with ⟨m₁, hm₁⟩
    have hdist01 : dist (winPt π k 0) (winPt π k 1) = 1 := by
      rw [dist_comm, dist_eq_norm, winPt_top_eq hk, winPt_top_eq hk, ← smul_sub]
      have harg : (((1 : ℤ) : ℝ) + ((k : ℝ) - 1) / 2) * step k =
          (((0 : ℤ) : ℝ) + ((k : ℝ) - 1) / 2) * step k + step k := by push_cast; ring
      rw [harg, unitDir_sub_unitDir, smul_smul, norm_smul, Real.norm_eq_abs, norm_unitDir, mul_one]
      have hs : step k / 2 = Real.pi / (6 * (k : ℝ)) := by unfold step; ring
      rw [hs]; unfold radiusK
      have hsp := sin_pi_div_6k_pos hk
      have h1 : 1 / (2 * Real.sin (Real.pi / (6 * (k : ℝ)))) * (2 * Real.sin (Real.pi / (6 * (k : ℝ)))) = 1 := by
        field_simp [ne_of_gt hsp]
      rw [h1, abs_one]
    have hdist_m : dist (winPt π' k m₀) (winPt π' k m₁) = 1 := by
      rw [hm₀, hm₁, hg_eq, hg_eq, f.dist_eq, hdist01]
    have hstep_pos := step_pos hk
    have hstep_lt_pi : step k < Real.pi := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      unfold step
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    set α₀ : ℝ := ((k : ℝ) - 1) / 2 * step k
    have hRne : radiusK k ≠ 0 := ne_of_gt (radiusK_pos hk)
    have hu_action : ∃ (s : ℤ) (ε : Bool), ∀ j : ℤ,
        g (uVec k j) = uVec k ((if ε then j else -j) + s) := by
      rcases top_unit_neighbor_cases hk π' m₀ m₁ hdist_m with hplus | hminus
      · refine ⟨m₀, true, fun j => ?_⟩
        have h0 : g (unitDir α₀) = rotStep k m₀ (unitDir α₀) := by
          have h := hm₀.symm
          rw [winPt_top_eq hk, winPt_top_eq hk, map_smul] at h
          have h' := smul_right_injective Plane hRne h
          have ha0 : (((0 : ℤ) : ℝ) + ((k : ℝ) - 1) / 2) * step k = α₀ := by
            dsimp [α₀]; push_cast; ring
          have hm0a : ((m₀ : ℝ) + ((k : ℝ) - 1) / 2) * step k = α₀ + (m₀ : ℝ) * step k := by
            dsimp [α₀]; ring
          rw [ha0, hm0a] at h'
          rw [rotStep_unitDir]; exact h'
        have h1 : g (unitDir (α₀ + step k)) = rotStep k m₀ (unitDir (α₀ + step k)) := by
          have h := hm₁.symm.trans hplus
          rw [winPt_top_eq hk, winPt_top_eq hk, map_smul] at h
          have h' := smul_right_injective Plane hRne h
          have ha1 : (((1 : ℤ) : ℝ) + ((k : ℝ) - 1) / 2) * step k = α₀ + step k := by
            dsimp [α₀]; push_cast; ring
          have hm1a : (((m₀ + 1 : ℤ) : ℝ) + ((k : ℝ) - 1) / 2) * step k =
              (α₀ + step k) + (m₀ : ℝ) * step k := by
            dsimp [α₀]; push_cast; ring
          rw [ha1, hm1a] at h'
          rw [rotStep_unitDir]; exact h'
        have heq := linear_eq_of_eq_on_unitDir_pair hstep_pos hstep_lt_pi
          (g₁ := g.toLinearMap) (g₂ := (rotStep k m₀).toLinearMap) h0 h1 (uVec k j)
        simpa [rotStep_uVec] using heq
      · refine ⟨m₀ + (k : ℤ) - 1, false, fun j => ?_⟩
        set β : ℝ := ((m₀ + (k : ℤ) - 1 : ℤ) : ℝ) * step k
        have h0 : g (unitDir α₀) = reflAngle β (unitDir α₀) := by
          have h := hm₀.symm
          rw [winPt_top_eq hk, winPt_top_eq hk, map_smul] at h
          have h' := smul_right_injective Plane hRne h
          have ha0 : (((0 : ℤ) : ℝ) + ((k : ℝ) - 1) / 2) * step k = α₀ := by
            dsimp [α₀]; push_cast; ring
          have hm0a : ((m₀ : ℝ) + ((k : ℝ) - 1) / 2) * step k = β - α₀ := by
            dsimp [α₀, β]; push_cast; ring
          rw [ha0, hm0a] at h'
          rw [reflAngle_unitDir]; exact h'
        have h1 : g (unitDir (α₀ + step k)) = reflAngle β (unitDir (α₀ + step k)) := by
          have h := hm₁.symm.trans hminus
          rw [winPt_top_eq hk, winPt_top_eq hk, map_smul] at h
          have h' := smul_right_injective Plane hRne h
          have ha1 : (((1 : ℤ) : ℝ) + ((k : ℝ) - 1) / 2) * step k = α₀ + step k := by
            dsimp [α₀]; push_cast; ring
          have hm1a : (((m₀ - 1 : ℤ) : ℝ) + ((k : ℝ) - 1) / 2) * step k = β - (α₀ + step k) := by
            dsimp [α₀, β]; push_cast; ring
          rw [ha1, hm1a] at h'
          rw [reflAngle_unitDir]; exact h'
        have heq := linear_eq_of_eq_on_unitDir_pair hstep_pos hstep_lt_pi
          (g₁ := g.toLinearMap) (g₂ := (reflAngle β).toLinearMap) h0 h1 (uVec k j)
        change g (uVec k j) = reflAngle β (uVec k j) at heq
        rw [heq]; unfold uVec; rw [reflAngle_unitDir]
        congr 1; dsimp [β]; push_cast; ring
    -- Step 5: Read off `π' i = (if ε then π i else -π i) + s` from inter-layer unit edges `r → r+1`!
    rcases hu_action with ⟨s, ε, hgu⟩
    refine ⟨(s : ZMod k), ε, fun i => ?_⟩
    have : NeZero k := ⟨by omega⟩
    set r : ℕ := i.1
    have hr : r < k := i.2
    -- Take `x = winPt π r 0 ∈ layer π r`, `y = winPt π (r + 1) 0 ∈ layer π (r + 1)` with `y - x = uVec k (π i).val`!
    have hx_mem : winPt π r 0 ∈ layer π r := (mem_layer_iff hk π r _).2 ⟨0, rfl⟩
    have hy_mem : winPt π (r + 1) 0 ∈ layer π (r + 1) := (mem_layer_iff hk π (r + 1) _).2 ⟨0, rfl⟩
    have hyx : winPt π (r + 1) 0 - winPt π r 0 = uVec k ((π i).val : ℤ) := by
      rw [winPt_eq_sum_residues hk π (r + 1) 0, winPt_eq_sum_residues hk π r 0]
      set t₀ : ℕ := (π i).val
      have ht₀_lt : t₀ < k := ZMod.val_lt _
      have ht₀_cast : (t₀ : ZMod k) = π i := ZMod.natCast_zmod_val _
      set S₁ := (Finset.range k).filter (fun (t : ℕ) => (π.symm (t : ZMod k)).1 < r)
      set S₂ := (Finset.range k).filter (fun (t : ℕ) => (π.symm (t : ZMod k)).1 < r + 1)
      have hS₂_eq : S₂ = insert t₀ S₁ := by
        ext t
        simp only [S₂, S₁, Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨ht, hlt⟩
          by_cases heq : (π.symm (t : ZMod k)).1 = r
          · left
            have hfin : π.symm (t : ZMod k) = i := Fin.ext heq
            have hcast : (t : ZMod k) = π i := by rw [← hfin, Equiv.apply_symm_apply]
            have hval : t = (t : ZMod k).val := (ZMod.val_natCast_of_lt ht).symm
            rw [hval, hcast]
          · right; exact ⟨ht, by omega⟩
        · rintro (rfl | ⟨ht, hlt⟩)
          · exact ⟨ht₀_lt, by rw [ht₀_cast, Equiv.symm_apply_apply]; exact Nat.lt_succ_self r⟩
          · exact ⟨ht, Nat.lt_succ_of_lt hlt⟩
      have ht₀_not : t₀ ∉ S₁ := by simp [S₁, ht₀_cast, r]
      rw [hS₂_eq, Finset.sum_insert ht₀_not, add_sub_cancel_right, winRep_zero ht₀_lt]
    have hgx_mem : g (winPt π r 0) ∈ layer π' r := by
      rw [← hlayer_pres r (by omega)]; exact Finset.mem_image_of_mem g hx_mem
    have hgy_mem : g (winPt π (r + 1) 0) ∈ layer π' (r + 1) := by
      rw [← hlayer_pres (r + 1) (by omega)]; exact Finset.mem_image_of_mem g hy_mem
    have hgd1 : dist (g (winPt π r 0)) (g (winPt π (r + 1) 0)) = 1 := by
      rw [hg_eq, hg_eq, f.dist_eq, dist_comm, dist_eq_norm, hyx, uVec, norm_unitDir]
    obtain ⟨b, hb_eq, hb_mod⟩ := sub_eq_uVec_of_unit_interlayer hk π' hr hgx_mem hgy_mem hgd1
    have hgu_eq : uVec k b = uVec k ((if ε then ((π i).val : ℤ) else -((π i).val : ℤ)) + s) := by
      rw [← hb_eq, ← map_sub, hyx, hgu]
    have hdvd := (uVec_eq_iff_mod hk).1 hgu_eq
    have hdvd_k : (k : ℤ) ∣ (b - ((if ε then ((π i).val : ℤ) else -((π i).val : ℤ)) + s)) :=
      dvd_trans ⟨6, by ring⟩ hdvd
    have hzm : ((b - ((if ε then ((π i).val : ℤ) else -((π i).val : ℤ)) + s) : ℤ) : ZMod k) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd_k
    have hbm : (b : ZMod k) = (((if ε then ((π i).val : ℤ) else -((π i).val : ℤ)) + s : ℤ) : ZMod k) :=
      sub_eq_zero.1 (by simpa using hzm)
    have hb_mod' : (b : ZMod k) = π' i := hb_mod
    rw [← hb_mod', hbm]
    cases ε <;> simp
  · -- Reverse direction: `DihedralEquiv π π' → Congruent (curvedHex π) (curvedHex π')`
    rintro ⟨s, ε, hs⟩
    have : NeZero k := ⟨by omega⟩
    cases ε
    · -- `π' i = -π i + s`: compose `reflAngle (k * step k)` with `rotStep k s.val`
      have hperm : π' = shiftPerm s (negPerm π) := by
        ext i; simp [shiftPerm, negPerm, hs i]
      rw [hperm]
      let g : Plane ≃ₗᵢ[ℝ] Plane := (reflAngle ((k : ℝ) * step k)).trans (rotStep k (s.val : ℤ))
      refine ⟨g.toIsometryEquiv, ?_⟩
      have himg : (curvedHex π).image g = curvedHex (shiftPerm s (negPerm π)) := by
        have h1 : (curvedHex π).image g =
            ((curvedHex π).image (reflAngle ((k : ℝ) * step k))).image (rotStep k (s.val : ℤ)) := by
          ext x; simp [g]
        rw [h1, reflAngle_image_curvedHex hk π, rotStep_image_curvedHex hk (negPerm π)]
        simp
      simpa [Finset.coe_image] using congrArg (fun S : Finset Plane => (S : Set Plane)) himg
    · -- `π' i = π i + s`: `rotStep k s.val`
      have hperm : π' = shiftPerm s π := by
        ext i; simp [shiftPerm, hs i]
      rw [hperm]
      refine ⟨(rotStep k (s.val : ℤ)).toIsometryEquiv, ?_⟩
      have himg : (curvedHex π).image (rotStep k (s.val : ℤ)) = curvedHex (shiftPerm s π) := by
        rw [rotStep_image_curvedHex hk π]
        simp
      simpa [Finset.coe_image] using congrArg (fun S : Finset Plane => (S : Set Plane)) himg

/-- Exact orbit-size upper bound (`≤ 2 * k`) and existence of at least `max 1 ((k - 1)! / 2)`
pairwise non-`DihedralEquiv` permutations `Fin k ≃ ZMod k` for every `k ≥ 1`. -/
theorem exists_dihedral_reps {k : ℕ} (hk : 1 ≤ k) :
    ∃ R : Finset (Fin k ≃ ZMod k),
      R.card = max 1 (Nat.factorial (k - 1) / 2) ∧
      ∀ π₁ ∈ R, ∀ π₂ ∈ R, π₁ ≠ π₂ → ¬ DihedralEquiv π₁ π₂ := by
  have hk_fact : k < 3 → Nat.factorial (k - 1) / 2 = 0 := by
    intro hk3; interval_cases k <;> decide
  have : NeZero k := ⟨by omega⟩
  let s : Setoid (Fin k ≃ ZMod k) :=
    ⟨DihedralEquiv, ⟨dihedralEquiv_refl, dihedralEquiv_symm, dihedralEquiv_trans⟩⟩
  -- Pick one representative from every equivalence class in `Quotient s`
  let Q := Quotient s
  have hQ_ge : max 1 (Nat.factorial (k - 1) / 2) ≤ Fintype.card Q := by
    have h1 : 1 ≤ Fintype.card Q := by
      have : Nonempty Q := ⟨Quotient.mk s (ZMod.finEquiv k).toEquiv⟩
      exact Fintype.card_pos
    refine max_le h1 ?_
    by_cases hk3 : k < 3
    · have := hk_fact hk3
      omega
    · -- Every fiber of `Quotient.mk s` has cardinality `≤ 2 * k`!
      have hfiber_le : ∀ q : Q, (Finset.univ.filter (fun π : Fin k ≃ ZMod k => Quotient.mk s π = q)).card ≤ 2 * k := by
        intro q
        rcases Quotient.exists_rep q with ⟨π₀, rfl⟩
        set F := Finset.univ.filter (fun π : Fin k ≃ ZMod k => Quotient.mk s π = Quotient.mk s π₀)
        let act : ZMod k × Bool → Fin k ≃ ZMod k := fun p =>
          if p.2 then shiftPerm p.1 π₀ else shiftPerm p.1 (negPerm π₀)
        have hsub : F ⊆ Finset.univ.image act := by
          intro π hπ
          have heq : DihedralEquiv π₀ π :=
            dihedralEquiv_symm (Quotient.exact (Finset.mem_filter.1 hπ).2)
          rcases heq with ⟨a, ε, h⟩
          refine Finset.mem_image.2 ⟨(a, ε), Finset.mem_univ _, ?_⟩
          ext i; dsimp [act]; cases ε <;> simp [shiftPerm, negPerm, h i]
        calc F.card ≤ (Finset.univ.image act).card := Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (ZMod k × Bool)).card := Finset.card_image_le
          _ = 2 * k := by simp [Fintype.card_prod, ZMod.card, mul_comm]
      have htotal : Fintype.card (Fin k ≃ ZMod k) ≤ Fintype.card Q * (2 * k) := by
        have hpart : (Finset.univ : Finset (Fin k ≃ ZMod k)).card =
            ∑ q : Q, (Finset.univ.filter (fun π => Quotient.mk s π = q)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext π; simp
          · intro q₁ _ q₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro π h₁ h₂
            exact hne ((Finset.mem_filter.1 h₁).2.symm.trans (Finset.mem_filter.1 h₂).2)
        calc Fintype.card (Fin k ≃ ZMod k)
            = ∑ q : Q, (Finset.univ.filter (fun π => Quotient.mk s π = q)).card := hpart
          _ ≤ ∑ _q : Q, (2 * k) := Finset.sum_le_sum fun q _ => hfiber_le q
          _ = Fintype.card Q * (2 * k) := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]
      have hcard_perm : Fintype.card (Fin k ≃ ZMod k) = Nat.factorial k := by
        rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin k)) (ZMod.finEquiv k).toEquiv.symm),
          Fintype.card_perm, Fintype.card_fin]
      rw [hcard_perm] at htotal
      have hfact : Nat.factorial k = k * Nat.factorial (k - 1) := by
        cases k with
        | zero => omega
        | succ n => simp [Nat.factorial_succ]
      rw [hfact] at htotal
      have hmul : Nat.factorial (k - 1) ≤ 2 * Fintype.card Q := by
        have : k * Nat.factorial (k - 1) ≤ k * (2 * Fintype.card Q) := by linarith
        exact Nat.le_of_mul_le_mul_left this (by omega)
      omega
  -- Choose `max 1 ((k - 1)! / 2)` elements from `Q` and lift via `Quotient.out`
  obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset Q))
    (n := max 1 (Nat.factorial (k - 1) / 2)) (by rw [Finset.card_univ]; exact hQ_ge)
  refine ⟨S.image Quotient.out, ?_, ?_⟩
  · rw [Finset.card_image_of_injective S Quotient.out_injective, hScard]
  · intro π₁ h₁ π₂ h₂ hne heq
    rcases Finset.mem_image.1 h₁ with ⟨q₁, _, rfl⟩
    rcases Finset.mem_image.1 h₂ with ⟨q₂, _, rfl⟩
    have hqeq : q₁ = q₂ := by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact Quotient.sound heq
    exact hne (congrArg Quotient.out hqeq)

end CurvedHex

/-! ### 7. Public Headline Theorems (`∀ k ≥ 1`, `k ≥ 10` Non-Optimality, and `n = 91`) -/

/-- **Unconditional Lubachevsky–Graham `6k`-Gon Diameter Bound (`∀ k ≥ 1`):**
`minDiam (1 + 3 * k * (k + 1)) ≤ 1 / sin (π / (6k))`. -/
theorem minDiam_curvedHex_le {k : ℕ} (hk : 1 ≤ k) :
    minDiam (1 + 3 * k * (k + 1)) ≤ 1 / Real.sin (Real.pi / (6 * (k : ℝ))) :=
  CurvedHex.minDiam_curvedHex_le hk

/-- **Unconditional Factorial Family of Pairwise Incongruent Equal-Diameter Packings (`∀ k ≥ 1`):**
For every `k ≥ 1`, there exists a family `S` of `max 1 ((k - 1)! / 2)` pairwise `E(2)`-incongruent
unit-separated `(1 + 3 * k * (k + 1))`-point planar configurations, all attaining the exact regular
`6k`-gon diameter `1 / sin (π / (6k))`. -/
theorem exists_curvedHex_family {k : ℕ} (hk : 1 ≤ k) :
    ∃ S : Finset (Finset Plane),
      S.card = max 1 (Nat.factorial (k - 1) / 2) ∧
      (∀ A ∈ S, A ∈ separatedSets (1 + 3 * k * (k + 1)) ∧
        Metric.diam (A : Set Plane) = 1 / Real.sin (Real.pi / (6 * (k : ℝ)))) ∧
      (∀ A ∈ S, ∀ B ∈ S, A ≠ B → ¬ Congruent A B) := by
  obtain ⟨R, hRcard, hRnc⟩ := CurvedHex.exists_dihedral_reps hk
  have hinj : Set.InjOn (fun π : Fin k ≃ ZMod k => CurvedHex.curvedHex π) (R : Set _) := by
    intro π₁ h₁ π₂ h₂ heq
    by_contra hne
    have heq' : CurvedHex.curvedHex π₁ = CurvedHex.curvedHex π₂ := heq
    exact hRnc π₁ h₁ π₂ h₂ hne
      ((CurvedHex.curvedHex_congruent_iff hk π₁ π₂).1 (by rw [heq']; exact congruent_refl _))
  refine ⟨R.image CurvedHex.curvedHex, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hinj, hRcard]
  · intro A hA
    rcases Finset.mem_image.1 hA with ⟨π, _, rfl⟩
    exact ⟨CurvedHex.curvedHex_mem_separatedSets hk π, CurvedHex.curvedHex_diam hk π⟩
  · intro A hA B hB hne hc
    rcases Finset.mem_image.1 hA with ⟨π₁, h₁, rfl⟩
    rcases Finset.mem_image.1 hB with ⟨π₂, h₂, rfl⟩
    have hπne : π₁ ≠ π₂ := fun h => hne (congrArg CurvedHex.curvedHex h)
    exact hRnc π₁ h₁ π₂ h₂ hπne ((CurvedHex.curvedHex_congruent_iff hk π₁ π₂).1 hc)

/-- **Conditional Multiplicity Bound (`∀ k ≥ 1`):**
Whenever `minDiam (1 + 3 * k * (k + 1)) = 1 / sin (π / (6k))`,
`(max 1 ((k - 1)! / 2) : ℕ∞) ≤ Erdos103.h (1 + 3 * k * (k + 1))`.
*Vacuity note:* The hypothesis fails numerically at `k = 6` (`n = 127`, certified `D² ≤ 130.7855 <
131.6461`) and is proved false for every `k ≥ 10` (`minDiam_curvedHex_lt_of_ten_le` below), so this
conditional bound is plausibly non-vacuous only for `k ≤ 5` (yielding `3 ≤ h 61` at `k = 4` and
`12 ≤ h 91` at `k = 5`). -/
theorem curvedHex_h_lower_bound {k : ℕ} (hk : 1 ≤ k)
    (hopt : minDiam (1 + 3 * k * (k + 1)) = 1 / Real.sin (Real.pi / (6 * (k : ℝ)))) :
    ((max 1 (Nat.factorial (k - 1) / 2) : ℕ) : ℕ∞) ≤ h (1 + 3 * k * (k + 1)) := by
  obtain ⟨S, hScard, hSmem, hSnc⟩ := exists_curvedHex_family hk
  have hSmin : ∀ A ∈ S, IsMinimiser (1 + 3 * k * (k + 1)) A := fun A hA =>
    isMinimiser_iff_diam_eq.2 ⟨(hSmem A hA).1, (hSmem A hA).2.trans hopt.symm⟩
  have hle : (S.card : ℕ∞) ≤ h (1 + 3 * k * (k + 1)) := by
    unfold h
    exact le_iSup₂_of_le S ⟨hSmin, fun A hA B hB hne => hSnc A hA B hB hne⟩ le_rfl
  rwa [hScard] at hle

/-- Elementary 5th-order Taylor upper bound `sin x ≤ x - x³ / 6 + x⁵ / 120` for all `x ≥ 0`. -/
private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have hstep : ∀ {f f' : ℝ → ℝ},
      (∀ t, HasDerivAt f (f' t) t) → (∀ t ≥ 0, 0 ≤ f' t) → f 0 = 0 → ∀ t ≥ 0, 0 ≤ f t := by
    intro f f' hderiv hnn h0 t ht
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ => (hderiv y).continuousAt.continuousWithinAt)
        (fun y _ => (hderiv y).differentiableAt.differentiableWithinAt)
        (fun y hy => by rw [(hderiv y).deriv]; exact hnn y (interior_subset hy))
    have hle := hmono (le_refl (0 : ℝ)) ht ht
    linarith
  have hcos1 : ∀ t ≥ 0, 0 ≤ Real.cos t - (1 - t ^ 2 / 2) :=
    hstep (f := fun t => Real.cos t - (1 - t ^ 2 / 2)) (f' := fun t => -Real.sin t + t)
      (fun t => by
        have h1 := (Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub
          (((hasDerivAt_pow 2 t).div_const 2)))
        convert h1 using 1; norm_num)
      (fun t ht => by linarith [Real.sin_le ht]) (by simp)
  have hsin3 : ∀ t ≥ 0, 0 ≤ Real.sin t - (t - t ^ 3 / 6) :=
    hstep (f := fun t => Real.sin t - (t - t ^ 3 / 6)) (f' := fun t => Real.cos t - (1 - t ^ 2 / 2))
      (fun t => by
        have h1 := (Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).sub
          (((hasDerivAt_pow 3 t).div_const 6)))
        convert h1 using 1; norm_num; ring)
      hcos1 (by simp)
  have hcos4 : ∀ t ≥ 0, 0 ≤ (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t :=
    hstep (f := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (f' := fun t => Real.sin t - (t - t ^ 3 / 6))
      (fun t => by
        have h1 := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
          ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)
        convert h1 using 1; norm_num; ring)
      hsin3 (by simp)
  have hsin5 : ∀ t ≥ 0, 0 ≤ (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t :=
    hstep (f := fun t => (t - t ^ 3 / 6 + t ^ 5 / 120) - Real.sin t)
      (f' := fun t => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t)
      (fun t => by
        have h1 := (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
          ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)
        convert h1 using 1; norm_num; ring)
      hcos4 (by simp)
  linarith [hsin5 x hx]

/-- **Formal Refutation of `6k`-Gon Optimality for ALL `k ≥ 10`:**
By `Bridge.pi_div_four_mul_minDiam_sq_le` (`minDiam n ≤ √((2√3/π) n)`), every Lubachevsky–Graham
`6k`-gon configuration (`k ≥ 10`) is strictly suboptimal:
`minDiam (1 + 3 * k * (k + 1)) < 1 / Real.sin (Real.pi / (6 * k))`. -/
theorem minDiam_curvedHex_lt_of_ten_le {k : ℕ} (hk : 10 ≤ k) :
    minDiam (1 + 3 * k * (k + 1)) < 1 / Real.sin (Real.pi / (6 * (k : ℝ))) := by
  set n : ℕ := 1 + 3 * k * (k + 1)
  have hk1 : 1 ≤ k := by omega
  have hsin_pos : 0 < Real.sin (Real.pi / (6 * (k : ℝ))) := CurvedHex.sin_pi_div_6k_pos hk1
  have hD_nn : 0 ≤ minDiam n := by
    unfold minDiam
    exact Real.sInf_nonneg fun _ ⟨_, _, h⟩ => h ▸ Metric.diam_nonneg
  have hOm := pi_div_four_mul_minDiam_sq_le n
  have hpi_gt : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_lt : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hsqrt3_lt : Real.sqrt 3 < (1.73206 : ℝ) := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hnR : (n : ℝ) = 3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1 := by
    dsimp [n]; push_cast; ring
  have hsin_sq_lt : (Real.pi / 4) * (minDiam n) ^ 2 <
      (Real.pi / 4) * (1 / Real.sin (Real.pi / (6 * (k : ℝ)))) ^ 2 := by
    have htarget : (Real.sqrt 3 / 2) * (n : ℝ) * (Real.sin (Real.pi / (6 * (k : ℝ)))) ^ 2 <
        Real.pi / 4 := by
      by_cases hk10 : k = 10
      · subst hk10
        set x : ℝ := Real.pi / (6 * ((10 : ℕ) : ℝ))
        have hx0 : 0 ≤ x := by dsimp [x]; positivity
        have hx_lo : (0.052358 : ℝ) < x := by dsimp [x]; norm_num at hpi_gt ⊢; linarith
        have hx_hi : x < (0.0523601 : ℝ) := by dsimp [x]; norm_num at hpi_lt ⊢; linarith
        have hsin_ub : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := sin_le_taylor5 hx0
        have hsin_num : Real.sin x < (0.0523362 : ℝ) := by
          have hx3 : (0.052358 : ℝ) ^ 3 < x ^ 3 := pow_lt_pow_left₀ hx_lo (by norm_num) (by decide)
          have hx5 : x ^ 5 < (0.0523601 : ℝ) ^ 5 := pow_lt_pow_left₀ hx_hi hx0 (by decide)
          linarith
        have hsin2 : (Real.sin x) ^ 2 < (0.0523362 : ℝ) ^ 2 := by nlinarith
        have hn331 : (n : ℝ) = 331 := by rw [hnR]; norm_num
        rw [hn331]
        have h1 : (Real.sqrt 3 / 2) * 331 < (1.73206 / 2) * 331 := by linarith
        have h2 : (Real.sqrt 3 / 2) * 331 * (Real.sin x) ^ 2 <
            (1.73206 / 2) * 331 * (0.0523362 : ℝ) ^ 2 := by nlinarith
        linarith
      · have hk11 : 11 ≤ k := by omega
        have hk11R : (11 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk11
        have hx_pos : 0 < Real.pi / (6 * (k : ℝ)) := by positivity
        have hsin_lt_x : Real.sin (Real.pi / (6 * (k : ℝ))) < Real.pi / (6 * (k : ℝ)) :=
          Real.sin_lt hx_pos
        have hsin2 : (Real.sin (Real.pi / (6 * (k : ℝ)))) ^ 2 < (Real.pi / (6 * (k : ℝ))) ^ 2 := by
          nlinarith
        have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
        have hpoly : (1.73206 : ℝ) * (3.1416 : ℝ) * (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) <
            18 * (k : ℝ) ^ 2 := by
          nlinarith [sq_nonneg ((k : ℝ) - 11)]
        have hpi_sqrt : Real.sqrt 3 * Real.pi < (1.73206 : ℝ) * (3.1416 : ℝ) := by
          nlinarith [Real.sqrt_nonneg 3]
        have hnum : (Real.sqrt 3 / 2) * (n : ℝ) * (Real.pi / (6 * (k : ℝ))) ^ 2 < Real.pi / 4 := by
          rw [hnR]
          have h1 : Real.sqrt 3 * Real.pi * (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) <
              18 * (k : ℝ) ^ 2 := by
            have hpos_n : 0 < 3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1 := by nlinarith
            nlinarith
          have h2 : (Real.sqrt 3 / 2) * (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) *
              (Real.pi / (6 * (k : ℝ))) ^ 2 =
              (Real.pi / 4) * (Real.sqrt 3 * Real.pi * (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) /
                (18 * (k : ℝ) ^ 2)) := by
            field_simp [ne_of_gt hk_pos]; ring
          rw [h2]
          have hfrac : Real.sqrt 3 * Real.pi * (3 * (k : ℝ) ^ 2 + 3 * (k : ℝ) + 1) /
              (18 * (k : ℝ) ^ 2) < 1 := (div_lt_one (by positivity)).2 h1
          nlinarith
        have hnn : 0 < (Real.sqrt 3 / 2) * (n : ℝ) := by rw [hnR]; positivity
        nlinarith
    have hdiv : (Real.sqrt 3 / 2) * (n : ℝ) <
        (Real.pi / 4) * (1 / Real.sin (Real.pi / (6 * (k : ℝ)))) ^ 2 := by
      have heq : (Real.pi / 4) * (1 / Real.sin (Real.pi / (6 * (k : ℝ)))) ^ 2 =
          (Real.pi / 4) / (Real.sin (Real.pi / (6 * (k : ℝ)))) ^ 2 := by ring
      rw [heq, lt_div_iff₀ (by positivity)]
      exact htarget
    linarith
  have hsq_lt : (minDiam n) ^ 2 < (1 / Real.sin (Real.pi / (6 * (k : ℝ)))) ^ 2 :=
    lt_of_mul_lt_mul_left hsin_sq_lt (by positivity)
  nlinarith [div_pos one_pos hsin_pos]

/-- Every Lubachevsky–Graham `6k`-gon configuration `CurvedHex.curvedHex π` is NOT a diameter
minimiser for any `k ≥ 10`. -/
theorem not_isMinimiser_curvedHex_of_ten_le {k : ℕ} (hk : 10 ≤ k) (π : Fin k ≃ ZMod k) :
    ¬ IsMinimiser (1 + 3 * k * (k + 1)) (CurvedHex.curvedHex π) := by
  intro hmin
  have hdiam := hmin.diam_eq
  rw [CurvedHex.curvedHex_diam (by omega) π] at hdiam
  have hlt := minDiam_curvedHex_lt_of_ten_le hk
  change minDiam (1 + 3 * k * (k + 1)) < CurvedHex.diamK k at hlt
  linarith

/-! ### 8. Rational-Center `A₂` Disk Cuts (`k = 8, 9`) Upgrading Refutation to All `k ≥ 8` -/

private def a2RowFinset : List (ℤ × ℤ × ℤ) → Finset (ℤ × ℤ)
  | [] => ∅
  | t :: rest => ((Finset.Icc t.2.1 t.2.2).image fun a => (a, t.1)) ∪ a2RowFinset rest

private def a2RowCount : List (ℤ × ℤ × ℤ) → ℕ
  | [] => 0
  | t :: rest => (t.2.2 + 1 - t.2.1).toNat + a2RowCount rest

private def a2RowsSorted : List (ℤ × ℤ × ℤ) → Bool
  | [] => true
  | [_] => true
  | t₁ :: t₂ :: rest => decide (t₁.1 < t₂.1) && a2RowsSorted (t₂ :: rest)

private def a2RowsBounded (d p q M : ℤ) : List (ℤ × ℤ × ℤ) → Bool
  | [] => true
  | t :: rest =>
      let b := t.1
      let lo := t.2.1
      let hi := t.2.2
      let qf := fun a => (d * a - p) ^ 2 + (d * a - p) * (d * b - q) + (d * b - q) ^ 2
      decide (lo ≤ hi) && decide (qf lo ≤ M) && decide (qf hi ≤ M) && a2RowsBounded d p q M rest

private lemma mem_a2RowFinset_snd_ge {rows : List (ℤ × ℤ × ℤ)} {b₀ : ℤ}
    (hsort : a2RowsSorted rows = true)
    (hhead : ∀ t ∈ rows.head?, b₀ ≤ t.1) :
    ∀ x ∈ a2RowFinset rows, b₀ ≤ x.2 := by
  induction rows generalizing b₀ with
  | nil => simp [a2RowFinset]
  | cons t rest ih =>
      intro x hx
      simp only [a2RowFinset, Finset.mem_union, Finset.mem_image] at hx
      have ht : b₀ ≤ t.1 := hhead t rfl
      rcases hx with ⟨a, _, rfl⟩ | hrest
      · exact ht
      · cases rest with
        | nil => simp [a2RowFinset] at hrest
        | cons t₂ rest₂ =>
            simp only [a2RowsSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
            exact ih hsort.2 (fun u hu => by
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hu
              subst hu; omega) x hrest

private lemma a2RowFinset_card {rows : List (ℤ × ℤ × ℤ)} (hsort : a2RowsSorted rows = true) :
    (a2RowFinset rows).card = a2RowCount rows := by
  induction rows with
  | nil => simp [a2RowFinset, a2RowCount]
  | cons t rest ih =>
      simp only [a2RowFinset, a2RowCount]
      have hsort_rest : a2RowsSorted rest = true := by
        cases rest with
        | nil => rfl
        | cons t₂ rest₂ =>
            simp only [a2RowsSorted, Bool.and_eq_true] at hsort; exact hsort.2
      have hdisj : Disjoint ((Finset.Icc t.2.1 t.2.2).image fun a => (a, t.1)) (a2RowFinset rest) := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        rcases Finset.mem_image.1 hx₁ with ⟨a, _, rfl⟩
        cases rest with
        | nil => simp [a2RowFinset] at hx₂
        | cons t₂ rest₂ =>
            simp only [a2RowsSorted, Bool.and_eq_true, decide_eq_true_eq] at hsort
            have hge := mem_a2RowFinset_snd_ge hsort.2 (b₀ := t₂.1)
              (fun u hu => by simp at hu; subst hu; exact le_rfl) (a, t.1) hx₂
            dsimp at hge; omega
      rw [Finset.card_union_of_disjoint hdisj, ih hsort_rest]
      congr 1
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), Int.card_Icc]

private lemma a2RowFinset_quad_le {d p q M : ℤ} {rows : List (ℤ × ℤ × ℤ)}
    (hbnd : a2RowsBounded d p q M rows = true) :
    ∀ x ∈ a2RowFinset rows,
      (d * x.1 - p) ^ 2 + (d * x.1 - p) * (d * x.2 - q) + (d * x.2 - q) ^ 2 ≤ M := by
  induction rows with
  | nil => simp [a2RowFinset]
  | cons t rest ih =>
      simp only [a2RowsBounded, Bool.and_eq_true, decide_eq_true_eq] at hbnd
      rcases hbnd with ⟨⟨⟨hle, hlo⟩, hhi⟩, hrest⟩
      intro x hx
      simp only [a2RowFinset, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hx
      rcases hx with ⟨a, ⟨ha1, ha2⟩, rfl⟩ | hxrest
      · -- Convexity of `a ↦ Q(a, t.1)` on `[t.2.1, t.2.2]`
        by_cases heq : t.2.1 = t.2.2
        · have : a = t.2.1 := by omega
          subst this; exact hlo
        · have hspan : 0 < t.2.2 - t.2.1 := by omega
          set Q : ℤ → ℤ := fun u =>
            (d * u - p) ^ 2 + (d * u - p) * (d * t.1 - q) + (d * t.1 - q) ^ 2
          have hconv : (t.2.2 - t.2.1) * Q a =
              (t.2.2 - a) * Q t.2.1 + (a - t.2.1) * Q t.2.2 -
                (t.2.2 - t.2.1) * d ^ 2 * (a - t.2.1) * (t.2.2 - a) := by
            dsimp [Q]; ring
          have hnonneg : 0 ≤ (t.2.2 - t.2.1) * d ^ 2 * (a - t.2.1) * (t.2.2 - a) := by
            have h1 : 0 ≤ d ^ 2 := sq_nonneg d
            have h2 : 0 ≤ a - t.2.1 := by omega
            have h3 : 0 ≤ t.2.2 - a := by omega
            positivity
          have hmul : (t.2.2 - t.2.1) * Q a ≤ (t.2.2 - t.2.1) * M := by nlinarith
          nlinarith
      · exact ih hrest x hxrest

/-- General `minDiam` upper bound from any sorted, quadratically bounded `A₂` row list:
if `∀ (a,b) ∈ S`, `Q_d(a,b) ≤ M` (`d > 0, M ≥ 0`), then `minDiam (a2RowCount rows) ≤ 2 * √M / d`. -/
private lemma minDiam_le_of_a2Rows {d p q M : ℤ} (hd : 0 < d) (hM : 0 ≤ M)
    {rows : List (ℤ × ℤ × ℤ)}
    (hsort : a2RowsSorted rows = true)
    (hbnd : a2RowsBounded d p q M rows = true) :
    minDiam (a2RowCount rows) ≤ 2 * Real.sqrt (M : ℝ) / (d : ℝ) := by
  set S : Finset (ℤ × ℤ) := a2RowFinset rows
  set A : Finset Plane := S.image a2Vec
  have hcard : A.card = a2RowCount rows := by
    rw [Finset.card_image_of_injective _ a2Vec_injective, a2RowFinset_card hsort]
  have hsep : IsSeparated' 1 (A : Set Plane) := by
    rw [isSeparated'_one_iff_dist]
    intro x hx y hy hxy
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hx) with ⟨u, _, rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hy) with ⟨v, _, rfl⟩
    exact one_le_dist_a2Vec (fun h => hxy (congrArg a2Vec h))
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hMR : (0 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  set c : Plane := ofPair (a2Map ((p : ℝ) / (d : ℝ), (q : ℝ) / (d : ℝ)))
  have hrad : ∀ x ∈ A, ‖x - c‖ ≤ Real.sqrt (M : ℝ) / (d : ℝ) := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨u, huS, rfl⟩
    have hqZ := a2RowFinset_quad_le hbnd u huS
    have hqR : ((d : ℝ) * (u.1 : ℝ) - (p : ℝ)) ^ 2 +
        ((d : ℝ) * (u.1 : ℝ) - (p : ℝ)) * ((d : ℝ) * (u.2 : ℝ) - (q : ℝ)) +
        ((d : ℝ) * (u.2 : ℝ) - (q : ℝ)) ^ 2 ≤ (M : ℝ) := by exact_mod_cast hqZ
    have hdiff : a2Vec u - c =
        ofPair (a2Map ((u.1 : ℝ) - (p : ℝ) / (d : ℝ), (u.2 : ℝ) - (q : ℝ) / (d : ℝ))) := by
      rw [a2Vec_eq_ofPair_a2Map, ← ofPair_sub, ← map_sub]; rfl
    have hnorm_sq : ‖a2Vec u - c‖ ^ 2 ≤ (Real.sqrt (M : ℝ) / (d : ℝ)) ^ 2 := by
      rw [hdiff, norm_sq_ofPair, a2Map_norm_sq, div_pow, Real.sq_sqrt hMR]
      have hid : ((u.1 : ℝ) - (p : ℝ) / (d : ℝ)) ^ 2 +
          ((u.1 : ℝ) - (p : ℝ) / (d : ℝ)) * ((u.2 : ℝ) - (q : ℝ) / (d : ℝ)) +
          ((u.2 : ℝ) - (q : ℝ) / (d : ℝ)) ^ 2 =
          (((d : ℝ) * (u.1 : ℝ) - (p : ℝ)) ^ 2 +
            ((d : ℝ) * (u.1 : ℝ) - (p : ℝ)) * ((d : ℝ) * (u.2 : ℝ) - (q : ℝ)) +
            ((d : ℝ) * (u.2 : ℝ) - (q : ℝ)) ^ 2) / (d : ℝ) ^ 2 := by
        field_simp [ne_of_gt hdR]
      rw [hid]
      exact div_le_div_of_nonneg_right hqR (sq_nonneg _)
    nlinarith [norm_nonneg (a2Vec u - c), div_nonneg (Real.sqrt_nonneg (M : ℝ)) hdR.le]
  have hdiam : Metric.diam (A : Set Plane) ≤ 2 * Real.sqrt (M : ℝ) / (d : ℝ) := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_
    have h1 := hrad x (Finset.mem_coe.1 hx)
    have h2 := hrad y (Finset.mem_coe.1 hy)
    have htri : dist x y ≤ ‖x - c‖ + ‖y - c‖ := by
      rw [dist_eq_norm, show x - y = (x - c) - (y - c) by abel]
      exact norm_sub_le (x - c) (y - c)
    have hsum : Real.sqrt (M : ℝ) / (d : ℝ) + Real.sqrt (M : ℝ) / (d : ℝ) =
        2 * Real.sqrt (M : ℝ) / (d : ℝ) := by ring
    linarith
  exact (minDiam_le_of_mem ⟨hcard, hsep⟩).trans hdiam

private def rowsK8 : List (ℤ × ℤ × ℤ) :=
  [(-8, 2, 7), (-7, 0, 8), (-6, -2, 8), (-5, -3, 9), (-4, -4, 9), (-3, -5, 8),
   (-2, -6, 8), (-1, -6, 8), (0, -7, 8), (1, -7, 7), (2, -8, 6), (3, -8, 6),
   (4, -8, 5), (5, -8, 4), (6, -8, 3), (7, -8, 1), (8, -7, 0), (9, -5, -4)]

private def rowsK9 : List (ℤ × ℤ × ℤ) :=
  [(-9, 3, 7), (-8, 0, 9), (-7, -1, 9), (-6, -3, 10), (-5, -4, 10), (-4, -5, 10),
   (-3, -6, 10), (-2, -6, 9), (-1, -7, 9), (0, -8, 8), (1, -8, 8), (2, -9, 7),
   (3, -9, 7), (4, -9, 6), (5, -9, 5), (6, -9, 4), (7, -9, 3), (8, -9, 1),
   (9, -8, 0), (10, -6, -3)]

/-- **Formal Refutation of `6k`-Gon Optimality for ALL `k ≥ 8`:**
Combines rational-center `A₂` disk cuts at `k = 8` (`n = 217`, `4R² = 931/4 = 232.75 < csc²(π/48)`)
and `k = 9` (`n = 271`, `2R = 103/6 < csc(π/54)`) with `minDiam_curvedHex_lt_of_ten_le` (`k ≥ 10`). -/
theorem minDiam_curvedHex_lt_of_eight_le {k : ℕ} (hk : 8 ≤ k) :
    minDiam (1 + 3 * k * (k + 1)) < 1 / Real.sin (Real.pi / (6 * (k : ℝ))) := by
  by_cases hk10 : 10 ≤ k
  · exact minDiam_curvedHex_lt_of_ten_le hk10
  · have hk89 : k = 8 ∨ k = 9 := by omega
    rcases hk89 with rfl | rfl
    · -- `k = 8` (`n = 217`): `A₂` disk centered at `(1/4, 1/4)` in `A₂`-basis has `diam ≤ √931 / 2`
      have hle := minDiam_le_of_a2Rows (d := 4) (p := 1) (q := 1) (M := 931)
        (by decide) (by decide) (rows := rowsK8) (by decide) (by decide)
      have hcnt : a2RowCount rowsK8 = 1 + 3 * 8 * (8 + 1) := by decide
      rw [hcnt] at hle
      have hsin_pos : 0 < Real.sin (Real.pi / (6 * ((8 : ℕ) : ℝ))) :=
        CurvedHex.sin_pi_div_6k_pos (by decide)
      have hsin_lt : Real.sin (Real.pi / (6 * ((8 : ℕ) : ℝ))) < (3.1416 : ℝ) / 48 := by
        have h1 : Real.sin (Real.pi / (6 * ((8 : ℕ) : ℝ))) < Real.pi / (6 * ((8 : ℕ) : ℝ)) :=
          Real.sin_lt (by positivity)
        have h2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
        norm_num at h1 ⊢; linarith
      have hlt : 2 * Real.sqrt (931 : ℝ) / (4 : ℝ) < 1 / Real.sin (Real.pi / (6 * ((8 : ℕ) : ℝ))) := by
        rw [lt_div_iff₀ hsin_pos]
        have hsq : Real.sqrt (931 : ℝ) < (30.513 : ℝ) := by
          nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 931), Real.sqrt_nonneg 931]
        nlinarith [Real.sqrt_nonneg 931]
      exact lt_of_le_of_lt (by simpa using hle) hlt
    · -- `k = 9` (`n = 271`): `A₂` disk centered at `(1/4, 1/3)` in `A₂`-basis has `diam ≤ 103 / 6`
      have hle := minDiam_le_of_a2Rows (d := 12) (p := 3) (q := 4) (M := 10609)
        (by decide) (by decide) (rows := rowsK9) (by decide) (by decide)
      have hcnt : a2RowCount rowsK9 = 1 + 3 * 9 * (9 + 1) := by decide
      rw [hcnt] at hle
      have hsin_pos : 0 < Real.sin (Real.pi / (6 * ((9 : ℕ) : ℝ))) :=
        CurvedHex.sin_pi_div_6k_pos (by decide)
      have hsin_lt : Real.sin (Real.pi / (6 * ((9 : ℕ) : ℝ))) < (3.1416 : ℝ) / 54 := by
        have h1 : Real.sin (Real.pi / (6 * ((9 : ℕ) : ℝ))) < Real.pi / (6 * ((9 : ℕ) : ℝ)) :=
          Real.sin_lt (by positivity)
        have h2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
        norm_num at h1 ⊢; linarith
      have hsq : Real.sqrt (10609 : ℝ) = 103 := by
        rw [show (10609 : ℝ) = 103 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hlt : 2 * Real.sqrt (10609 : ℝ) / (12 : ℝ) < 1 / Real.sin (Real.pi / (6 * ((9 : ℕ) : ℝ))) := by
        rw [hsq, lt_div_iff₀ hsin_pos]
        nlinarith
      exact lt_of_le_of_lt (by simpa using hle) hlt

/-- Every Lubachevsky–Graham `6k`-gon configuration `CurvedHex.curvedHex π` is NOT a diameter
minimiser for any `k ≥ 8`. -/
theorem not_isMinimiser_curvedHex_of_eight_le {k : ℕ} (hk : 8 ≤ k) (π : Fin k ≃ ZMod k) :
    ¬ IsMinimiser (1 + 3 * k * (k + 1)) (CurvedHex.curvedHex π) := by
  intro hmin
  have hdiam := hmin.diam_eq
  rw [CurvedHex.curvedHex_diam (by omega) π] at hdiam
  have hlt := minDiam_curvedHex_lt_of_eight_le hk
  change minDiam (1 + 3 * k * (k + 1)) < CurvedHex.diamK k at hlt
  linarith

/-- **Explicit `k = 5` (`n = 91`) Unconditional Diameter Upper Bound:**
`minDiam 91 ≤ 1 / sin (π / 30)`. -/
theorem minDiam_91_le : minDiam 91 ≤ 1 / Real.sin (Real.pi / 30) := by
  have h := minDiam_curvedHex_le (k := 5) (by decide)
  have h1 : 1 + 3 * 5 * (5 + 1) = 91 := by decide
  have h2 : (6 * ((5 : ℕ) : ℝ)) = 30 := by norm_num
  rwa [h1, h2] at h

/-- **Explicit `k = 5` (`n = 91`) Conditional Multiplicity `12 ≤ h(91)`:**
If `minDiam 91 = 1 / sin (π / 30)` (attained by the 12 Lubachevsky–Graham `30`-gon polytypes),
then `(12 : ℕ∞) ≤ Erdos103.h 91`. -/
theorem twelve_le_h_91_of_minDiam_eq (hopt : minDiam 91 = 1 / Real.sin (Real.pi / 30)) :
    (12 : ℕ∞) ≤ h 91 := by
  have h1 : 1 + 3 * 5 * (5 + 1) = 91 := by decide
  have h2 : (6 * ((5 : ℕ) : ℝ)) = 30 := by norm_num
  have hopt' : minDiam (1 + 3 * 5 * (5 + 1)) = 1 / Real.sin (Real.pi / (6 * ((5 : ℕ) : ℝ))) := by
    rw [h1, h2]; exact hopt
  have h := curvedHex_h_lower_bound (k := 5) (by decide) hopt'
  have h12 : max 1 (Nat.factorial (5 - 1) / 2) = 12 := by decide
  rw [h1, h12] at h
  exact h

end Erdos103
