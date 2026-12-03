module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.SmallN
public import Erdos103.BezdekFodor8
public import Erdos103.VoronoiPacking
public import Erdos103.HullDefectScaling
public import Erdos103.LatticeSecondOrder
public import Erdos103.SecondOrderBounds
public import Erdos103.SharpOler
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Unconditional Uniform `Ω(√n)` Off-Lattice Defects & Quantitative `SharpOler` Hull Stability (`SharpOffLatticeAndStability`)

Self-contained `sorry`-free formalization building strictly on already-compiled public modules
(zero edits to any frozen module) to establish two unconditional structural theorems for all
planar diameter minimisers:

1. **Unconditional Uniform `Ω(√n)` Off-Lattice Defect Theorem (Zero `h n < ⊤` Hypothesis;
   quantitative strengthening of Schürmann 2002):**
   - `eventually_uniform_offLattice_ge_sqrt_of_defect_ge`: Given ANY positive asymptotic defect
     floor `∀ᶠ n, δ ≤ secondOrderDefect n` (`δ > 0`), for all sufficiently large `n` (threshold
     `N₀(δ)` uniform across ALL planar lattices, isometries, and minimisers), every `n`-point
     diameter minimiser `A` places at least `(3 / 2) * δ * √n` points outside every isometric
     copy of every unit-separated planar lattice `Λ(v₁, v₂)` — including degenerate collinear
     (`covolume = 0`) lattices, with **no** `h n < ⊤` hypothesis!
   - `eventually_uniform_offLattice_ge_three_div_200000_sqrt`: Immediate instantiation with
     `SecondOrderBounds.eventually_secondOrderDefect_ge` (`δ = 1 / 100000`), upgrading
     `HullDefectScaling.eventually_lattice_defect_gt_pow_five` (`h n < ⊤`, exponent `1 / 5`)
     to unconditional exponent `1 / 2` (optimal for this method, matching the `O(√n)` off-lattice
     boundary size of armchair modifications).

2. **Quantitative `SharpOler` Area, Perimeter, and Sublinear Hull-Edge Stability (`∀ n ≥ 3`,
   Unconditional; coupling Oler 1961, Bieberbach 1915, and Barbier 1860 — cf. Maggi–Ponsiglione–Pratelli
   2014 for general-dimension Fraenkel isodiametric stability):**
   - `sharpOler_master_deficit_le`: Exact non-negative Oler–isodiametric–Barbier deficit identity
     `(2/√3)(π D²/4 - Area P) + (1/2)(π D - Perim P) ≤ (π/√3)(√3/2 - c_n) D - (π/(2√3)) c_n² + 1`.
   - `linear_isodiametric_area_stability`: Drops the isodiametric area deficit from `O(D²)` to
     `O(D)`: `(π/4) D² - polyArea P ≤ (π/2)(√3/2 - c_n) D + √3/2 ≤ (π√3/4) D + √3/2`.
   - `hull_cubic_edge_sum_le`: Combines linear area stability with
     `LatticeSecondOrder.polyArea_isodiametric_cubic_deficit` to prove
     `∑ i, ℓ_i³ ≤ 24π(√3/2 - c_n) D² + 24√3 D`.
   - `hull_max_edge_le_five_mul_diam_rpow`: Every convex-hull edge of every `n`-minimiser
     (`n ≥ 3`) satisfies `ℓ_i ≤ 5 * D^{2/3}` (`o(D)`, ruling out macroscopic flat facets
     unconditionally without `h n < ⊤`).
-/

open scoped BigOperators Real ENNReal Classical
open Filter Erdos103.BezdekFodor8 Erdos103.VoronoiPacking

@[expose] public section

namespace Erdos103

/-! ### 1. Local Collinear-Lattice & Collinear Cardinality Helpers -/

private lemma collinear_planarLattice_of_covolume_eq_zero_local {v₁ v₂ : Plane}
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

/-- Any finite unit-separated collinear planar set of pairwise diameter `≤ D` (`0 ≤ D`) has
cardinality at most `D + 1`. -/
private lemma card_le_diam_add_one_of_collinear {S : Finset Plane} {D : ℝ}
    (hD : 0 ≤ D) (hsep : IsSeparated' 1 (S : Set Plane))
    (hcol : Collinear ℝ (S : Set Plane))
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    (S.card : ℝ) ≤ D + 1 := by
  by_cases hcard1 : S.card ≤ 1
  · have h1 : (S.card : ℝ) ≤ 1 := by exact_mod_cast hcard1
    linarith
  · have hcard2 : 2 ≤ S.card := by omega
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    rcases hcol with ⟨p₀, v, hv⟩
    have hv_ne : v ≠ 0 := by
      intro hv0
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
      obtain ⟨tx, rfl⟩ := hv x hx
      obtain ⟨ty, rfl⟩ := hv y hy
      exact hxy (by simp [hv0])
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv_ne
    set u : Plane := (‖v‖⁻¹) • v
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    have hx_repr : ∀ x ∈ S, ∃ s : ℝ, x = s • u + p₀ := fun x hx => by
      obtain ⟨t, ht⟩ := hv x hx
      refine ⟨t * ‖v‖, ?_⟩
      rw [ht, vadd_eq_add]
      dsimp only [u]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hv_pos.ne', mul_one]
    let coord : Plane → ℝ := fun x => inner ℝ (x - p₀) u
    have hcoord_eq : ∀ x ∈ S, x = coord x • u + p₀ := fun x hx => by
      obtain ⟨s, hs⟩ := hx_repr x hx
      have hc : coord x = s := by
        dsimp only [coord]
        rw [hs, add_sub_cancel_right, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_norm]
        ring
      rw [hc]; exact hs
    have hdist_coord : ∀ x ∈ S, ∀ y ∈ S, dist x y = |coord x - coord y| := fun x hx y hy => by
      rw [dist_eq_norm]
      have hsub : x - y = (coord x - coord y) • u := by
        conv_lhs => rw [hcoord_eq x hx, hcoord_eq y hy]
        rw [sub_smul]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, hu_norm, mul_one]
    set m : ℝ := S.inf' hSne coord
    obtain ⟨x₀, hx₀, hm_eq⟩ := Finset.exists_mem_eq_inf' hSne coord
    have hcoord_ge : ∀ x ∈ S, 0 ≤ coord x - m := fun x hx => by
      have := Finset.inf'_le coord hx
      dsimp only [m]; linarith
    have hcoord_le : ∀ x ∈ S, coord x - m ≤ D := fun x hx => by
      have hd := hdiam x hx x₀ hx₀
      rw [hdist_coord x hx x₀ hx₀, ← hm_eq] at hd
      have hnn := hcoord_ge x hx
      rw [abs_of_nonneg hnn] at hd
      exact hd
    let φ : Plane → ℕ := fun x => Nat.floor (coord x - m)
    have hφ_inj : Set.InjOn φ (S : Set Plane) := by
      intro x hx y hy hxy
      by_contra hne
      have hd1 : (1 : ℝ) ≤ dist x y := (isSeparated'_one_iff_dist (S : Set Plane)).1 hsep hx hy hne
      rw [hdist_coord x hx y hy] at hd1
      have hfx1 : (φ x : ℝ) ≤ coord x - m := Nat.floor_le (hcoord_ge x hx)
      have hfx2 : coord x - m < (φ x : ℝ) + 1 := Nat.lt_floor_add_one (coord x - m)
      have hfy1 : (φ y : ℝ) ≤ coord y - m := Nat.floor_le (hcoord_ge y hy)
      have hfy2 : coord y - m < (φ y : ℝ) + 1 := Nat.lt_floor_add_one (coord y - m)
      have heq_r : (φ x : ℝ) = (φ y : ℝ) := by exact_mod_cast hxy
      rcases abs_cases (coord x - coord y) with ⟨habs, _⟩ | ⟨habs, _⟩ <;> linarith
    have hφ_sub : S.image φ ⊆ Finset.range (Nat.floor D + 1) := by
      intro k hk
      rcases Finset.mem_image.1 hk with ⟨x, hx, rfl⟩
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.floor_mono (hcoord_le x hx))
    have hcard_le_nat : S.card ≤ Nat.floor D + 1 := by
      calc S.card = (S.image φ).card := (Finset.card_image_of_injOn hφ_inj).symm
        _ ≤ (Finset.range (Nat.floor D + 1)).card := Finset.card_le_card hφ_sub
        _ = Nat.floor D + 1 := Finset.card_range _
    have hcard_le_r : (S.card : ℝ) ≤ (Nat.floor D : ℝ) + 1 := by exact_mod_cast hcard_le_nat
    have hfl_le : (Nat.floor D : ℝ) ≤ D := Nat.floor_le hD
    linarith

private lemma sep_int_comb_of_covolume_ne_zero {v₁ v₂ : Plane}
    (hlat_sep : IsSeparated' 1 (planarLattice v₁ v₂))
    (hcov : covolume v₁ v₂ ≠ 0) :
    ∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖ := by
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

/-! ### 2. Unconditional Uniform `Ω(√n)` Off-Lattice Defect Theorem -/

/-- Pure real-algebraic core for the non-degenerate branch of
`eventually_uniform_offLattice_ge_sqrt_of_defect_ge`. -/
private lemma offLattice_ge_of_real_bounds {n D T δ M s_on s_off : ℝ}
    (hδ : 0 < δ) (hM_pos : 0 < M) (hD_pos : 0 < D) (hT_pos : 0 < T)
    (hD_le_Tsub : D ≤ T - δ) (hT_sq : T ^ 2 = (2 * Real.sqrt 3 / Real.pi) * n)
    (hsqrt_n_le_T : Real.sqrt n ≤ T) (hT_ge_M3 : M ^ 3 ≤ T)
    (hT_ge_20d : 20 * δ ≤ T) (hM_def : M = 80000 / δ + 1)
    (hcard_split : s_on + s_off = n)
    (hSon_le : s_on ≤ (Real.pi / (2 * Real.sqrt 3)) * D ^ 2 + 4000 * D ^ (2 / 3 : ℝ)) :
    (3 / 2 : ℝ) * δ * Real.sqrt n ≤ s_off := by
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_gt : (173 / 100 : ℝ) < Real.sqrt 3 := by nlinarith [hrt3_sq, hrt3_pos]
  have hrt3_lt : Real.sqrt 3 < (174 / 100 : ℝ) := by nlinarith [hrt3_sq, hrt3_pos]
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_lt : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  have hD_le_T : D ≤ T := by linarith
  have hD_rpow_le : D ^ (2 / 3 : ℝ) ≤ T ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow hD_pos.le hD_le_T (by norm_num)
  have hM_le_T13 : M ≤ T ^ (1 / 3 : ℝ) := by
    have h1 : (M ^ 3) ^ (1 / 3 : ℝ) ≤ T ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow (pow_nonneg hM_pos.le 3) hT_ge_M3 (by norm_num)
    have h2 : (M ^ 3) ^ (1 / 3 : ℝ) = M := by
      rw [← Real.rpow_natCast M 3, ← Real.rpow_mul hM_pos.le]; norm_num
    rwa [h2] at h1
  have hT23_mul : T ^ (1 / 3 : ℝ) * T ^ (2 / 3 : ℝ) = T := by
    rw [← Real.rpow_add hT_pos]; norm_num
  have h4000_le : 4000 * D ^ (2 / 3 : ℝ) ≤ (δ / 20) * T := by
    have h1 : M * T ^ (2 / 3 : ℝ) ≤ T := by
      calc M * T ^ (2 / 3 : ℝ)
          ≤ T ^ (1 / 3 : ℝ) * T ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right hM_le_T13 (Real.rpow_nonneg hT_pos.le _)
        _ = T := hT23_mul
    have h4000_M : (4000 : ℝ) ≤ (δ / 20) * M := by
      rw [hM_def]; field_simp [hδ.ne']; nlinarith
    calc 4000 * D ^ (2 / 3 : ℝ)
        ≤ 4000 * T ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_left hD_rpow_le (by norm_num)
      _ ≤ ((δ / 20) * M) * T ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_right h4000_M (Real.rpow_nonneg hT_pos.le _)
      _ = (δ / 20) * (M * T ^ (2 / 3 : ℝ)) := by ring
      _ ≤ (δ / 20) * T := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hD2_le : D ^ 2 ≤ (T - δ) ^ 2 := pow_le_pow_left₀ hD_pos.le hD_le_Tsub 2
  have harea_T : (Real.pi / (2 * Real.sqrt 3)) * T ^ 2 = n := by
    rw [hT_sq]; field_simp [Real.pi_pos.ne', hrt3_pos.ne']
  have harea_D : (Real.pi / (2 * Real.sqrt 3)) * D ^ 2 ≤
      n - (Real.pi / Real.sqrt 3) * δ * T + (Real.pi / (2 * Real.sqrt 3)) * δ ^ 2 := by
    have hmul : (Real.pi / (2 * Real.sqrt 3)) * D ^ 2 ≤
        (Real.pi / (2 * Real.sqrt 3)) * (T - δ) ^ 2 :=
      mul_le_mul_of_nonneg_left hD2_le (div_nonneg Real.pi_pos.le (by positivity))
    have hexp : (Real.pi / (2 * Real.sqrt 3)) * (T - δ) ^ 2 =
        (Real.pi / (2 * Real.sqrt 3)) * T ^ 2 -
          (Real.pi / Real.sqrt 3) * δ * T + (Real.pi / (2 * Real.sqrt 3)) * δ ^ 2 := by ring
    rw [hexp, harea_T] at hmul
    exact hmul
  have hcoeff_ge : (18 / 10 : ℝ) ≤ Real.pi / Real.sqrt 3 := by
    rw [le_div_iff₀ hrt3_pos]; linarith
  have hcoeff_le : Real.pi / (2 * Real.sqrt 3) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith
  have hquad_le : (Real.pi / (2 * Real.sqrt 3)) * δ ^ 2 ≤ (δ / 20) * T := by
    nlinarith [hcoeff_le, sq_nonneg δ, hT_ge_20d]
  have hSoff_ge_T : (3 / 2 : ℝ) * δ * T ≤ s_off := by
    have hmain : (18 / 10 : ℝ) * δ * T ≤ (Real.pi / Real.sqrt 3) * δ * T := by
      nlinarith [hcoeff_ge, mul_pos hδ hT_pos]
    have hcoeff_sum : (3 / 2 : ℝ) * δ * T + (δ / 20) * T + (δ / 20) * T ≤ (18 / 10 : ℝ) * δ * T := by
      nlinarith [mul_pos hδ hT_pos]
    linarith
  nlinarith [hsqrt_n_le_T, hSoff_ge_T]

/-- **Unconditional Uniform `Ω(√n)` Off-Lattice Defect Theorem (Parameterized by `δ`):**
Whenever `∀ᶠ n, δ ≤ secondOrderDefect n` (`δ > 0`), for all sufficiently large `n` (threshold
depending only on `δ` and `hdef`, **uniform** in lattice basis `(v₁, v₂)`, isometry `f`, and
minimiser `A`, with **no** `h n < ⊤` hypothesis and covering degenerate `covolume = 0` bases),
every `n`-point diameter minimiser `A` places at least `(3 / 2) * δ * √n` points outside every
isometric copy of every unit-separated planar lattice `planarLattice v₁ v₂`. -/
theorem eventually_uniform_offLattice_ge_sqrt_of_defect_ge {δ : ℝ} (hδ : 0 < δ)
    (hdef : ∀ᶠ n in Filter.atTop, δ ≤ secondOrderDefect n) :
    ∀ᶠ n in Filter.atTop, ∀ A : Finset Plane, IsMinimiser n A →
      ∀ v₁ v₂ : Plane, IsSeparated' 1 (planarLattice v₁ v₂) →
      ∀ f : Plane ≃ᵢ Plane,
        (3 / 2 : ℝ) * δ * Real.sqrt (n : ℝ) ≤
          (((A.image f).filter (· ∉ planarLattice v₁ v₂)).card : ℝ) := by
  rw [Filter.eventually_atTop] at hdef ⊢
  obtain ⟨N_def, hN_def⟩ := hdef
  set M : ℝ := 80000 / δ + 1
  have hM_pos : 0 < M := by positivity
  set K₁ : ℕ := Nat.ceil (M ^ 6) + 1
  set K₂ : ℕ := Nat.ceil ((20 * δ + 4) ^ 2) + 1
  refine ⟨max (max N_def 2) (max K₁ K₂), fun n hn A hA v₁ v₂ hlat_sep f => ?_⟩
  have hn_def : N_def ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnK1 : K₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnK2 : K₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hc_ge : δ ≤ secondOrderDefect n := hN_def n hn_def
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_gt : (173 / 100 : ℝ) < Real.sqrt 3 := by nlinarith [hrt3_sq, hrt3_pos]
  have hrt3_lt : Real.sqrt 3 < (174 / 100 : ℝ) := by nlinarith [hrt3_sq, hrt3_pos]
  have hpi_gt : (314 / 100 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_lt : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  set D : ℝ := minDiam n
  set T : ℝ := Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ))
  have hD_ge1 : 1 ≤ D := by
    have h2 : minDiam 2 ≤ minDiam n := minDiam_mono hn2
    rw [minDiam_two] at h2; exact h2
  have hD_pos : 0 < D := by linarith
  have hD_le_Tsub : D ≤ T - δ := by
    have := hc_ge; unfold secondOrderDefect at this; linarith
  have hT_sq : T ^ 2 = (2 * Real.sqrt 3 / Real.pi) * (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  have hT_nonneg : 0 ≤ T := Real.sqrt_nonneg _
  have hratio_gt1 : (1 : ℝ) < 2 * Real.sqrt 3 / Real.pi := by
    rw [one_lt_div Real.pi_pos]; linarith
  have hratio_lt4 : 2 * Real.sqrt 3 / Real.pi < 4 := by
    rw [div_lt_iff₀ Real.pi_pos]; linarith
  have hsqrt_n_le_T : Real.sqrt (n : ℝ) ≤ T := by
    apply Real.sqrt_le_sqrt
    nlinarith [hratio_gt1, hn_pos]
  have hT_le_two_sqrt_n : T ≤ 2 * Real.sqrt (n : ℝ) := by
    have hsq : T ^ 2 ≤ (2 * Real.sqrt (n : ℝ)) ^ 2 := by
      rw [hT_sq, mul_pow, Real.sq_sqrt hn_pos.le]
      nlinarith [hratio_lt4, hn_pos]
    nlinarith [hT_nonneg, Real.sqrt_nonneg (n : ℝ)]
  have hsqrt_n_ge_M3 : M ^ 3 ≤ Real.sqrt (n : ℝ) := by
    have h1 : M ^ 6 ≤ (n : ℝ) := by
      have hceil := Nat.le_ceil (M ^ 6)
      have hn1 : (Nat.ceil (M ^ 6) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show Nat.ceil (M ^ 6) ≤ n by omega)
      linarith
    have hsq : (M ^ 3) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hn_pos.le]; linarith
    nlinarith [pow_nonneg hM_pos.le 3, Real.sqrt_nonneg (n : ℝ)]
  have hT_ge_M3 : M ^ 3 ≤ T := le_trans hsqrt_n_ge_M3 hsqrt_n_le_T
  have hT_pos : 0 < T := lt_of_lt_of_le (pow_pos hM_pos 3) hT_ge_M3
  have hsqrt_n_ge_K2 : 20 * δ + 4 ≤ Real.sqrt (n : ℝ) := by
    have h1 : (20 * δ + 4) ^ 2 ≤ (n : ℝ) := by
      have hceil := Nat.le_ceil ((20 * δ + 4) ^ 2)
      have hn1 : (Nat.ceil ((20 * δ + 4) ^ 2) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show Nat.ceil ((20 * δ + 4) ^ 2) ≤ n by omega)
      linarith
    have hsq : (20 * δ + 4) ^ 2 ≤ (Real.sqrt (n : ℝ)) ^ 2 := by
      rw [Real.sq_sqrt hn_pos.le]; exact h1
    nlinarith [Real.sqrt_nonneg (n : ℝ)]
  -- Split `A.image f` into on-lattice and off-lattice points
  set B : Finset Plane := A.image f
  have hB_card : B.card = n := by
    rw [Finset.card_image_of_injective _ f.injective, hA.1.1]
  have hB_sep : IsSeparated' 1 (B : Set Plane) := by
    rw [isSeparated'_one_iff_dist]
    intro x hx y hy hxy
    simp only [B, Finset.coe_image, Set.mem_image] at hx hy
    rcases hx with ⟨x', hx', rfl⟩
    rcases hy with ⟨y', hy', rfl⟩
    have hne' : x' ≠ y' := fun heq => hxy (congrArg f heq)
    rw [f.dist_eq]
    exact (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2 hx' hy' hne'
  have hB_diam : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ D := fun x hx y hy => by
    rcases Finset.mem_image.1 hx with ⟨x', hx', rfl⟩
    rcases Finset.mem_image.1 hy with ⟨y', hy', rfl⟩
    dsimp only [D]
    rw [f.dist_eq, ← hA.diam_eq]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx' hy'
  set S_on : Finset Plane := B.filter (· ∈ planarLattice v₁ v₂)
  set S_off : Finset Plane := B.filter (· ∉ planarLattice v₁ v₂)
  have hcard_split : (S_on.card : ℝ) + (S_off.card : ℝ) = (n : ℝ) := by
    have hdisj : Disjoint S_on S_off := Finset.disjoint_filter.2 (fun _ _ h1 h2 => h2 h1)
    have hunion : S_on ∪ S_off = B := Finset.filter_union_filter_not_eq _ _
    have hnat : S_on.card + S_off.card = n := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, hB_card]
    exact_mod_cast hnat
  have hSon_sub_B : S_on ⊆ B := Finset.filter_subset _ _
  have hSon_sub_lat : (S_on : Set Plane) ⊆ planarLattice v₁ v₂ := fun x hx =>
    (Finset.mem_filter.1 hx).2
  have hSon_sep : IsSeparated' 1 (S_on : Set Plane) :=
    hB_sep.mono (Finset.coe_subset.2 hSon_sub_B)
  have hSon_diam : ∀ x ∈ S_on, ∀ y ∈ S_on, dist x y ≤ D := fun x hx y hy =>
    hB_diam x (hSon_sub_B hx) y (hSon_sub_B hy)
  by_cases hcov : covolume v₁ v₂ = 0
  · -- Degenerate (collinear) lattice branch: `|S_on| ≤ D + 1 ≤ 2 √n + 1`.
    have hcol_lat : Collinear ℝ (planarLattice v₁ v₂) :=
      collinear_planarLattice_of_covolume_eq_zero_local hcov
    have hSon_le : (S_on.card : ℝ) ≤ D + 1 :=
      card_le_diam_add_one_of_collinear hD_pos.le hSon_sep (hcol_lat.subset hSon_sub_lat) hSon_diam
    have hD_le_T : D ≤ T := by linarith
    have hn_eq_sq : (n : ℝ) = Real.sqrt (n : ℝ) ^ 2 := (Real.sq_sqrt hn_pos.le).symm
    nlinarith [Real.sqrt_nonneg (n : ℝ), hsqrt_n_ge_K2, hT_le_two_sqrt_n, hSon_le, hcard_split]
  · -- Non-degenerate lattice branch: apply `card_lattice_subset_le_isodiametric_plus_two_thirds`.
    have hsep_ab := sep_int_comb_of_covolume_ne_zero hlat_sep hcov
    have hSon_le : (S_on.card : ℝ) ≤
        (Real.pi / (2 * Real.sqrt 3)) * D ^ 2 + 4000 * D ^ (2 / 3 : ℝ) :=
      card_lattice_subset_le_isodiametric_plus_two_thirds v₁ v₂ hsep_ab hSon_sub_lat hD_ge1 hSon_diam
    have hT_ge_20d : 20 * δ ≤ T := by linarith only [hsqrt_n_ge_K2, hsqrt_n_le_T]
    exact offLattice_ge_of_real_bounds hδ hM_pos hD_pos hT_pos hD_le_Tsub hT_sq
      hsqrt_n_le_T hT_ge_M3 hT_ge_20d rfl hcard_split hSon_le

/-- **Immediate Unconditional `Ω(√n)` Off-Lattice Defect Corollary (`δ = 1 / 100000`):**
Upgrades `HullDefectScaling.eventually_lattice_defect_gt_pow_five` (`h n < ⊤`, exponent `1/5`)
to unconditional uniform `(3 / 200000) * √n` across all unit-separated planar lattices. -/
theorem eventually_uniform_offLattice_ge_three_div_200000_sqrt :
    ∀ᶠ n in Filter.atTop, ∀ A : Finset Plane, IsMinimiser n A →
      ∀ v₁ v₂ : Plane, IsSeparated' 1 (planarLattice v₁ v₂) →
      ∀ f : Plane ≃ᵢ Plane,
        (3 / 200000 : ℝ) * Real.sqrt (n : ℝ) ≤
          (((A.image f).filter (· ∉ planarLattice v₁ v₂)).card : ℝ) := by
  have h := eventually_uniform_offLattice_ge_sqrt_of_defect_ge
    (δ := (1 / 100000 : ℝ)) (by norm_num) eventually_secondOrderDefect_ge
  filter_upwards [h] with n hn A hA v₁ v₂ hsep f
  have h1 := hn A hA v₁ v₂ hsep f
  have hconst : (3 / 2 : ℝ) * (1 / 100000 : ℝ) = (3 / 200000 : ℝ) := by norm_num
  rwa [hconst] at h1

/-! ### 3. Quantitative `SharpOler` Hull Stability (`∀ n ≥ 3`, Unconditional) -/

/-- **Master `SharpOler`–Isodiametric–Barbier Deficit Identity (`∀ n ≥ 3`, Unconditional):**
For every `n ≥ 3`, every `n`-minimiser `A`, and any convex-hull polygon
`P : CyclicPoly (extremePts A) m`, the combined isodiametric area deficit and Barbier perimeter
deficit satisfy:
```
  (2/√3)(π D²/4 - polyArea P) + (1/2)(π D - polyPerim P)
    ≤ (π/√3)(√3/2 - secondOrderDefect n) D - (π/(2√3)) (secondOrderDefect n)² + 1.
``` -/
theorem sharpOler_master_deficit_le {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    (P : CyclicPoly (extremePts A) m) :
    (2 / Real.sqrt 3) * ((Real.pi / 4) * minDiam n ^ 2 - polyArea P) +
      (1 / 2 : ℝ) * (Real.pi * minDiam n - polyPerim P) ≤
      (Real.pi / Real.sqrt 3) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n -
        (Real.pi / (2 * Real.sqrt 3)) * secondOrderDefect n ^ 2 + 1 := by
  have hpack := SharpOler.card_le_sharp_oler hA.1.2 P
  rw [hA.1.1] at hpack
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  set D : ℝ := minDiam n
  set c : ℝ := secondOrderDefect n
  have hDc : D + c = Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) := by
    dsimp only [D, c]; unfold secondOrderDefect; ring
  have hDc_sq : (D + c) ^ 2 = (2 * Real.sqrt 3 / Real.pi) * (n : ℝ) := by
    rw [hDc, Real.sq_sqrt (by positivity)]
  have hn_eq : (n : ℝ) = (Real.pi / (2 * Real.sqrt 3)) * (D + c) ^ 2 := by
    rw [hDc_sq]; field_simp [Real.pi_pos.ne', hrt3_pos.ne']
  have halg : (2 / Real.sqrt 3) * ((Real.pi / 4) * D ^ 2) + (1 / 2 : ℝ) * (Real.pi * D) -
      (Real.pi / (2 * Real.sqrt 3)) * (D + c) ^ 2 =
      (Real.pi / Real.sqrt 3) * (Real.sqrt 3 / 2 - c) * D -
        (Real.pi / (2 * Real.sqrt 3)) * c ^ 2 := by
    field_simp [hrt3_pos.ne']
    ring
  linarith

/-- **Linear `O(D)` Isodiametric Area Stability (`∀ n ≥ 3`, Unconditional):**
For every `n ≥ 3`, every `n`-minimiser `A`, and every convex-hull polygon
`P : CyclicPoly (extremePts A) m`:
```
  (π / 4) * minDiam n ^ 2 - polyArea P ≤ (π / 2) * (√3 / 2 - secondOrderDefect n) * minDiam n + √3 / 2
                                       ≤ (π * √3 / 4) * minDiam n + √3 / 2.
``` -/
theorem linear_isodiametric_area_stability {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    (P : CyclicPoly (extremePts A) m) :
    (Real.pi / 4) * minDiam n ^ 2 - polyArea P ≤
      (Real.pi / 2) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n + Real.sqrt 3 / 2 ∧
    (Real.pi / 2) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n + Real.sqrt 3 / 2 ≤
      (Real.pi * Real.sqrt 3 / 4) * minDiam n + Real.sqrt 3 / 2 := by
  have hD_ge1 : 1 ≤ minDiam n := by
    have h2 : minDiam 2 ≤ minDiam n := minDiam_mono (by omega)
    rw [minDiam_two] at h2; exact h2
  have hD_pos : 0 < minDiam n := by linarith
  have hdiam_E : ∀ x ∈ extremePts A, ∀ y ∈ extremePts A, dist x y ≤ minDiam n := fun x hx y hy => by
    rw [← hA.diam_eq]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
      (extremePts_subset A hx) (extremePts_subset A hy)
  have hperim : polyPerim P ≤ Real.pi * minDiam n :=
    polyPerim_le_pi_mul_diam P hD_pos.le hdiam_E
  have hmaster := sharpOler_master_deficit_le hn hA P
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hsq_nn : 0 ≤ (Real.pi / (2 * Real.sqrt 3)) * secondOrderDefect n ^ 2 := by positivity
  have hstep1 : (2 / Real.sqrt 3) * ((Real.pi / 4) * minDiam n ^ 2 - polyArea P) ≤
      (Real.pi / Real.sqrt 3) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n + 1 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hstep1 (by positivity : (0 : ℝ) ≤ Real.sqrt 3 / 2)
  have hlhs : (Real.sqrt 3 / 2) * ((2 / Real.sqrt 3) * ((Real.pi / 4) * minDiam n ^ 2 - polyArea P)) =
      (Real.pi / 4) * minDiam n ^ 2 - polyArea P := by
    field_simp [hrt3_pos.ne']
  have hrhs : (Real.sqrt 3 / 2) *
      ((Real.pi / Real.sqrt 3) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n + 1) =
      (Real.pi / 2) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n + Real.sqrt 3 / 2 := by
    field_simp [hrt3_pos.ne']
  constructor
  · linarith
  · have hc_nn : 0 ≤ secondOrderDefect n := zero_le_secondOrderDefect n
    have hprod_nn : 0 ≤ (Real.pi / 2) * secondOrderDefect n * minDiam n := by positivity
    linarith

/-- **Unconditional Cubic Hull-Edge Sum Bound (`∀ n ≥ 3`):**
For every `n ≥ 3`, every `n`-minimiser `A`, and every convex-hull polygon
`P : CyclicPoly (extremePts A) m`:
```
  ∑ i, dist (P.v i) (P.v (cyclicNext _ i)) ^ 3
    ≤ 24 * π * (√3 / 2 - secondOrderDefect n) * minDiam n ^ 2 + 24 * √3 * minDiam n.
``` -/
theorem hull_cubic_edge_sum_le {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    (P : CyclicPoly (extremePts A) m) :
    ∑ i : Fin m, dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) ^ 3 ≤
      24 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n ^ 2 +
        24 * Real.sqrt 3 * minDiam n := by
  have hD_ge1 : 1 ≤ minDiam n := by
    have h2 : minDiam 2 ≤ minDiam n := minDiam_mono (by omega)
    rw [minDiam_two] at h2; exact h2
  have hD_pos : 0 < minDiam n := by linarith
  have hdiam_E : ∀ x ∈ extremePts A, ∀ y ∈ extremePts A, dist x y ≤ minDiam n := fun x hx y hy => by
    rw [← hA.diam_eq]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
      (extremePts_subset A hx) (extremePts_subset A hy)
  have hcub := polyArea_isodiametric_cubic_deficit P hD_pos hdiam_E
  have hlin := (linear_isodiametric_area_stability hn hA P).1
  have hcomb : (1 / (48 * minDiam n)) *
      ∑ i : Fin m, dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) ^ 3 ≤
      (Real.pi / 2) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n + Real.sqrt 3 / 2 :=
    le_trans hcub hlin
  have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 48 * minDiam n)
  have hlhs : (48 * minDiam n) * ((1 / (48 * minDiam n)) *
      ∑ i : Fin m, dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) ^ 3) =
      ∑ i : Fin m, dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) ^ 3 := by
    field_simp [hD_pos.ne']
  have hrhs : (48 * minDiam n) *
      ((Real.pi / 2) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n + Real.sqrt 3 / 2) =
      24 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n ^ 2 +
        24 * Real.sqrt 3 * minDiam n := by ring
  linarith

/-- **Unconditional Sublinear Convex-Hull Edge Bound (`∀ n ≥ 3`, `ℓ_i ≤ 5 * D^{2/3}`):**
Every convex-hull edge of every `n`-point diameter minimiser (`n ≥ 3`) has length at most
`5 * minDiam n ^ (2 / 3 : ℝ)` (ruling out flat macroscopic facets unconditionally without
`h n < ⊤`). -/
theorem hull_max_edge_le_five_mul_diam_rpow {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    (P : CyclicPoly (extremePts A) m) (i : Fin m) :
    dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) ≤
      5 * minDiam n ^ (2 / 3 : ℝ) := by
  have hD_ge1 : 1 ≤ minDiam n := by
    have h2 : minDiam 2 ≤ minDiam n := minDiam_mono (by omega)
    rw [minDiam_two] at h2; exact h2
  have hD_pos : 0 < minDiam n := by linarith
  have hsum := hull_cubic_edge_sum_le hn hA P
  have hsingle : dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) ^ 3 ≤
      ∑ j : Fin m, dist (P.v j) (P.v (cyclicNext (by have := P.hm; omega) j)) ^ 3 :=
    Finset.single_le_sum
      (f := fun j => dist (P.v j) (P.v (cyclicNext (by have := P.hm; omega) j)) ^ 3)
      (fun j _ => pow_nonneg dist_nonneg 3) (Finset.mem_univ i)
  have hrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3_lt : Real.sqrt 3 < (174 / 100 : ℝ) := by nlinarith [hrt3_sq, hrt3_pos]
  have hpi_lt : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
  have hc_nn : 0 ≤ secondOrderDefect n := zero_le_secondOrderDefect n
  have hD_le_D2 : minDiam n ≤ minDiam n ^ 2 := by nlinarith
  have hcub_le : dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) ^ 3 ≤
      125 * minDiam n ^ 2 := by
    have h1 : 24 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n ^ 2 ≤
        12 * Real.pi * Real.sqrt 3 * minDiam n ^ 2 := by
      have : 0 ≤ 24 * Real.pi * secondOrderDefect n * minDiam n ^ 2 := by positivity
      linarith
    have h2 : 12 * Real.pi * Real.sqrt 3 + 24 * Real.sqrt 3 ≤ 125 := by nlinarith
    have h3 : 24 * Real.sqrt 3 * minDiam n ≤ 24 * Real.sqrt 3 * minDiam n ^ 2 :=
      mul_le_mul_of_nonneg_left hD_le_D2 (by positivity)
    nlinarith [hsingle, hsum, h1, h2, h3, sq_nonneg (minDiam n)]
  have hrhs_cube : (5 * minDiam n ^ (2 / 3 : ℝ)) ^ 3 = 125 * minDiam n ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast (minDiam n ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hD_pos.le]
    norm_num
  have hnn_l : 0 ≤ dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) := dist_nonneg
  have hnn_r : 0 ≤ 5 * minDiam n ^ (2 / 3 : ℝ) := by positivity
  by_contra hlt
  push Not at hlt
  have hpow_lt : (5 * minDiam n ^ (2 / 3 : ℝ)) ^ 3 <
      dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) ^ 3 :=
    pow_lt_pow_left₀ hlt hnn_r (by norm_num)
  linarith

end Erdos103
