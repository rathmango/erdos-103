module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.SmallN
public import Erdos103.BoxBM
public import Erdos103.Bridge
import Mathlib.Tactic

/-!
# Erdős Problem 103 — General Unit-Separated Planar Lattice Dichotomy

Upgrades the Triangular-Lattice Minimiser Bridge Theorem (`Erdos103/Bridge.lean`) from
the triangular lattice `A₂` to **every** unit-separated planar lattice
`Λ = ℤ v₁ + ℤ v₂ ⊂ ℝ²`.

Main results:
1. `sqrt_three_div_two_le_covolume`: Every unit-separated planar lattice
   `Λ = ℤ v₁ + ℤ v₂` automatically has nonzero covolume (by Dirichlet pigeonhole) and
   satisfies `covolume v₁ v₂ ≥ √3 / 2` (2D Hermite / Minkowski bound, proved via one-step
   shortest-vector + Bézout + projection reduction).
2. `exists_isometry_planarLattice_eq_a2`: If `covolume v₁ v₂ = √3 / 2`, then
   `Λ` is isometric to `A₂` (`∃ φ : Plane ≃ᵢ Plane, φ '' planarLattice v₁ v₂ = a2Lattice`).
3. `eventually_not_isMinimiser_of_covolume_gt`: If `√3 / 2 < covolume v₁ v₂` (which
   automatically implies full rank, with no unit-separation hypothesis needed), then for all
   sufficiently large `n`, NO `n`-point diameter minimiser is congruent to a subset of `Λ`.
4. `eventually_h_eq_top_of_lattice_minimiser`: **General Planar Lattice Dichotomy** —
   for every unit-separated planar lattice `Λ = ℤ v₁ + ℤ v₂`, for all sufficiently
   large `n`, if an `n`-point diameter minimiser is congruent to a subset of `Λ`, then
   `covolume v₁ v₂ = √3 / 2` (so `Λ ≅ A₂`) AND `Erdos103.h n = ⊤`.
   *(No extra hypotheses; note that no large `n` is known to satisfy the antecedent — the
   contrapositive rules out lattice minimisers whenever `h n < ⊤`, while item 3 is
   genuinely non-vacuous.)*
-/

open MeasureTheory Set
open scoped Pointwise BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

private lemma covolume_sq_eq (v₁ v₂ : Plane) :
    covolume v₁ v₂ ^ 2 = ‖v₁‖ ^ 2 * ‖v₂‖ ^ 2 - inner ℝ v₁ v₂ ^ 2 := by
  unfold covolume
  rw [sq_abs, norm_sq_plane_eq, norm_sq_plane_eq, inner_plane_eq]
  ring

private lemma det_unimodular_covolume (v₁ v₂ : Plane) (a₀ b₀ c₀ d₀ : ℤ)
    (hdet : a₀ * d₀ - b₀ * c₀ = 1) :
    covolume ((a₀ : ℝ) • v₁ + (b₀ : ℝ) • v₂) ((c₀ : ℝ) • v₁ + (d₀ : ℝ) • v₂) =
      covolume v₁ v₂ := by
  unfold covolume
  have hdetR : (a₀ : ℝ) * (d₀ : ℝ) - (b₀ : ℝ) * (c₀ : ℝ) = 1 := by exact_mod_cast hdet
  have hcalc :
      ((a₀ : ℝ) • v₁ + (b₀ : ℝ) • v₂) 0 * ((c₀ : ℝ) • v₁ + (d₀ : ℝ) • v₂) 1 -
      ((c₀ : ℝ) • v₁ + (d₀ : ℝ) • v₂) 0 * ((a₀ : ℝ) • v₁ + (b₀ : ℝ) • v₂) 1 =
      ((a₀ : ℝ) * (d₀ : ℝ) - (b₀ : ℝ) * (c₀ : ℝ)) * (v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1) := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hcalc, hdetR, one_mul]

private lemma planarLattice_unimodular_eq (v₁ v₂ : Plane) (a₀ b₀ c₀ d₀ : ℤ)
    (hdet : a₀ * d₀ - b₀ * c₀ = 1) :
    planarLattice ((a₀ : ℝ) • v₁ + (b₀ : ℝ) • v₂) ((c₀ : ℝ) • v₁ + (d₀ : ℝ) • v₂) =
      planarLattice v₁ v₂ := by
  ext z
  simp only [planarLattice, Set.mem_range]
  constructor
  · rintro ⟨⟨u, w⟩, rfl⟩
    refine ⟨(u * a₀ + w * c₀, u * b₀ + w * d₀), ?_⟩
    push_cast
    module
  · rintro ⟨⟨a, b⟩, rfl⟩
    refine ⟨(d₀ * a - c₀ * b, -b₀ * a + a₀ * b), ?_⟩
    have hdetR : (a₀ : ℝ) * (d₀ : ℝ) - (b₀ : ℝ) * (c₀ : ℝ) = 1 := by exact_mod_cast hdet
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    push_cast
    have h1 : ((d₀ : ℝ) * (a : ℝ) - (c₀ : ℝ) * (b : ℝ)) * ((a₀ : ℝ) * v₁ i + (b₀ : ℝ) * v₂ i) +
        (-(b₀ : ℝ) * (a : ℝ) + (a₀ : ℝ) * (b : ℝ)) * ((c₀ : ℝ) * v₁ i + (d₀ : ℝ) * v₂ i) =
        ((a₀ : ℝ) * (d₀ : ℝ) - (b₀ : ℝ) * (c₀ : ℝ)) * ((a : ℝ) * v₁ i + (b : ℝ) * v₂ i) := by
      ring
    rw [h1, hdetR, one_mul]

private lemma planarLattice_shear_eq (b₁ b₂ : Plane) (m : ℤ) :
    planarLattice b₁ (b₂ - (m : ℝ) • b₁) = planarLattice b₁ b₂ := by
  have h := planarLattice_unimodular_eq b₁ b₂ 1 0 (-m) 1 (by ring)
  simpa [sub_eq_add_neg, add_comm] using h

private lemma covolume_shear_eq (b₁ b₂ : Plane) (m : ℤ) :
    covolume b₁ (b₂ - (m : ℝ) • b₁) = covolume b₁ b₂ := by
  have h := det_unimodular_covolume b₁ b₂ 1 0 (-m) 1 (by ring)
  simpa [sub_eq_add_neg, add_comm] using h

private lemma planarLattice_neg_right_eq (b₁ b₂ : Plane) :
    planarLattice b₁ (-b₂) = planarLattice b₁ b₂ := by
  ext z
  simp only [planarLattice, Set.mem_range]
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    refine ⟨(a, -b), ?_⟩
    push_cast; module
  · rintro ⟨⟨a, b⟩, rfl⟩
    refine ⟨(a, -b), ?_⟩
    push_cast; module

/-! ### 1. One-Step Minkowski–Hermite Basis Reduction -/

private lemma exists_reduced_basis (v₁ v₂ : Plane)
    (hfull : covolume v₁ v₂ ≠ 0)
    (hsep : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖) :
    ∃ b₁ b₂ : Plane,
      planarLattice b₁ b₂ = planarLattice v₁ v₂ ∧
      covolume b₁ b₂ = covolume v₁ v₂ ∧
      (1 : ℝ) ≤ ‖b₁‖ ∧
      ‖b₁‖ ≤ ‖b₂‖ ∧
      |inner ℝ b₁ b₂| ≤ (1 / 2 : ℝ) * ‖b₁‖ ^ 2 := by
  have hcov_pos : 0 < covolume v₁ v₂ := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hfull)
  set Δ : ℝ := covolume v₁ v₂
  set det0 : ℝ := v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1
  have hΔ : Δ = |det0| := rfl
  -- Any lattice point `w = a v₁ + b v₂` with `‖w‖ ≤ ‖v₁‖` has bounded integer coordinates `|a|, |b| ≤ B`
  set B : ℤ := ⌈(2 * ‖v₁‖ * (‖v₁‖ + ‖v₂‖ + 1)) / Δ⌉ + 2
  have hB_ge1 : 1 ≤ B := by
    have : (0 : ℤ) ≤ ⌈(2 * ‖v₁‖ * (‖v₁‖ + ‖v₂‖ + 1)) / Δ⌉ := Int.ceil_nonneg (by positivity)
    omega
  set box : Finset (ℤ × ℤ) :=
    (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter fun p => p ≠ (0, 0)
  have h10_mem : (1, 0) ∈ box := by
    refine Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩,
      by decide⟩
  have hbox_ne : box.Nonempty := ⟨(1, 0), h10_mem⟩
  obtain ⟨⟨a₀, b₀⟩, hp₀_mem, hp₀_min⟩ :=
    box.exists_min_image (fun p : ℤ × ℤ => ‖(p.1 : ℝ) • v₁ + (p.2 : ℝ) • v₂‖) hbox_ne
  have hp₀_ne : (a₀, b₀) ≠ (0, 0) := (Finset.mem_filter.1 hp₀_mem).2
  set b₁ : Plane := (a₀ : ℝ) • v₁ + (b₀ : ℝ) • v₂
  have hb₁_le_v1 : ‖b₁‖ ≤ ‖v₁‖ := by
    have h := hp₀_min (1, 0) h10_mem
    simpa [b₁] using h
  -- Verify `b₁` is globally shortest among ALL nonzero vectors of `Λ(v₁, v₂)`
  have hb₁_global_min : ∀ a b : ℤ, (a, b) ≠ (0, 0) → ‖b₁‖ ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖ := by
    intro a b hab
    set w : Plane := (a : ℝ) • v₁ + (b : ℝ) • v₂
    by_cases hw : ‖w‖ ≤ ‖v₁‖
    · -- Cramer's rule bounds `|a|, |b| ≤ B`, so `(a, b) ∈ box`
      have hcoord_bnd : ∀ u : Plane, |u 0| ≤ ‖u‖ ∧ |u 1| ≤ ‖u‖ := fun u => by
        have hsq := norm_sq_plane_eq u
        have h0 : |u 0| ≤ ‖u‖ := by
          have hsq' : ‖u‖ ^ 2 = |u 0| ^ 2 + u 1 ^ 2 := by rw [hsq, sq_abs]
          nlinarith [abs_nonneg (u 0), norm_nonneg u, sq_nonneg (u 1)]
        have h1 : |u 1| ≤ ‖u‖ := by
          have hsq' : ‖u‖ ^ 2 = u 0 ^ 2 + |u 1| ^ 2 := by rw [hsq, sq_abs]
          nlinarith [abs_nonneg (u 1), norm_nonneg u, sq_nonneg (u 0)]
        exact ⟨h0, h1⟩
      have hw0 := (hcoord_bnd w).1
      have hw1 := (hcoord_bnd w).2
      have hv10 := (hcoord_bnd v₁).1
      have hv11 := (hcoord_bnd v₁).2
      have hv20 := (hcoord_bnd v₂).1
      have hv21 := (hcoord_bnd v₂).2
      have hcramer_a : det0 * (a : ℝ) = w 0 * v₂ 1 - v₂ 0 * w 1 := by
        simp only [w, det0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have hcramer_b : det0 * (b : ℝ) = v₁ 0 * w 1 - w 0 * v₁ 1 := by
        simp only [w, det0, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      have ha_abs : |(a : ℝ)| ≤ (2 * ‖v₁‖ * (‖v₁‖ + ‖v₂‖ + 1)) / Δ := by
        rw [le_div_iff₀ hcov_pos, mul_comm, hΔ, ← abs_mul, hcramer_a]
        calc
          |w 0 * v₂ 1 - v₂ 0 * w 1|
            ≤ |w 0 * v₂ 1| + |v₂ 0 * w 1| := abs_sub _ _
          _ = |w 0| * |v₂ 1| + |v₂ 0| * |w 1| := by rw [abs_mul, abs_mul]
          _ ≤ ‖v₁‖ * ‖v₂‖ + ‖v₂‖ * ‖v₁‖ := by
              nlinarith [abs_nonneg (w 0), abs_nonneg (w 1), abs_nonneg (v₂ 0), abs_nonneg (v₂ 1)]
          _ ≤ 2 * ‖v₁‖ * (‖v₁‖ + ‖v₂‖ + 1) := by nlinarith [norm_nonneg v₁, norm_nonneg v₂]
      have hb_abs : |(b : ℝ)| ≤ (2 * ‖v₁‖ * (‖v₁‖ + ‖v₂‖ + 1)) / Δ := by
        rw [le_div_iff₀ hcov_pos, mul_comm, hΔ, ← abs_mul, hcramer_b]
        calc
          |v₁ 0 * w 1 - w 0 * v₁ 1|
            ≤ |v₁ 0 * w 1| + |w 0 * v₁ 1| := abs_sub _ _
          _ = |v₁ 0| * |w 1| + |w 0| * |v₁ 1| := by rw [abs_mul, abs_mul]
          _ ≤ ‖v₁‖ * ‖v₁‖ + ‖v₁‖ * ‖v₁‖ := by
              nlinarith [abs_nonneg (w 0), abs_nonneg (w 1), abs_nonneg (v₁ 0), abs_nonneg (v₁ 1)]
          _ ≤ 2 * ‖v₁‖ * (‖v₁‖ + ‖v₂‖ + 1) := by nlinarith [norm_nonneg v₁, norm_nonneg v₂]
      have hceil : (2 * ‖v₁‖ * (‖v₁‖ + ‖v₂‖ + 1)) / Δ ≤ (B : ℝ) := by
        have hc := Int.le_ceil ((2 * ‖v₁‖ * (‖v₁‖ + ‖v₂‖ + 1)) / Δ)
        simp only [B, Int.cast_add, Int.cast_ofNat]
        linarith
      have ha_lo : -B ≤ a := by
        have h1 : -(B : ℝ) ≤ (a : ℝ) := by linarith [(abs_le.1 ha_abs).1]
        exact_mod_cast h1
      have ha_hi : a ≤ B := by
        have h1 : (a : ℝ) ≤ (B : ℝ) := by linarith [(abs_le.1 ha_abs).2]
        exact_mod_cast h1
      have hb_lo : -B ≤ b := by
        have h1 : -(B : ℝ) ≤ (b : ℝ) := by linarith [(abs_le.1 hb_abs).1]
        exact_mod_cast h1
      have hb_hi : b ≤ B := by
        have h1 : (b : ℝ) ≤ (B : ℝ) := by linarith [(abs_le.1 hb_abs).2]
        exact_mod_cast h1
      have hmem : (a, b) ∈ box := Finset.mem_filter.2 ⟨Finset.mem_product.2
        ⟨Finset.mem_Icc.2 ⟨ha_lo, ha_hi⟩, Finset.mem_Icc.2 ⟨hb_lo, hb_hi⟩⟩, hab⟩
      exact hp₀_min (a, b) hmem
    · push Not at hw
      exact hb₁_le_v1.trans hw.le
  -- `b₁` is primitive (`Int.gcd a₀ b₀ = 1`)
  have hgcd : Int.gcd a₀ b₀ = 1 := by
    set g : ℕ := Int.gcd a₀ b₀
    have hg_pos : 0 < g := by
      refine Nat.pos_of_ne_zero fun hg0 => hp₀_ne ?_
      have h1 := Int.gcd_eq_zero_iff.1 hg0
      exact Prod.ext h1.1 h1.2
    have hga : (g : ℤ) ∣ a₀ := Int.gcd_dvd_left a₀ b₀
    have hgb : (g : ℤ) ∣ b₀ := Int.gcd_dvd_right a₀ b₀
    rcases hga with ⟨a₁, ha₁⟩
    rcases hgb with ⟨b₁', hb₁'⟩
    have hne1 : (a₁, b₁') ≠ (0, 0) := by
      intro h
      have ha0 : a₁ = 0 := congrArg Prod.fst h
      have hb0 : b₁' = 0 := congrArg Prod.snd h
      rw [ha0, mul_zero] at ha₁
      rw [hb0, mul_zero] at hb₁'
      exact hp₀_ne (Prod.ext ha₁ hb₁')
    have hscale : b₁ = (g : ℝ) • ((a₁ : ℝ) • v₁ + (b₁' : ℝ) • v₂) := by
      dsimp [b₁]
      rw [ha₁, hb₁']
      push_cast
      module
    have hnorm_eq : ‖b₁‖ = (g : ℝ) * ‖(a₁ : ℝ) • v₁ + (b₁' : ℝ) • v₂‖ := by
      rw [hscale, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg g)]
    have hmin1 := hb₁_global_min a₁ b₁' hne1
    have hpos1 : (1 : ℝ) ≤ ‖(a₁ : ℝ) • v₁ + (b₁' : ℝ) • v₂‖ := hsep a₁ b₁' hne1
    have hg_le1 : (g : ℝ) ≤ 1 := by nlinarith
    have hg_le1N : g ≤ 1 := by exact_mod_cast hg_le1
    omega
  -- Extend `(a₀, b₀)` to an `SL₂(ℤ)` basis `(b₁, b₂')` via Bézout, then project `b₂'` along `b₁`
  set c₀ : ℤ := -Int.gcdB a₀ b₀
  set d₀ : ℤ := Int.gcdA a₀ b₀
  have hdet1 : a₀ * d₀ - b₀ * c₀ = 1 := by
    have hbez := Int.gcd_eq_gcd_ab a₀ b₀
    rw [hgcd] at hbez
    dsimp [c₀, d₀]
    change (1 : ℤ) = a₀ * a₀.gcdA b₀ + b₀ * a₀.gcdB b₀ at hbez
    linarith
  set b₂' : Plane := (c₀ : ℝ) • v₁ + (d₀ : ℝ) • v₂
  have hb₁_ge1 : (1 : ℝ) ≤ ‖b₁‖ := hsep a₀ b₀ hp₀_ne
  have hb₁_sq_pos : 0 < ‖b₁‖ ^ 2 := by nlinarith
  set m : ℤ := ⌊inner ℝ b₂' b₁ / ‖b₁‖ ^ 2 + 1 / 2⌋
  set b₂ : Plane := b₂' - (m : ℝ) • b₁
  refine ⟨b₁, b₂, ?_, ?_, hb₁_ge1, ?_, ?_⟩
  · rw [planarLattice_shear_eq, planarLattice_unimodular_eq v₁ v₂ a₀ b₀ c₀ d₀ hdet1]
  · rw [covolume_shear_eq, det_unimodular_covolume v₁ v₂ a₀ b₀ c₀ d₀ hdet1]
  · -- `b₂` is a nonzero element of `Λ(v₁, v₂)` so `‖b₁‖ ≤ ‖b₂‖`
    have hb₂_comb : b₂ = ((c₀ - m * a₀ : ℤ) : ℝ) • v₁ + ((d₀ - m * b₀ : ℤ) : ℝ) • v₂ := by
      dsimp [b₂, b₂', b₁]
      push_cast; module
    have hne2 : (c₀ - m * a₀, d₀ - m * b₀) ≠ (0, 0) := by
      intro h
      have h1 : c₀ = m * a₀ := sub_eq_zero.1 (congrArg Prod.fst h)
      have h2 : d₀ = m * b₀ := sub_eq_zero.1 (congrArg Prod.snd h)
      rw [h1, h2] at hdet1
      linarith
    rw [hb₂_comb]
    exact hb₁_global_min (c₀ - m * a₀) (d₀ - m * b₀) hne2
  · -- `|⟪b₁, b₂⟫| ≤ ½ ‖b₁‖²` from the definition of rounding `m = ⌊⟪b₂', b₁⟫ / ‖b₁‖² + 1/2⌋`
    have hinner : inner ℝ b₁ b₂ = inner ℝ b₂' b₁ - (m : ℝ) * ‖b₁‖ ^ 2 := by
      dsimp [b₂]
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm b₁ b₂']
    rw [hinner]
    have hfl1 : (m : ℝ) ≤ inner ℝ b₂' b₁ / ‖b₁‖ ^ 2 + 1 / 2 := Int.floor_le _
    have hfl2 : inner ℝ b₂' b₁ / ‖b₁‖ ^ 2 + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
    have hmul1 : (m : ℝ) * ‖b₁‖ ^ 2 ≤ inner ℝ b₂' b₁ + (1 / 2 : ℝ) * ‖b₁‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hfl1 hb₁_sq_pos.le
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hb₁_sq_pos)] at this
      exact this
    have hmul2 : inner ℝ b₂' b₁ + (1 / 2 : ℝ) * ‖b₁‖ ^ 2 < ((m : ℝ) + 1) * ‖b₁‖ ^ 2 := by
      have := mul_lt_mul_of_pos_right hfl2 hb₁_sq_pos
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hb₁_sq_pos)] at this
      exact this
    rw [abs_le]
    constructor <;> linarith

/-- Unit separation of all nonzero integer combinations forces `v₁, v₂` to be linearly
independent (`covolume v₁ v₂ ≠ 0`), via Dirichlet's pigeonhole principle. -/
lemma covolume_ne_zero_of_hsep (v₁ v₂ : Plane)
    (hsep : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖) :
    covolume v₁ v₂ ≠ 0 := by
  intro hcov0
  have hdet0 : v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1 = 0 := abs_eq_zero.1 hcov0
  have hv1_ge1 : (1 : ℝ) ≤ ‖v₁‖ := by
    have := hsep 1 0 (by decide)
    simpa using this
  have hv1_ne : v₁ 0 ≠ 0 ∨ v₁ 1 ≠ 0 := by
    by_contra h
    push Not at h
    have hsq : ‖v₁‖ ^ 2 = 0 := by rw [norm_sq_plane_eq, h.1, h.2]; norm_num
    nlinarith
  set α : ℝ := if v₁ 0 ≠ 0 then v₂ 0 / v₁ 0 else v₂ 1 / v₁ 1
  have hv2_eq : v₂ = α • v₁ := by
    ext i
    fin_cases i
    · change v₂ 0 = α * v₁ 0
      dsimp only [α]
      split_ifs with h0
      · exact (div_mul_cancel₀ _ h0).symm
      · have hv10 : v₁ 0 = 0 := not_not.1 h0
        have h1 : v₁ 1 ≠ 0 := hv1_ne.resolve_left h0
        rw [hv10, zero_mul, zero_sub, neg_eq_zero] at hdet0
        have hv20 : v₂ 0 = 0 := (mul_eq_zero.1 hdet0).resolve_right h1
        rw [hv20, hv10, mul_zero]
    · change v₂ 1 = α * v₁ 1
      dsimp only [α]
      split_ifs with h0
      · field_simp [h0]
        linarith
      · have h1 : v₁ 1 ≠ 0 := hv1_ne.resolve_left h0
        exact (div_mul_cancel₀ _ h1).symm
  set M : ℕ := Nat.floor ‖v₁‖ + 2
  have hM_pos : 0 < M := by positivity
  have hM_gt : ‖v₁‖ < (M : ℝ) := by
    have h1 : ‖v₁‖ < (Nat.floor ‖v₁‖ : ℝ) + 1 := Nat.lt_floor_add_one ‖v₁‖
    have h2 : (M : ℝ) = (Nat.floor ‖v₁‖ : ℝ) + 2 := by dsimp [M]; push_cast; ring
    linarith
  let bucket : Fin (M + 1) → Fin M := fun k =>
    ⟨Nat.floor (Int.fract ((k : ℝ) * α) * (M : ℝ)), by
      have hf0 : 0 ≤ Int.fract ((k : ℝ) * α) := Int.fract_nonneg _
      have hf1 : Int.fract ((k : ℝ) * α) < 1 := Int.fract_lt_one _
      have hmul : Int.fract ((k : ℝ) * α) * (M : ℝ) < (M : ℝ) := by
        have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
        nlinarith
      exact (Nat.floor_lt (by positivity)).2 hmul⟩
  have hcard : Fintype.card (Fin M) < Fintype.card (Fin (M + 1)) := by simp
  obtain ⟨i, j, hij, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hfl_eq : Nat.floor (Int.fract ((i : ℝ) * α) * (M : ℝ)) =
      Nat.floor (Int.fract ((j : ℝ) * α) * (M : ℝ)) := congrArg Fin.val hbeq
  set q : ℕ := Nat.floor (Int.fract ((i : ℝ) * α) * (M : ℝ))
  have hi_lo : (q : ℝ) ≤ Int.fract ((i : ℝ) * α) * (M : ℝ) :=
    Nat.floor_le (by have := Int.fract_nonneg ((i : ℝ) * α); positivity)
  have hi_hi : Int.fract ((i : ℝ) * α) * (M : ℝ) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj_lo : (q : ℝ) ≤ Int.fract ((j : ℝ) * α) * (M : ℝ) := by
    rw [hfl_eq]; exact Nat.floor_le (by have := Int.fract_nonneg ((j : ℝ) * α); positivity)
  have hj_hi : Int.fract ((j : ℝ) * α) * (M : ℝ) < (q : ℝ) + 1 := by
    rw [hfl_eq]; exact Nat.lt_floor_add_one _
  have hdiff_lt : |Int.fract ((i : ℝ) * α) - Int.fract ((j : ℝ) * α)| * (M : ℝ) < 1 := by
    have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have heq : |Int.fract ((i : ℝ) * α) - Int.fract ((j : ℝ) * α)| * (M : ℝ) =
        |Int.fract ((i : ℝ) * α) * (M : ℝ) - Int.fract ((j : ℝ) * α) * (M : ℝ)| := by
      calc |Int.fract ((i : ℝ) * α) - Int.fract ((j : ℝ) * α)| * (M : ℝ)
          = |Int.fract ((i : ℝ) * α) - Int.fract ((j : ℝ) * α)| * |(M : ℝ)| := by
              rw [abs_of_pos hMR]
        _ = |(Int.fract ((i : ℝ) * α) - Int.fract ((j : ℝ) * α)) * (M : ℝ)| := (abs_mul _ _).symm
        _ = |Int.fract ((i : ℝ) * α) * (M : ℝ) - Int.fract ((j : ℝ) * α) * (M : ℝ)| := by
              rw [sub_mul]
    rw [heq, abs_lt]
    constructor <;> linarith
  set b : ℤ := (i : ℤ) - (j : ℤ)
  set a : ℤ := -(Int.floor ((i : ℝ) * α) - Int.floor ((j : ℝ) * α))
  have hb_ne : b ≠ 0 := by
    intro hb0
    apply hij
    apply Fin.ext
    have : (i : ℤ) = (j : ℤ) := sub_eq_zero.1 hb0
    exact_mod_cast this
  have hab_ne : (a, b) ≠ (0, 0) := fun h => hb_ne (congrArg Prod.snd h)
  have hcomb : (a : ℝ) + (b : ℝ) * α = Int.fract ((i : ℝ) * α) - Int.fract ((j : ℝ) * α) := by
    dsimp [a, b]
    rw [Int.fract, Int.fract]
    push_cast
    ring
  have hnorm_eq : ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖ = |(a : ℝ) + (b : ℝ) * α| * ‖v₁‖ := by
    rw [hv2_eq, smul_smul, ← add_smul, norm_smul, Real.norm_eq_abs]
  have hge1 := hsep a b hab_ne
  rw [hnorm_eq, hcomb] at hge1
  have hlt1 : |Int.fract ((i : ℝ) * α) - Int.fract ((j : ℝ) * α)| * ‖v₁‖ < 1 := by
    have h1 : |Int.fract ((i : ℝ) * α) - Int.fract ((j : ℝ) * α)| * ‖v₁‖ ≤
        |Int.fract ((i : ℝ) * α) - Int.fract ((j : ℝ) * α)| * (M : ℝ) :=
      mul_le_mul_of_nonneg_left hM_gt.le (abs_nonneg _)
    linarith
  linarith

/-- **2D Hermite / Minkowski Minimum Covolume Theorem:**
Every unit-separated planar lattice `Λ(v₁, v₂)` has covolume at least `√3 / 2`. -/
theorem sqrt_three_div_two_le_covolume (v₁ v₂ : Plane)
    (hsep : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖) :
    Real.sqrt 3 / 2 ≤ covolume v₁ v₂ := by
  have hfull : covolume v₁ v₂ ≠ 0 := covolume_ne_zero_of_hsep v₁ v₂ hsep
  obtain ⟨b₁, b₂, _, hcov, hb1, hb12, hproj⟩ := exists_reduced_basis v₁ v₂ hfull hsep
  rw [← hcov]
  have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ covolume b₁ b₂ ^ 2 := by
    rw [covolume_sq_eq, div_pow, Real.sq_sqrt (by norm_num)]
    have hproj_sq : inner ℝ b₁ b₂ ^ 2 ≤ ((1 / 2 : ℝ) * ‖b₁‖ ^ 2) ^ 2 := by
      rw [← sq_abs (inner ℝ b₁ b₂)]
      exact pow_le_pow_left₀ (abs_nonneg _) hproj 2
    have hb1_sq : (1 : ℝ) ≤ ‖b₁‖ ^ 2 := by nlinarith
    have hb12_sq : ‖b₁‖ ^ 2 ≤ ‖b₂‖ ^ 2 := by nlinarith
    have hprod : ‖b₁‖ ^ 2 * ‖b₁‖ ^ 2 ≤ ‖b₁‖ ^ 2 * ‖b₂‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hb12_sq (sq_nonneg _)
    nlinarith
  have hcov_nn : 0 ≤ covolume b₁ b₂ := abs_nonneg _
  nlinarith [Real.sqrt_nonneg 3]

/-- **Rigidity of Minimum Covolume:**
If a unit-separated full-rank planar lattice `Λ(v₁, v₂)` achieves the minimum covolume `√3 / 2`,
then `Λ(v₁, v₂)` is isometric to the unit triangular lattice `A₂`. -/
theorem exists_isometry_planarLattice_eq_a2 (v₁ v₂ : Plane)
    (hsep : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖)
    (heq : covolume v₁ v₂ = Real.sqrt 3 / 2) :
    ∃ φ : Plane ≃ᵢ Plane, φ '' planarLattice v₁ v₂ = a2Lattice := by
  have hfull : covolume v₁ v₂ ≠ 0 := by rw [heq]; positivity
  obtain ⟨b₁, b₂, hlat, hcov, hb1, hb12, hproj⟩ := exists_reduced_basis v₁ v₂ hfull hsep
  have hcov_eq : covolume b₁ b₂ = Real.sqrt 3 / 2 := hcov.trans heq
  have hsq_eq : ‖b₁‖ ^ 2 * ‖b₂‖ ^ 2 - inner ℝ b₁ b₂ ^ 2 = 3 / 4 := by
    have h1 := congrArg (· ^ 2) hcov_eq
    rw [covolume_sq_eq, div_pow, Real.sq_sqrt (by norm_num)] at h1
    linarith
  have hproj_sq : inner ℝ b₁ b₂ ^ 2 ≤ (1 / 4 : ℝ) * ‖b₁‖ ^ 4 := by
    have : inner ℝ b₁ b₂ ^ 2 ≤ ((1 / 2 : ℝ) * ‖b₁‖ ^ 2) ^ 2 := by
      rw [← sq_abs (inner ℝ b₁ b₂)]
      exact pow_le_pow_left₀ (abs_nonneg _) hproj 2
    linarith
  have hb1_sq : ‖b₁‖ ^ 2 = 1 := by
    have h1 : (1 : ℝ) ≤ ‖b₁‖ ^ 2 := by nlinarith
    have h2 : ‖b₁‖ ^ 2 ≤ ‖b₂‖ ^ 2 := by nlinarith
    have h3 : ‖b₁‖ ^ 4 ≤ ‖b₁‖ ^ 2 * ‖b₂‖ ^ 2 := by nlinarith
    nlinarith
  have hb1_norm : ‖b₁‖ = 1 := by nlinarith [norm_nonneg b₁]
  have hb2_sq : ‖b₂‖ ^ 2 = 1 := by
    have h2 : 1 ≤ ‖b₂‖ ^ 2 := by nlinarith
    nlinarith
  have hb2_norm : ‖b₂‖ = 1 := by nlinarith [norm_nonneg b₂]
  have hinner_sq : inner ℝ b₁ b₂ ^ 2 = 1 / 4 := by nlinarith
  -- Flip sign of `b₂` if needed so `⟪b₁, b₂'⟫ = 1 / 2`
  set b₂' : Plane := if 0 ≤ inner ℝ b₁ b₂ then b₂ else -b₂
  have hb2'_lat : planarLattice b₁ b₂' = planarLattice v₁ v₂ := by
    dsimp [b₂']
    split_ifs
    · exact hlat
    · rw [planarLattice_neg_right_eq, hlat]
  have hb2'_norm : ‖b₂'‖ = 1 := by
    dsimp [b₂']; split_ifs <;> simp [hb2_norm]
  have hb2'_inner : inner ℝ b₁ b₂' = 1 / 2 := by
    dsimp [b₂']
    split_ifs with hpos
    · nlinarith
    · push Not at hpos
      rw [inner_neg_right]
      nlinarith
  -- Build orthonormal frame `(e₁, e₂)` with `b₁ = e₁` and `b₂' = ½ e₁ + (√3/2) e₂`
  set e₁ : Plane := b₁
  set e₂ : Plane := (2 / Real.sqrt 3) • (b₂' - (1 / 2 : ℝ) • b₁)
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have he₁_norm : ‖e₁‖ = 1 := hb1_norm
  have he₂_norm : ‖e₂‖ = 1 := by
    have hdiff_sq : ‖b₂' - (1 / 2 : ℝ) • b₁‖ ^ 2 = 3 / 4 := by
      have hin : inner ℝ b₂' b₁ = 1 / 2 := by rw [real_inner_comm]; exact hb2'_inner
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
        real_inner_smul_right, hin, hb1_norm, hb2'_norm]
      ring
    have hsq2 : ‖e₂‖ ^ 2 = 1 := by
      dsimp [e₂]
      rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by positivity), hdiff_sq,
        div_pow, hsqrt3_sq]
      ring
    nlinarith [norm_nonneg e₂]
  have horth : inner ℝ e₁ e₂ = 0 := by
    dsimp [e₁, e₂]
    rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hb1_norm, hb2'_inner]
    ring
  let ψ : Plane ≃ᵢ Plane := orthoFrameIsometry 0 e₁ e₂ he₁_norm he₂_norm horth
  have hψ_a2 : ∀ p : ℤ × ℤ, ψ (a2Vec p) = (p.1 : ℝ) • b₁ + (p.2 : ℝ) • b₂' := by
    intro ⟨a, b⟩
    have ha2 : a2Vec (a, b) = !₂[(a : ℝ) + (b : ℝ) / 2, (b : ℝ) * (Real.sqrt 3 / 2)] := rfl
    rw [ha2, orthoFrameIsometry_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_add, e₁, e₂, smul_smul]
    have hcoeff : (b : ℝ) * (Real.sqrt 3 / 2) * (2 / Real.sqrt 3) = (b : ℝ) := by
      field_simp [ne_of_gt hsqrt3_pos]
    rw [hcoeff]
    module
  refine ⟨ψ.symm, ?_⟩
  rw [← hb2'_lat]
  ext z
  simp only [Set.mem_image, planarLattice, a2Lattice, Set.mem_range]
  constructor
  · rintro ⟨w, ⟨p, rfl⟩, rfl⟩
    refine ⟨p, ?_⟩
    rw [← hψ_a2 p, ψ.symm_apply_apply]
  · rintro ⟨p, rfl⟩
    exact ⟨ψ (a2Vec p), ⟨p, (hψ_a2 p).symm⟩, ψ.symm_apply_apply _⟩

/-! ### 2. Strict Covolume Exclusion (`√3 / 2 < covolume v₁ v₂`) -/

/-- **Strict Covolume Exclusion (Unconditional & Non-Vacuous):**
If a planar lattice `Λ(v₁, v₂)` has covolume strictly exceeding `√3 / 2` (which already
implies full rank, and requires no unit-separation hypothesis), then for all sufficiently
large `n`, NO `n`-point diameter minimiser is congruent to a subset of `Λ`. -/
theorem eventually_not_isMinimiser_of_covolume_gt (v₁ v₂ : Plane)
    (hgt : Real.sqrt 3 / 2 < covolume v₁ v₂) :
    ∀ᶠ n in Filter.atTop,
      ¬ ∃ A : Finset Plane, IsMinimiser n A ∧ IsLatticeSubset v₁ v₂ A := by
  set Δ : ℝ := covolume v₁ v₂
  set δ : ℝ := Δ - Real.sqrt 3 / 2
  have hδ : 0 < δ := sub_pos.2 hgt
  set C : ℝ := ‖v₁‖ + ‖v₂‖
  have hC : 0 ≤ C := by positivity
  -- Choose `N₁` large enough so `δ * n > (π * C / 2) * √(2 * n) + π * C² / 4`
  set B : ℝ := (Real.pi * C * Real.sqrt 2 + Real.pi * C ^ 2 / 4 + 1) / δ
  set N₁ : ℕ := max 1 (Nat.ceil (B ^ 2) + 1)
  rw [Filter.eventually_atTop]
  refine ⟨N₁, fun n hn ⟨A, hAmin, f, hfsub⟩ => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnB : B ^ 2 < (n : ℝ) := by
    have h1 : Nat.ceil (B ^ 2) + 1 ≤ n := le_trans (le_max_right _ _) hn
    have h2 : B ^ 2 ≤ (Nat.ceil (B ^ 2) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (B ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  set X : Finset Plane := A.image f
  have hXmin : IsMinimiser n X := isMinimiser_image_isometry hAmin f
  have hXsub : (X : Set Plane) ⊆ planarLattice v₁ v₂ := by
    simpa [X, Finset.coe_image] using hfsub
  have hXcard : X.card = n := hXmin.1.1
  set D : ℝ := Metric.diam (X : Set Plane)
  have hD_eq : D = minDiam n := hXmin.diam_eq
  -- Pull `X` back to `S : Finset (ℤ × ℤ)` of size `n`
  have hcoord : ∀ x : Plane, x ∈ X → ∃ p : ℤ × ℤ, (p.1 : ℝ) • v₁ + (p.2 : ℝ) • v₂ = x :=
    fun x hx => hXsub hx
  choose coord hcoord_eq using hcoord
  set S : Finset (ℤ × ℤ) := X.attach.image fun x => coord x.1 x.2
  have hScard : S.card = n := by
    have hinj : Function.Injective (fun x : {x // x ∈ X} => coord x.1 x.2) := by
      intro x₁ x₂ h
      dsimp only at h
      apply Subtype.ext
      rw [← hcoord_eq x₁.1 x₁.2, ← hcoord_eq x₂.1 x₂.2, h]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hXcard]
  have hS_to_X : ∀ p ∈ S, (p.1 : ℝ) • v₁ + (p.2 : ℝ) • v₂ ∈ X := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨x, _, rfl⟩
    rw [hcoord_eq x.1 x.2]; exact x.2
  -- Map `W₀ = ½ (U₀ - U₀)` by `L = latticeMap (toPair v₁) (toPair v₂)`
  set L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := latticeMap (toPair v₁) (toPair v₂)
  have hL_det : |LinearMap.det L| = Δ := by
    rw [det_latticeMap]; rfl
  have hL_ofPair : ∀ z : ℝ × ℝ, ofPair (L z) = z.1 • v₁ + z.2 • v₂ := by
    intro z
    ext i
    fin_cases i <;> simp [ofPair, L, latticeMap, toPair]
  set U₀ : Set (ℝ × ℝ) := BoxBM.unitSquareUnion S
  set W₀ : Set (ℝ × ℝ) := (2⁻¹ : ℝ) • (U₀ - U₀)
  set W : Set (ℝ × ℝ) := L '' W₀
  -- Lower bound `volume W ≥ ENNReal.ofReal (Δ * n)` via `BoxBM` + `addHaar_image_linearMap`
  have hW_vol_ge : ENNReal.ofReal (Δ * (n : ℝ)) ≤ volume W := by
    have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
      Measure.prod.instIsAddHaarMeasure _ _
    have h1 := Measure.addHaar_image_linearMap (volume : Measure (ℝ × ℝ)) L W₀
    rw [hL_det] at h1
    have hBM := BoxBM.unitSquareUnion_symm_volume_le S
    rw [hScard] at hBM
    have hΔ0 : 0 ≤ Δ := abs_nonneg _
    rw [show W = L '' W₀ from rfl, h1, ENNReal.ofReal_mul hΔ0]
    gcongr
  -- Upper bound `W ⊆ Disk(0, (D + C) / 2)`
  set R : ℝ := (D + C) / 2
  have hR_nn : 0 ≤ R := by
    have hD0 : 0 ≤ D := Metric.diam_nonneg
    dsimp [R]; linarith
  have hW_sub_disk : W ⊆ {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2} := by
    rintro z ⟨w0, ⟨d0, ⟨u0, hu0, v0, hv0, rfl⟩, rfl⟩, rfl⟩
    simp only [U₀, BoxBM.unitSquareUnion, mem_iUnion] at hu0 hv0
    rcases hu0 with ⟨p, hpS, hpBox⟩
    rcases hv0 with ⟨q, hqS, hqBox⟩
    set δ₁ : ℝ × ℝ := (u0.1 - (p.1 : ℝ), u0.2 - (p.2 : ℝ))
    set δ₂ : ℝ × ℝ := (v0.1 - (q.1 : ℝ), v0.2 - (q.2 : ℝ))
    have hδ_bnd : ∀ (δ : ℝ × ℝ), |δ.1| ≤ 1 / 2 → |δ.2| ≤ 1 / 2 → ‖ofPair (L δ)‖ ≤ C / 2 := by
      intro δ h1 h2
      rw [hL_ofPair]
      calc
        ‖δ.1 • v₁ + δ.2 • v₂‖ ≤ ‖δ.1 • v₁‖ + ‖δ.2 • v₂‖ := norm_add_le _ _
        _ = |δ.1| * ‖v₁‖ + |δ.2| * ‖v₂‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (1 / 2) * ‖v₁‖ + (1 / 2) * ‖v₂‖ := by
            gcongr
        _ = C / 2 := by dsimp [C]; ring
    have hδ₁ : ‖ofPair (L δ₁)‖ ≤ C / 2 := by
      refine hδ_bnd δ₁ (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;>
        · dsimp [δ₁, BoxBM.unitBox, BoxBM.OpenBox.toSet] at hpBox ⊢
          linarith [hpBox.1.1, hpBox.1.2, hpBox.2.1, hpBox.2.2]
    have hδ₂ : ‖ofPair (L δ₂)‖ ≤ C / 2 := by
      refine hδ_bnd δ₂ (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;>
        · dsimp [δ₂, BoxBM.unitBox, BoxBM.OpenBox.toSet] at hqBox ⊢
          linarith [hqBox.1.1, hqBox.1.2, hqBox.2.1, hqBox.2.2]
    have hu_eq : u0 = ((p.1 : ℝ), (p.2 : ℝ)) + δ₁ := by ext <;> dsimp [δ₁] <;> ring
    have hv_eq : v0 = ((q.1 : ℝ), (q.2 : ℝ)) + δ₂ := by ext <;> dsimp [δ₂] <;> ring
    have hsub_eq : u0 - v0 = (((p.1 : ℝ), (p.2 : ℝ)) - ((q.1 : ℝ), (q.2 : ℝ))) + (δ₁ - δ₂) := by
      rw [hu_eq, hv_eq]; abel
    have hvec : ofPair (L ((2⁻¹ : ℝ) • (u0 - v0))) =
        (2⁻¹ : ℝ) • ((((p.1 : ℝ) • v₁ + (p.2 : ℝ) • v₂) - ((q.1 : ℝ) • v₁ + (q.2 : ℝ) • v₂)) +
          (ofPair (L δ₁) - ofPair (L δ₂))) := by
      rw [hsub_eq, map_smul, map_add, map_sub, map_sub, ofPair_smul, ofPair_add,
        ofPair_sub, ofPair_sub, hL_ofPair, hL_ofPair, hL_ofPair, hL_ofPair]
    have hnorm_le : ‖ofPair (L ((2⁻¹ : ℝ) • (u0 - v0)))‖ ≤ R := by
      rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      have hxy : ‖((p.1 : ℝ) • v₁ + (p.2 : ℝ) • v₂) - ((q.1 : ℝ) • v₁ + (q.2 : ℝ) • v₂)‖ ≤ D := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem X.finite_toSet.isBounded (hS_to_X p hpS) (hS_to_X q hqS)
      have htri1 := norm_add_le
        (((p.1 : ℝ) • v₁ + (p.2 : ℝ) • v₂) - ((q.1 : ℝ) • v₁ + (q.2 : ℝ) • v₂))
        (ofPair (L δ₁) - ofPair (L δ₂))
      have htri2 := norm_sub_le (ofPair (L δ₁)) (ofPair (L δ₂))
      dsimp [R]
      linarith
    change (L ((2⁻¹ : ℝ) • (u0 - v0))).1 ^ 2 + (L ((2⁻¹ : ℝ) • (u0 - v0))).2 ^ 2 ≤ R ^ 2
    rw [← norm_sq_ofPair]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  -- Compare areas: `Δ * n ≤ π * R² = (π/4) D² + (π C / 2) D + π C² / 4 ≤ (√3/2) n + O(√n)`
  have harea_enn : ENNReal.ofReal (Δ * (n : ℝ)) ≤ ENNReal.ofReal (Real.pi * R ^ 2) := by
    calc
      ENNReal.ofReal (Δ * (n : ℝ)) ≤ volume W := hW_vol_ge
      _ ≤ volume {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2} := measure_mono hW_sub_disk
      _ = ENNReal.ofReal (Real.pi * R ^ 2) := volume_disk_eq hR_nn
  have harea_R : Δ * (n : ℝ) ≤ Real.pi * R ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 harea_enn
  have hOm1 : (Real.pi / 4) * D ^ 2 ≤ (Real.sqrt 3 / 2) * (n : ℝ) := by
    rw [hD_eq]; exact pi_div_four_mul_minDiam_sq_le n
  have hD_sqrt : D ≤ Real.sqrt (2 * (n : ℝ)) := by
    rw [hD_eq]; exact minDiam_le_sqrt_two_mul n
  have hδn : δ * (n : ℝ) ≤ (Real.pi * C / 2) * Real.sqrt (2 * (n : ℝ)) + Real.pi * C ^ 2 / 4 := by
    have hRsq : Real.pi * R ^ 2 = (Real.pi / 4) * D ^ 2 + (Real.pi * C / 2) * D + Real.pi * C ^ 2 / 4 := by
      dsimp [R]; ring
    have hCD : (Real.pi * C / 2) * D ≤ (Real.pi * C / 2) * Real.sqrt (2 * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hD_sqrt (by positivity)
    dsimp [δ]
    linarith
  have hsqrtn_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hB_pos : 0 < B := by positivity
  have hB_lt_sqrtn : B < Real.sqrt (n : ℝ) := by
    rw [Real.lt_sqrt hB_pos.le]; exact hnB
  have hsqrt2n : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt (n : ℝ) :=
    Real.sqrt_mul (by norm_num) (n : ℝ)
  have hsq_n : (n : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
    (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  have hcontra1 : δ * Real.sqrt (n : ℝ) ≤
      Real.pi * C * Real.sqrt 2 + Real.pi * C ^ 2 / 4 := by
    have h1 : δ * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) ≤
        (Real.pi * C * Real.sqrt 2 + Real.pi * C ^ 2 / 4) * Real.sqrt (n : ℝ) := by
      have h2 : (Real.pi * C / 2) * Real.sqrt (2 * (n : ℝ)) ≤
          Real.pi * C * Real.sqrt 2 * Real.sqrt (n : ℝ) := by
        rw [hsqrt2n]
        have hp : 0 ≤ Real.pi * C * Real.sqrt 2 * Real.sqrt (n : ℝ) := by positivity
        linarith
      have h3 : Real.pi * C ^ 2 / 4 ≤ (Real.pi * C ^ 2 / 4) * Real.sqrt (n : ℝ) := by
        have hp : 0 ≤ Real.pi * C ^ 2 / 4 := by positivity
        nlinarith only [hp, hsqrtn_ge1]
      have h4 : δ * (n : ℝ) = δ * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
        calc
          δ * (n : ℝ) = δ * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [← hsq_n]
          _ = δ * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by ring
      linarith
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := by linarith
    exact le_of_mul_le_mul_right h1 hsn_pos
  have hcontra2 : Real.pi * C * Real.sqrt 2 + Real.pi * C ^ 2 / 4 + 1 < δ * Real.sqrt (n : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hB_lt_sqrtn hδ
    have hBmul : δ * B = Real.pi * C * Real.sqrt 2 + Real.pi * C ^ 2 / 4 + 1 := by
      dsimp [B]; exact mul_div_cancel₀ _ (ne_of_gt hδ)
    linarith
  linarith

/-! ### 3. Combined General Unit-Separated Planar Lattice Dichotomy -/

/-- **General Unit-Separated Planar Lattice Dichotomy:**
Let `Λ = ℤ v₁ + ℤ v₂ ⊂ ℝ²` be ANY planar lattice whose nonzero vectors have length `≥ 1`
(which automatically forces full rank by Dirichlet pigeonhole). Then for all sufficiently
large `n : ℕ`, if there exists an `n`-point diameter minimiser `A` congruent to a subset of `Λ`,
then BOTH:
1. `covolume v₁ v₂ = √3 / 2` (so `Λ` is isometric to the triangular lattice `A₂`), AND
2. `Erdos103.h n = ⊤` (infinitely many pairwise incongruent `n`-point diameter minimisers).
*(No extra hypotheses; antecedent not known to be satisfiable for large `n`.)* -/
theorem eventually_h_eq_top_of_lattice_minimiser (v₁ v₂ : Plane)
    (hsep : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖) :
    ∀ᶠ n in Filter.atTop,
      (∃ A : Finset Plane, IsMinimiser n A ∧ IsLatticeSubset v₁ v₂ A) →
        covolume v₁ v₂ = Real.sqrt 3 / 2 ∧ h n = ⊤ := by
  have hcov_ge := sqrt_three_div_two_le_covolume v₁ v₂ hsep
  rcases eq_or_lt_of_le hcov_ge with heq | hgt
  · have hcov_eq : covolume v₁ v₂ = Real.sqrt 3 / 2 := heq.symm
    obtain ⟨φ, hφ⟩ := exists_isometry_planarLattice_eq_a2 v₁ v₂ hsep hcov_eq
    filter_upwards [eventually_h_eq_top_of_triangularLattice_minimiser] with n hn ⟨A, hAmin, f, hfsub⟩
    refine ⟨hcov_eq, hn ⟨A, hAmin, f.trans φ, ?_⟩⟩
    change (φ ∘ f) '' (A : Set Plane) ⊆ a2Lattice
    rw [Set.image_comp, ← hφ]
    exact Set.image_mono hfsub
  · filter_upwards [eventually_not_isMinimiser_of_covolume_gt v₁ v₂ hgt] with n hno hex
    exact (hno hex).elim

end Erdos103
