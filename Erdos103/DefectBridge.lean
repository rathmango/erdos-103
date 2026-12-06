module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Release
public import Erdos103.Eisenstein
public import Erdos103.BoxBM
public import Erdos103.Bridge
public import Erdos103.Lattice
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Quantitative Lattice-Defect Obstructions (`Ω(n)` and `> n^{1/m}`)

Self-contained `sorry`-free formalization strengthening the planar-lattice dichotomy
(`Bridge.lean`, `Lattice.lean`) to growing polynomial and linear numbers of off-lattice defects:

1. `eventually_lattice_defect_linear_of_covolume_gt` (unconditional):
   For every planar lattice `Λ = ℤ v₁ + ℤ v₂` with `Δ = covolume v₁ v₂ > √3 / 2` and every
   `ε > 0`, for all sufficiently large `n`, every `n`-point diameter minimiser `A` places
   at least `(1 - √3 / (2 Δ) - ε) * n` points outside every isometric copy of `Λ`.
2. `card_a2_on_sphere_le` (Cramer Gram-matrix concyclic `A₂` bound):
   For any `Xlat ⊆ A₂` with pairwise distances `≤ D` (`D > 0`) and any planar center
   `y : Plane` (possibly off-lattice), the set `C = {u ∈ Xlat | dist u y = D}` satisfies
   either `C.card ≤ 2` or `C.card ≤ (EisensteinInt.normFinset M').card` for some
   `0 < M' ≤ 12 * D⁶`.
3. `eventually_a2_defect_gt_pow` (quantitative `A₂`-defect bridge theorem, `∀ m ≥ 9`):
   For every `m ≥ 9` (in particular `m = 9`), for all sufficiently large `n`, if `h n < ⊤`,
   then every `n`-point diameter minimiser `A` places strictly more than `n^{1/m}` points
   outside every isometric copy of `A₂`:
   `n < ((A.image f).filter (· ∉ a2Lattice)).card ^ m`.
4. `eventually_lattice_defect_gt_pow` (general unit-separated lattice defect theorem):
   Extends (3) to every unit-separated planar lattice `Λ(v₁, v₂)` (for `covol > √3/2`,
   defects are `Ω(n)` unconditionally; for `covol = √3/2`, `Λ ≅ A₂` so `h n < ⊤` forces
   defects exceeding `n^{1/m}`).
-/

open MeasureTheory Set
open scoped Pointwise BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

/-! ### 1. Unconditional Linear Defect Obstruction for `covolume > √3 / 2` -/

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ hp hnp => hnp hp)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

/-- **Unconditional Linear Defect Obstruction (`covolume v₁ v₂ > √3 / 2`):**
For every planar lattice `Λ(v₁, v₂)` with `Δ = covolume v₁ v₂ > √3 / 2` and every `ε > 0`,
for all sufficiently large `n`, every `n`-point diameter minimiser `A` places at least
`(1 - √3 / (2 Δ) - ε) * n` points outside every isometric copy of `Λ`. -/
theorem eventually_lattice_defect_linear_of_covolume_gt (v₁ v₂ : Plane)
    (hgt : Real.sqrt 3 / 2 < covolume v₁ v₂) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in Filter.atTop,
      ∀ A : Finset Plane, IsMinimiser n A → ∀ f : Plane ≃ᵢ Plane,
        (1 - Real.sqrt 3 / (2 * covolume v₁ v₂) - ε) * (n : ℝ) ≤
          (((A.image f).filter (· ∉ planarLattice v₁ v₂)).card : ℝ) := by
  set Δ : ℝ := covolume v₁ v₂
  have hΔ_pos : 0 < Δ := lt_of_le_of_lt (by positivity) hgt
  set C : ℝ := ‖v₁‖ + ‖v₂‖
  have hC : 0 ≤ C := by positivity
  set B : ℝ := (Real.pi * C * Real.sqrt 2 + Real.pi * C ^ 2 / 4 + 1) / (ε * Δ)
  set N₁ : ℕ := max 1 (Nat.ceil (B ^ 2) + 1)
  rw [Filter.eventually_atTop]
  refine ⟨N₁, fun n hn A hAmin f => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnB : B ^ 2 < (n : ℝ) := by
    have h1 : Nat.ceil (B ^ 2) + 1 ≤ n := le_trans (le_max_right _ _) hn
    have h2 : B ^ 2 ≤ (Nat.ceil (B ^ 2) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil (B ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith
  set X : Finset Plane := A.image f
  have hXmin : IsMinimiser n X := isMinimiser_image_isometry hAmin f
  have hXcard : X.card = n := hXmin.1.1
  set D : ℝ := Metric.diam (X : Set Plane)
  have hD_eq : D = minDiam n := hXmin.diam_eq
  set Xlat : Finset Plane := X.filter (· ∈ planarLattice v₁ v₂)
  set Xdef : Finset Plane := X.filter (· ∉ planarLattice v₁ v₂)
  have hcard_split : Xlat.card + Xdef.card = n := by
    simpa [Xlat, Xdef, hXcard] using card_filter_add_not X (· ∈ planarLattice v₁ v₂)
  have hcoord : ∀ x : Plane, x ∈ Xlat → ∃ p : ℤ × ℤ, (p.1 : ℝ) • v₁ + (p.2 : ℝ) • v₂ = x :=
    fun x hx => (Finset.mem_filter.1 hx).2
  choose coord hcoord_eq using hcoord
  set S : Finset (ℤ × ℤ) := Xlat.attach.image fun x => coord x.1 x.2
  have hScard : S.card = Xlat.card := by
    have hinj : Function.Injective (fun x : {x // x ∈ Xlat} => coord x.1 x.2) := by
      intro x₁ x₂ h
      dsimp only at h
      apply Subtype.ext
      rw [← hcoord_eq x₁.1 x₁.2, ← hcoord_eq x₂.1 x₂.2, h]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have hS_to_X : ∀ p ∈ S, (p.1 : ℝ) • v₁ + (p.2 : ℝ) • v₂ ∈ X := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨x, _, rfl⟩
    rw [hcoord_eq x.1 x.2]
    exact (Finset.mem_filter.1 x.2).1
  set L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := latticeMap (toPair v₁) (toPair v₂)
  have hL_det : |LinearMap.det L| = Δ := by rw [det_latticeMap]; rfl
  have hL_ofPair : ∀ z : ℝ × ℝ, ofPair (L z) = z.1 • v₁ + z.2 • v₂ := by
    intro z; ext i; fin_cases i <;> simp [ofPair, L, latticeMap, toPair]
  set U₀ : Set (ℝ × ℝ) := BoxBM.unitSquareUnion S
  set W₀ : Set (ℝ × ℝ) := (2⁻¹ : ℝ) • (U₀ - U₀)
  set W : Set (ℝ × ℝ) := L '' W₀
  have hW_vol_ge : ENNReal.ofReal (Δ * (Xlat.card : ℝ)) ≤ volume W := by
    have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
      Measure.prod.instIsAddHaarMeasure _ _
    have h1 := Measure.addHaar_image_linearMap (volume : Measure (ℝ × ℝ)) L W₀
    rw [hL_det] at h1
    have hBM := BoxBM.unitSquareUnion_symm_volume_le S
    rw [hScard] at hBM
    rw [show W = L '' W₀ from rfl, h1, ENNReal.ofReal_mul hΔ_pos.le]
    gcongr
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
      calc ‖δ.1 • v₁ + δ.2 • v₂‖ ≤ ‖δ.1 • v₁‖ + ‖δ.2 • v₂‖ := norm_add_le _ _
        _ = |δ.1| * ‖v₁‖ + |δ.2| * ‖v₂‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        _ ≤ (1 / 2) * ‖v₁‖ + (1 / 2) * ‖v₂‖ := by gcongr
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
      dsimp [R]; linarith
    change (L ((2⁻¹ : ℝ) • (u0 - v0))).1 ^ 2 + (L ((2⁻¹ : ℝ) • (u0 - v0))).2 ^ 2 ≤ R ^ 2
    rw [← norm_sq_ofPair]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have harea_enn : ENNReal.ofReal (Δ * (Xlat.card : ℝ)) ≤ ENNReal.ofReal (Real.pi * R ^ 2) :=
    hW_vol_ge.trans ((measure_mono hW_sub_disk).trans (volume_disk_eq hR_nn).le)
  have harea_R : Δ * (Xlat.card : ℝ) ≤ Real.pi * R ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 harea_enn
  have hOm1 : (Real.pi / 4) * D ^ 2 ≤ (Real.sqrt 3 / 2) * (n : ℝ) := by
    rw [hD_eq]; exact pi_div_four_mul_minDiam_sq_le n
  have hD_sqrt : D ≤ Real.sqrt (2 * (n : ℝ)) := by
    rw [hD_eq]; exact minDiam_le_sqrt_two_mul n
  have hsplitR : (Xlat.card : ℝ) + (Xdef.card : ℝ) = (n : ℝ) := by exact_mod_cast hcard_split
  have hRsq : Real.pi * R ^ 2 =
      (Real.pi / 4) * D ^ 2 + (Real.pi * C / 2) * D + Real.pi * C ^ 2 / 4 := by
    dsimp [R]; ring
  have hCD : (Real.pi * C / 2) * D ≤ (Real.pi * C / 2) * Real.sqrt (2 * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hD_sqrt (by positivity)
  -- Bound the `O(√n)` boundary term by `ε * Δ * n`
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
  have hbdry_lt :
      (Real.pi * C / 2) * Real.sqrt (2 * (n : ℝ)) + Real.pi * C ^ 2 / 4 ≤ ε * Δ * (n : ℝ) := by
    have hmul := mul_lt_mul_of_pos_left hB_lt_sqrtn (mul_pos hε hΔ_pos)
    have hBmul : (ε * Δ) * B = Real.pi * C * Real.sqrt 2 + Real.pi * C ^ 2 / 4 + 1 := by
      dsimp [B]; exact mul_div_cancel₀ _ (ne_of_gt (mul_pos hε hΔ_pos))
    have h1 : Real.pi * C * Real.sqrt 2 + Real.pi * C ^ 2 / 4 ≤ (ε * Δ) * Real.sqrt (n : ℝ) := by
      linarith
    have h2 : (Real.pi * C * Real.sqrt 2 + Real.pi * C ^ 2 / 4) * Real.sqrt (n : ℝ) ≤
        (ε * Δ) * (n : ℝ) := by
      have := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (n : ℝ))
      calc (Real.pi * C * Real.sqrt 2 + Real.pi * C ^ 2 / 4) * Real.sqrt (n : ℝ)
          ≤ (ε * Δ) * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := this
        _ = (ε * Δ) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
        _ = (ε * Δ) * (n : ℝ) := by rw [← hsq_n]
    have h3 : (Real.pi * C / 2) * Real.sqrt (2 * (n : ℝ)) ≤
        Real.pi * C * Real.sqrt 2 * Real.sqrt (n : ℝ) := by
      rw [hsqrt2n]
      have hp : 0 ≤ Real.pi * C * Real.sqrt 2 * Real.sqrt (n : ℝ) := by positivity
      linarith
    have h4 : Real.pi * C ^ 2 / 4 ≤ (Real.pi * C ^ 2 / 4) * Real.sqrt (n : ℝ) := by
      have hp : 0 ≤ Real.pi * C ^ 2 / 4 := by positivity
      nlinarith only [hp, hsqrtn_ge1]
    linarith
  have hΔs : (Δ - Real.sqrt 3 / 2 - ε * Δ) * (n : ℝ) ≤ Δ * (Xdef.card : ℝ) := by
    nlinarith only [harea_R, hRsq, hOm1, hCD, hbdry_lt, hsplitR, hΔ_pos]
  have hlhs_eq :
      (1 - Real.sqrt 3 / (2 * Δ) - ε) * (n : ℝ) * Δ = (Δ - Real.sqrt 3 / 2 - ε * Δ) * (n : ℝ) := by
    field_simp [ne_of_gt hΔ_pos]
  nlinarith only [hΔs, hlhs_eq, hΔ_pos]

/-! ### 2. Cramer Gram-Matrix Concyclic `A₂` Bound -/

private lemma a2Vec_sub_eq (p q : ℤ × ℤ) :
    a2Vec p - a2Vec q = a2Vec (p.1 - q.1, p.2 - q.2) := by
  ext i; fin_cases i <;> simp [a2Vec] <;> ring

private lemma a2Vec_smul_sub_eq (c : ℤ) (p q : ℤ × ℤ) :
    (c : ℝ) • a2Vec p - a2Vec q = a2Vec (c * p.1 - q.1, c * p.2 - q.2) := by
  ext i; fin_cases i <;> simp [a2Vec] <;> ring

/-- **Cramer Gram-Matrix Concyclic `A₂` Bound:**
Let `Xlat ⊆ A₂` be a finite set of lattice points with pairwise distances `≤ D` (`D > 0`),
and let `y : Plane` be ANY planar point (possibly off-lattice). Then the set
`C = {u ∈ Xlat | dist u y = D}` satisfies either `C.card ≤ 2` or
`C.card ≤ (EisensteinInt.normFinset M').card` for some positive integer `M' ≤ 12 * D⁶`. -/
theorem card_a2_on_sphere_le {Xlat : Finset Plane} (hsub : (Xlat : Set Plane) ⊆ a2Lattice)
    {y : Plane} {D : ℝ} (hD : 0 < D)
    (hpair : ∀ u ∈ Xlat, ∀ v ∈ Xlat, dist u v ≤ D) :
    let C := Xlat.filter (fun u => dist u y = D)
    C.card ≤ 2 ∨ ∃ M' : ℕ, 0 < M' ∧ (M' : ℝ) ≤ 12 * D ^ 6 ∧
      C.card ≤ (EisensteinInt.normFinset M').card := by
  intro C
  by_cases hle2 : C.card ≤ 2
  · left; exact hle2
  · right
    have hge3 : 3 ≤ C.card := by omega
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.1 (by omega : 0 < C.card)
    have hcard_er1 : 2 ≤ (C.erase u₁).card := by
      rw [Finset.card_erase_of_mem hu₁]; omega
    obtain ⟨u₂, hu₂_er⟩ := Finset.card_pos.1 (by omega : 0 < (C.erase u₁).card)
    have hu₂ : u₂ ∈ C := Finset.mem_of_mem_erase hu₂_er
    have h12 : u₂ ≠ u₁ := Finset.ne_of_mem_erase hu₂_er
    have hcard_er2 : 1 ≤ ((C.erase u₁).erase u₂).card := by
      rw [Finset.card_erase_of_mem hu₂_er]; omega
    obtain ⟨u₃, hu₃_er⟩ := Finset.card_pos.1 (by omega : 0 < ((C.erase u₁).erase u₂).card)
    have hu₃_er1 : u₃ ∈ C.erase u₁ := Finset.mem_of_mem_erase hu₃_er
    have hu₃ : u₃ ∈ C := Finset.mem_of_mem_erase hu₃_er1
    have h13 : u₃ ≠ u₁ := Finset.ne_of_mem_erase hu₃_er1
    have h23 : u₃ ≠ u₂ := Finset.ne_of_mem_erase hu₃_er
    have hcoord : ∀ u : Plane, u ∈ Xlat → ∃ p : ℤ × ℤ, a2Vec p = u := fun u hu => hsub hu
    choose coord hcoord_eq using hcoord
    have hu₁X : u₁ ∈ Xlat := (Finset.mem_filter.1 hu₁).1
    have hu₂X : u₂ ∈ Xlat := (Finset.mem_filter.1 hu₂).1
    have hu₃X : u₃ ∈ Xlat := (Finset.mem_filter.1 hu₃).1
    set p₁ : ℤ × ℤ := coord u₁ hu₁X
    set p₂ : ℤ × ℤ := coord u₂ hu₂X
    set p₃ : ℤ × ℤ := coord u₃ hu₃X
    set a₂ : ℤ := p₂.1 - p₁.1
    set b₂ : ℤ := p₂.2 - p₁.2
    set a₃ : ℤ := p₃.1 - p₁.1
    set b₃ : ℤ := p₃.2 - p₁.2
    set d : ℤ := a₂ * b₃ - a₃ * b₂
    set v₂ : Plane := u₂ - u₁
    set v₃ : Plane := u₃ - u₁
    set y' : Plane := y - u₁
    have hv₂_eq : v₂ = a2Vec (a₂, b₂) := by
      dsimp [v₂, a₂, b₂]; rw [← hcoord_eq u₁ hu₁X, ← hcoord_eq u₂ hu₂X, a2Vec_sub_eq]
    have hv₃_eq : v₃ = a2Vec (a₃, b₃) := by
      dsimp [v₃, a₃, b₃]; rw [← hcoord_eq u₁ hu₁X, ← hcoord_eq u₃ hu₃X, a2Vec_sub_eq]
    have hy'_norm : ‖y'‖ = D := by
      dsimp [y']; rw [← dist_eq_norm, dist_comm]; exact (Finset.mem_filter.1 hu₁).2
    have hv₂y' : ‖v₂ - y'‖ = D := by
      have : v₂ - y' = u₂ - y := by dsimp [v₂, y']; abel
      rw [this, ← dist_eq_norm]; exact (Finset.mem_filter.1 hu₂).2
    have hv₃y' : ‖v₃ - y'‖ = D := by
      have : v₃ - y' = u₃ - y := by dsimp [v₃, y']; abel
      rw [this, ← dist_eq_norm]; exact (Finset.mem_filter.1 hu₃).2
    have hinner2 : 2 * inner ℝ v₂ y' = ‖v₂‖ ^ 2 := by
      have hsq : ‖v₂ - y'‖ ^ 2 = ‖v₂‖ ^ 2 - 2 * inner ℝ v₂ y' + ‖y'‖ ^ 2 := norm_sub_sq_real v₂ y'
      rw [hv₂y', hy'_norm] at hsq; linarith
    have hinner3 : 2 * inner ℝ v₃ y' = ‖v₃‖ ^ 2 := by
      have hsq : ‖v₃ - y'‖ ^ 2 = ‖v₃‖ ^ 2 - 2 * inner ℝ v₃ y' + ‖y'‖ ^ 2 := norm_sub_sq_real v₃ y'
      rw [hv₃y', hy'_norm] at hsq; linarith
    -- Determinant identity `v₂ 0 * v₃ 1 - v₃ 0 * v₂ 1 = (√3 / 2) * d`
    have hdet_eq : v₂ 0 * v₃ 1 - v₃ 0 * v₂ 1 = (Real.sqrt 3 / 2) * (d : ℝ) := by
      rw [hv₂_eq, hv₃_eq]
      simp only [a2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, d]
      push_cast; ring
    -- Prove `d ≠ 0` (3 distinct points on a circle cannot be collinear)
    have hd_ne : d ≠ 0 := by
      intro hd0
      have hv2_ne : v₂ ≠ 0 := sub_ne_zero.2 h12
      have hv3_ne : v₃ ≠ 0 := sub_ne_zero.2 h13
      have hv23_ne : v₃ ≠ v₂ := fun h => h23 (by
        have : u₃ - u₁ = u₂ - u₁ := h
        exact sub_left_inj.1 this)
      have hdet0 : v₂ 0 * v₃ 1 - v₃ 0 * v₂ 1 = 0 := by rw [hdet_eq, hd0]; simp
      have hv2_coord : v₂ 0 ≠ 0 ∨ v₂ 1 ≠ 0 := by
        by_contra hc; push Not at hc
        apply hv2_ne; ext i; fin_cases i
        · exact hc.1
        · exact hc.2
      set lam : ℝ := if v₂ 0 ≠ 0 then v₃ 0 / v₂ 0 else v₃ 1 / v₂ 1
      have hv3_smul : v₃ = lam • v₂ := by
        ext i; fin_cases i
        · change v₃ 0 = lam * v₂ 0; dsimp only [lam]; split_ifs with h0
          · exact (div_mul_cancel₀ _ h0).symm
          · have hv20 : v₂ 0 = 0 := not_not.1 h0
            have hv21 : v₂ 1 ≠ 0 := hv2_coord.resolve_left h0
            rw [hv20, zero_mul, zero_sub, neg_eq_zero] at hdet0
            have hv30 : v₃ 0 = 0 := (mul_eq_zero.1 hdet0).resolve_right hv21
            rw [hv30, hv20, mul_zero]
        · change v₃ 1 = lam * v₂ 1; dsimp only [lam]; split_ifs with h0
          · field_simp [h0]; linarith
          · have hv21 : v₂ 1 ≠ 0 := hv2_coord.resolve_left h0
            exact (div_mul_cancel₀ _ hv21).symm
      have hlam_eq : lam * ‖v₂‖ ^ 2 = lam ^ 2 * ‖v₂‖ ^ 2 := by
        have h1 : 2 * inner ℝ (lam • v₂) y' = ‖lam • v₂‖ ^ 2 := by rw [← hv3_smul]; exact hinner3
        rw [real_inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h1
        have h2 : lam * (2 * inner ℝ v₂ y') = lam ^ 2 * ‖v₂‖ ^ 2 := by linarith
        rwa [hinner2] at h2
      have hv2_sq_pos : 0 < ‖v₂‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv2_ne)
      have hlam01 : lam = 0 ∨ lam = 1 := by
        have : lam * (lam - 1) * ‖v₂‖ ^ 2 = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · rcases mul_eq_zero.1 h with h0 | h1
          · left; exact h0
          · right; linarith
        · exact (ne_of_gt hv2_sq_pos h).elim
      rcases hlam01 with h0 | h1
      · rw [h0, zero_smul] at hv3_smul; exact hv3_ne hv3_smul
      · rw [h1, one_smul] at hv3_smul; exact hv23_ne hv3_smul
    -- Cramer's rule in the `A₂` basis: `(3 * d) • y' = a2Vec (A₀, B₀)`
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    set β : ℝ := y' 1 / (Real.sqrt 3 / 2)
    set α : ℝ := y' 0 - β / 2
    have hy'0 : y' 0 = α + β / 2 := by dsimp [α]; ring
    have hy'1 : y' 1 = β * (Real.sqrt 3 / 2) := by
      dsimp [β]; exact (div_mul_cancel₀ _ (by positivity)).symm
    have hgram : ∀ a b : ℤ,
        2 * inner ℝ (a2Vec (a, b)) y' =
          (2 * (a : ℝ) + (b : ℝ)) * α + ((a : ℝ) + 2 * (b : ℝ)) * β := by
      intro a b
      rw [inner_plane_eq]
      simp only [a2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, hy'0, hy'1]
      have hsq3 : (b : ℝ) * (Real.sqrt 3 / 2) * (β * (Real.sqrt 3 / 2)) =
          (b : ℝ) * β * (Real.sqrt 3 ^ 2 / 4) := by ring
      rw [hsq3, h3]; ring
    have hnorm_a2 : ∀ a b : ℤ,
        ‖a2Vec (a, b)‖ ^ 2 = ((a * a + a * b + b * b : ℤ) : ℝ) := by
      intro a b
      rw [norm_sq_plane_eq]
      simp only [a2Vec, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast; nlinarith only [h3]
    set N₂ : ℤ := a₂ * a₂ + a₂ * b₂ + b₂ * b₂
    set N₃ : ℤ := a₃ * a₃ + a₃ * b₃ + b₃ * b₃
    have heq2 : (2 * (a₂ : ℝ) + (b₂ : ℝ)) * α + ((a₂ : ℝ) + 2 * (b₂ : ℝ)) * β = (N₂ : ℝ) := by
      rw [← hgram a₂ b₂, ← hv₂_eq, hinner2, hv₂_eq, hnorm_a2]
    have heq3 : (2 * (a₃ : ℝ) + (b₃ : ℝ)) * α + ((a₃ : ℝ) + 2 * (b₃ : ℝ)) * β = (N₃ : ℝ) := by
      rw [← hgram a₃ b₃, ← hv₃_eq, hinner3, hv₃_eq, hnorm_a2]
    set A₀ : ℤ := N₂ * (a₃ + 2 * b₃) - N₃ * (a₂ + 2 * b₂)
    set B₀ : ℤ := (2 * a₂ + b₂) * N₃ - (2 * a₃ + b₃) * N₂
    have hA₀ : 3 * (d : ℝ) * α = (A₀ : ℝ) := by
      have : (3 * (d : ℝ)) * α =
          ((2 * (a₂ : ℝ) + (b₂ : ℝ)) * α + ((a₂ : ℝ) + 2 * (b₂ : ℝ)) * β) * ((a₃ : ℝ) + 2 * (b₃ : ℝ)) -
          ((2 * (a₃ : ℝ) + (b₃ : ℝ)) * α + ((a₃ : ℝ) + 2 * (b₃ : ℝ)) * β) * ((a₂ : ℝ) + 2 * (b₂ : ℝ)) := by
        dsimp [d]; push_cast; ring
      rw [this, heq2, heq3]; dsimp [A₀]; push_cast; ring
    have hB₀ : 3 * (d : ℝ) * β = (B₀ : ℝ) := by
      have : (3 * (d : ℝ)) * β =
          (2 * (a₂ : ℝ) + (b₂ : ℝ)) * ((2 * (a₃ : ℝ) + (b₃ : ℝ)) * α + ((a₃ : ℝ) + 2 * (b₃ : ℝ)) * β) -
          (2 * (a₃ : ℝ) + (b₃ : ℝ)) * ((2 * (a₂ : ℝ) + (b₂ : ℝ)) * α + ((a₂ : ℝ) + 2 * (b₂ : ℝ)) * β) := by
        dsimp [d]; push_cast; ring
      rw [this, heq2, heq3]; dsimp [B₀]; push_cast; ring
    have h3dy' : ((3 * d : ℤ) : ℝ) • y' = a2Vec (A₀, B₀) := by
      ext i; fin_cases i
      · change ((3 * d : ℤ) : ℝ) * y' 0 = (A₀ : ℝ) + (B₀ : ℝ) / 2
        rw [hy'0, ← hA₀, ← hB₀]; push_cast; ring
      · change ((3 * d : ℤ) : ℝ) * y' 1 = (B₀ : ℝ) * (Real.sqrt 3 / 2)
        rw [hy'1, ← hB₀]; push_cast; ring
    -- Size bound `M' = natNorm ⟨A₀, B₀⟩ = (3 d)² D² ≤ 12 D⁶`
    set M' : ℕ := EisensteinInt.natNorm ⟨A₀, B₀⟩
    have hM'_eq : (M' : ℝ) = ((3 * d : ℤ) : ℝ) ^ 2 * D ^ 2 := by
      have h1 : dist (a2Vec (A₀, B₀)) (a2Vec (0, 0)) ^ 2 = (M' : ℝ) := by
        simpa [M'] using dist_a2Vec_sq (A₀, B₀) (0, 0)
      have ha20 : a2Vec (0, 0) = 0 := by ext i; fin_cases i <;> simp [a2Vec]
      rw [ha20, dist_zero_right, ← h3dy', norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
        hy'_norm] at h1
      exact h1.symm
    have hM'_pos : 0 < M' := by
      have h3d_ne : ((3 * d : ℤ) : ℝ) ≠ 0 := by exact_mod_cast mul_ne_zero (by decide) hd_ne
      have hposR : (0 : ℝ) < (M' : ℝ) := by rw [hM'_eq]; positivity
      exact_mod_cast hposR
    have hM'_le : (M' : ℝ) ≤ 12 * D ^ 6 := by
      have hv₂_le : ‖v₂‖ ≤ D := by
        dsimp [v₂]; rw [← dist_eq_norm]; exact hpair u₂ hu₂X u₁ hu₁X
      have hv₃_le : ‖v₃‖ ≤ D := by
        dsimp [v₃]; rw [← dist_eq_norm]; exact hpair u₃ hu₃X u₁ hu₁X
      have hlag : (v₂ 0 * v₃ 1 - v₃ 0 * v₂ 1) ^ 2 ≤ ‖v₂‖ ^ 2 * ‖v₃‖ ^ 2 := by
        rw [norm_sq_plane_eq, norm_sq_plane_eq]
        nlinarith [sq_nonneg (v₂ 0 * v₃ 0 + v₂ 1 * v₃ 1)]
      have hdet_sq : (3 / 4 : ℝ) * (d : ℝ) ^ 2 ≤ D ^ 4 := by
        have h1 : (v₂ 0 * v₃ 1 - v₃ 0 * v₂ 1) ^ 2 = (3 / 4 : ℝ) * (d : ℝ) ^ 2 := by
          rw [hdet_eq, mul_pow, div_pow, h3]; ring
        have h2 : ‖v₂‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv₂_le 2
        have h3' : ‖v₃‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hv₃_le 2
        have h4 : ‖v₂‖ ^ 2 * ‖v₃‖ ^ 2 ≤ D ^ 2 * D ^ 2 :=
          mul_le_mul h2 h3' (sq_nonneg _) (sq_nonneg _)
        linarith
      rw [hM'_eq]
      push_cast
      nlinarith only [hdet_sq, sq_nonneg D]
    -- Inject `C` into `EisensteinInt.normFinset M'`
    refine ⟨M', hM'_pos, hM'_le, ?_⟩
    let Ψ : {u // u ∈ C} → EisensteinInt := fun u =>
      let p := coord u.1 (Finset.mem_filter.1 u.2).1
      ⟨3 * d * (p.1 - p₁.1) - A₀, 3 * d * (p.2 - p₁.2) - B₀⟩
    have hΨ_mem : ∀ u : {u // u ∈ C}, Ψ u ∈ EisensteinInt.normFinset M' := by
      intro u
      rw [EisensteinInt.mem_normFinset]
      have huX : u.1 ∈ Xlat := (Finset.mem_filter.1 u.2).1
      have hu_dist : dist u.1 y = D := (Finset.mem_filter.1 u.2).2
      set p := coord u.1 huX
      have ha2_eq : a2Vec ((Ψ u).re, (Ψ u).im) = ((3 * d : ℤ) : ℝ) • (u.1 - y) := by
        have h1 : a2Vec ((Ψ u).re, (Ψ u).im) =
            ((3 * d : ℤ) : ℝ) • a2Vec (p.1 - p₁.1, p.2 - p₁.2) - a2Vec (A₀, B₀) := by
          simpa [Ψ, p] using (a2Vec_smul_sub_eq (3 * d) (p.1 - p₁.1, p.2 - p₁.2) (A₀, B₀)).symm
        rw [h1, ← a2Vec_sub_eq, hcoord_eq u.1 huX, hcoord_eq u₁ hu₁X, ← h3dy', ← smul_sub]
        congr 1; dsimp [y']; abel
      have hnorm : ((EisensteinInt.natNorm (Ψ u) : ℕ) : ℝ) = (M' : ℝ) := by
        have hsq := dist_a2Vec_sq ((Ψ u).re, (Ψ u).im) (0, 0)
        have ha20 : a2Vec (0, 0) = 0 := by ext i; fin_cases i <;> simp [a2Vec]
        rw [ha20, dist_zero_right, ha2_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
          ← dist_eq_norm, hu_dist, ← hM'_eq] at hsq
        simpa using hsq.symm
      exact_mod_cast hnorm
    have hΨ_inj : Function.Injective Ψ := by
      intro u v huv
      have hre : 3 * d * ((coord u.1 (Finset.mem_filter.1 u.2).1).1 - p₁.1) - A₀ =
          3 * d * ((coord v.1 (Finset.mem_filter.1 v.2).1).1 - p₁.1) - A₀ :=
        congrArg EisensteinInt.re huv
      have him : 3 * d * ((coord u.1 (Finset.mem_filter.1 u.2).1).2 - p₁.2) - B₀ =
          3 * d * ((coord v.1 (Finset.mem_filter.1 v.2).1).2 - p₁.2) - B₀ :=
        congrArg EisensteinInt.im huv
      have h3d : (3 * d : ℤ) ≠ 0 := mul_ne_zero (by decide) hd_ne
      have hp1 : (coord u.1 (Finset.mem_filter.1 u.2).1).1 =
          (coord v.1 (Finset.mem_filter.1 v.2).1).1 := by
        have h1 : 3 * d * ((coord u.1 (Finset.mem_filter.1 u.2).1).1 - p₁.1) =
            3 * d * ((coord v.1 (Finset.mem_filter.1 v.2).1).1 - p₁.1) := by linarith
        have h2 := mul_left_cancel₀ h3d h1
        linarith
      have hp2 : (coord u.1 (Finset.mem_filter.1 u.2).1).2 =
          (coord v.1 (Finset.mem_filter.1 v.2).1).2 := by
        have h1 : 3 * d * ((coord u.1 (Finset.mem_filter.1 u.2).1).2 - p₁.2) =
            3 * d * ((coord v.1 (Finset.mem_filter.1 v.2).1).2 - p₁.2) := by linarith
        have h2 := mul_left_cancel₀ h3d h1
        linarith
      have hpeq : coord u.1 (Finset.mem_filter.1 u.2).1 = coord v.1 (Finset.mem_filter.1 v.2).1 :=
        Prod.ext hp1 hp2
      apply Subtype.ext
      rw [← hcoord_eq u.1 (Finset.mem_filter.1 u.2).1, ← hcoord_eq v.1 (Finset.mem_filter.1 v.2).1,
        hpeq]
    have hcard_le : (C.attach.image Ψ).card ≤ (EisensteinInt.normFinset M').card :=
      Finset.card_le_card fun z hz => by
        rcases Finset.mem_image.1 hz with ⟨u, _, rfl⟩
        exact hΨ_mem u
    rw [Finset.card_image_of_injective _ hΨ_inj, Finset.card_attach] at hcard_le
    exact hcard_le

/-! ### 3. Quantitative `A₂`-Defect & General Lattice Defect Bridge Theorems -/

private lemma a2Map_norm_box_le (δ : ℝ × ℝ) (h1 : |δ.1| ≤ 1 / 2) (h2 : |δ.2| ≤ 1 / 2) :
    ‖ofPair (a2Map δ)‖ ≤ Real.sqrt 3 / 2 := by
  have hsq : ‖ofPair (a2Map δ)‖ ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by
    rw [norm_sq_ofPair, a2Map_norm_sq, div_pow, Real.sq_sqrt (by norm_num)]
    have h1sq : δ.1 ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ (abs_nonneg δ.1) h1 2
      rw [sq_abs] at this; linarith
    have h2sq : δ.2 ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ (abs_nonneg δ.2) h2 2
      rw [sq_abs] at this; linarith
    have hprod : δ.1 * δ.2 ≤ 1 / 4 := by
      have := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      have hle := le_abs_self (δ.1 * δ.2)
      rw [abs_mul] at hle; linarith
    linarith
  nlinarith only [hsq, norm_nonneg (ofPair (a2Map δ)), Real.sqrt_nonneg 3]

private lemma a2_symm_vol_and_meas (X : Finset Plane) :
    ∃ (S : Finset (ℤ × ℤ)),
      S.card = (X.filter (· ∈ a2Lattice)).card ∧
      (∀ p ∈ S, a2Vec p ∈ X) ∧
      MeasurableSet (a2Map '' ((2⁻¹ : ℝ) • (BoxBM.unitSquareUnion S - BoxBM.unitSquareUnion S))) ∧
      ENNReal.ofReal ((Real.sqrt 3 / 2) * ((X.filter (· ∈ a2Lattice)).card : ℝ)) ≤
        volume (a2Map '' ((2⁻¹ : ℝ) • (BoxBM.unitSquareUnion S - BoxBM.unitSquareUnion S))) := by
  set Xlat : Finset Plane := X.filter (· ∈ a2Lattice)
  have hcoord : ∀ x : Plane, x ∈ Xlat → ∃ p : ℤ × ℤ, a2Vec p = x :=
    fun x hx => (Finset.mem_filter.1 hx).2
  choose coord hcoord_eq using hcoord
  set S : Finset (ℤ × ℤ) := Xlat.attach.image fun x => coord x.1 x.2
  have hScard : S.card = Xlat.card := by
    have hinj : Function.Injective (fun x : {x // x ∈ Xlat} => coord x.1 x.2) := by
      intro x₁ x₂ h
      dsimp only at h
      apply Subtype.ext
      rw [← hcoord_eq x₁.1 x₁.2, ← hcoord_eq x₂.1 x₂.2, h]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have hS_to_X : ∀ p ∈ S, a2Vec p ∈ X := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨x, _, rfl⟩
    rw [hcoord_eq x.1 x.2]
    exact (Finset.mem_filter.1 x.2).1
  set U₀ : Set (ℝ × ℝ) := BoxBM.unitSquareUnion S
  set W₀ : Set (ℝ × ℝ) := (2⁻¹ : ℝ) • (U₀ - U₀)
  set W : Set (ℝ × ℝ) := a2Map '' W₀
  have hW_meas : MeasurableSet W := by
    have hU₀_open : IsOpen U₀ := isOpen_biUnion fun p _ => (BoxBM.unitBox p).isOpen_toSet
    have hW₀_open : IsOpen W₀ := by
      have hsub_open : IsOpen (U₀ - U₀) := by
        rw [sub_eq_add_neg]; exact hU₀_open.add_right
      exact (Homeomorph.smulOfNeZero (2⁻¹ : ℝ) (by norm_num)).isOpenMap _ hsub_open
    have hbij : Function.Bijective a2Map :=
      ⟨a2Map_injective, LinearMap.surjective_of_injective a2Map_injective⟩
    let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      (LinearEquiv.ofBijective a2Map hbij).toContinuousLinearEquiv
    have heq : W = e '' W₀ := rfl
    rw [heq]
    exact (e.toHomeomorph.isOpenMap W₀ hW₀_open).measurableSet
  have hW_vol_ge : ENNReal.ofReal ((Real.sqrt 3 / 2) * (Xlat.card : ℝ)) ≤ volume W := by
    have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
      Measure.prod.instIsAddHaarMeasure _ _
    have h1 := Measure.addHaar_image_linearMap (volume : Measure (ℝ × ℝ)) a2Map W₀
    rw [det_a2Map, abs_of_pos (by positivity)] at h1
    have hBM := BoxBM.unitSquareUnion_symm_volume_le S
    rw [hScard] at hBM
    rw [show W = a2Map '' W₀ from rfl, h1, ENNReal.ofReal_mul (by positivity)]
    gcongr
  exact ⟨S, hScard, hS_to_X, hW_meas, hW_vol_ge⟩

private lemma a2_defect_n_le_25D2 {n : ℕ} {X : Finset Plane} (hXmin : IsMinimiser n X)
    (hD_ge_one : (1 : ℝ) ≤ Metric.diam (X : Set Plane))
    (h2s : 2 * (X.filter (· ∉ a2Lattice)).card ≤ n) :
    (n : ℝ) ≤ 25 * Metric.diam (X : Set Plane) ^ 2 := by
  set D : ℝ := Metric.diam (X : Set Plane)
  set Xlat : Finset Plane := X.filter (· ∈ a2Lattice)
  set Xdef : Finset Plane := X.filter (· ∉ a2Lattice)
  have hcard_split : Xlat.card + Xdef.card = n := by
    simpa [Xlat, Xdef, hXmin.1.1] using card_filter_add_not X (· ∈ a2Lattice)
  obtain ⟨S, _, hS_to_X, _, hW_vol_ge⟩ := a2_symm_vol_and_meas X
  set U₀ : Set (ℝ × ℝ) := BoxBM.unitSquareUnion S
  set W₀ : Set (ℝ × ℝ) := (2⁻¹ : ℝ) • (U₀ - U₀)
  set W : Set (ℝ × ℝ) := a2Map '' W₀
  set R : ℝ := (D + Real.sqrt 3) / 2
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have hW_sub : W ⊆ {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2} := by
    rintro z ⟨w0, ⟨d0, ⟨u0, hu0, v0, hv0, rfl⟩, rfl⟩, rfl⟩
    simp only [U₀, BoxBM.unitSquareUnion, mem_iUnion] at hu0 hv0
    rcases hu0 with ⟨p, hpS, hpBox⟩
    rcases hv0 with ⟨q, hqS, hqBox⟩
    set δ₁ : ℝ × ℝ := (u0.1 - (p.1 : ℝ), u0.2 - (p.2 : ℝ))
    set δ₂ : ℝ × ℝ := (v0.1 - (q.1 : ℝ), v0.2 - (q.2 : ℝ))
    have hδ₁ : ‖ofPair (a2Map δ₁)‖ ≤ Real.sqrt 3 / 2 := by
      refine a2Map_norm_box_le δ₁ (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;>
        · dsimp [δ₁, BoxBM.unitBox, BoxBM.OpenBox.toSet] at hpBox ⊢
          linarith [hpBox.1.1, hpBox.1.2, hpBox.2.1, hpBox.2.2]
    have hδ₂ : ‖ofPair (a2Map δ₂)‖ ≤ Real.sqrt 3 / 2 := by
      refine a2Map_norm_box_le δ₂ (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;>
        · dsimp [δ₂, BoxBM.unitBox, BoxBM.OpenBox.toSet] at hqBox ⊢
          linarith [hqBox.1.1, hqBox.1.2, hqBox.2.1, hqBox.2.2]
    have hu_eq : u0 = ((p.1 : ℝ), (p.2 : ℝ)) + δ₁ := by ext <;> dsimp [δ₁] <;> ring
    have hv_eq : v0 = ((q.1 : ℝ), (q.2 : ℝ)) + δ₂ := by ext <;> dsimp [δ₂] <;> ring
    have hsub_eq : u0 - v0 = (((p.1 : ℝ), (p.2 : ℝ)) - ((q.1 : ℝ), (q.2 : ℝ))) + (δ₁ - δ₂) := by
      rw [hu_eq, hv_eq]; abel
    have hvec : ofPair (a2Map ((2⁻¹ : ℝ) • (u0 - v0))) =
        (2⁻¹ : ℝ) • ((a2Vec p - a2Vec q) + (ofPair (a2Map δ₁) - ofPair (a2Map δ₂))) := by
      rw [hsub_eq, map_smul, map_add, map_sub, map_sub, ofPair_smul, ofPair_add,
        ofPair_sub, ofPair_sub, a2Vec_eq_ofPair_a2Map, a2Vec_eq_ofPair_a2Map]
    have hnorm_le : ‖ofPair (a2Map ((2⁻¹ : ℝ) • (u0 - v0)))‖ ≤ R := by
      rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
      have hxy : ‖a2Vec p - a2Vec q‖ ≤ D := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem X.finite_toSet.isBounded (hS_to_X p hpS) (hS_to_X q hqS)
      have htri1 := norm_add_le (a2Vec p - a2Vec q) (ofPair (a2Map δ₁) - ofPair (a2Map δ₂))
      have htri2 := norm_sub_le (ofPair (a2Map δ₁)) (ofPair (a2Map δ₂))
      dsimp [R]; linarith
    change (a2Map ((2⁻¹ : ℝ) • (u0 - v0))).1 ^ 2 + (a2Map ((2⁻¹ : ℝ) • (u0 - v0))).2 ^ 2 ≤ R ^ 2
    rw [← norm_sq_ofPair]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have harea_enn : ENNReal.ofReal ((Real.sqrt 3 / 2) * (Xlat.card : ℝ)) ≤
      ENNReal.ofReal (Real.pi * R ^ 2) :=
    hW_vol_ge.trans ((measure_mono hW_sub).trans (volume_disk_eq hR_nn).le)
  have harea_R : (Real.sqrt 3 / 2) * (Xlat.card : ℝ) ≤ Real.pi * R ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 harea_enn
  have hXlat_ge : (n : ℝ) / 2 ≤ (Xlat.card : ℝ) := by
    have : (n : ℝ) ≤ 2 * (Xlat.card : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * Xlat.card)
    linarith
  have hsqrt3_lo : (3 / 2 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hsqrt3_hi : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hR_le : R ≤ (3 / 2 : ℝ) * D := by dsimp [R]; linarith
  have hRsq_le : R ^ 2 ≤ (9 / 4 : ℝ) * D ^ 2 := by nlinarith only [hR_nn, hR_le]
  nlinarith only [harea_R, hXlat_ge, hsqrt3_lo, hpi4, hRsq_le]

private lemma a2_defect_polar_bound {n : ℕ} {X Ef : Finset Plane}
    (hXmin : IsMinimiser n X) (hn4 : 4 ≤ n)
    (hEf_eq : (Ef : Set Plane) = (convexHull ℝ (X : Set Plane)).extremePoints ℝ)
    (hD_ge_one : (1 : ℝ) ≤ Metric.diam (X : Set Plane))
    (hs_le_D : ((X.filter (· ∉ a2Lattice)).card : ℝ) ≤ Metric.diam (X : Set Plane)) :
    Metric.diam (X : Set Plane) ≤ 192 * (Ef.card : ℝ) ^ 4 := by
  set D : ℝ := Metric.diam (X : Set Plane)
  have hD_pos : 0 < D := by linarith
  have hD_eq : D = minDiam n := hXmin.diam_eq
  have hXcard : X.card = n := hXmin.1.1
  have hXne : X.Nonempty := Finset.card_pos.1 (by omega)
  have hX_two : ∃ x ∈ X, ∃ y ∈ X, x ≠ y := Finset.one_lt_card.1 (by omega)
  set Xlat : Finset Plane := X.filter (· ∈ a2Lattice)
  set Xdef : Finset Plane := X.filter (· ∉ a2Lattice)
  set s : ℕ := Xdef.card
  have hcard_split : Xlat.card + s = n := by
    simpa [Xlat, Xdef, s, hXcard] using card_filter_add_not X (· ∈ a2Lattice)
  set P : Set Plane := convexHull ℝ (X : Set Plane)
  set E : Set Plane := P.extremePoints ℝ
  have hEsub : E ⊆ (X : Set Plane) := extremePoints_convexHull_subset
  have hEfin : E.Finite := X.finite_toSet.subset hEsub
  have hmemEf : ∀ z, z ∈ Ef ↔ z ∈ E := fun z => by
    rw [← Finset.mem_coe, hEf_eq]
  set k : ℕ := Ef.card
  have hEf_two : 1 < k := by
    by_contra hle1
    have hKM : convexHull ℝ E = P := by
      have hcl := closure_convexHull_extremePoints
        (X.finite_toSet.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ (X : Set Plane))
      rw [(hEfin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq] at hcl
      exact hcl
    rcases hX_two with ⟨x, hx, y, hy, hxy⟩
    have hxP : x ∈ convexHull ℝ E := by rw [hKM]; exact subset_convexHull ℝ (X : Set Plane) hx
    have hyP : y ∈ convexHull ℝ E := by rw [hKM]; exact subset_convexHull ℝ (X : Set Plane) hy
    by_cases hEf0 : Ef.card = 0
    · have hEempty : E = ∅ := by
        ext z; simp only [Set.mem_empty_iff_false, iff_false]
        intro hz
        exact Finset.notMem_empty z (Finset.card_eq_zero.1 hEf0 ▸ (hmemEf z).2 hz)
      rw [hEempty, convexHull_empty] at hxP; exact hxP
    · have hEf1 : Ef.card = 1 := by omega
      obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.1 hEf1
      have hEsing : E = {z₀} := by
        ext z; rw [← hmemEf z, hz₀]; simp
      rw [hEsing, convexHull_singleton] at hxP hyP
      exact hxy ((Set.mem_singleton_iff.1 hxP).trans (Set.mem_singleton_iff.1 hyP).symm)
  set pairs : Finset (Plane × Plane) := (Ef ×ˢ Ef).filter fun pq => pq.1 ≠ pq.2
  have hpairs_ne : pairs.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hEf_two
    exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩⟩
  let unitDir : Plane × Plane → Plane := fun pq => ‖pq.1 - pq.2‖⁻¹ • (pq.1 - pq.2)
  set Φ : Finset Plane := pairs.image unitDir
  have hΦ_ne : Φ.Nonempty := hpairs_ne.image unitDir
  have hΦ_card : Φ.card ≤ k ^ 2 := by
    calc Φ.card ≤ pairs.card := Finset.card_image_le
      _ ≤ (Ef ×ˢ Ef).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = k ^ 2 := by rw [Finset.card_product, sq]
  have hΦ_unit : ∀ w ∈ Φ, ‖w‖ = 1 := by
    intro w hw
    rcases Finset.mem_image.1 hw with ⟨pq, hpq, rfl⟩
    have hne : pq.1 - pq.2 ≠ 0 := sub_ne_zero.2 (Finset.mem_filter.1 hpq).2
    have hpos : 0 < ‖pq.1 - pq.2‖ := norm_pos_iff.2 hne
    dsimp only [unitDir]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (ne_of_gt hpos)]
  have hΦ_sym : ∀ w ∈ Φ, -w ∈ Φ := by
    intro w hw
    rcases Finset.mem_image.1 hw with ⟨⟨a, b⟩, hab, rfl⟩
    have h1 := Finset.mem_filter.1 hab
    have h2 := Finset.mem_product.1 h1.1
    have hba : (b, a) ∈ pairs :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h2.2, h2.1⟩, Ne.symm h1.2⟩
    refine Finset.mem_image.2 ⟨(b, a), hba, ?_⟩
    dsimp only [unitDir]
    rw [norm_sub_rev, ← neg_sub a b, smul_neg]
  obtain ⟨S, _, hS_to_X, hW_meas, hW_vol_ge⟩ := a2_symm_vol_and_meas X
  set U₀ : Set (ℝ × ℝ) := BoxBM.unitSquareUnion S
  set W₀ : Set (ℝ × ℝ) := (2⁻¹ : ℝ) • (U₀ - U₀)
  set W : Set (ℝ × ℝ) := a2Map '' W₀
  set Rfun : ℝ → ℝ := fun θ => (D * supCos Φ hΦ_ne θ + Real.sqrt 3) / 2
  have hRfun_cont : Continuous Rfun := by
    dsimp only [Rfun]
    exact ((continuous_const.mul (continuous_supCos Φ hΦ_ne)).add continuous_const).div_const 2
  have hRfun_nn : ∀ θ : ℝ, 0 ≤ Rfun θ := fun θ => by
    have hsc := supCos_nonneg hΦ_ne hΦ_sym θ
    dsimp only [Rfun]; positivity
  have hW_polar : ∀ r > 0, ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi,
      (r * Real.cos θ, r * Real.sin θ) ∈ W → r ≤ Rfun θ := by
    rintro r _ θ _ ⟨w0, ⟨d0, ⟨u0, hu0, v0, hv0, rfl⟩, rfl⟩, hEq⟩
    simp only [U₀, BoxBM.unitSquareUnion, mem_iUnion] at hu0 hv0
    rcases hu0 with ⟨p, hpS, hpBox⟩
    rcases hv0 with ⟨q, hqS, hqBox⟩
    set δ₁ : ℝ × ℝ := (u0.1 - (p.1 : ℝ), u0.2 - (p.2 : ℝ))
    set δ₂ : ℝ × ℝ := (v0.1 - (q.1 : ℝ), v0.2 - (q.2 : ℝ))
    have hδ₁_bnd : ‖ofPair (a2Map δ₁)‖ ≤ Real.sqrt 3 / 2 := by
      refine a2Map_norm_box_le δ₁ (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;>
        · dsimp [δ₁, BoxBM.unitBox, BoxBM.OpenBox.toSet] at hpBox ⊢
          linarith [hpBox.1.1, hpBox.1.2, hpBox.2.1, hpBox.2.2]
    have hδ₂_bnd : ‖ofPair (a2Map δ₂)‖ ≤ Real.sqrt 3 / 2 := by
      refine a2Map_norm_box_le δ₂ (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;>
        · dsimp [δ₂, BoxBM.unitBox, BoxBM.OpenBox.toSet] at hqBox ⊢
          linarith [hqBox.1.1, hqBox.1.2, hqBox.2.1, hqBox.2.2]
    set uθ : Plane := ofPair (Real.cos θ, Real.sin θ)
    have huθ_norm : ‖uθ‖ = 1 := by
      have hsq : ‖uθ‖ ^ 2 = 1 := by
        rw [norm_sq_ofPair]; linarith [Real.sin_sq_add_cos_sq θ]
      nlinarith only [hsq, norm_nonneg uθ]
    have hr_inner : r = inner ℝ (ofPair (r * Real.cos θ, r * Real.sin θ)) uθ := by
      rw [inner_ofPair]; dsimp only
      have hsc := Real.sin_sq_add_cos_sq θ
      calc r = r * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by rw [hsc, mul_one]
        _ = r * Real.cos θ * Real.cos θ + r * Real.sin θ * Real.sin θ := by ring
    have hdecomp : ofPair (r * Real.cos θ, r * Real.sin θ) =
        (2⁻¹ : ℝ) • ((a2Vec p - a2Vec q) + (ofPair (a2Map δ₁) - ofPair (a2Map δ₂))) := by
      rw [← hEq]; dsimp only
      have hu_eq : u0 = ((p.1 : ℝ), (p.2 : ℝ)) + δ₁ := by ext <;> dsimp [δ₁] <;> ring
      have hv_eq : v0 = ((q.1 : ℝ), (q.2 : ℝ)) + δ₂ := by ext <;> dsimp [δ₂] <;> ring
      have hsub_eq : u0 - v0 = (((p.1 : ℝ), (p.2 : ℝ)) - ((q.1 : ℝ), (q.2 : ℝ))) + (δ₁ - δ₂) := by
        rw [hu_eq, hv_eq]; abel
      rw [hsub_eq, map_smul, map_add, map_sub, map_sub, ofPair_smul, ofPair_add,
        ofPair_sub, ofPair_sub, a2Vec_eq_ofPair_a2Map, a2Vec_eq_ofPair_a2Map]
    obtain ⟨a, haE, ha_ge⟩ := exists_extreme_inner_ge hXne uθ (a2Vec p) (hS_to_X p hpS)
    obtain ⟨b, hbE, hb_ge⟩ := exists_extreme_inner_ge hXne (-uθ) (a2Vec q) (hS_to_X q hqS)
    have hdiff_le : inner ℝ (a2Vec p - a2Vec q) uθ ≤ inner ℝ (a - b) uθ := by
      rw [inner_sub_left, inner_sub_left]
      have hb' : -inner ℝ (a2Vec q) uθ ≤ -inner ℝ b uθ := by simpa [inner_neg_right] using hb_ge
      linarith
    have hab_le : inner ℝ (a - b) uθ ≤ D * supCos Φ hΦ_ne θ := by
      by_cases hab : a = b
      · subst hab; rw [sub_self, inner_zero_left]
        exact mul_nonneg hD_pos.le (supCos_nonneg hΦ_ne hΦ_sym θ)
      · have hab_pairs : (a, b) ∈ pairs :=
          Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨(hmemEf a).2 haE, (hmemEf b).2 hbE⟩, hab⟩
        have hwΦ : unitDir (a, b) ∈ Φ := Finset.mem_image_of_mem unitDir hab_pairs
        have hnorm_pos : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
        have hnorm_le : ‖a - b‖ ≤ D := by
          rw [← dist_eq_norm]
          exact Metric.dist_le_diam_of_mem X.finite_toSet.isBounded (hEsub haE) (hEsub hbE)
        have hrepr : inner ℝ (a - b) uθ = ‖a - b‖ * inner ℝ (unitDir (a, b)) uθ := by
          dsimp only [unitDir]
          rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hnorm_pos), one_mul]
        have hdir_le : inner ℝ (unitDir (a, b)) uθ ≤ supCos Φ hΦ_ne θ := by
          have : inner ℝ (unitDir (a, b)) uθ =
              (unitDir (a, b)) 0 * Real.cos θ + (unitDir (a, b)) 1 * Real.sin θ := by
            rw [inner_plane_eq]; rfl
          rw [this]
          exact Finset.le_sup' (fun w : Plane => w 0 * Real.cos θ + w 1 * Real.sin θ) hwΦ
        have hsup_nn : 0 ≤ supCos Φ hΦ_ne θ := supCos_nonneg hΦ_ne hΦ_sym θ
        rw [hrepr]
        calc ‖a - b‖ * inner ℝ (unitDir (a, b)) uθ
            ≤ ‖a - b‖ * supCos Φ hΦ_ne θ := mul_le_mul_of_nonneg_left hdir_le hnorm_pos.le
          _ ≤ D * supCos Φ hΦ_ne θ := mul_le_mul_of_nonneg_right hnorm_le hsup_nn
    have herr_le : inner ℝ (ofPair (a2Map δ₁) - ofPair (a2Map δ₂)) uθ ≤ Real.sqrt 3 := by
      have hcs := real_inner_le_norm (ofPair (a2Map δ₁) - ofPair (a2Map δ₂)) uθ
      rw [huθ_norm, mul_one] at hcs
      have htri := norm_sub_le (ofPair (a2Map δ₁)) (ofPair (a2Map δ₂))
      linarith
    rw [hr_inner, hdecomp, real_inner_smul_left, inner_add_left]
    dsimp only [Rfun]
    linarith
  have hvol_le : volume W ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ∫ θ in Ioo (-Real.pi) Real.pi, Rfun θ ^ 2) :=
    volume_le_polar_integral hW_meas hRfun_cont hRfun_nn hW_polar
  have harea_R : (Real.sqrt 3 / 2) * (Xlat.card : ℝ) ≤
      (1 / 2 : ℝ) * ∫ θ in Ioo (-Real.pi) Real.pi, Rfun θ ^ 2 := by
    have hcomb := hW_vol_ge.trans hvol_le
    have hrhs_nn : 0 ≤ (1 / 2 : ℝ) * ∫ θ in Ioo (-Real.pi) Real.pi, Rfun θ ^ 2 :=
      mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun θ _ => sq_nonneg (Rfun θ))
    exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).1 hcomb
  have hc_cont : Continuous (supCos Φ hΦ_ne) := continuous_supCos Φ hΦ_ne
  have hint_c : IntegrableOn (supCos Φ hΦ_ne) (Ioo (-Real.pi) Real.pi) volume :=
    hc_cont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  have hint_c2_int : IntegrableOn (fun θ => (supCos Φ hΦ_ne θ) ^ 2) (Ioo (-Real.pi) Real.pi) volume :=
    (hc_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  have hint_const : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hvol_2pi : ∫ _θ in Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul, mul_one]; ring
  have hint_c1 : ∫ θ in Ioo (-Real.pi) Real.pi, supCos Φ hΦ_ne θ ≤ 2 * Real.pi := by
    rw [← hvol_2pi]
    exact setIntegral_mono_on hint_c hint_const measurableSet_Ioo fun θ _ =>
      supCos_le_one hΦ_ne hΦ_unit θ
  have hint_expand : ∫ θ in Ioo (-Real.pi) Real.pi, Rfun θ ^ 2 =
      (D ^ 2 / 4) * (∫ θ in Ioo (-Real.pi) Real.pi, supCos Φ hΦ_ne θ ^ 2) +
      (D * Real.sqrt 3 / 2) * (∫ θ in Ioo (-Real.pi) Real.pi, supCos Φ hΦ_ne θ) +
      (3 / 4 : ℝ) * (2 * Real.pi) := by
    have hpt : (fun θ => Rfun θ ^ 2) = fun θ =>
        ((D ^ 2 / 4) * supCos Φ hΦ_ne θ ^ 2 + (D * Real.sqrt 3 / 2) * supCos Φ hΦ_ne θ) +
          (3 / 4 : ℝ) * (1 : ℝ) := by
      ext θ; dsimp only [Rfun]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith only [h3]
    have hi1 : IntegrableOn (fun θ => (D ^ 2 / 4) * supCos Φ hΦ_ne θ ^ 2)
        (Ioo (-Real.pi) Real.pi) volume := hint_c2_int.const_mul _
    have hi2 : IntegrableOn (fun θ => (D * Real.sqrt 3 / 2) * supCos Φ hΦ_ne θ)
        (Ioo (-Real.pi) Real.pi) volume := hint_c.const_mul _
    have hi12 : IntegrableOn (fun θ => (D ^ 2 / 4) * supCos Φ hΦ_ne θ ^ 2 +
        (D * Real.sqrt 3 / 2) * supCos Φ hΦ_ne θ) (Ioo (-Real.pi) Real.pi) volume :=
      hi1.add hi2
    have hi3 : IntegrableOn (fun _ : ℝ => (3 / 4 : ℝ) * (1 : ℝ))
        (Ioo (-Real.pi) Real.pi) volume := hint_const.const_mul _
    rw [hpt, integral_add hi12 hi3, integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul, hvol_2pi]
  have hint_c2 := integral_supCos_sq_le hΦ_ne hΦ_unit hΦ_sym
  have hOm1 : (Real.pi / 4) * D ^ 2 ≤ (Real.sqrt 3 / 2) * (n : ℝ) := by
    rw [hD_eq]; exact pi_div_four_mul_minDiam_sq_le n
  have hsplitR : (Xlat.card : ℝ) + (s : ℝ) = (n : ℝ) := by exact_mod_cast hcard_split
  have hdeficit :
      (Real.pi / (72 * (Φ.card : ℝ) ^ 2)) * D ^ 2 ≤
        (Real.sqrt 3 / 2) * (s : ℝ) + (Real.sqrt 3 * Real.pi / 2) * D + 3 * Real.pi / 4 := by
    have hstep : (D ^ 2 / 4) * (∫ θ in Ioo (-Real.pi) Real.pi, supCos Φ hΦ_ne θ ^ 2) +
        (D * Real.sqrt 3 / 2) * (∫ θ in Ioo (-Real.pi) Real.pi, supCos Φ hΦ_ne θ) +
        (3 / 4 : ℝ) * (2 * Real.pi) ≤
        (D ^ 2 / 4) * (2 * Real.pi - Real.pi / (9 * (Φ.card : ℝ) ^ 2)) +
        (D * Real.sqrt 3 / 2) * (2 * Real.pi) + (3 / 4 : ℝ) * (2 * Real.pi) := by
      have hD2 : 0 ≤ D ^ 2 / 4 := by positivity
      have hDs : 0 ≤ D * Real.sqrt 3 / 2 := by positivity
      nlinarith only [hD2, hDs, hint_c2, hint_c1]
    have halg : (1 / 2 : ℝ) * ((D ^ 2 / 4) * (2 * Real.pi - Real.pi / (9 * (Φ.card : ℝ) ^ 2)) +
        (D * Real.sqrt 3 / 2) * (2 * Real.pi) + (3 / 4 : ℝ) * (2 * Real.pi)) =
        (Real.pi / 4) * D ^ 2 - (Real.pi / (72 * (Φ.card : ℝ) ^ 2)) * D ^ 2 +
        (Real.sqrt 3 * Real.pi / 2) * D + 3 * Real.pi / 4 := by ring
    rw [hint_expand] at harea_R
    have harea_split : (Real.sqrt 3 / 2) * (n : ℝ) - (Real.sqrt 3 / 2) * (s : ℝ) =
        (Real.sqrt 3 / 2) * (Xlat.card : ℝ) := by
      rw [← hsplitR]; ring
    linarith only [harea_R, hstep, halg, hOm1, harea_split]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hsqrt3_hi : Real.sqrt 3 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hrhs : (Real.sqrt 3 / 2) * (s : ℝ) + (Real.sqrt 3 * Real.pi / 2) * D + 3 * Real.pi / 4 ≤
      8 * D := by
    have h1 : (Real.sqrt 3 / 2) * (s : ℝ) ≤ D := by
      nlinarith only [hsqrt3_hi, hs_le_D, show (0 : ℝ) ≤ (s : ℝ) from Nat.cast_nonneg s]
    have h2 : (Real.sqrt 3 * Real.pi / 2) * D ≤ 4 * D := by
      have hprod : Real.sqrt 3 * Real.pi ≤ 8 := by
        have := mul_le_mul hsqrt3_hi hpi4.le Real.pi_pos.le (by norm_num)
        linarith
      nlinarith only [hprod, hD_pos]
    have h3 : 3 * Real.pi / 4 ≤ 3 * D := by nlinarith only [hpi4, hD_ge_one]
    linarith
  have hΦ_pos : (0 : ℝ) < (Φ.card : ℝ) ^ 2 := by
    have : (0 : ℝ) < (Φ.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hΦ_ne
    positivity
  have hlhs : D ^ 2 / (24 * (Φ.card : ℝ) ^ 2) ≤ (Real.pi / (72 * (Φ.card : ℝ) ^ 2)) * D ^ 2 := by
    have h1 : (3 : ℝ) / (72 * (Φ.card : ℝ) ^ 2) ≤ Real.pi / (72 * (Φ.card : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right hpi3.le (by positivity)
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg D)
    have heq : (3 : ℝ) / (72 * (Φ.card : ℝ) ^ 2) * D ^ 2 = D ^ 2 / (24 * (Φ.card : ℝ) ^ 2) := by
      ring
    linarith
  have hD2_le : D ^ 2 ≤ 192 * (Φ.card : ℝ) ^ 2 * D := by
    have hcomb : D ^ 2 / (24 * (Φ.card : ℝ) ^ 2) ≤ 8 * D := hlhs.trans (hdeficit.trans hrhs)
    have hmul := (div_le_iff₀ (by positivity : 0 < 24 * (Φ.card : ℝ) ^ 2)).1 hcomb
    linarith
  have hD_le_Φ : D ≤ 192 * (Φ.card : ℝ) ^ 2 := by
    nlinarith only [hD2_le, hD_pos]
  have hΦk : (Φ.card : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hΦ_card
  have hΦk2 : (Φ.card : ℝ) ^ 2 ≤ ((k : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hΦk 2
  nlinarith only [hD_le_Φ, hΦk2]

private lemma a2_defect_extreme_bound {n Ce C₀ : ℕ} {X Ef : Finset Plane}
    (hXmin : IsMinimiser n X) (hn4 : 4 ≤ n) (hfin : h n < ⊤)
    (hEf_eq : (Ef : Set Plane) = (convexHull ℝ (X : Set Plane)).extremePoints ℝ)
    (hD_ge_one : (1 : ℝ) ≤ Metric.diam (X : Set Plane))
    (hs1 : 1 ≤ (X.filter (· ∉ a2Lattice)).card)
    (hCe : ∀ M : ℕ, 0 < M → (EisensteinInt.normFinset M).card ^ 250 ≤ Ce * M)
    (hC₀_1 : 1 ≤ C₀) (hC₀_pow : 2 ^ 250 ≤ C₀) (hC₀_Ce : 12 * Ce ≤ C₀) :
    ∃ M_max : ℕ,
      (Ef.card : ℝ) ≤ 3 * ((X.filter (· ∉ a2Lattice)).card : ℝ) * (M_max : ℝ) ∧
      (M_max : ℝ) ^ 250 ≤ (C₀ : ℝ) * Metric.diam (X : Set Plane) ^ 6 := by
  set D : ℝ := Metric.diam (X : Set Plane)
  have hD_pos : 0 < D := by linarith
  set Xlat : Finset Plane := X.filter (· ∈ a2Lattice)
  set Xdef : Finset Plane := X.filter (· ∉ a2Lattice)
  set s : ℕ := Xdef.card
  set E : Set Plane := (convexHull ℝ (X : Set Plane)).extremePoints ℝ
  have hEsub : E ⊆ (X : Set Plane) := extremePoints_convexHull_subset
  have hmemEf : ∀ z, z ∈ Ef ↔ z ∈ E := fun z => by
    rw [← Finset.mem_coe, hEf_eq]
  have hEf_sub : Ef ⊆ X := fun x hx => hEsub ((hmemEf x).1 hx)
  have hXcol : ¬ Collinear ℝ (X : Set Plane) := not_collinear_of_isMinimiser hn4 hXmin
  have hEf_partner : ∀ x ∈ Ef, ∃ y ∈ X, dist x y = D := by
    intro x hxEf
    have hxE : x ∈ E := (hmemEf x).1 hxEf
    have hxfr : x ∈ frontier (convexHull ℝ (X : Set Plane)) := mem_frontier_of_mem_extremePoints hxE
    exact exists_diam_partner_of_frontier (by omega) hfin hXmin hXcol (hEf_sub hxEf) hxfr
  have hcoord : ∀ x : Plane, x ∈ Xlat → ∃ p : ℤ × ℤ, a2Vec p = x :=
    fun x hx => (Finset.mem_filter.1 hx).2
  choose coord hcoord_eq using hcoord
  set Ef_def : Finset Plane := Ef.filter (· ∉ a2Lattice)
  set Ef_lat_lat : Finset Plane := Ef.filter fun x => x ∈ a2Lattice ∧ ∃ y ∈ Xlat, dist x y = D
  set Ef_lat_def : Finset Plane := Ef.filter fun x => x ∈ a2Lattice ∧ ∃ y ∈ Xdef, dist x y = D
  have hEf_cover : Ef ⊆ Ef_def ∪ (Ef_lat_lat ∪ Ef_lat_def) := by
    intro x hxEf
    by_cases hxa2 : x ∈ a2Lattice
    · obtain ⟨y, hyX, hyd⟩ := hEf_partner x hxEf
      by_cases hya2 : y ∈ a2Lattice
      · exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_filter.2 ⟨hxEf, hxa2, y, Finset.mem_filter.2 ⟨hyX, hya2⟩, hyd⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨hxEf, hxa2, y, Finset.mem_filter.2 ⟨hyX, hya2⟩, hyd⟩))
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hxEf, hxa2⟩)
  have hEf_def_le : Ef_def.card ≤ s := by
    refine Finset.card_le_card fun x hx => ?_
    have h1 := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hEf_sub h1.1, h1.2⟩
  have hD6 : (1 : ℝ) ≤ D ^ 6 := one_le_pow₀ hD_ge_one
  have hCe_le_C₀ : (Ce : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast (by omega : Ce ≤ C₀)
  have h12Ce_le_C₀ : (12 : ℝ) * (Ce : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀_Ce
  have h2pow_le_C₀ : (2 : ℝ) ^ 250 ≤ (C₀ : ℝ) := by exact_mod_cast hC₀_pow
  have hlat_lat_pow : (Ef_lat_lat.card : ℝ) ^ 250 ≤ (C₀ : ℝ) * D ^ 6 := by
    by_cases hne : Ef_lat_lat.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hx₀f := Finset.mem_filter.1 hx₀
      obtain ⟨y₀, hy₀, hxy₀⟩ := hx₀f.2.2
      have hx₀lat : x₀ ∈ Xlat := Finset.mem_filter.2 ⟨hEf_sub hx₀f.1, hx₀f.2.1⟩
      have hdiam_Xlat : Metric.diam (Xlat : Set Plane) = D := by
        refine le_antisymm ?_ ?_
        · exact Metric.diam_mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
            X.finite_toSet.isBounded
        · rw [← hxy₀]; exact Metric.dist_le_diam_of_mem Xlat.finite_toSet.isBounded hx₀lat hy₀
      set p₀ := coord x₀ hx₀lat
      set q₀ := coord y₀ hy₀
      set M : ℕ := EisensteinInt.natNorm ⟨p₀.1 - q₀.1, p₀.2 - q₀.2⟩
      have hM_eq : Metric.diam (Xlat : Set Plane) ^ 2 = (M : ℝ) := by
        rw [hdiam_Xlat, ← hxy₀, ← hcoord_eq x₀ hx₀lat, ← hcoord_eq y₀ hy₀, dist_a2Vec_sq]
      have hM_pos : 0 < M := by
        have : (0 : ℝ) < (M : ℝ) := by rw [← hM_eq, hdiam_Xlat]; positivity
        exact_mod_cast this
      have hsub_dp : Ef_lat_lat ⊆ diamPaired Xlat := by
        intro x hx
        have hxf := Finset.mem_filter.1 hx
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hEf_sub hxf.1, hxf.2.1⟩, ?_⟩
        rw [hdiam_Xlat]; exact hxf.2.2
      have hcard_le : Ef_lat_lat.card ≤ (EisensteinInt.normFinset M).card :=
        (Finset.card_le_card hsub_dp).trans
          (card_diamPaired_le_normFinset (fun x hx => (Finset.mem_filter.1 hx).2) hM_eq)
      have hpow_nat : Ef_lat_lat.card ^ 250 ≤ Ce * M :=
        (Nat.pow_le_pow_left hcard_le 250).trans (hCe M hM_pos)
      have hpow_R : (Ef_lat_lat.card : ℝ) ^ 250 ≤ (Ce : ℝ) * D ^ 2 := by
        have h1 : ((Ef_lat_lat.card ^ 250 : ℕ) : ℝ) ≤ ((Ce * M : ℕ) : ℝ) := by exact_mod_cast hpow_nat
        rw [Nat.cast_pow, Nat.cast_mul, ← hM_eq, hdiam_Xlat] at h1
        exact h1
      have hD2_le_D6 : D ^ 2 ≤ D ^ 6 := by
        have hD4 : (1 : ℝ) ≤ D ^ 4 := one_le_pow₀ hD_ge_one
        have : D ^ 6 = D ^ 2 * D ^ 4 := by ring
        rw [this]; nlinarith only [hD4, sq_nonneg D]
      calc (Ef_lat_lat.card : ℝ) ^ 250
          ≤ (Ce : ℝ) * D ^ 2 := hpow_R
        _ ≤ (Ce : ℝ) * D ^ 6 := mul_le_mul_of_nonneg_left hD2_le_D6 (Nat.cast_nonneg _)
        _ ≤ (C₀ : ℝ) * D ^ 6 := mul_le_mul_of_nonneg_right hCe_le_C₀ (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      simp only [Finset.card_empty, Nat.cast_zero, zero_pow (by decide : 250 ≠ 0)]
      positivity
  let fiber : Plane → Finset Plane := fun y => Xlat.filter fun u => dist u y = D
  have hfiber_pow : ∀ y ∈ Xdef, ((fiber y).card : ℝ) ^ 250 ≤ (C₀ : ℝ) * D ^ 6 := by
    intro y _
    have hXlat_pair : ∀ u ∈ Xlat, ∀ v ∈ Xlat, dist u v ≤ D := fun u hu v hv =>
      Metric.dist_le_diam_of_mem X.finite_toSet.isBounded
        (Finset.mem_filter.1 hu).1 (Finset.mem_filter.1 hv).1
    rcases card_a2_on_sphere_le (fun u hu => (Finset.mem_filter.1 hu).2) hD_pos hXlat_pair
      (y := y) with hle2 | ⟨M', hM'pos, hM'le, hcle⟩
    · have h1 : ((fiber y).card : ℝ) ≤ 2 := by exact_mod_cast hle2
      have h2 : ((fiber y).card : ℝ) ^ 250 ≤ (2 : ℝ) ^ 250 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) h1 250
      calc ((fiber y).card : ℝ) ^ 250
          ≤ (2 : ℝ) ^ 250 := h2
        _ ≤ (C₀ : ℝ) := h2pow_le_C₀
        _ = (C₀ : ℝ) * 1 := (mul_one _).symm
        _ ≤ (C₀ : ℝ) * D ^ 6 := mul_le_mul_of_nonneg_left hD6 (Nat.cast_nonneg _)
    · have hpow_nat : (fiber y).card ^ 250 ≤ Ce * M' :=
        (Nat.pow_le_pow_left hcle 250).trans (hCe M' hM'pos)
      have hpow_R : ((fiber y).card : ℝ) ^ 250 ≤ (Ce : ℝ) * (M' : ℝ) := by exact_mod_cast hpow_nat
      calc ((fiber y).card : ℝ) ^ 250
          ≤ (Ce : ℝ) * (M' : ℝ) := hpow_R
        _ ≤ (Ce : ℝ) * (12 * D ^ 6) := mul_le_mul_of_nonneg_left hM'le (Nat.cast_nonneg _)
        _ = (12 * (Ce : ℝ)) * D ^ 6 := by ring
        _ ≤ (C₀ : ℝ) * D ^ 6 := mul_le_mul_of_nonneg_right h12Ce_le_C₀ (by positivity)
  have hXdef_ne : Xdef.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨y_max, hy_max_mem, hy_max_ge⟩ := Xdef.exists_max_image (fun y => (fiber y).card) hXdef_ne
  set M_max : ℕ := max 1 (max Ef_lat_lat.card (fiber y_max).card)
  have hMmax_1 : 1 ≤ M_max := le_max_left _ _
  have hMmax_ll : Ef_lat_lat.card ≤ M_max := (le_max_left _ _).trans (le_max_right _ _)
  have hMmax_fib : ∀ y ∈ Xdef, (fiber y).card ≤ M_max := fun y hy =>
    (hy_max_ge y hy).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hMmax_pow : (M_max : ℝ) ^ 250 ≤ (C₀ : ℝ) * D ^ 6 := by
    rcases max_choice 1 (max Ef_lat_lat.card (fiber y_max).card) with h1 | h2
    · rw [show M_max = 1 from h1]
      simp only [Nat.cast_one, one_pow]
      have hC1 : (1 : ℝ) ≤ (C₀ : ℝ) := by exact_mod_cast hC₀_1
      nlinarith only [hD6, hC1]
    · rcases max_choice Ef_lat_lat.card (fiber y_max).card with h3 | h4
      · rw [show M_max = Ef_lat_lat.card from h2.trans h3]; exact hlat_lat_pow
      · rw [show M_max = (fiber y_max).card from h2.trans h4]; exact hfiber_pow y_max hy_max_mem
  have hEf_ld_le : Ef_lat_def.card ≤ s * M_max := by
    have hsub : Ef_lat_def ⊆ Xdef.biUnion fiber := by
      intro x hx
      have hxf := Finset.mem_filter.1 hx
      obtain ⟨y, hy, hyd⟩ := hxf.2.2
      exact Finset.mem_biUnion.2 ⟨y, hy, Finset.mem_filter.2
        ⟨Finset.mem_filter.2 ⟨hEf_sub hxf.1, hxf.2.1⟩, hyd⟩⟩
    calc Ef_lat_def.card ≤ (Xdef.biUnion fiber).card := Finset.card_le_card hsub
      _ ≤ ∑ y ∈ Xdef, (fiber y).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ Xdef, M_max := Finset.sum_le_sum fun y hy => hMmax_fib y hy
      _ = s * M_max := by rw [Finset.sum_const, smul_eq_mul]
  have hk_le : (Ef.card : ℝ) ≤ 3 * (s : ℝ) * (M_max : ℝ) := by
    have hk_nat : Ef.card ≤ s + M_max + s * M_max := by
      calc Ef.card ≤ (Ef_def ∪ (Ef_lat_lat ∪ Ef_lat_def)).card := Finset.card_le_card hEf_cover
        _ ≤ Ef_def.card + (Ef_lat_lat ∪ Ef_lat_def).card := Finset.card_union_le _ _
        _ ≤ Ef_def.card + (Ef_lat_lat.card + Ef_lat_def.card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) _
        _ ≤ s + (M_max + s * M_max) := Nat.add_le_add hEf_def_le (Nat.add_le_add hMmax_ll hEf_ld_le)
        _ = s + M_max + s * M_max := by omega
    have h1 : s ≤ s * M_max := Nat.le_mul_of_pos_right s (by omega)
    have h2 : M_max ≤ s * M_max := Nat.le_mul_of_pos_left M_max hs1
    have h3 : Ef.card ≤ 3 * (s * M_max) := by omega
    have h3R : (Ef.card : ℝ) ≤ ((3 * (s * M_max) : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at h3R; linarith
  exact ⟨M_max, hk_le, hMmax_pow⟩

/-- **Quantitative `A₂`-Defect Bridge Theorem (`∀ m ≥ 9`):**
For every integer `m ≥ 9` (in particular `m = 9`), for all sufficiently large `n`, if
`Erdos103.h n < ⊤`, then **every** `n`-point diameter minimiser `A` places strictly more than
`n^{1/m}` points outside **every** isometric copy of the unit triangular lattice `A₂`:
`n < ((A.image f).filter (· ∉ a2Lattice)).card ^ m`. -/
theorem eventually_a2_defect_gt_pow (m : ℕ) (hm : 9 ≤ m) :
    ∀ᶠ n in Filter.atTop,
      h n < ⊤ →
        ∀ A : Finset Plane, IsMinimiser n A → ∀ f : Plane ≃ᵢ Plane,
          n < ((A.image f).filter (· ∉ a2Lattice)).card ^ m := by
  obtain ⟨Ce, hCe1, hCe⟩ := EisensteinInt.exists_card_normFinset_pow_le 250
  -- Opaque constants so kernel/tactics never expand huge numeric powers
  obtain ⟨C₀, hC₀_1, hC₀_pow, hC₀_Ce⟩ : ∃ C₀ : ℕ, 1 ≤ C₀ ∧ 2 ^ 250 ≤ C₀ ∧ 12 * Ce ≤ C₀ :=
    ⟨max (2 ^ 250) (12 * Ce), le_trans (by omega : 1 ≤ 12 * Ce) (le_max_right _ _),
      le_max_left _ _, le_max_right _ _⟩
  obtain ⟨K, hK_pos, hK_eq⟩ : ∃ K : ℝ, 0 < K ∧
      K = (15552 : ℝ) ^ 2250 * (25 : ℝ) ^ 1000 * (C₀ : ℝ) ^ 36 :=
    ⟨_, by positivity, rfl⟩
  set N₀ : ℕ := max 1000 (25 * (Nat.ceil K + 1) ^ 2 + 1)
  filter_upwards [eventually_h_eq_top_of_triangularLattice_minimiser,
    Filter.eventually_ge_atTop N₀] with n hbridge hn hfin A hAmin f
  by_contra hle
  push Not at hle
  set X : Finset Plane := A.image f
  have hXmin : IsMinimiser n X := isMinimiser_image_isometry hAmin f
  have hXcard : X.card = n := hXmin.1.1
  set Xdef : Finset Plane := X.filter (· ∉ a2Lattice)
  set s : ℕ := Xdef.card
  by_cases hs0 : s = 0
  · have hXsub : f '' (A : Set Plane) ⊆ a2Lattice := by
      intro y hy
      have hyX : y ∈ X := by simpa [X, Finset.coe_image] using hy
      by_contra hnot
      have : y ∈ Xdef := Finset.mem_filter.2 ⟨hyX, hnot⟩
      have hpos : 0 < s := Finset.card_pos.2 ⟨y, this⟩
      omega
    exact hfin.ne (hbridge ⟨A, hAmin, f, hXsub⟩)
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
  have hn1000 : 1000 ≤ n := le_trans (le_max_left _ _) hn
  have hn4 : 4 ≤ n := by omega
  have hs9 : s ^ 9 ≤ n := (Nat.pow_le_pow_right hs1 hm).trans hle
  have h2s_le : 2 * s ≤ n := by
    by_contra hgt
    have hs500 : 500 ≤ s := by omega
    have hpow : 500 * s ≤ s ^ 9 := by
      have h1 : s * s ≤ s ^ 9 := by
        rw [← pow_two]; exact Nat.pow_le_pow_right hs1 (by decide)
      nlinarith
    omega
  set D : ℝ := Metric.diam (X : Set Plane)
  have hX_two : ∃ x ∈ X, ∃ y ∈ X, x ≠ y := Finset.one_lt_card.1 (by omega)
  have hD_ge_one : (1 : ℝ) ≤ D := by
    rcases hX_two with ⟨x, hx, y, hy, hxy⟩
    have h1 := (isSeparated'_one_iff_dist (X : Set Plane)).1 hXmin.1.2 hx hy hxy
    exact h1.trans (Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx hy)
  have hD_pos : 0 < D := by linarith
  have hn_le_25D2 : (n : ℝ) ≤ 25 * D ^ 2 := a2_defect_n_le_25D2 hXmin hD_ge_one h2s_le
  have hs9_D2 : (s : ℝ) ^ 9 ≤ 25 * D ^ 2 := by
    have hs9R : (s : ℝ) ^ 9 ≤ (n : ℝ) := by exact_mod_cast hs9
    linarith
  have hD_ge_5 : (5 : ℝ) ≤ D := by
    have hn1000R : (1000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1000
    nlinarith only [hn1000R, hn_le_25D2, hD_pos]
  have hs_le_D : (s : ℝ) ≤ D := by
    by_contra hgt
    push Not at hgt
    have hD9 : D ^ 9 < (s : ℝ) ^ 9 := pow_lt_pow_left₀ hgt hD_pos.le (by decide)
    have hD7 : (25 : ℝ) < D ^ 7 := by
      have h5 : (5 : ℝ) ^ 7 ≤ D ^ 7 := pow_le_pow_left₀ (by norm_num) hD_ge_5 7
      norm_num at h5; linarith
    have h25 : 25 * D ^ 2 < D ^ 9 := by
      have : D ^ 9 = D ^ 7 * D ^ 2 := by ring
      rw [this]; exact mul_lt_mul_of_pos_right hD7 (sq_pos_of_pos hD_pos)
    linarith
  have hEfin : ((convexHull ℝ (X : Set Plane)).extremePoints ℝ).Finite :=
    X.finite_toSet.subset extremePoints_convexHull_subset
  set Ef : Finset Plane := hEfin.toFinset
  have hEf_eq : (Ef : Set Plane) = (convexHull ℝ (X : Set Plane)).extremePoints ℝ :=
    hEfin.coe_toFinset
  have hD_le_192k4 : D ≤ 192 * (Ef.card : ℝ) ^ 4 :=
    a2_defect_polar_bound hXmin hn4 hEf_eq hD_ge_one hs_le_D
  obtain ⟨M_max, hk_le, hMmax_pow⟩ :=
    a2_defect_extreme_bound hXmin hn4 hfin hEf_eq hD_ge_one hs1 hCe hC₀_1 hC₀_pow hC₀_Ce
  have hD_step : D ≤ 15552 * (s : ℝ) ^ 4 * (M_max : ℝ) ^ 4 := by
    have hk4 : (Ef.card : ℝ) ^ 4 ≤ (3 * (s : ℝ) * (M_max : ℝ)) ^ 4 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le 4
    have hmul : 192 * (Ef.card : ℝ) ^ 4 ≤ 192 * (3 * (s : ℝ) * (M_max : ℝ)) ^ 4 :=
      mul_le_mul_of_nonneg_left hk4 (by norm_num)
    have heq : 192 * (3 * (s : ℝ) * (M_max : ℝ)) ^ 4 = 15552 * (s : ℝ) ^ 4 * (M_max : ℝ) ^ 4 := by
      ring
    linarith
  have hD2250 : D ^ 2250 ≤ K * D ^ 2216 := by
    have h1 : D ^ 2250 ≤ (15552 * (s : ℝ) ^ 4 * (M_max : ℝ) ^ 4) ^ 2250 :=
      pow_le_pow_left₀ hD_pos.le hD_step 2250
    have h2 : (15552 * (s : ℝ) ^ 4 * (M_max : ℝ) ^ 4) ^ 2250 =
        (15552 : ℝ) ^ 2250 * ((s : ℝ) ^ 9) ^ 1000 * ((M_max : ℝ) ^ 250) ^ 36 := by
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
    have h3 : ((s : ℝ) ^ 9) ^ 1000 ≤ (25 * D ^ 2) ^ 1000 :=
      pow_le_pow_left₀ (by positivity) hs9_D2 1000
    have h4 : ((M_max : ℝ) ^ 250) ^ 36 ≤ ((C₀ : ℝ) * D ^ 6) ^ 36 :=
      pow_le_pow_left₀ (by positivity) hMmax_pow 36
    have h5 : (15552 : ℝ) ^ 2250 * ((s : ℝ) ^ 9) ^ 1000 * ((M_max : ℝ) ^ 250) ^ 36 ≤
        (15552 : ℝ) ^ 2250 * (25 * D ^ 2) ^ 1000 * ((C₀ : ℝ) * D ^ 6) ^ 36 := by
      gcongr
    have h6 : (15552 : ℝ) ^ 2250 * (25 * D ^ 2) ^ 1000 * ((C₀ : ℝ) * D ^ 6) ^ 36 =
        K * D ^ 2216 := by
      rw [hK_eq, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
      set a1 : ℝ := (15552 : ℝ) ^ 2250
      set a2 : ℝ := (25 : ℝ) ^ 1000
      set a3 : ℝ := (C₀ : ℝ) ^ 36
      have hDpow : D ^ 2000 * D ^ 216 = D ^ 2216 := by rw [← pow_add]
      calc a1 * (a2 * D ^ 2000) * (a3 * D ^ 216)
          = a1 * a2 * a3 * (D ^ 2000 * D ^ 216) := by
              rw [← mul_assoc a1 a2, mul_assoc (a1 * a2) (D ^ 2000),
                mul_left_comm (D ^ 2000) a3, ← mul_assoc (a1 * a2) a3]
        _ = a1 * a2 * a3 * D ^ 2216 := by rw [hDpow]
    exact h1.trans (h2.le.trans (h5.trans h6.le))
  have hD_le_K : D ≤ K := by
    have hD2216_pos : 0 < D ^ 2216 := pow_pos hD_pos 2216
    have hD34 : D ≤ D ^ 34 := by
      have : (1 : ℝ) ≤ D ^ 33 := one_le_pow₀ hD_ge_one
      have heq : D ^ 34 = D * D ^ 33 := by ring
      rw [heq]; nlinarith only [this, hD_pos]
    have hmul : D * D ^ 2216 ≤ K * D ^ 2216 := by
      calc D * D ^ 2216 ≤ D ^ 34 * D ^ 2216 := mul_le_mul_of_nonneg_right hD34 hD2216_pos.le
        _ = D ^ 2250 := by rw [← pow_add]
        _ ≤ K * D ^ 2216 := hD2250
    exact le_of_mul_le_mul_right hmul hD2216_pos
  have hn_gt : 25 * (K + 1) ^ 2 < (n : ℝ) := by
    have h1 : 25 * (Nat.ceil K + 1) ^ 2 + 1 ≤ n := le_trans (le_max_right _ _) hn
    have h2 : K ≤ (Nat.ceil K : ℝ) := Nat.le_ceil K
    have h3 : (25 * (Nat.ceil K + 1) ^ 2 + 1 : ℕ) ≤ n := h1
    have h3R : (25 : ℝ) * ((Nat.ceil K : ℝ) + 1) ^ 2 + 1 ≤ (n : ℝ) := by
      exact_mod_cast h3
    nlinarith only [h2, h3R, hK_pos]
  nlinarith only [hn_le_25D2, hD_le_K, hn_gt, hK_pos, hD_pos]

/-- **General Unit-Separated Planar Lattice Quantitative Defect Theorem (`∀ m ≥ 9`):**
For EVERY unit-separated planar lattice `Λ(v₁, v₂)` and EVERY integer `m ≥ 9`, for all
sufficiently large `n`, if `Erdos103.h n < ⊤`, then every `n`-point diameter minimiser `A`
places strictly more than `n^{1/m}` points outside every isometric copy of `Λ(v₁, v₂)`. -/
theorem eventually_lattice_defect_gt_pow (v₁ v₂ : Plane)
    (hsep : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖)
    (m : ℕ) (hm : 9 ≤ m) :
    ∀ᶠ n in Filter.atTop,
      h n < ⊤ →
        ∀ A : Finset Plane, IsMinimiser n A → ∀ f : Plane ≃ᵢ Plane,
          n < ((A.image f).filter (· ∉ planarLattice v₁ v₂)).card ^ m := by
  have hcov_ge := sqrt_three_div_two_le_covolume v₁ v₂ hsep
  rcases eq_or_lt_of_le hcov_ge with heq | hgt
  · have hcov_eq : covolume v₁ v₂ = Real.sqrt 3 / 2 := heq.symm
    obtain ⟨φ, hφ⟩ := exists_isometry_planarLattice_eq_a2 v₁ v₂ hsep hcov_eq
    filter_upwards [eventually_a2_defect_gt_pow m hm] with n hn hfin A hAmin f
    have h1 := hn hfin A hAmin (f.trans φ)
    have hcard_eq :
        ((A.image (f.trans φ)).filter (· ∉ a2Lattice)).card =
          ((A.image f).filter (· ∉ planarLattice v₁ v₂)).card := by
      have himg : (A.image (f.trans φ)).filter (· ∉ a2Lattice) =
          ((A.image f).filter (· ∉ planarLattice v₁ v₂)).image φ := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, haA, rfl⟩, hza2⟩
          refine ⟨f a, ⟨⟨a, haA, rfl⟩, fun hfmem => hza2 ?_⟩, rfl⟩
          rw [← hφ]; exact Set.mem_image_of_mem φ hfmem
        · rintro ⟨y, ⟨⟨a, haA, rfl⟩, hydef⟩, rfl⟩
          refine ⟨⟨a, haA, rfl⟩, fun hza2 => hydef ?_⟩
          rw [← hφ] at hza2
          rcases hza2 with ⟨w, hw, hweq⟩
          rwa [← φ.injective hweq]
      rw [himg, Finset.card_image_of_injective _ φ.injective]
    rwa [← hcard_eq]
  · set Δ : ℝ := covolume v₁ v₂
    have hΔ_pos : 0 < Δ := lt_of_le_of_lt (by positivity) hgt
    set c : ℝ := (1 - Real.sqrt 3 / (2 * Δ)) / 2
    have hc_pos : 0 < c := by
      have hlt : Real.sqrt 3 / (2 * Δ) < 1 := by
        rw [div_lt_one (by positivity)]; linarith
      dsimp [c]; linarith
    -- For large `n`, `(c * n)^m ≥ (c * n)^9 > n`
    set N₂ : ℕ := max 2 (Nat.ceil (2 / c) ^ 2 + 1)
    filter_upwards [eventually_lattice_defect_linear_of_covolume_gt v₁ v₂ hgt hc_pos,
      Filter.eventually_ge_atTop N₂] with n hlin hn _ A hAmin f
    have hdef_ge : c * (n : ℝ) ≤ (((A.image f).filter (· ∉ planarLattice v₁ v₂)).card : ℝ) := by
      have h1 := hlin A hAmin f
      have heq : 1 - Real.sqrt 3 / (2 * Δ) - c = c := by dsimp [c]; ring
      rwa [heq] at h1
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have hcn_ge2 : (2 : ℝ) ≤ c * (n : ℝ) := by
      have h1 : Nat.ceil (2 / c) ^ 2 + 1 ≤ n := le_trans (le_max_right _ _) hn
      have h2 : 2 / c ≤ (Nat.ceil (2 / c) : ℝ) := Nat.le_ceil _
      have h3 : (Nat.ceil (2 / c) : ℝ) ≤ (Nat.ceil (2 / c) : ℝ) ^ 2 := by
        have hpos : (1 : ℝ) ≤ (Nat.ceil (2 / c) : ℝ) ∨ (Nat.ceil (2 / c) : ℝ) = 0 := by
          have : 0 ≤ Nat.ceil (2 / c) := Nat.zero_le _
          rcases Nat.eq_zero_or_pos (Nat.ceil (2 / c)) with hz | hp
          · right; exact_mod_cast hz
          · left; exact_mod_cast hp
        rcases hpos with hge1 | hz
        · nlinarith only [hge1]
        · rw [hz]; norm_num
      have h4 : (Nat.ceil (2 / c) : ℝ) ^ 2 + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      have h5 : 2 / c ≤ (n : ℝ) := by linarith
      have := mul_le_mul_of_nonneg_left h5 hc_pos.le
      rwa [mul_div_cancel₀ _ (ne_of_gt hc_pos)] at this
    have hcn_sq_gt : (n : ℝ) < (c * (n : ℝ)) ^ 2 := by
      have h1 : (2 : ℝ) / c < (n : ℝ) := by
        have h1' : Nat.ceil (2 / c) ^ 2 + 1 ≤ n := le_trans (le_max_right _ _) hn
        have h2 : 2 / c ≤ (Nat.ceil (2 / c) : ℝ) := Nat.le_ceil _
        have h4 : (Nat.ceil (2 / c) : ℝ) ^ 2 + 1 ≤ (n : ℝ) := by exact_mod_cast h1'
        have h5 : (Nat.ceil (2 / c) : ℝ) ≤ (Nat.ceil (2 / c) : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos (Nat.ceil (2 / c)) with hz | hp
          · rw [hz]; norm_num
          · have : (1 : ℝ) ≤ (Nat.ceil (2 / c) : ℝ) := by exact_mod_cast hp
            nlinarith only [this]
        linarith
      have hc2n : 1 < c ^ 2 * (n : ℝ) := by
        have h1' : Nat.ceil (2 / c) ^ 2 + 1 ≤ n := le_trans (le_max_right _ _) hn
        have h2 : 2 / c ≤ (Nat.ceil (2 / c) : ℝ) := Nat.le_ceil _
        have h4 : (Nat.ceil (2 / c) : ℝ) ^ 2 + 1 ≤ (n : ℝ) := by exact_mod_cast h1'
        have hsq : (2 / c) ^ 2 ≤ (Nat.ceil (2 / c) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h2 2
        have hlt : 4 / c ^ 2 < (n : ℝ) := by
          have : (2 / c) ^ 2 = 4 / c ^ 2 := by rw [div_pow]; norm_num
          linarith
        have := mul_lt_mul_of_pos_left hlt (sq_pos_of_pos hc_pos)
        rw [mul_div_cancel₀ _ (ne_of_gt (sq_pos_of_pos hc_pos))] at this
        linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have := mul_lt_mul_of_pos_right hc2n hn_pos
      nlinarith only [this]
    have hpow2_le : (c * (n : ℝ)) ^ 2 ≤ (c * (n : ℝ)) ^ m :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have hdef_pow : (c * (n : ℝ)) ^ m ≤
        (((A.image f).filter (· ∉ planarLattice v₁ v₂)).card : ℝ) ^ m :=
      pow_le_pow_left₀ (by linarith) hdef_ge m
    have hstrictR : (n : ℝ) < (((A.image f).filter (· ∉ planarLattice v₁ v₂)).card : ℝ) ^ m :=
      lt_of_lt_of_le hcn_sq_gt (hpow2_le.trans hdef_pow)
    exact_mod_cast hstrictR

end Erdos103
