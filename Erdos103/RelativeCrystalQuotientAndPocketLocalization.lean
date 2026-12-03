/-
Copyright (c) 2026 Mingyu Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.BezdekFodor8
public import Erdos103.Plateau
public import Erdos103.PlateauCollapse
public import Erdos103.Tensegrity2
public import Erdos103.K3DomainsAndCrystallinity
public import Erdos103.PocketSwitchMultiplicity
public import Erdos103.HullStabilizerAndCrystalQuotient
import Mathlib.Tactic

/-!
# Relative Shell-Defect Crystal Quotient & Single-Vertex Pocket Localization (`RelativeCrystalQuotientAndPocketLocalization`)

Self-contained `sorry`-free formalization (Cycle 27 Track 27-1A; zero edits to frozen modules,
zero `native_decide`):

1. `card_unitTriangles_sdiff_le_six_mul_sdiff`: Sharp zero-trigonometry bound
   `(unitTriangles D \ unitTriangles B).card ≤ 6 * (D \ B).card` (`∀ B D`, `IsSeparated' 1 D`;
   elementary consequence of the classical planar kissing number `≤ 6`, Thue / Fejes Tóth).
2. `prod_pocket_card_le_twelve_mul_grains_of_shell_defect`: Exact factor-of-1 relative shell-defect
   `12 * g`-fold polycrystalline quotient (`|T₁(B) \ ⋃ T₁(Kⱼ)| + 6 ∑ szᵢ < |T₁(K₀)|`, via the
   classical order-`12` point group `D_6` of `A₂`, Barlow 1883 / Fedorov 1891 / Coxeter 1989),
   removing the unreachable global `2n - 2` triangle floor.
3. `prod_pocket_card_le_twelve_of_shell_defect`: Single-grain (`g = 1`) specialization.
4. `dist_lt_one_of_single_vertex_relocation_of_h_lt_top`: Under `h n < ⊤` (`3 ≤ n`), any point
   `z ∈ diamHull A` `1`-separated from `A.erase p` satisfies `dist z p < 1`.
5. `no_single_vertex_switch_of_five_le_unitDeg_of_h_lt_top`: Under `h n < ⊤` (`3 ≤ n`), no vertex
   `p ∈ A` with `5 ≤ (unitNeighbors A p).card` admits a distinct single-vertex switch in `diamHull A`.

Also exports self-contained `A₂` lattice-basis and centroid helpers (`a2BasisPairs_rcq`,
`linear_maps_e1_e2_to_a2BasisPairs_rcq`, `isometry_fixes_centroid_rcq`,
`isometry_eq_of_linear_and_fixed_rcq`, `image_unitTriangle_mem_rcq`) for one-way reuse by
`Erdos103.RotationalCrystallographicObstructions`.
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

open Erdos103.BezdekFodor8

/-! ### 1. Shared Self-Contained Planar, `A₂`-Lattice, & Quotient Helpers (`rcq`) -/

private lemma plane_ext_rcq {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma inner_plane_rcq (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_plane_rcq (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  have h := real_inner_self_eq_norm_sq u
  rw [inner_plane_rcq] at h
  linarith

/-- Any planar isometry fixing a nonempty finite set `H` setwise fixes its centroid. -/
lemma isometry_fixes_centroid_rcq {H : Finset Plane} (hHne : H.Nonempty)
    {f : Plane ≃ᵢ Plane} (hfH : f '' (H : Set Plane) = (H : Set Plane)) :
    f ((H.card : ℝ)⁻¹ • ∑ x ∈ H, x) = (H.card : ℝ)⁻¹ • ∑ x ∈ H, x := by
  let φ := f.toRealAffineIsometryEquiv
  have hφ_eq : ∀ x : Plane, φ x = φ.linear x + φ 0 := fun x => by
    have h := φ.map_vadd (0 : Plane) x
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h
    exact h
  have hφ_f : ∀ x : Plane, φ x = f x := fun _ => rfl
  have himg : H.image f = H := by
    apply Finset.coe_injective
    simpa [Finset.coe_image] using hfH
  have hsum_img : ∑ x ∈ H, f x = ∑ x ∈ H, x := by
    calc ∑ x ∈ H, f x = ∑ y ∈ H.image f, y :=
          (Finset.sum_image (f := id) (fun x _ y _ h => f.injective h)).symm
      _ = ∑ x ∈ H, x := by rw [himg]
  have hsum_lin : ∑ x ∈ H, f x = φ.linear (∑ x ∈ H, x) + (H.card : ℝ) • φ 0 := by
    calc ∑ x ∈ H, f x = ∑ x ∈ H, (φ.linear x + φ 0) :=
          Finset.sum_congr rfl (fun x _ => by rw [← hφ_f, hφ_eq])
      _ = (∑ x ∈ H, φ.linear x) + ∑ _x ∈ H, φ 0 := Finset.sum_add_distrib
      _ = φ.linear (∑ x ∈ H, x) + (H.card : ℝ) • φ 0 := by
          rw [map_sum, Finset.sum_const, Nat.cast_smul_eq_nsmul]
  have hcard_ne : (H.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hHne).ne'
  rw [← hφ_f, hφ_eq, map_smul]
  have hscale : (H.card : ℝ)⁻¹ • (∑ x ∈ H, x) =
      (H.card : ℝ)⁻¹ • (φ.linear (∑ x ∈ H, x) + (H.card : ℝ) • φ 0) := by
    rw [← hsum_lin, hsum_img]
  rw [smul_add, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul] at hscale
  exact hscale.symm

/-- Two planar isometries sharing a fixed point and identical linear part are equal. -/
lemma isometry_eq_of_linear_and_fixed_rcq {f g : Plane ≃ᵢ Plane} {c₀ : Plane}
    (hf : f c₀ = c₀) (hg : g c₀ = c₀)
    (hlin : f.toRealAffineIsometryEquiv.linearIsometryEquiv =
      g.toRealAffineIsometryEquiv.linearIsometryEquiv) :
    f = g := by
  apply IsometryEquiv.ext
  intro x
  have hfx : f x = f.toRealAffineIsometryEquiv.linearIsometryEquiv (x - c₀) + c₀ := by
    have h := f.toRealAffineIsometryEquiv.map_vadd c₀ (x - c₀)
    simp only [vadd_eq_add, sub_add_cancel] at h
    change f x = f.toRealAffineIsometryEquiv.linearIsometryEquiv (x - c₀) + f c₀ at h
    rw [hf] at h; exact h
  have hgx : g x = g.toRealAffineIsometryEquiv.linearIsometryEquiv (x - c₀) + c₀ := by
    have h := g.toRealAffineIsometryEquiv.map_vadd c₀ (x - c₀)
    simp only [vadd_eq_add, sub_add_cancel] at h
    change g x = g.toRealAffineIsometryEquiv.linearIsometryEquiv (x - c₀) + g c₀ at h
    rw [hg] at h; exact h
  rw [hfx, hgx, hlin]

/-- Exact 6-element set of unit integer lattice coordinates in `A₂`. -/
def a2UnitCoords_rcq : Finset (ℤ × ℤ) :=
  {(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)}

/-- Exact 12-element set of ordered unit-triangle basis coordinate pairs `(q₁, q₂)` in `A₂`. -/
def a2BasisPairs_rcq : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (a2UnitCoords_rcq ×ˢ a2UnitCoords_rcq).filter (fun pq =>
    (pq.1.1 - pq.2.1) ^ 2 + (pq.1.1 - pq.2.1) * (pq.1.2 - pq.2.2) + (pq.1.2 - pq.2.2) ^ 2 = 1)

lemma card_a2BasisPairs_rcq : a2BasisPairs_rcq.card = 12 := by decide

private lemma a2Vec_add_rcq (p q : ℤ × ℤ) :
    a2Vec (p.1 + q.1, p.2 + q.2) = a2Vec p + a2Vec q := by
  apply plane_ext_rcq <;>
    simp only [a2Vec, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add] <;> ring

private lemma a2Vec_sub_rcq (p q : ℤ × ℤ) :
    a2Vec (p.1 - q.1, p.2 - q.2) = a2Vec p - a2Vec q := by
  apply plane_ext_rcq <;>
    simp only [a2Vec, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub] <;> ring

private lemma a2Vec_zsmul_rcq (k : ℤ) (p : ℤ × ℤ) :
    a2Vec (k * p.1, k * p.2) = (k : ℝ) • a2Vec p := by
  apply plane_ext_rcq <;>
    simp only [a2Vec, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_mul] <;> ring

private lemma norm_sq_a2Vec_rcq (p : ℤ × ℤ) :
    ‖a2Vec p‖ ^ 2 = ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : ℤ) : ℝ) := by
  rw [norm_sq_plane_rcq]
  simp only [a2Vec, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  push_cast
  linear_combination ((p.2 : ℝ) ^ 2 / 4) * h3

private lemma det2_a2Vec_rcq (p q : ℤ × ℤ) :
    det2 (a2Vec p) (a2Vec q) = ((p.1 * q.2 - p.2 * q.1 : ℤ) : ℝ) * (Real.sqrt 3 / 2) := by
  simp only [det2, a2Vec, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

private lemma a2Vec_norm_one_mem_a2UnitCoords_rcq {p : ℤ × ℤ} (hn : ‖a2Vec p‖ = 1) :
    p ∈ a2UnitCoords_rcq := by
  have hsqR : ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    rw [← norm_sq_a2Vec_rcq, hn]; norm_num
  have hsq : p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 1 := Int.cast_injective hsqR
  have h4 : (2 * p.1 + p.2) ^ 2 + 3 * p.2 ^ 2 = 4 := by linarith
  have hb_lo : -1 ≤ p.2 := by nlinarith [sq_nonneg (2 * p.1 + p.2)]
  have hb_hi : p.2 ≤ 1 := by nlinarith [sq_nonneg (2 * p.1 + p.2)]
  have ha_lo : -1 ≤ p.1 := by nlinarith [sq_nonneg (p.1 + 2 * p.2), sq_nonneg (p.2)]
  have ha_hi : p.1 ≤ 1 := by nlinarith [sq_nonneg (p.1 + 2 * p.2), sq_nonneg (p.2)]
  rcases p with ⟨a, b⟩
  dsimp only at hb_lo hb_hi ha_lo ha_hi hsq
  interval_cases a <;> interval_cases b <;> simp [a2UnitCoords_rcq] at hsq ⊢

/-- Any planar isometry mapping one unit equilateral triangle in `a2Lattice` into `a2Lattice`
has its linear part uniquely determined by an ordered pair in `a2BasisPairs_rcq` (`card = 12`). -/
lemma linear_maps_e1_e2_to_a2BasisPairs_rcq {h : Plane ≃ᵢ Plane} {τ : Finset Plane}
    (hτ_card : τ.card = 3)
    (hτ_dist : ∀ x ∈ τ, ∀ y ∈ τ, x ≠ y → dist x y = 1)
    (hτ_a2 : (τ : Set Plane) ⊆ a2Lattice)
    (himg_a2 : h '' (τ : Set Plane) ⊆ a2Lattice) :
    ∃ pq ∈ a2BasisPairs_rcq,
      h.toRealAffineIsometryEquiv.linearIsometryEquiv (a2Vec (1, 0)) = a2Vec pq.1 ∧
      h.toRealAffineIsometryEquiv.linearIsometryEquiv (a2Vec (0, 1)) = a2Vec pq.2 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hτeq⟩ := Finset.card_eq_three.1 hτ_card
  have hxτ : x ∈ τ := by rw [hτeq]; simp
  have hyτ : y ∈ τ := by rw [hτeq]; simp
  have hzτ : z ∈ τ := by rw [hτeq]; simp
  obtain ⟨px, hpx⟩ := hτ_a2 hxτ
  obtain ⟨py, hpy⟩ := hτ_a2 hyτ
  obtain ⟨pz, hpz⟩ := hτ_a2 hzτ
  obtain ⟨qx, hqx⟩ := himg_a2 ⟨x, hxτ, rfl⟩
  obtain ⟨qy, hqy⟩ := himg_a2 ⟨y, hyτ, rfl⟩
  obtain ⟨qz, hqz⟩ := himg_a2 ⟨z, hzτ, rfl⟩
  let L := h.toRealAffineIsometryEquiv.linearIsometryEquiv
  have hL_sub : ∀ u v : Plane, L (u - v) = h u - h v := fun u v => by
    have hmap := h.toRealAffineIsometryEquiv.map_vadd v (u - v)
    simp only [vadd_eq_add, sub_add_cancel] at hmap
    change h u = L (u - v) + h v at hmap
    exact eq_sub_of_add_eq hmap.symm
  set p1 : ℤ × ℤ := (py.1 - px.1, py.2 - px.2)
  set p2 : ℤ × ℤ := (pz.1 - px.1, pz.2 - px.2)
  set r1 : ℤ × ℤ := (qy.1 - qx.1, qy.2 - qx.2)
  set r2 : ℤ × ℤ := (qz.1 - qx.1, qz.2 - qx.2)
  have hp1_eq : a2Vec p1 = y - x := by rw [a2Vec_sub_rcq, hpy, hpx]
  have hp2_eq : a2Vec p2 = z - x := by rw [a2Vec_sub_rcq, hpz, hpx]
  have hr1_eq : L (a2Vec p1) = a2Vec r1 := by rw [hp1_eq, hL_sub, a2Vec_sub_rcq, hqy, hqx]
  have hr2_eq : L (a2Vec p2) = a2Vec r2 := by rw [hp2_eq, hL_sub, a2Vec_sub_rcq, hqz, hqx]
  have hn1 : ‖a2Vec p1‖ = 1 := by rw [hp1_eq, ← dist_eq_norm, dist_comm, hτ_dist x hxτ y hyτ hxy]
  have hn2 : ‖a2Vec p2‖ = 1 := by rw [hp2_eq, ← dist_eq_norm, dist_comm, hτ_dist x hxτ z hzτ hxz]
  have hn12 : ‖a2Vec p1 - a2Vec p2‖ = 1 := by
    rw [hp1_eq, hp2_eq, show (y - x) - (z - x) = y - z by abel, ← dist_eq_norm,
      hτ_dist y hyτ z hzτ hyz]
  have hinner12 : inner ℝ (a2Vec p1) (a2Vec p2) = 1 / 2 := by
    have hsub := norm_sub_sq_real (a2Vec p1) (a2Vec p2)
    rw [hn1, hn2, hn12] at hsub
    linarith
  have hlag : inner ℝ (a2Vec p1) (a2Vec p2) ^ 2 + det2 (a2Vec p1) (a2Vec p2) ^ 2 =
      ‖a2Vec p1‖ ^ 2 * ‖a2Vec p2‖ ^ 2 := by
    rw [inner_plane_rcq, norm_sq_plane_rcq, norm_sq_plane_rcq, det2]
    ring
  rw [hinner12, hn1, hn2, det2_a2Vec_rcq] at hlag
  have hΔ_sqR : (((p1.1 * p2.2 - p1.2 * p2.1 : ℤ) : ℝ)) ^ 2 = 1 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hmul : (((p1.1 * p2.2 - p1.2 * p2.1 : ℤ) : ℝ) * (Real.sqrt 3 / 2)) ^ 2 =
        (((p1.1 * p2.2 - p1.2 * p2.1 : ℤ) : ℝ)) ^ 2 * (3 / 4) := by
      linear_combination ((((p1.1 * p2.2 - p1.2 * p2.1 : ℤ) : ℝ)) ^ 2 / 4) * h3
    linarith
  set Δ : ℤ := p1.1 * p2.2 - p1.2 * p2.1
  have hΔ_sq : Δ * Δ = 1 := by
    have hR : ((Δ * Δ : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
      push_cast; nlinarith [hΔ_sqR]
    exact Int.cast_injective hR
  have he1_comb : a2Vec (1, 0) = ((Δ * p2.2 : ℤ) : ℝ) • a2Vec p1 + ((-(Δ * p1.2) : ℤ) : ℝ) • a2Vec p2 := by
    rw [← a2Vec_zsmul_rcq, ← a2Vec_zsmul_rcq, ← a2Vec_add_rcq]
    congr 1; apply Prod.ext
    · change (1 : ℤ) = Δ * p2.2 * p1.1 + -(Δ * p1.2) * p2.1
      have : Δ * p2.2 * p1.1 + -(Δ * p1.2) * p2.1 = Δ * (p1.1 * p2.2 - p1.2 * p2.1) := by ring
      rw [this]; exact hΔ_sq.symm
    · change (0 : ℤ) = Δ * p2.2 * p1.2 + -(Δ * p1.2) * p2.2; ring
  have he2_comb : a2Vec (0, 1) = ((-(Δ * p2.1) : ℤ) : ℝ) • a2Vec p1 + ((Δ * p1.1 : ℤ) : ℝ) • a2Vec p2 := by
    rw [← a2Vec_zsmul_rcq, ← a2Vec_zsmul_rcq, ← a2Vec_add_rcq]
    congr 1; apply Prod.ext
    · change (0 : ℤ) = -(Δ * p2.1) * p1.1 + Δ * p1.1 * p2.1; ring
    · change (1 : ℤ) = -(Δ * p2.1) * p1.2 + Δ * p1.1 * p2.2
      have : -(Δ * p2.1) * p1.2 + Δ * p1.1 * p2.2 = Δ * (p1.1 * p2.2 - p1.2 * p2.1) := by ring
      rw [this]; exact hΔ_sq.symm
  let q1 : ℤ × ℤ := (Δ * p2.2 * r1.1 + -(Δ * p1.2) * r2.1, Δ * p2.2 * r1.2 + -(Δ * p1.2) * r2.2)
  let q2 : ℤ × ℤ := (-(Δ * p2.1) * r1.1 + Δ * p1.1 * r2.1, -(Δ * p2.1) * r1.2 + Δ * p1.1 * r2.2)
  have hLe1 : L (a2Vec (1, 0)) = a2Vec q1 := by
    rw [he1_comb, map_add, map_smul, map_smul, hr1_eq, hr2_eq,
      ← a2Vec_zsmul_rcq, ← a2Vec_zsmul_rcq, ← a2Vec_add_rcq]
  have hLe2 : L (a2Vec (0, 1)) = a2Vec q2 := by
    rw [he2_comb, map_add, map_smul, map_smul, hr1_eq, hr2_eq,
      ← a2Vec_zsmul_rcq, ← a2Vec_zsmul_rcq, ← a2Vec_add_rcq]
  have hq1_norm : ‖a2Vec q1‖ = 1 := by
    rw [← hLe1, L.norm_map]
    have hsq : ‖a2Vec (1, 0)‖ ^ 2 = 1 := by rw [norm_sq_a2Vec_rcq]; norm_num
    nlinarith [norm_nonneg (a2Vec (1, 0))]
  have hq2_norm : ‖a2Vec q2‖ = 1 := by
    rw [← hLe2, L.norm_map]
    have hsq : ‖a2Vec (0, 1)‖ ^ 2 = 1 := by rw [norm_sq_a2Vec_rcq]; norm_num
    nlinarith [norm_nonneg (a2Vec (0, 1))]
  have hq12_norm : ‖a2Vec (q1.1 - q2.1, q1.2 - q2.2)‖ = 1 := by
    rw [a2Vec_sub_rcq, ← hLe1, ← hLe2, ← map_sub, L.norm_map, ← a2Vec_sub_rcq]
    have hsq : ‖a2Vec (1 - 0, 0 - 1)‖ ^ 2 = 1 := by rw [norm_sq_a2Vec_rcq]; norm_num
    nlinarith [norm_nonneg (a2Vec (1 - 0, 0 - 1))]
  have hq12_sq : (q1.1 - q2.1) ^ 2 + (q1.1 - q2.1) * (q1.2 - q2.2) + (q1.2 - q2.2) ^ 2 = 1 := by
    have hR : (((q1.1 - q2.1) ^ 2 + (q1.1 - q2.1) * (q1.2 - q2.2) + (q1.2 - q2.2) ^ 2 : ℤ) : ℝ) =
        ((1 : ℤ) : ℝ) := by
      rw [← norm_sq_a2Vec_rcq (q1.1 - q2.1, q1.2 - q2.2), hq12_norm]; norm_num
    exact Int.cast_injective hR
  refine ⟨(q1, q2), Finset.mem_filter.2 ⟨Finset.mem_product.2
    ⟨a2Vec_norm_one_mem_a2UnitCoords_rcq hq1_norm, a2Vec_norm_one_mem_a2UnitCoords_rcq hq2_norm⟩, hq12_sq⟩,
    hLe1, hLe2⟩

/-- Two linear planar isometries agreeing on the `A₂` basis `(a2Vec (1,0), a2Vec (0,1))` are equal. -/
lemma linearIsometry_eq_of_eq_on_e1_e2_rcq {L₁ L₂ : Plane ≃ₗᵢ[ℝ] Plane}
    (h1 : L₁ (a2Vec (1, 0)) = L₂ (a2Vec (1, 0)))
    (h2 : L₁ (a2Vec (0, 1)) = L₂ (a2Vec (0, 1))) : L₁ = L₂ := by
  ext x
  have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hx : x = (x 0 - x 1 / Real.sqrt 3) • a2Vec (1, 0) + (2 * x 1 / Real.sqrt 3) • a2Vec (0, 1) := by
    apply plane_ext_rcq <;>
      simp only [a2Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero] <;>
      field_simp [h3_ne] <;> ring
  rw [hx, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2]

lemma unitTriangles_mono_rcq {X Y : Finset Plane} (hXY : X ⊆ Y) :
    unitTriangles X ⊆ unitTriangles Y := by
  intro t ht
  have h1 := Finset.mem_powersetCard.1 (Finset.mem_filter.1 ht).1
  exact Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨h1.1.trans hXY, h1.2⟩,
    (Finset.mem_filter.1 ht).2⟩

lemma image_unitTriangle_mem_rcq {C D : Finset Plane} {f : Plane ≃ᵢ Plane}
    (hf : f '' (C : Set Plane) = (D : Set Plane)) {t : Finset Plane} (ht : t ∈ unitTriangles C) :
    t.image f ∈ unitTriangles D := by
  have ht_sub : t ⊆ C := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 ht).1).1
  have ht_card : t.card = 3 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 ht).1).2
  have ht_dist : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → dist x y = 1 := (Finset.mem_filter.1 ht).2
  refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩
  · intro y hy
    rcases Finset.mem_image.1 hy with ⟨x, hxt, rfl⟩
    have hmem : f x ∈ f '' (C : Set Plane) := ⟨x, ht_sub hxt, rfl⟩
    rwa [hf] at hmem
  · rw [Finset.card_image_of_injective _ f.injective, ht_card]
  · intro u hu v hv huv
    rcases Finset.mem_image.1 hu with ⟨x, hxt, rfl⟩
    rcases Finset.mem_image.1 hv with ⟨y, hyt, rfl⟩
    rw [f.dist_eq]
    exact ht_dist x hxt y hyt fun h => huv (congrArg f h)

private lemma not_collinear_extremePts_of_isMinimiser_rcq {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ¬ Collinear ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) := by
  intro hEcol
  apply not_collinear_of_isMinimiser_three hn hA
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hEcol ⊢
  rcases hEcol with ⟨p₀, v, hp₀⟩
  refine ⟨p₀, v, fun x hxA => ?_⟩
  have hx_hull : x ∈ convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) := by
    rw [← BezdekFodor8.convexHull_extremePts A]
    exact subset_convexHull ℝ _ hxA
  have hline_conv : Convex ℝ {y : Plane | ∃ r : ℝ, y = r • v +ᵥ p₀} := by
    intro y₁ hy₁ y₂ hy₂ a b _ _ hab
    rcases hy₁ with ⟨r₁, rfl⟩
    rcases hy₂ with ⟨r₂, rfl⟩
    refine ⟨a * r₁ + b * r₂, ?_⟩
    simp only [vadd_eq_add]
    calc a • (r₁ • v + p₀) + b • (r₂ • v + p₀)
        = (a * r₁ + b * r₂) • v + (a + b) • p₀ := by
            rw [smul_add, smul_add, smul_smul, smul_smul, add_smul, add_smul]; abel
      _ = (a * r₁ + b * r₂) • v + p₀ := by rw [hab, one_smul]
  exact convexHull_min (fun y hy => hp₀ y hy) hline_conv hx_hull

private lemma prod_pocket_card_le_of_class_bound_rcq {n k M : ℕ}
    {A B : Finset Plane} {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F)
    (hbound : ∀ C ∈ (Finset.univ : Finset (∀ i : Fin k, F i)).image (pocketConfig B),
      (((Finset.univ : Finset (∀ i : Fin k, F i)).image (pocketConfig B)).filter
        (fun D => Congruent C D)).card ≤ M) :
    (∏ i : Fin k, ((F i).card : ℕ∞)) ≤ (M : ℕ∞) * h n := by
  classical
  set T : Finset (Finset Plane) :=
    (Finset.univ : Finset (∀ i : Fin k, F i)).image (pocketConfig B)
  have hT_card : T.card = ∏ i : Fin k, (F i).card := by
    rw [Finset.card_image_of_injective _ (pocketConfig_injective hFam), Finset.card_univ,
      Fintype.card_pi]
    refine Finset.prod_congr rfl fun i _ => Fintype.card_coe (F i)
  have hT_prop : ∀ C ∈ T,
      IsMinimiser n C ∧ BezdekFodor8.extremePts C = BezdekFodor8.extremePts A := by
    intro C hC
    rcases Finset.mem_image.1 hC with ⟨c, _, rfl⟩
    exact isMinimiser_and_extremePts_pocketConfig hA hFam c
  let cls : Finset Plane → Finset (Finset Plane) := fun C => T.filter (fun D => Congruent C D)
  let Classes : Finset (Finset (Finset Plane)) := T.image cls
  have hcls_ne : ∀ K ∈ Classes, K.Nonempty := by
    intro K hK
    rcases Finset.mem_image.1 hK with ⟨C, hCT, rfl⟩
    exact ⟨C, Finset.mem_filter.2 ⟨hCT, congruent_refl C⟩⟩
  let rep : Finset (Finset Plane) → Finset Plane := fun K =>
    if hK : K.Nonempty then hK.choose else ∅
  have hrep_mem : ∀ K ∈ Classes, rep K ∈ K := by
    intro K hK
    have hne := hcls_ne K hK
    dsimp only [rep]
    rw [dite_eq_left hne]
    exact hne.choose_spec
  let R : Finset (Finset Plane) := Classes.image rep
  have hR_sub : R ⊆ T := by
    intro C hCR
    rcases Finset.mem_image.1 hCR with ⟨K, hK, rfl⟩
    have hmemK := hrep_mem K hK
    rcases Finset.mem_image.1 hK with ⟨C₀, _, rfl⟩
    exact (Finset.mem_filter.1 hmemK).1
  have hcls_eq_of_cong : ∀ {C₁ C₂ : Finset Plane}, Congruent C₁ C₂ → cls C₁ = cls C₂ := by
    intro C₁ C₂ h12
    ext D
    simp only [cls, Finset.mem_filter]
    exact ⟨fun ⟨hDT, h1D⟩ => ⟨hDT, congruent_trans (congruent_symm h12) h1D⟩,
      fun ⟨hDT, h2D⟩ => ⟨hDT, congruent_trans h12 h2D⟩⟩
  have hR_noncong : ∀ C₁ ∈ R, ∀ C₂ ∈ R, C₁ ≠ C₂ → ¬ Congruent C₁ C₂ := by
    intro C₁ h1 C₂ h2 hne hcong
    rcases Finset.mem_image.1 h1 with ⟨K₁, hK₁, rfl⟩
    rcases Finset.mem_image.1 h2 with ⟨K₂, hK₂, rfl⟩
    have hm₁ := hrep_mem K₁ hK₁
    have hm₂ := hrep_mem K₂ hK₂
    rcases Finset.mem_image.1 hK₁ with ⟨D₁, _, rfl⟩
    rcases Finset.mem_image.1 hK₂ with ⟨D₂, _, rfl⟩
    have hc₁ : Congruent D₁ (rep (cls D₁)) := (Finset.mem_filter.1 hm₁).2
    have hc₂ : Congruent D₂ (rep (cls D₂)) := (Finset.mem_filter.1 hm₂).2
    have hD12 : Congruent D₁ D₂ :=
      congruent_trans (congruent_trans hc₁ hcong) (congruent_symm hc₂)
    exact hne (congrArg rep (hcls_eq_of_cong hD12))
  have hR_le_h : (R.card : ℕ∞) ≤ h n := by
    unfold h
    exact le_iSup₂_of_le R ⟨fun C hCR => (hT_prop C (hR_sub hCR)).1, hR_noncong⟩ le_rfl
  have hT_sub_biUnion : T ⊆ R.biUnion cls := by
    intro D hDT
    have hKmem : cls D ∈ Classes := Finset.mem_image_of_mem cls hDT
    have hrR : rep (cls D) ∈ R := Finset.mem_image_of_mem rep hKmem
    have hr_in : rep (cls D) ∈ cls D := hrep_mem (cls D) hKmem
    have hcong : Congruent D (rep (cls D)) := (Finset.mem_filter.1 hr_in).2
    exact Finset.mem_biUnion.2 ⟨rep (cls D), hrR,
      Finset.mem_filter.2 ⟨hDT, congruent_symm hcong⟩⟩
  have hT_le_nat : T.card ≤ M * R.card := by
    calc T.card
        ≤ (R.biUnion cls).card := Finset.card_le_card hT_sub_biUnion
      _ ≤ ∑ C ∈ R, (cls C).card := Finset.card_biUnion_le
      _ ≤ ∑ _C ∈ R, M := Finset.sum_le_sum fun C hCR => hbound C (hR_sub hCR)
      _ = R.card * M := by rw [Finset.sum_const, smul_eq_mul]
      _ = M * R.card := mul_comm _ _
  have hprod_cast : (∏ i : Fin k, ((F i).card : ℕ∞)) = (T.card : ℕ∞) := by
    rw [hT_card, Nat.cast_prod]
  rw [hprod_cast]
  calc (T.card : ℕ∞)
      ≤ ((M * R.card : ℕ) : ℕ∞) := Nat.cast_le.2 hT_le_nat
    _ = (M : ℕ∞) * (R.card : ℕ∞) := by push_cast; rfl
    _ ≤ (M : ℕ∞) * h n := by gcongr

/-! ### 2. Sharp Relative Unit-Triangle Difference Bound (`|T₁(D) \ T₁(B)| ≤ 6 |D \ B|`) -/

private lemma card_unitTriangles_containing_le_six {D : Finset Plane}
    (hsep : IsSeparated' 1 (D : Set Plane)) (p : Plane) :
    ((unitTriangles D).filter (fun T => p ∈ T)).card ≤ 6 := by
  classical
  set N : Finset Plane := unitNeighbors D p
  have hN_le : N.card ≤ 6 := unitNeighbor_card_le_six hsep
  set P_N : Finset (Plane × Plane) := (N ×ˢ N).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 = 1)
  -- For each `q ∈ N`, at most `2` neighbors `r ∈ N.erase q` have `dist q r = 1` (sign of `⟪r - p, u⊥⟫`).
  have hdeg_le_two : ∀ q ∈ N, ((N.erase q).filter (fun r => dist q r = 1)).card ≤ 2 := by
    intro q hq
    set u : Plane := q - p
    have hu_norm : ‖u‖ = 1 := by
      have hd := (mem_unitNeighbors.1 hq).2.2
      rw [← dist_eq_norm, dist_comm, hd]
    set u_perp : Plane := !₂[-u 1, u 0]
    have hinj : Set.InjOn (fun r : Plane => decide (0 ≤ inner ℝ (r - p) u_perp))
        (((N.erase q).filter (fun r => dist q r = 1) : Finset Plane) : Set Plane) := by
      intro r₁ hr₁ r₂ hr₂ hdec
      have hprop : ∀ r ∈ (N.erase q).filter (fun r => dist q r = 1),
          inner ℝ (r - p) u = 1 / 2 ∧ inner ℝ (r - p) u_perp ^ 2 = 3 / 4 := by
        intro r hr
        have hrN : r ∈ N := (Finset.mem_erase.1 (Finset.mem_filter.1 hr).1).2
        have hdr : dist q r = 1 := (Finset.mem_filter.1 hr).2
        have hr_norm : ‖r - p‖ = 1 := by
          have hd := (mem_unitNeighbors.1 hrN).2.2
          rw [← dist_eq_norm, dist_comm, hd]
        have hsub_norm : ‖(r - p) - u‖ = 1 := by
          rw [show (r - p) - u = r - q by dsimp only [u]; abel, ← dist_eq_norm, dist_comm, hdr]
        have hdot : inner ℝ (r - p) u = 1 / 2 := by
          have h := norm_sub_sq_real (r - p) u
          rw [hr_norm, hu_norm, hsub_norm] at h
          linarith
        have hpyth : inner ℝ (r - p) u ^ 2 + inner ℝ (r - p) u_perp ^ 2 =
            ‖r - p‖ ^ 2 * ‖u‖ ^ 2 := by
          rw [inner_plane_rcq, inner_plane_rcq, norm_sq_plane_rcq, norm_sq_plane_rcq]
          simp only [u_perp, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        rw [hdot, hr_norm, hu_norm] at hpyth
        exact ⟨hdot, by linarith⟩
      rcases hprop r₁ (Finset.mem_coe.1 hr₁) with ⟨hd1, hp1⟩
      rcases hprop r₂ (Finset.mem_coe.1 hr₂) with ⟨hd2, hp2⟩
      have hperp_eq : inner ℝ (r₁ - p) u_perp = inner ℝ (r₂ - p) u_perp := by
        dsimp only at hdec
        by_cases hs1 : 0 ≤ inner ℝ (r₁ - p) u_perp
        · have hs2 : 0 ≤ inner ℝ (r₂ - p) u_perp := by
            have h1 : decide (0 ≤ inner ℝ (r₁ - p) u_perp) = true := decide_eq_true hs1
            rw [h1] at hdec
            exact of_decide_eq_true hdec.symm
          nlinarith only [hp1, hp2, hs1, hs2]
        · have hs2 : ¬ (0 ≤ inner ℝ (r₂ - p) u_perp) := by
            have h1 : decide (0 ≤ inner ℝ (r₁ - p) u_perp) = false := decide_eq_false hs1
            rw [h1] at hdec
            exact of_decide_eq_false hdec.symm
          nlinarith only [hp1, hp2, hs1, hs2]
      have hdiff0 : inner ℝ (r₁ - r₂) u = 0 := by
        rw [show r₁ - r₂ = (r₁ - p) - (r₂ - p) by abel, inner_sub_left, hd1, hd2, sub_self]
      have hdiff1 : inner ℝ (r₁ - r₂) u_perp = 0 := by
        rw [show r₁ - r₂ = (r₁ - p) - (r₂ - p) by abel, inner_sub_left, hperp_eq, sub_self]
      have hnorm0 : ‖r₁ - r₂‖ ^ 2 * ‖u‖ ^ 2 = 0 := by
        have hpyth : inner ℝ (r₁ - r₂) u ^ 2 + inner ℝ (r₁ - r₂) u_perp ^ 2 =
            ‖r₁ - r₂‖ ^ 2 * ‖u‖ ^ 2 := by
          rw [inner_plane_rcq, inner_plane_rcq, norm_sq_plane_rcq, norm_sq_plane_rcq]
          simp only [u_perp, Matrix.cons_val_zero, Matrix.cons_val_one]
          ring
        rw [hdiff0, hdiff1] at hpyth
        linarith
      rw [hu_norm] at hnorm0
      have hnr : ‖r₁ - r₂‖ = 0 := by nlinarith [norm_nonneg (r₁ - r₂)]
      exact sub_eq_zero.1 (norm_eq_zero.1 hnr)
    calc ((N.erase q).filter (fun r => dist q r = 1)).card
        ≤ (Finset.univ : Finset Bool).card :=
          Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
      _ = 2 := by decide
  have hPN_le : P_N.card ≤ 12 := by
    have hbij : P_N.card = (N.sigma (fun q => (N.erase q).filter (fun r => dist q r = 1))).card := by
      refine Finset.card_bij (fun e _ => ⟨e.1, e.2⟩) ?_ ?_ ?_
      · intro ⟨a, b⟩ hab
        rcases Finset.mem_filter.1 hab with ⟨hprod, hne, hd⟩
        rcases Finset.mem_product.1 hprod with ⟨ha, hb⟩
        exact Finset.mem_sigma.2 ⟨ha, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne.symm, hb⟩, hd⟩⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq; cases heq; rfl
      · intro ⟨a, b⟩ hab
        rcases Finset.mem_sigma.1 hab with ⟨ha, hb⟩
        rcases Finset.mem_filter.1 hb with ⟨hber, hd⟩
        rcases Finset.mem_erase.1 hber with ⟨hba, hbN⟩
        exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hbN⟩, hba.symm, hd⟩, rfl⟩
    calc P_N.card
        = ∑ q ∈ N, ((N.erase q).filter (fun r => dist q r = 1)).card := by
            rw [hbij, Finset.card_sigma]
      _ ≤ ∑ _q ∈ N, 2 := Finset.sum_le_sum hdeg_le_two
      _ = 2 * N.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ 12 := by omega
  -- Map each ordered pair `(q, r) ∈ P_N` to the unit triangle `{p, q, r}`; each triangle in
  -- `(unitTriangles D).filter (p ∈ ·)` has fiber of size `2`.
  set S_T : Finset (Finset Plane) := (unitTriangles D).filter (fun T => p ∈ T)
  have hfib2 : ∀ T ∈ S_T, 2 ≤ (P_N.filter (fun e => ({p, e.1, e.2} : Finset Plane) = T)).card := by
    intro T hT
    have hT_ut : T ∈ unitTriangles D := (Finset.mem_filter.1 hT).1
    have hpT : p ∈ T := (Finset.mem_filter.1 hT).2
    have hT_sub : T ⊆ D := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hT_ut).1).1
    have hT_card : T.card = 3 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hT_ut).1).2
    have hT_dist : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → dist x y = 1 := (Finset.mem_filter.1 hT_ut).2
    have her_card : (T.erase p).card = 2 := by rw [Finset.card_erase_of_mem hpT, hT_card]
    obtain ⟨q, r, hqr, her_eq⟩ := Finset.card_eq_two.1 her_card
    have hq_er : q ∈ T.erase p := by rw [her_eq]; simp
    have hr_er : r ∈ T.erase p := by rw [her_eq]; simp
    have hqp : q ≠ p := (Finset.mem_erase.1 hq_er).1
    have hrp : r ≠ p := (Finset.mem_erase.1 hr_er).1
    have hqT : q ∈ T := (Finset.mem_erase.1 hq_er).2
    have hrT : r ∈ T := (Finset.mem_erase.1 hr_er).2
    have hqN : q ∈ N := mem_unitNeighbors.2 ⟨hT_sub hqT, hqp, hT_dist p hpT q hqT hqp.symm⟩
    have hrN : r ∈ N := mem_unitNeighbors.2 ⟨hT_sub hrT, hrp, hT_dist p hpT r hrT hrp.symm⟩
    have hd_qr : dist q r = 1 := hT_dist q hqT r hrT hqr
    have hTeq1 : ({p, q, r} : Finset Plane) = T := by
      rw [← Finset.insert_erase hpT, her_eq]
    have hTeq2 : ({p, r, q} : Finset Plane) = T := by
      rw [← hTeq1]; ext x; simp [or_comm]
    have hmem1 : (q, r) ∈ P_N.filter (fun e => ({p, e.1, e.2} : Finset Plane) = T) :=
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hqN, hrN⟩, hqr, hd_qr⟩, hTeq1⟩
    have hmem2 : (r, q) ∈ P_N.filter (fun e => ({p, e.1, e.2} : Finset Plane) = T) :=
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hrN, hqN⟩, hqr.symm,
        by rwa [dist_comm]⟩, hTeq2⟩
    have hsub2 : ({(q, r), (r, q)} : Finset (Plane × Plane)) ⊆
        P_N.filter (fun e => ({p, e.1, e.2} : Finset Plane) = T) := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact hmem1
      · rw [Finset.mem_singleton.1 hx']; exact hmem2
    have hne_pair : (q, r) ≠ (r, q) := fun h => hqr (Prod.mk.inj h).1
    calc 2 = ({(q, r), (r, q)} : Finset (Plane × Plane)).card := (Finset.card_pair hne_pair).symm
      _ ≤ (P_N.filter (fun e => ({p, e.1, e.2} : Finset Plane) = T)).card :=
          Finset.card_le_card hsub2
  have h2_le : 2 * S_T.card ≤ P_N.card := by
    calc 2 * S_T.card
        = ∑ _T ∈ S_T, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ T ∈ S_T, (P_N.filter (fun e => ({p, e.1, e.2} : Finset Plane) = T)).card :=
          Finset.sum_le_sum hfib2
      _ = (S_T.biUnion (fun T => P_N.filter (fun e => ({p, e.1, e.2} : Finset Plane) = T))).card := by
          symm
          refine Finset.card_biUnion fun T₁ _ T₂ _ hne => Finset.disjoint_left.2 fun e he1 he2 => ?_
          exact hne ((Finset.mem_filter.1 he1).2.symm.trans (Finset.mem_filter.1 he2).2)
      _ ≤ P_N.card := Finset.card_le_card fun e he => by
          rcases Finset.mem_biUnion.1 he with ⟨_, _, hmem⟩
          exact (Finset.mem_filter.1 hmem).1
  omega

/-- **Sharp Relative Unit-Triangle Difference Bound (`∀ B D`, `IsSeparated' 1 D`):**
`(unitTriangles D \ unitTriangles B).card ≤ 6 * (D \ B).card`. -/
theorem card_unitTriangles_sdiff_le_six_mul_sdiff {B D : Finset Plane}
    (hsep : IsSeparated' 1 (D : Set Plane)) :
    (unitTriangles D \ unitTriangles B).card ≤ 6 * (D \ B).card := by
  classical
  have hsub : unitTriangles D \ unitTriangles B ⊆
      (D \ B).biUnion (fun p => (unitTriangles D).filter (fun T => p ∈ T)) := by
    intro T hT
    rcases Finset.mem_sdiff.1 hT with ⟨hTD, hTB⟩
    have hT_sub : T ⊆ D := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hTD).1).1
    have hT_card : T.card = 3 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hTD).1).2
    have hT_dist : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → dist x y = 1 := (Finset.mem_filter.1 hTD).2
    have hex : ∃ p ∈ T, p ∉ B := by
      by_contra hall
      push Not at hall
      apply hTB
      exact Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨hall, hT_card⟩, hT_dist⟩
    rcases hex with ⟨p, hpT, hpB⟩
    exact Finset.mem_biUnion.2 ⟨p, Finset.mem_sdiff.2 ⟨hT_sub hpT, hpB⟩,
      Finset.mem_filter.2 ⟨hTD, hpT⟩⟩
  calc (unitTriangles D \ unitTriangles B).card
      ≤ ((D \ B).biUnion (fun p => (unitTriangles D).filter (fun T => p ∈ T))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ p ∈ D \ B, ((unitTriangles D).filter (fun T => p ∈ T)).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ D \ B, 6 := Finset.sum_le_sum fun p _ => card_unitTriangles_containing_le_six hsep p
    _ = 6 * (D \ B).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### 3. Relative Shell-Defect `12 * g`-Fold Polycrystalline Quotient Theorems -/

/-- **Relative Shell-Defect `12 * g`-Fold Polycrystalline Quotient (`∀ n ≥ 3`, Zero `2n - 2` Floor):**
Whenever the shell `B` satisfies
`(unitTriangles B \ ⋃_{j < g} unitTriangles (K j)).card + 6 * ∑ i, sz i < (unitTriangles K₀).card`,
at most `12 * g` pocket configurations can lie in any single congruence class:
`∏ i, (F i).card ≤ (12 * g) * h n`. -/
theorem prod_pocket_card_le_twelve_mul_grains_of_shell_defect {n k g : ℕ} (hn : 3 ≤ n)
    {A B K₀ : Finset Plane} {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    {K : Fin g → Finset Plane}
    (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F)
    (hK₀_sub : K₀ ⊆ B) (hK₀_a2 : IsTriangularLatticeSubset K₀)
    (hK_sub : ∀ j : Fin g, K j ⊆ B)
    (hK_a2 : ∀ j : Fin g, IsTriangularLatticeSubset (K j))
    (hdefect : (unitTriangles B \ Finset.univ.biUnion (fun j : Fin g => unitTriangles (K j))).card +
        6 * ∑ i : Fin k, sz i < (unitTriangles K₀).card) :
    (∏ i : Fin k, ((F i).card : ℕ∞)) ≤ ((12 * g : ℕ) : ℕ∞) * h n := by
  classical
  have _ := hK_sub
  set E : Finset Plane := BezdekFodor8.extremePts A
  have hcolE : ¬ Collinear ℝ (E : Set Plane) := not_collinear_extremePts_of_isMinimiser_rcq hn hA
  have hEne : E.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.1 hemp] at hcolE
    exact hcolE (by simp [collinear_empty])
  set c_E : Plane := (E.card : ℝ)⁻¹ • ∑ x ∈ E, x
  obtain ⟨φ₀, hφ₀⟩ := hK₀_a2
  let ψ : Fin g → (Plane ≃ᵢ Plane) := fun j => (hK_a2 j).choose
  have hψ : ∀ j : Fin g, (ψ j) '' (K j : Set Plane) ⊆ a2Lattice := fun j => (hK_a2 j).choose_spec
  refine prod_pocket_card_le_of_class_bound_rcq hA hFam fun C hCT => ?_
  set T : Finset (Finset Plane) :=
    (Finset.univ : Finset (∀ i : Fin k, F i)).image (pocketConfig B)
  have hT_prop : ∀ D ∈ T,
      IsMinimiser n D ∧ BezdekFodor8.extremePts D = E ∧ B ⊆ D ∧ (D \ B).card = ∑ i : Fin k, sz i := by
    intro D hD
    rcases Finset.mem_image.1 hD with ⟨c, _, rfl⟩
    have hm := isMinimiser_and_extremePts_pocketConfig hA hFam c
    have hBD : B ⊆ pocketConfig B c := Finset.subset_union_left
    have hDcard : (pocketConfig B c).card = n := hm.1.1.1
    have hBcard : B.card + ∑ i : Fin k, sz i = n := hFam.2.2.2.1.trans hA.1.1
    have hsdiff_card : (pocketConfig B c \ B).card = ∑ i : Fin k, sz i := by
      have h := Finset.card_sdiff_add_card_eq_card hBD
      omega
    exact ⟨hm.1, hm.2, hBD, hsdiff_card⟩
  have hEC : BezdekFodor8.extremePts C = E := (hT_prop C hCT).2.1
  have hBC : B ⊆ C := (hT_prop C hCT).2.2.1
  set clsC : Finset (Finset Plane) := T.filter (fun D => Congruent C D)
  let iso : Finset Plane → Plane ≃ᵢ Plane := fun D =>
    if hCD : Congruent C D then hCD.choose else IsometryEquiv.refl Plane
  have hiso_spec : ∀ D ∈ clsC, (iso D) '' (C : Set Plane) = (D : Set Plane) := by
    intro D hD
    have hCD : Congruent C D := (Finset.mem_filter.1 hD).2
    dsimp only [iso]; rw [dite_eq_left hCD]; exact hCD.choose_spec
  have hiso_fixes_cE : ∀ D ∈ clsC, iso D c_E = c_E := by
    intro D hD
    have hED : BezdekFodor8.extremePts D = E := (hT_prop D (Finset.mem_filter.1 hD).1).2.1
    have himg := image_extremePts_of_isometry_image_eq (hiso_spec D hD)
    rw [hEC, hED] at himg
    exact isometry_fixes_centroid_rcq hEne himg
  set U : Finset (Finset Plane) := Finset.univ.biUnion (fun j : Fin g => unitTriangles (K j))
  let combLin : Fin g → (Plane ≃ᵢ Plane) → (Plane ≃ₗᵢ[ℝ] Plane) := fun j f =>
    (φ₀.symm.toRealAffineIsometryEquiv.linearIsometryEquiv.trans
      f.toRealAffineIsometryEquiv.linearIsometryEquiv).trans
      (ψ j).toRealAffineIsometryEquiv.linearIsometryEquiv
  have hex_code : ∀ D ∈ clsC, ∃ code : Fin g × ((ℤ × ℤ) × (ℤ × ℤ)),
      code ∈ (Finset.univ : Finset (Fin g)) ×ˢ a2BasisPairs_rcq ∧
      combLin code.1 (iso D) (a2Vec (1, 0)) = a2Vec code.2.1 ∧
      combLin code.1 (iso D) (a2Vec (0, 1)) = a2Vec code.2.2 := by
    intro D hD
    have hDT : D ∈ T := (Finset.mem_filter.1 hD).1
    have hDmin : IsMinimiser n D := (hT_prop D hDT).1
    have hBD : B ⊆ D := (hT_prop D hDT).2.2.1
    have hDB_card : (D \ B).card = ∑ i : Fin k, sz i := (hT_prop D hDT).2.2.2
    have hD_sep : IsSeparated' 1 (D : Set Plane) := hDmin.1.2
    set imgT₀ : Finset (Finset Plane) := (unitTriangles K₀).image (Finset.image (iso D))
    have himgT₀_card : imgT₀.card = (unitTriangles K₀).card := by
      refine Finset.card_image_of_injective _ fun t₁ t₂ heq => ?_
      exact Finset.image_injective (iso D).injective heq
    have himgT₀_sub : imgT₀ ⊆ unitTriangles D := by
      intro t' ht'
      rcases Finset.mem_image.1 ht' with ⟨t, ht, rfl⟩
      exact image_unitTriangle_mem_rcq (hiso_spec D hD)
        (unitTriangles_mono_rcq (hK₀_sub.trans hBC) ht)
    -- Relative shell-defect pigeonhole: `(unitTriangles D \ U).card < imgT₀.card` forces `(imgT₀ ∩ U).Nonempty`!
    have hsdiff_sub : unitTriangles D \ U ⊆ (unitTriangles D \ unitTriangles B) ∪ (unitTriangles B \ U) := by
      intro t ht
      rcases Finset.mem_sdiff.1 ht with ⟨htD, htU⟩
      by_cases htB : t ∈ unitTriangles B
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨htB, htU⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨htD, htB⟩)
    have hDU_le : (unitTriangles D \ U).card ≤
        6 * ∑ i : Fin k, sz i + (unitTriangles B \ U).card := by
      calc (unitTriangles D \ U).card
          ≤ ((unitTriangles D \ unitTriangles B) ∪ (unitTriangles B \ U)).card :=
            Finset.card_le_card hsdiff_sub
        _ ≤ (unitTriangles D \ unitTriangles B).card + (unitTriangles B \ U).card :=
            Finset.card_union_le _ _
        _ ≤ 6 * (D \ B).card + (unitTriangles B \ U).card :=
            Nat.add_le_add_right (card_unitTriangles_sdiff_le_six_mul_sdiff hD_sep) _
        _ = 6 * ∑ i : Fin k, sz i + (unitTriangles B \ U).card := by rw [hDB_card]
    have hinter_ne : (imgT₀ ∩ U).Nonempty := by
      by_contra hnot
      have hdisj : Disjoint imgT₀ U := Finset.disjoint_iff_inter_eq_empty.2
        (Finset.not_nonempty_iff_eq_empty.1 hnot)
      have himg_sub_sdiff : imgT₀ ⊆ unitTriangles D \ U := fun t ht =>
        Finset.mem_sdiff.2 ⟨himgT₀_sub ht, Finset.disjoint_left.1 hdisj ht⟩
      have hcard_le := Finset.card_le_card himg_sub_sdiff
      omega
    obtain ⟨t', ht'⟩ := hinter_ne
    rcases Finset.mem_image.1 (Finset.mem_inter.1 ht').1 with ⟨t, htK₀, rfl⟩
    rcases Finset.mem_biUnion.1 (Finset.mem_inter.1 ht').2 with ⟨j, _, htKj⟩
    set h : Plane ≃ᵢ Plane := (φ₀.symm.trans (iso D)).trans (ψ j)
    set τ : Finset Plane := t.image φ₀
    have ht_sub : t ⊆ K₀ := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 htK₀).1).1
    have ht_card : t.card = 3 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 htK₀).1).2
    have ht_dist : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → dist x y = 1 := (Finset.mem_filter.1 htK₀).2
    have hτ_card : τ.card = 3 := by rw [Finset.card_image_of_injective _ φ₀.injective, ht_card]
    have hτ_dist : ∀ u ∈ τ, ∀ v ∈ τ, u ≠ v → dist u v = 1 := by
      intro u hu v hv huv
      rcases Finset.mem_image.1 hu with ⟨x, hxt, rfl⟩
      rcases Finset.mem_image.1 hv with ⟨y, hyt, rfl⟩
      rw [φ₀.dist_eq]
      exact ht_dist x hxt y hyt fun he => huv (congrArg φ₀ he)
    have hτ_a2 : (τ : Set Plane) ⊆ a2Lattice := by
      intro u hu
      rcases Finset.mem_image.1 hu with ⟨x, hxt, rfl⟩
      exact hφ₀ ⟨x, ht_sub hxt, rfl⟩
    have himg_a2 : h '' (τ : Set Plane) ⊆ a2Lattice := by
      intro w hw
      rcases hw with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.1 hu with ⟨x, hxt, rfl⟩
      have hx_img : iso D x ∈ t.image (iso D) := Finset.mem_image_of_mem (iso D) hxt
      have hx_Kj : iso D x ∈ K j :=
        (Finset.mem_powersetCard.1 (Finset.mem_filter.1 htKj).1).1 hx_img
      have hsimp : h (φ₀ x) = ψ j (iso D x) := by
        change ψ j (iso D (φ₀.symm (φ₀ x))) = ψ j (iso D x)
        rw [φ₀.symm_apply_apply]
      rw [hsimp]
      exact hψ j ⟨iso D x, hx_Kj, rfl⟩
    obtain ⟨pq, hpq, h1, h2⟩ := linear_maps_e1_e2_to_a2BasisPairs_rcq hτ_card hτ_dist hτ_a2 himg_a2
    have hlin_comp : ∀ v : Plane, h.toRealAffineIsometryEquiv.linearIsometryEquiv v =
        combLin j (iso D) v := by
      intro v
      have hlin_sub : ∀ (f : Plane ≃ᵢ Plane) (u : Plane),
          f.toRealAffineIsometryEquiv.linearIsometryEquiv u = f u - f 0 := fun f u => by
        have hm := f.toRealAffineIsometryEquiv.map_vadd (0 : Plane) u
        simp only [vadd_eq_add, add_zero] at hm
        change f u = f.toRealAffineIsometryEquiv.linearIsometryEquiv u + f 0 at hm
        exact eq_sub_of_add_eq hm.symm
      have hlin_diff : ∀ (f : Plane ≃ᵢ Plane) (a b : Plane),
          f.toRealAffineIsometryEquiv.linearIsometryEquiv (a - b) = f a - f b := fun f a b => by
        rw [map_sub, hlin_sub, hlin_sub]; abel
      dsimp only [combLin, LinearIsometryEquiv.trans_apply]
      rw [hlin_sub h v, hlin_sub φ₀.symm v, hlin_diff (iso D), hlin_diff (ψ j)]
      rfl
    refine ⟨(j, pq), Finset.mem_product.2 ⟨Finset.mem_univ j, hpq⟩, ?_, ?_⟩
    · rwa [← hlin_comp]
    · rwa [← hlin_comp]
  by_cases hcls_ne : clsC.Nonempty
  · obtain ⟨D₀, hD₀⟩ := hcls_ne
    obtain ⟨code₀, _, _, _⟩ := hex_code D₀ hD₀
    let encode : Finset Plane → Fin g × ((ℤ × ℤ) × (ℤ × ℤ)) := fun D =>
      if hD : D ∈ clsC then (hex_code D hD).choose else code₀
    have henc_spec : ∀ D ∈ clsC,
        encode D ∈ (Finset.univ : Finset (Fin g)) ×ˢ a2BasisPairs_rcq ∧
        combLin (encode D).1 (iso D) (a2Vec (1, 0)) = a2Vec (encode D).2.1 ∧
        combLin (encode D).1 (iso D) (a2Vec (0, 1)) = a2Vec (encode D).2.2 := by
      intro D hD
      dsimp only [encode]
      rw [dite_eq_left hD]
      exact (hex_code D hD).choose_spec
    have henc_inj : Set.InjOn encode (clsC : Set (Finset Plane)) := by
      intro D₁ hD₁ D₂ hD₂ heq
      obtain ⟨_, h1a, h1b⟩ := henc_spec D₁ (Finset.mem_coe.1 hD₁)
      obtain ⟨_, h2a, h2b⟩ := henc_spec D₂ (Finset.mem_coe.1 hD₂)
      rw [heq] at h1a h1b
      set j := (encode D₂).1
      have hL_eq : combLin j (iso D₁) = combLin j (iso D₂) :=
        linearIsometry_eq_of_eq_on_e1_e2_rcq (h1a.trans h2a.symm) (h1b.trans h2b.symm)
      have hiso_lin_eq : (iso D₁).toRealAffineIsometryEquiv.linearIsometryEquiv =
          (iso D₂).toRealAffineIsometryEquiv.linearIsometryEquiv := by
        apply LinearIsometryEquiv.ext
        intro v
        have hcomp := congrArg (fun (L : Plane ≃ₗᵢ[ℝ] Plane) =>
          L (φ₀.toRealAffineIsometryEquiv.linearIsometryEquiv v)) hL_eq
        dsimp only [combLin, LinearIsometryEquiv.trans_apply] at hcomp
        have hφ_inv : φ₀.symm.toRealAffineIsometryEquiv.linearIsometryEquiv
            (φ₀.toRealAffineIsometryEquiv.linearIsometryEquiv v) = v := by
          have hlin_sub : ∀ (f : Plane ≃ᵢ Plane) (u : Plane),
              f.toRealAffineIsometryEquiv.linearIsometryEquiv u = f u - f 0 := fun f u => by
            have hm := f.toRealAffineIsometryEquiv.map_vadd (0 : Plane) u
            simp only [vadd_eq_add, add_zero] at hm
            change f u = f.toRealAffineIsometryEquiv.linearIsometryEquiv u + f 0 at hm
            exact eq_sub_of_add_eq hm.symm
          have hlin_diff : ∀ (f : Plane ≃ᵢ Plane) (a b : Plane),
              f.toRealAffineIsometryEquiv.linearIsometryEquiv (a - b) = f a - f b := fun f a b => by
            rw [map_sub, hlin_sub, hlin_sub]; abel
          rw [hlin_sub φ₀ v, hlin_diff φ₀.symm, φ₀.symm_apply_apply, φ₀.symm_apply_apply, sub_zero]
        rw [hφ_inv] at hcomp
        exact (ψ j).toRealAffineIsometryEquiv.linearIsometryEquiv.injective hcomp
      have hiso_eq : iso D₁ = iso D₂ :=
        isometry_eq_of_linear_and_fixed_rcq
          (hiso_fixes_cE D₁ (Finset.mem_coe.1 hD₁))
          (hiso_fixes_cE D₂ (Finset.mem_coe.1 hD₂))
          hiso_lin_eq
      have h1 := hiso_spec D₁ (Finset.mem_coe.1 hD₁)
      have h2 := hiso_spec D₂ (Finset.mem_coe.1 hD₂)
      rw [hiso_eq] at h1
      exact Finset.coe_injective (h1.symm.trans h2)
    calc clsC.card
        = (clsC.image encode).card := (Finset.card_image_of_injOn henc_inj).symm
      _ ≤ ((Finset.univ : Finset (Fin g)) ×ˢ a2BasisPairs_rcq).card :=
          Finset.card_le_card fun z hz => by
            rcases Finset.mem_image.1 hz with ⟨D, hD, rfl⟩
            exact (henc_spec D hD).1
      _ = g * 12 := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_a2BasisPairs_rcq]
      _ = 12 * g := mul_comm g 12
  · rw [Finset.not_nonempty_iff_eq_empty.1 hcls_ne, Finset.card_empty]
    omega

/-- **Single-Grain Relative Shell-Defect Quotient (`g = 1`):**
Whenever `(unitTriangles B \ unitTriangles K₀).card + 6 * ∑ i, sz i < (unitTriangles K₀).card`,
`∏ i, (F i).card ≤ 12 * h n`. -/
theorem prod_pocket_card_le_twelve_of_shell_defect {n k : ℕ} (hn : 3 ≤ n)
    {A B K₀ : Finset Plane} {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F)
    (hK₀_sub : K₀ ⊆ B) (hK₀_a2 : IsTriangularLatticeSubset K₀)
    (hdefect : (unitTriangles B \ unitTriangles K₀).card +
        6 * ∑ i : Fin k, sz i < (unitTriangles K₀).card) :
    (∏ i : Fin k, ((F i).card : ℕ∞)) ≤ (12 : ℕ∞) * h n := by
  have huniv : (Finset.univ.biUnion (fun _ : Fin 1 => unitTriangles K₀)) = unitTriangles K₀ := by
    ext t; simp
  have hdef1 : (unitTriangles B \ Finset.univ.biUnion (fun _ : Fin 1 => unitTriangles K₀)).card +
      6 * ∑ i : Fin k, sz i < (unitTriangles K₀).card := by
    rwa [huniv]
  simpa using prod_pocket_card_le_twelve_mul_grains_of_shell_defect (g := 1) hn hA hFam
    hK₀_sub hK₀_a2 (fun _ => hK₀_sub) (fun _ => hK₀_a2) hdef1

/-! ### 4. Single-Vertex Pocket Localization & Tight Degree-`≥ 5` Switch Obstruction -/

/-- **Single-Vertex Relocation Distance Bound (`dist z p < 1`, `∀ n ≥ 3`, `h n < ⊤`):**
Under `h n < ⊤`, any point `z ∈ diamHull A` `1`-separated from `A.erase p` must lie strictly inside
the open unit disk around `p`. -/
theorem dist_lt_one_of_single_vertex_relocation_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
    (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p z : Plane} (_hp : p ∈ A) (hz : z ∈ diamHull A)
    (hsep_z : ∀ q ∈ A.erase p, (1 : ℝ) ≤ dist z q) :
    dist z p < 1 := by
  have hsat := isUnitSaturated_of_isMinimiser_of_h_lt_top hn hh hA
  obtain ⟨q, hqA, hq_lt⟩ := hsat z hz
  by_cases hqp : q = p
  · rwa [hqp] at hq_lt
  · have hge := hsep_z q (Finset.mem_erase.2 ⟨hqp, hqA⟩)
    linarith

private lemma frame_ortho_rcq {u : Plane} (hu : ‖u‖ = 1) (v w : Plane) :
    let e₂ : Plane := !₂[-u 1, u 0]
    inner ℝ v u ^ 2 + inner ℝ v e₂ ^ 2 = ‖v‖ ^ 2 ∧
    inner ℝ v w = inner ℝ v u * inner ℝ w u + inner ℝ v e₂ * inner ℝ w e₂ := by
  intro e₂
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_plane_rcq, hu]; norm_num
  constructor
  · rw [inner_plane_rcq, inner_plane_rcq, norm_sq_plane_rcq]
    simp only [e₂, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (v 0 ^ 2 + v 1 ^ 2) * hu2
  · rw [inner_plane_rcq, inner_plane_rcq, inner_plane_rcq, inner_plane_rcq, inner_plane_rcq]
    simp only [e₂, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination -(v 0 * w 0 + v 1 * w 1) * hu2

private lemma inner_unitNeighbors_le_half_rcq {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p q₁ q₂ : Plane}
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p) (hne : q₁ ≠ q₂) :
    inner ℝ (q₁ - p) (q₂ - p) ≤ 1 / 2 := by
  have h1 : ‖q₁ - p‖ = 1 := by rw [← dist_eq_norm, dist_comm, (mem_unitNeighbors.1 hq₁).2.2]
  have h2 : ‖q₂ - p‖ = 1 := by rw [← dist_eq_norm, dist_comm, (mem_unitNeighbors.1 hq₂).2.2]
  have hd : 1 ≤ dist q₁ q₂ :=
    (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep
      (mem_unitNeighbors.1 hq₁).1 (mem_unitNeighbors.1 hq₂).1 hne
  have hsub : 1 ≤ ‖(q₁ - p) - (q₂ - p)‖ ^ 2 := by
    rw [show (q₁ - p) - (q₂ - p) = q₁ - q₂ by abel, ← dist_eq_norm]
    nlinarith [hd]
  have hsq := norm_sub_sq_real (q₁ - p) (q₂ - p)
  rw [h1, h2] at hsq
  linarith

private lemma s_lower_dot_gt_half_rcq {u₁ v₁ u₂ v₂ : ℝ}
    (h1 : u₁ ^ 2 + v₁ ^ 2 = 1) (h2 : u₂ ^ 2 + v₂ ^ 2 = 1)
    (hu₁ : 1 / 2 < u₁) (hv₁ : 0 ≤ v₁) (hu₂ : 1 / 2 < u₂) (hv₂ : 0 ≤ v₂) :
    1 / 2 < u₁ * u₂ + v₁ * v₂ := by
  by_cases hprod : 1 / 2 < u₁ * u₂
  · nlinarith only [hprod, hv₁, hv₂]
  · push Not at hprod
    have hu₁_le : u₁ ≤ 1 := by nlinarith only [h1, sq_nonneg v₁]
    have hu₂_le : u₂ ≤ 1 := by nlinarith only [h2, sq_nonneg v₂]
    have hu₁_lt : u₁ < 1 := lt_of_le_of_ne hu₁_le fun heq => by rw [heq, one_mul] at hprod; linarith
    have hu₂_lt : u₂ < 1 := lt_of_le_of_ne hu₂_le fun heq => by rw [heq, mul_one] at hprod; linarith
    have hident : 3 / 4 - u₁ ^ 2 - u₂ ^ 2 + u₁ * u₂ =
        (1 - u₁) * (u₁ - 1 / 2) + (1 - u₂) * (u₂ - 1 / 2) +
        (3 / 2) * (1 - u₁) * (1 - u₂) + (1 / 2) * (1 / 2 - u₁ * u₂) := by ring
    have hpos : 0 < 3 / 4 - u₁ ^ 2 - u₂ ^ 2 + u₁ * u₂ := by
      rw [hident]
      have t1 : 0 < (1 - u₁) * (u₁ - 1 / 2) := mul_pos (by linarith) (by linarith)
      have t2 : 0 < (1 - u₂) * (u₂ - 1 / 2) := mul_pos (by linarith) (by linarith)
      have t3 : 0 < (3 / 2) * (1 - u₁) * (1 - u₂) := by nlinarith only [hu₁_lt, hu₂_lt]
      have t4 : 0 ≤ (1 / 2) * (1 / 2 - u₁ * u₂) := by linarith
      linarith
    have hvsq : (1 / 2 - u₁ * u₂) ^ 2 < (v₁ * v₂) ^ 2 := by
      have hveq : (v₁ * v₂) ^ 2 - (1 / 2 - u₁ * u₂) ^ 2 = 3 / 4 - u₁ ^ 2 - u₂ ^ 2 + u₁ * u₂ := by
        have hv1sq : v₁ ^ 2 = 1 - u₁ ^ 2 := by linarith
        have hv2sq : v₂ ^ 2 = 1 - u₂ ^ 2 := by linarith
        calc (v₁ * v₂) ^ 2 - (1 / 2 - u₁ * u₂) ^ 2
            = v₁ ^ 2 * v₂ ^ 2 - (1 / 2 - u₁ * u₂) ^ 2 := by ring
          _ = (1 - u₁ ^ 2) * (1 - u₂ ^ 2) - (1 / 2 - u₁ * u₂) ^ 2 := by rw [hv1sq, hv2sq]
          _ = 3 / 4 - u₁ ^ 2 - u₂ ^ 2 + u₁ * u₂ := by ring
      linarith
    have hnn_lhs : 0 ≤ 1 / 2 - u₁ * u₂ := by linarith
    have hnn_rhs : 0 ≤ v₁ * v₂ := mul_nonneg hv₁ hv₂
    nlinarith only [hvsq, hnn_lhs, hnn_rhs]

private noncomputable def bucket3Upper_rcq (x : ℝ) : Fin 3 :=
  if 1 / 2 < x then 0 else if -1 / 2 < x then 1 else 2

private lemma bucket3Upper_dot_gt_half_rcq {x₁ y₁ x₂ y₂ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = 1) (h2 : x₂ ^ 2 + y₂ ^ 2 = 1)
    (hu₁ : 0 < y₁ ∨ (y₁ = 0 ∧ 0 < x₁)) (hu₂ : 0 < y₂ ∨ (y₂ = 0 ∧ 0 < x₂))
    (hb : bucket3Upper_rcq x₁ = bucket3Upper_rcq x₂) :
    1 / 2 < x₁ * x₂ + y₁ * y₂ := by
  have hs_pos : 0 < Real.sqrt 3 / 2 := by positivity
  have hs_sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set s : ℝ := Real.sqrt 3 / 2
  have hy1_nn : 0 ≤ y₁ := by rcases hu₁ with h | ⟨h, _⟩ <;> linarith
  have hy2_nn : 0 ≤ y₂ := by rcases hu₂ with h | ⟨h, _⟩ <;> linarith
  unfold bucket3Upper_rcq at hb
  by_cases h1a : 1 / 2 < x₁ <;> by_cases h2a : 1 / 2 < x₂
  · exact s_lower_dot_gt_half_rcq h1 h2 h1a hy1_nn h2a hy2_nn
  · rw [ite_eq_left h1a, ite_eq_right h2a] at hb
    split_ifs at hb <;> exact absurd (congrArg Fin.val hb) (by decide)
  · rw [ite_eq_right h1a, ite_eq_left h2a] at hb
    split_ifs at hb <;> exact absurd (congrArg Fin.val hb) (by decide)
  · rw [ite_eq_right h1a, ite_eq_right h2a] at hb
    push Not at h1a h2a
    by_cases h1b : -1 / 2 < x₁ <;> by_cases h2b : -1 / 2 < x₂
    · have hrot : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → (0 < y ∨ (y = 0 ∧ 0 < x)) →
          -1 / 2 < x → x ≤ 1 / 2 →
          ((1 / 2) * x + s * y) ^ 2 + (-s * x + (1 / 2) * y) ^ 2 = 1 ∧
          1 / 2 < (1 / 2) * x + s * y ∧ 0 ≤ -s * x + (1 / 2) * y := by
        intro x y hxy hup hlo hhi
        have hy_pos : 0 < y := by
          rcases hup with h | ⟨hy0, _⟩
          · exact h
          · rw [hy0] at hxy; nlinarith only [hxy, hlo, hhi]
        have hnorm' : ((1 / 2) * x + s * y) ^ 2 + (-s * x + (1 / 2) * y) ^ 2 = 1 := by
          linear_combination (x ^ 2 + y ^ 2) * hs_sq + hxy
        have hu_gt : 1 / 2 < (1 / 2) * x + s * y := by
          have hsq : (1 - x) ^ 2 < (2 * s * y) ^ 2 := by
            have hident : (2 * s * y) ^ 2 - (1 - x) ^ 2 = 2 * (1 - x) * (1 + 2 * x) := by
              linear_combination 4 * y ^ 2 * hs_sq + 3 * hxy
            have hpos : 0 < 2 * (1 - x) * (1 + 2 * x) := by nlinarith only [hlo, hhi]
            linarith
          have h1x : 0 ≤ 1 - x := by linarith
          have hsy : 0 ≤ 2 * s * y := by nlinarith only [hs_pos, hy_pos]
          nlinarith only [hsq, h1x, hsy]
        have hv_nn : 0 ≤ -s * x + (1 / 2) * y := by
          by_cases hx0 : x ≤ 0
          · nlinarith only [hs_pos, hy_pos, hx0]
          · push Not at hx0
            have hsq : (s * x) ^ 2 ≤ ((1 / 2) * y) ^ 2 := by
              have hident : ((1 / 2) * y) ^ 2 - (s * x) ^ 2 = 1 / 4 - x ^ 2 := by
                linear_combination -x ^ 2 * hs_sq + (1 / 4) * hxy
              nlinarith only [hident, hx0, hhi]
            nlinarith only [hsq, hs_pos, hy_pos, hx0]
        exact ⟨hnorm', hu_gt, hv_nn⟩
      rcases hrot x₁ y₁ h1 hu₁ h1b h1a with ⟨hn1, hu1', hv1'⟩
      rcases hrot x₂ y₂ h2 hu₂ h2b h2a with ⟨hn2, hu2', hv2'⟩
      have hdot := s_lower_dot_gt_half_rcq hn1 hn2 hu1' hv1' hu2' hv2'
      have heq : ((1 / 2) * x₁ + s * y₁) * ((1 / 2) * x₂ + s * y₂) +
          (-s * x₁ + (1 / 2) * y₁) * (-s * x₂ + (1 / 2) * y₂) = x₁ * x₂ + y₁ * y₂ := by
        linear_combination (x₁ * x₂ + y₁ * y₂) * hs_sq
      linarith
    · rw [ite_eq_left h1b, ite_eq_right h2b] at hb
      exact absurd (congrArg Fin.val hb) (by decide)
    · rw [ite_eq_right h1b, ite_eq_left h2b] at hb
      exact absurd (congrArg Fin.val hb) (by decide)
    · push Not at h1b h2b
      have hrot : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → (0 < y ∨ (y = 0 ∧ 0 < x)) →
          x ≤ -1 / 2 →
          ((-1 / 2) * x + s * y) ^ 2 + (-s * x - (1 / 2) * y) ^ 2 = 1 ∧
          1 / 2 < (-1 / 2) * x + s * y ∧ 0 ≤ -s * x - (1 / 2) * y := by
        intro x y hxy hup hhi
        have hy_pos : 0 < y := by
          rcases hup with h | ⟨_, hxpos⟩
          · exact h
          · linarith
        have hx_gt : -1 < x := by nlinarith only [hxy, hy_pos]
        have hnorm' : ((-1 / 2) * x + s * y) ^ 2 + (-s * x - (1 / 2) * y) ^ 2 = 1 := by
          linear_combination (x ^ 2 + y ^ 2) * hs_sq + hxy
        have hu_gt : 1 / 2 < (-1 / 2) * x + s * y := by
          have hsq : (1 + x) ^ 2 < (2 * s * y) ^ 2 := by
            have hident : (2 * s * y) ^ 2 - (1 + x) ^ 2 = 2 * (1 + x) * (1 - 2 * x) := by
              linear_combination 4 * y ^ 2 * hs_sq + 3 * hxy
            have hpos : 0 < 2 * (1 + x) * (1 - 2 * x) := by nlinarith only [hx_gt, hhi]
            linarith
          have h1x : 0 ≤ 1 + x := by linarith
          have hsy : 0 ≤ 2 * s * y := by nlinarith only [hs_pos, hy_pos]
          nlinarith only [hsq, h1x, hsy]
        have hv_nn : 0 ≤ -s * x - (1 / 2) * y := by
          have hsq : ((1 / 2) * y) ^ 2 ≤ (-s * x) ^ 2 := by
            have hident : (-s * x) ^ 2 - ((1 / 2) * y) ^ 2 = x ^ 2 - 1 / 4 := by
              linear_combination x ^ 2 * hs_sq - (1 / 4) * hxy
            nlinarith only [hident, hhi]
          have hnx : 0 ≤ -s * x := by nlinarith only [hs_pos, hhi]
          nlinarith only [hsq, hnx, hy_pos]
        exact ⟨hnorm', hu_gt, hv_nn⟩
      rcases hrot x₁ y₁ h1 hu₁ h1b with ⟨hn1, hu1', hv1'⟩
      rcases hrot x₂ y₂ h2 hu₂ h2b with ⟨hn2, hu2', hv2'⟩
      have hdot := s_lower_dot_gt_half_rcq hn1 hn2 hu1' hv1' hu2' hv2'
      have heq : ((-1 / 2) * x₁ + s * y₁) * ((-1 / 2) * x₂ + s * y₂) +
          (-s * x₁ - (1 / 2) * y₁) * (-s * x₂ - (1 / 2) * y₂) = x₁ * x₂ + y₁ * y₂ := by
        linear_combination (x₁ * x₂ + y₁ * y₂) * hs_sq
      linarith

private lemma exists_unitNeighbor_inner_ge_half_rcq {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p u : Plane} (hu : ‖u‖ = 1)
    (hdeg : 5 ≤ (unitNeighbors A p).card) :
    ∃ q ∈ unitNeighbors A p, 1 / 2 ≤ inner ℝ (q - p) u := by
  classical
  by_contra hnone
  push Not at hnone
  set e₂ : Plane := !₂[-u 1, u 0]
  let buck : Plane → Fin 4 := fun q =>
    if 0 < inner ℝ (q - p) e₂ then
      if -1 / 2 < inner ℝ (q - p) u then 0 else 1
    else
      if 1 / 2 < -inner ℝ (q - p) u then 2 else 3
  have hinj : Set.InjOn buck (unitNeighbors A p : Set Plane) := by
    intro q₁ hq₁ q₂ hq₂ hbeq
    by_contra hqne
    have hn1 : inner ℝ (q₁ - p) u ^ 2 + inner ℝ (q₁ - p) e₂ ^ 2 = 1 := by
      have hd := (mem_unitNeighbors.1 hq₁).2.2
      have h := (frame_ortho_rcq hu (q₁ - p) (q₁ - p)).1
      rw [← dist_eq_norm, dist_comm, hd, one_pow] at h; exact h
    have hn2 : inner ℝ (q₂ - p) u ^ 2 + inner ℝ (q₂ - p) e₂ ^ 2 = 1 := by
      have hd := (mem_unitNeighbors.1 hq₂).2.2
      have h := (frame_ortho_rcq hu (q₂ - p) (q₂ - p)).1
      rw [← dist_eq_norm, dist_comm, hd, one_pow] at h; exact h
    have hdot := (frame_ortho_rcq hu (q₁ - p) (q₂ - p)).2
    have hle := inner_unitNeighbors_le_half_rcq hsep hq₁ hq₂ hqne
    have hx1 : inner ℝ (q₁ - p) u < 1 / 2 := hnone q₁ hq₁
    have hx2 : inner ℝ (q₂ - p) u < 1 / 2 := hnone q₂ hq₂
    set x₁ := inner ℝ (q₁ - p) u; set y₁ := inner ℝ (q₁ - p) e₂
    set x₂ := inner ℝ (q₂ - p) u; set y₂ := inner ℝ (q₂ - p) e₂
    dsimp only [buck] at hbeq
    by_cases hy1 : 0 < y₁ <;> by_cases hy2 : 0 < y₂
    · rw [ite_eq_left hy1, ite_eq_left hy2] at hbeq
      have hb3 : bucket3Upper_rcq x₁ = bucket3Upper_rcq x₂ := by
        unfold bucket3Upper_rcq
        rw [ite_eq_right (not_lt.2 hx1.le), ite_eq_right (not_lt.2 hx2.le)]
        by_cases a1 : -1 / 2 < x₁ <;> by_cases a2 : -1 / 2 < x₂
        · rw [ite_eq_left a1, ite_eq_left a2]
        · rw [ite_eq_left a1, ite_eq_right a2] at hbeq
          exact absurd (congrArg Fin.val hbeq) (by decide)
        · rw [ite_eq_right a1, ite_eq_left a2] at hbeq
          exact absurd (congrArg Fin.val hbeq) (by decide)
        · rw [ite_eq_right a1, ite_eq_right a2]
      have hgt := bucket3Upper_dot_gt_half_rcq hn1 hn2 (Or.inl hy1) (Or.inl hy2) hb3
      linarith
    · rw [ite_eq_left hy1, ite_eq_right hy2] at hbeq
      split_ifs at hbeq <;> exact absurd (congrArg Fin.val hbeq) (by decide)
    · rw [ite_eq_right hy1, ite_eq_left hy2] at hbeq
      split_ifs at hbeq <;> exact absurd (congrArg Fin.val hbeq) (by decide)
    · rw [ite_eq_right hy1, ite_eq_right hy2] at hbeq
      push Not at hy1 hy2
      have hneg1 : (-x₁) ^ 2 + (-y₁) ^ 2 = 1 := by nlinarith only [hn1]
      have hneg2 : (-x₂) ^ 2 + (-y₂) ^ 2 = 1 := by nlinarith only [hn2]
      have hu1 : 0 < -y₁ ∨ (-y₁ = 0 ∧ 0 < -x₁) := by
        rcases lt_or_eq_of_le hy1 with h | h
        · exact Or.inl (by linarith)
        · right; rw [h] at hn1; exact ⟨by linarith, by nlinarith only [hn1, hx1]⟩
      have hu2 : 0 < -y₂ ∨ (-y₂ = 0 ∧ 0 < -x₂) := by
        rcases lt_or_eq_of_le hy2 with h | h
        · exact Or.inl (by linarith)
        · right; rw [h] at hn2; exact ⟨by linarith, by nlinarith only [hn2, hx2]⟩
      have hb3 : bucket3Upper_rcq (-x₁) = bucket3Upper_rcq (-x₂) := by
        unfold bucket3Upper_rcq
        have hlo1 : -1 / 2 < -x₁ := by linarith
        have hlo2 : -1 / 2 < -x₂ := by linarith
        by_cases a1 : 1 / 2 < -x₁ <;> by_cases a2 : 1 / 2 < -x₂
        · rw [ite_eq_left a1, ite_eq_left a2]
        · rw [ite_eq_left a1, ite_eq_right a2] at hbeq
          exact absurd (congrArg Fin.val hbeq) (by decide)
        · rw [ite_eq_right a1, ite_eq_left a2] at hbeq
          exact absurd (congrArg Fin.val hbeq) (by decide)
        · rw [ite_eq_right a1, ite_eq_right a2, ite_eq_left hlo1, ite_eq_left hlo2]
      have hgt := bucket3Upper_dot_gt_half_rcq hneg1 hneg2 hu1 hu2 hb3
      linarith
  have hle4 : (unitNeighbors A p).card ≤ 4 := by
    calc (unitNeighbors A p).card
        ≤ (Finset.univ : Finset (Fin 4)).card :=
          Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
      _ = 4 := by simp
  omega

/-- **Tight Degree-`≥ 5` Single-Vertex Switch Obstruction (`∀ n ≥ 3`, `h n < ⊤`):**
Under `h n < ⊤`, NO vertex `p ∈ A` with at least `5` unit neighbors admits any distinct
single-vertex relocation `z ∈ diamHull A \ {p}` `1`-separated from `A.erase p`.
(Forces all single-vertex pockets onto `deg ≤ 4` defects.) -/
theorem no_single_vertex_switch_of_five_le_unitDeg_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
    (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p z : Plane} (hp : p ∈ A) (hdeg : 5 ≤ (unitNeighbors A p).card)
    (hz : z ∈ diamHull A) (hne : z ≠ p)
    (hsep_z : ∀ q ∈ A.erase p, (1 : ℝ) ≤ dist z q) :
    False := by
  have ht_lt1 : dist z p < 1 :=
    dist_lt_one_of_single_vertex_relocation_of_h_lt_top hn hh hA hp hz hsep_z
  have ht_pos : 0 < dist z p := dist_pos.2 hne
  set t : ℝ := dist z p
  set u : Plane := t⁻¹ • (z - p)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u, t]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht_pos), ← dist_eq_norm,
      inv_mul_cancel₀ ht_pos.ne']
  obtain ⟨q, hq_nb, hq_dot⟩ := exists_unitNeighbor_inner_ge_half_rcq hA.1.2 hu_norm hdeg
  rcases mem_unitNeighbors.1 hq_nb with ⟨hqA, hqp, hqd⟩
  have hq_norm : ‖q - p‖ = 1 := by rw [← dist_eq_norm, dist_comm, hqd]
  have hzp_eq : z - p = t • u := by
    dsimp only [u]
    rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
  have hdist_sq : dist z q ^ 2 = 1 + t ^ 2 - 2 * t * inner ℝ (q - p) u := by
    rw [dist_eq_norm, show z - q = (z - p) - (q - p) by abel, norm_sub_sq_real, hzp_eq,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hu_norm, mul_one, hq_norm,
      real_inner_smul_left, real_inner_comm u (q - p)]
    ring
  have hlt1 : dist z q ^ 2 < 1 := by
    have hmul : t ≤ 2 * t * inner ℝ (q - p) u := by nlinarith [ht_pos, hq_dot]
    nlinarith [ht_pos, ht_lt1, hdist_sq, hmul]
  have hge1 : 1 ≤ dist z q := hsep_z q (Finset.mem_erase.2 ⟨hqp, hqA⟩)
  nlinarith [hge1, hlt1]

end Erdos103
