/-
Copyright (c) 2026 Mingyu Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.BezdekFodor8
public import Erdos103.Plateau
public import Erdos103.VoronoiPacking
public import Erdos103.HullDefectScaling
public import Erdos103.UnitContactAndDegreeBounds
public import Erdos103.TriangleConservationAndStraightChains
public import Erdos103.K3DomainsAndCrystallinity
public import Erdos103.PocketSwitchMultiplicity
import Mathlib.Tactic

/-!
# Exact Convex-Hull Stabilizer & Polycrystalline `12g`-Quotient Bounds (`HullStabilizerAndCrystalQuotient`)

Self-contained `sorry`-free formalization (Cycle 26 Track 26-1B; zero edits to any frozen module,
zero `native_decide`, without assuming the hull centroid lies in the lattice):

1. `hullIsoCard`: cardinality of the ambient planar-isometry permutation group induced on `E`.
2. `card_unitTriangles_add_three_le_two_mul_card`: unconditional unit-triangle cap
   `(unitTriangles D).card + 3 ≤ 2 * D.card` (`∀ D`, `IsSeparated' 1 D`, `3 ≤ D.card`; elementary
   zero-topology bound, weaker than planar `2n - 4` / Harborth 1974).
3. `hullIsoCard_bounds_of_cyclicPoly`: `1 ≤ hullIsoCard E ∧ hullIsoCard E ≤ 2 * E.card`
   for every convex `m`-gon `P : CyclicPoly E m` (classical dihedral polygon symmetry bound).
4. `prod_pocket_card_le_hullIsoCard_mul_h`: exact ambient hull-stabilizer pocket quotient
   `∏ i, (F i).card ≤ hullIsoCard (extremePts A) * h n` (`∀ n ≥ 3`).
5. `prod_pocket_card_le_twelve_mul_grains_mul_h`: `12 * g`-fold polycrystalline quotient
   `∏ i, (F i).card ≤ (12 * g) * h n` (`∀ n ≥ 3`, using the classical order-`12` point group `D_6`
   of `A_2`, Barlow 1883 / Fedorov 1891 / Coxeter 1989, without assuming the hull centroid lies in
   the lattice; note that the global `2n - 2` triangle floor is vacuous whenever `|T₁(B)| < n - 1`
   and is superseded by Cycle 27's relative shell-defect quotient in
   `RelativeCrystalQuotientAndPocketLocalization`).
6. `prod_pocket_card_le_twelve_mul_h`: `12`-fold single-crystal corollary (`g = 1`, `n - 1 ≤ |T₁(K₀)|`).
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

open Erdos103.BezdekFodor8

/-! ### 0. Public Definition -/

/-- Cardinality of the ambient planar-isometry permutation group induced on a finite point set `E`,
represented via `Equiv.Perm E` (`1 ≤ hullIsoCard E` always; equals the ambient stabilizer order
whenever `E` is non-collinear). -/
noncomputable def hullIsoCard (E : Finset Plane) : ℕ :=
  (Finset.univ.filter (fun σ : Equiv.Perm E =>
    ∃ f : Plane ≃ᵢ Plane, ∀ x : E, (σ x : Plane) = f x.1)).card

/-! ### 1. Private Planar, Isometry & `A₂`-Lattice Helpers -/

private lemma plane_ext_hc {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma inner_plane_hc (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_plane_hc (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  have h := real_inner_self_eq_norm_sq u
  rw [inner_plane_hc] at h
  linarith

private lemma dist_sq_plane_hc (u v : Plane) : dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane_hc]
  simp only [PiLp.sub_apply]

private lemma isometry_eq_of_eq_on_three_hc {f g : Plane ≃ᵢ Plane} {c a b : Plane}
    (hdet : det2 (a - c) (b - c) ≠ 0)
    (hc : f c = g c) (ha : f a = g a) (hb : f b = g b) : f = g := by
  apply IsometryEquiv.ext
  intro x
  let u := a - c
  let v := b - c
  let w := x - c
  let d := det2 u v
  let s := det2 w v / d
  let t := det2 u w / d
  have hd_ne : d ≠ 0 := hdet
  have hcomb : x = c + s • (a - c) + t • (b - c) := by
    apply plane_ext_hc
    · apply mul_left_cancel₀ hd_ne
      have hr : d * (c + s • (a - c) + t • (b - c)) 0 =
          d * c 0 + det2 w v * u 0 + det2 u w * v 0 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s, t]
        change d * (c 0 + det2 w v / d * u 0 + det2 u w / d * v 0) = _
        field_simp [hd_ne]
      rw [hr]
      simp only [d, det2, u, v, w, PiLp.sub_apply]
      ring
    · apply mul_left_cancel₀ hd_ne
      have hr : d * (c + s • (a - c) + t • (b - c)) 1 =
          d * c 1 + det2 w v * u 1 + det2 u w * v 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s, t]
        change d * (c 1 + det2 w v / d * u 1 + det2 u w / d * v 1) = _
        field_simp [hd_ne]
      rw [hr]
      simp only [d, det2, u, v, w, PiLp.sub_apply]
      ring
  let φf := f.toRealAffineIsometryEquiv
  let φg := g.toRealAffineIsometryEquiv
  have haff : ∀ (φ : Plane ≃ᵃⁱ[ℝ] Plane),
      φ (c + s • (a - c) + t • (b - c)) = φ c + s • (φ a - φ c) + t • (φ b - φ c) := by
    intro φ
    have hφ_eq : ∀ z : Plane, φ z = φ.linear z + φ 0 := fun z => by
      have h := φ.map_vadd (0 : Plane) z
      rw [vadd_eq_add, add_zero, vadd_eq_add] at h
      exact h
    rw [hφ_eq, hφ_eq c, hφ_eq a, hφ_eq b]
    simp only [map_add, map_smul, map_sub]
    module
  have hfe : f x = φf x := rfl
  have hge : g x = φg x := rfl
  rw [hfe, hge, hcomb, haff φf, haff φg]
  change f c + s • (f a - f c) + t • (f b - f c) = g c + s • (g a - g c) + t • (g b - g c)
  rw [hc, ha, hb]

private lemma isometry_eq_of_eq_on_noncollinear_hc {E : Finset Plane}
    (hcol : ¬ Collinear ℝ (E : Set Plane)) {f g : Plane ≃ᵢ Plane}
    (heq : ∀ x ∈ E, f x = g x) : f = g := by
  have hne : E.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.1 h] at hcol
    exact hcol (by simp [collinear_empty])
  obtain ⟨c, hcE⟩ := hne
  have ha_ex : ∃ a ∈ E, a ≠ c := by
    by_contra hno; push Not at hno
    apply hcol
    exact (collinear_singleton ℝ c).subset fun x hx => by simp [hno x hx]
  obtain ⟨a, haE, hac⟩ := ha_ex
  have hb_ex : ∃ b ∈ E, det2 (a - c) (b - c) ≠ 0 := by
    by_contra hno; push Not at hno
    apply hcol
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨c, a - c, fun x hx => ?_⟩
    have hd0 : det2 (a - c) (x - c) = 0 := hno x hx
    set u := a - c
    have hu0 : u ≠ 0 := sub_ne_zero.2 hac
    have hu2 : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
      intro h0; apply hu0
      exact plane_ext_hc (by simp only [PiLp.zero_apply]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])
        (by simp only [PiLp.zero_apply]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)])
    have hd0' : u 0 * (x 1 - c 1) - u 1 * (x 0 - c 0) = 0 := by
      simpa [det2, u, PiLp.sub_apply] using hd0
    refine ⟨(u 0 * (x 0 - c 0) + u 1 * (x 1 - c 1)) / (u 0 ^ 2 + u 1 ^ 2), ?_⟩
    apply plane_ext_hc
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_add' _ _ _ hu2, eq_div_iff hu2]
      linear_combination -(u 1) * hd0'
    · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [div_mul_eq_mul_div, div_add' _ _ _ hu2, eq_div_iff hu2]
      linear_combination (u 0) * hd0'
  obtain ⟨b, hbE, hdet⟩ := hb_ex
  exact isometry_eq_of_eq_on_three_hc hdet (heq c hcE) (heq a haE) (heq b hbE)

private lemma isometry_fixes_centroid_hc {H : Finset Plane} (hHne : H.Nonempty)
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

private lemma isometry_eq_of_linear_and_fixed_hc {f g : Plane ≃ᵢ Plane} {c₀ : Plane}
    (hf : f c₀ = c₀) (hg : g c₀ = c₀)
    (hlin : f.toRealAffineIsometryEquiv.linearIsometryEquiv = g.toRealAffineIsometryEquiv.linearIsometryEquiv) :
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

private lemma not_collinear_extremePts_of_not_collinear_hc {D : Finset Plane}
    (hcol : ¬ Collinear ℝ (D : Set Plane)) :
    ¬ Collinear ℝ ((BezdekFodor8.extremePts D : Finset Plane) : Set Plane) := by
  intro hEcol
  apply hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hEcol ⊢
  rcases hEcol with ⟨p₀, v, hp₀⟩
  refine ⟨p₀, v, fun x hxD => ?_⟩
  have hx_hull : x ∈ convexHull ℝ ((BezdekFodor8.extremePts D : Finset Plane) : Set Plane) := by
    rw [← BezdekFodor8.convexHull_extremePts D]
    exact subset_convexHull ℝ _ hxD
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

/-! ### 2. Unconditional Unit-Triangle Upper Bound (`|T₁(D)| + 3 ≤ 2 |D|`) -/

/-- **Unconditional Unit-Triangle Upper Bound (`∀ D`, `IsSeparated' 1 D`, `3 ≤ D.card`):**
`(unitTriangles D).card + 3 ≤ 2 * D.card` (hence `(unitTriangles D).card < 2 * D.card`). -/
theorem card_unitTriangles_add_three_le_two_mul_card {D : Finset Plane}
    (hsep : IsSeparated' 1 (D : Set Plane)) (hcard : 3 ≤ D.card) :
    (unitTriangles D).card + 3 ≤ 2 * D.card := by
  by_cases hcol : Collinear ℝ (D : Set Plane)
  · -- A collinear finite set contains zero unit equilateral triangles.
    have hemp : unitTriangles D = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro T hT
      have hT_sub : T ⊆ D := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hT).1).1
      have hT_card : T.card = 3 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 hT).1).2
      have hT_dist : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → dist x y = 1 := (Finset.mem_filter.1 hT).2
      obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ := Finset.card_eq_three.1 hT_card
      have haT : a ∈ T := by rw [hTeq]; simp
      have hbT : b ∈ T := by rw [hTeq]; simp
      have hcT : c ∈ T := by rw [hTeq]; simp
      have hd_ab : dist a b = 1 := hT_dist a haT b hbT hab
      have hd_ac : dist a c = 1 := hT_dist a haT c hcT hac
      have hd_bc : dist b c = 1 := hT_dist b hbT c hcT hbc
      rcases (collinear_iff_of_mem (hT_sub haT)).1 hcol with ⟨v, hv⟩
      obtain ⟨rb, hrb⟩ := hv b (hT_sub hbT)
      obtain ⟨rc, hrc⟩ := hv c (hT_sub hcT)
      have hba : b - a = rb • v := by rw [hrb, vadd_eq_add, add_sub_cancel_right]
      have hca : c - a = rc • v := by rw [hrc, vadd_eq_add, add_sub_cancel_right]
      have hcb : c - b = (rc - rb) • v := by
        calc c - b = (c - a) - (b - a) := by abel
          _ = rc • v - rb • v := by rw [hca, hba]
          _ = (rc - rb) • v := (sub_smul rc rb v).symm
      have hn_ab : |rb| * ‖v‖ = 1 := by
        rw [← Real.norm_eq_abs, ← norm_smul, ← hba, ← dist_eq_norm, dist_comm, hd_ab]
      have hn_ac : |rc| * ‖v‖ = 1 := by
        rw [← Real.norm_eq_abs, ← norm_smul, ← hca, ← dist_eq_norm, dist_comm, hd_ac]
      have hn_bc : |rc - rb| * ‖v‖ = 1 := by
        rw [← Real.norm_eq_abs, ← norm_smul, ← hcb, ← dist_eq_norm, dist_comm, hd_bc]
      have hv_pos : 0 < ‖v‖ := by
        by_contra h0
        have hv0 : ‖v‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg v)
        rw [hv0, mul_zero] at hn_ab; norm_num at hn_ab
      have hrb_abs : |rb| = |rc| := mul_right_cancel₀ hv_pos.ne' (hn_ab.trans hn_ac.symm)
      rcases abs_eq_abs.1 hrb_abs with heq | hneg
      · rw [← heq, sub_self, abs_zero, zero_mul] at hn_bc; norm_num at hn_bc
      · have hdiff : |rc - rb| = 2 * |rc| := by
          rw [hneg, sub_neg_eq_add, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        rw [hdiff, mul_assoc, hn_ac] at hn_bc; norm_num at hn_bc
    rw [hemp, Finset.card_empty]
    omega
  · -- Non-collinear `D` has `3 ≤ (extremePts D).card`; combine edge-triangle and extreme-point bounds.
    have hEcol : ¬ Collinear ℝ ((BezdekFodor8.extremePts D : Finset Plane) : Set Plane) :=
      not_collinear_extremePts_of_not_collinear_hc hcol
    have hEcard : 3 ≤ (BezdekFodor8.extremePts D).card := by
      by_contra hlt
      have hle2 : (BezdekFodor8.extremePts D).card ≤ 2 := by omega
      apply hEcol
      rcases Nat.lt_or_eq_of_le hle2 with hlt2 | heq2
      · have hle1 : (BezdekFodor8.extremePts D).card ≤ 1 := by omega
        rcases (BezdekFodor8.extremePts D).eq_empty_or_nonempty with hemp | ⟨p, hp⟩
        · rw [hemp]; simp [collinear_empty]
        · have hsing : BezdekFodor8.extremePts D = {p} := by
            ext x; simp only [Finset.mem_singleton]
            exact ⟨fun hx => Finset.card_le_one.1 hle1 x hx p hp, fun h => h ▸ hp⟩
          rw [hsing]; simp [collinear_singleton]
      · obtain ⟨p, q, _, hpq⟩ := Finset.card_eq_two.1 heq2
        rw [hpq]; simp [collinear_pair]
    have htri := three_mul_card_unitTriangles_eq_two_mul_unitEdges (A := D)
    have hed := two_mul_card_unitEdges_le_six_mul_sub_three_mul_extremePts hsep hcol
    omega

/-! ### 3. Dihedral Upper Bound on `hullIsoCard` (`1 ≤ hullIsoCard E ≤ 2 |E|`) -/

/-- **Dihedral Upper Bound on Convex-Hull Symmetry (`∀` convex `m`-gon `P : CyclicPoly E m`):**
`1 ≤ hullIsoCard E ∧ hullIsoCard E ≤ 2 * E.card`. -/
theorem hullIsoCard_bounds_of_cyclicPoly {E : Finset Plane} {m : ℕ}
    (P : BezdekFodor8.CyclicPoly E m) :
    1 ≤ hullIsoCard E ∧ hullIsoCard E ≤ 2 * E.card := by
  classical
  set S : Finset (Equiv.Perm E) :=
    Finset.univ.filter (fun σ : Equiv.Perm E =>
      ∃ f : Plane ≃ᵢ Plane, ∀ x : E, (σ x : Plane) = f x.1)
  have h1 : 1 ≤ S.card := by
    refine Finset.card_pos.2 ⟨Equiv.refl E, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      IsometryEquiv.refl Plane, fun _ => rfl⟩⟩
  -- Prove `E` is non-collinear from `P.det_edge_pos`.
  have hcolE : ¬ Collinear ℝ (E : Set Plane) := by
    intro hcol
    have hm0 : 0 < m := by have := P.hm; omega
    let i0 : Fin m := ⟨0, hm0⟩
    let i1 : Fin m := cyclicNext hm0 i0
    let i2 : Fin m := cyclicNext hm0 i1
    have hpos := P.det_edge_pos i0
    rcases (collinear_iff_of_mem (P.v_mem i1)).1 hcol with ⟨w, hw⟩
    obtain ⟨r0, hr0⟩ := hw (P.v i0) (P.v_mem i0)
    obtain ⟨r2, hr2⟩ := hw (P.v i2) (P.v_mem i2)
    have he1 : P.v i1 - P.v i0 = (-r0) • w := by
      have : P.v i0 - P.v i1 = r0 • w := by rw [hr0, vadd_eq_add, add_sub_cancel_right]
      rw [← neg_sub, this, neg_smul]
    have he2 : P.v i2 - P.v i1 = r2 • w := by rw [hr2, vadd_eq_add, add_sub_cancel_right]
    have hdet0 : det2 (P.v i1 - P.v i0) (P.v i2 - P.v i1) = 0 := by
      rw [he1, he2, det2_smul_left, det2_smul_right, det2_self]; ring
    change 0 < det2 (P.v i1 - P.v i0) (P.v i2 - P.v i1) at hpos
    linarith
  -- Map each `σ ∈ S` to its chosen witnessing isometry `f σ`; show injectivity and `E`-preservation.
  let pickIso : Equiv.Perm E → Plane ≃ᵢ Plane := fun σ =>
    if hσ : ∃ f : Plane ≃ᵢ Plane, ∀ x : E, (σ x : Plane) = f x.1 then hσ.choose
    else IsometryEquiv.refl Plane
  have hpick_spec : ∀ σ ∈ S, ∀ x : E, (σ x : Plane) = pickIso σ x.1 := by
    intro σ hσ
    have hex : ∃ f : Plane ≃ᵢ Plane, ∀ x : E, (σ x : Plane) = f x.1 := (Finset.mem_filter.1 hσ).2
    dsimp only [pickIso]
    rw [dite_eq_left hex]
    exact hex.choose_spec
  have hpick_inj : Set.InjOn pickIso (S : Set (Equiv.Perm E)) := by
    intro σ₁ h₁ σ₂ h₂ heq
    apply Equiv.ext; intro x; apply Subtype.ext
    have h1x := hpick_spec σ₁ h₁ x
    have h2x := hpick_spec σ₂ h₂ x
    rw [heq] at h1x
    exact h1x.trans h2x.symm
  set G : Finset (Plane ≃ᵢ Plane) := S.image pickIso
  have hG_pres : ∀ f ∈ G, f '' (E : Set Plane) = (E : Set Plane) := by
    intro f hf
    rcases Finset.mem_image.1 hf with ⟨σ, hσ, rfl⟩
    ext y
    constructor
    · rintro ⟨x, hxE, rfl⟩
      rw [← hpick_spec σ hσ ⟨x, hxE⟩]
      exact (σ ⟨x, hxE⟩).2
    · intro hyE
      refine ⟨(σ.symm ⟨y, hyE⟩).1, (σ.symm ⟨y, hyE⟩).2, ?_⟩
      rw [← hpick_spec σ hσ (σ.symm ⟨y, hyE⟩)]
      simp
  have h2 : S.card ≤ 2 * E.card := by
    calc S.card = G.card := (Finset.card_image_of_injOn hpick_inj).symm
      _ ≤ 2 * E.card := card_isometries_preserving_le hcolE hG_pres
  exact ⟨h1, h2⟩

/-! ### 4. Exact Hull-Stabilizer Pocket Quotient (`∏ |Fᵢ| ≤ hullIsoCard(ext A) · h(n)`) -/

private lemma not_collinear_extremePts_of_isMinimiser_hc {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ¬ Collinear ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) :=
  not_collinear_extremePts_of_not_collinear_hc (not_collinear_of_isMinimiser_three hn hA)

/-- Shared pocket congruence-class decomposition: if every congruence class inside
`T = image (pocketConfig B)` has cardinality `≤ M`, then `∏ i, (F i).card ≤ M * h n`. -/
private lemma prod_pocket_card_le_of_class_bound {n k M : ℕ}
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

/-- **Exact Hull-Stabilizer Pocket Quotient (`∀ n ≥ 3`):**
Upgrades `PocketSwitchMultiplicity`'s `2 * |extremePts A|` denominator to the exact ambient
hull stabilizer order `hullIsoCard (extremePts A)` (`= 1` for asymmetric hulls). -/
theorem prod_pocket_card_le_hullIsoCard_mul_h {n k : ℕ} (hn : 3 ≤ n)
    {A B : Finset Plane} {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F) :
    (∏ i : Fin k, ((F i).card : ℕ∞)) ≤
      (hullIsoCard (BezdekFodor8.extremePts A) : ℕ∞) * h n := by
  classical
  set E : Finset Plane := BezdekFodor8.extremePts A
  have hcolE : ¬ Collinear ℝ (E : Set Plane) := not_collinear_extremePts_of_isMinimiser_hc hn hA
  refine prod_pocket_card_le_of_class_bound hA hFam fun C hCT => ?_
  set T : Finset (Finset Plane) :=
    (Finset.univ : Finset (∀ i : Fin k, F i)).image (pocketConfig B)
  have hT_prop : ∀ D ∈ T,
      IsMinimiser n D ∧ BezdekFodor8.extremePts D = E := by
    intro D hD
    rcases Finset.mem_image.1 hD with ⟨c, _, rfl⟩
    exact isMinimiser_and_extremePts_pocketConfig hA hFam c
  have hEC : BezdekFodor8.extremePts C = E := (hT_prop C hCT).2
  set clsC : Finset (Finset Plane) := T.filter (fun D => Congruent C D)
  let iso : Finset Plane → Plane ≃ᵢ Plane := fun D =>
    if hCD : Congruent C D then hCD.choose else IsometryEquiv.refl Plane
  have hiso_spec : ∀ D ∈ clsC, (iso D) '' (C : Set Plane) = (D : Set Plane) := by
    intro D hD
    have hCD : Congruent C D := (Finset.mem_filter.1 hD).2
    dsimp only [iso]
    rw [dite_eq_left hCD]
    exact hCD.choose_spec
  have hiso_presE : ∀ D ∈ clsC, (iso D) '' (E : Set Plane) = (E : Set Plane) := by
    intro D hD
    have hDT : D ∈ T := (Finset.mem_filter.1 hD).1
    have hED : BezdekFodor8.extremePts D = E := (hT_prop D hDT).2
    have himg := image_extremePts_of_isometry_image_eq (hiso_spec D hD)
    rwa [hEC, hED] at himg
  -- Restrict each `iso D` to a permutation `perm D : Equiv.Perm E`.
  have hiso_memE : ∀ D ∈ clsC, ∀ x : E, iso D x.1 ∈ E := by
    intro D hD x
    have hmem : iso D x.1 ∈ (iso D) '' (E : Set Plane) := ⟨x.1, x.2, rfl⟩
    rw [hiso_presE D hD] at hmem
    exact hmem
  have hiso_symm_memE : ∀ D ∈ clsC, ∀ y : E, (iso D).symm y.1 ∈ E := by
    intro D hD y
    have hy : y.1 ∈ (iso D) '' (E : Set Plane) := by rw [hiso_presE D hD]; exact y.2
    rcases hy with ⟨x, hxE, hfx⟩
    have : (iso D).symm y.1 = x := by rw [← hfx, (iso D).symm_apply_apply]
    rwa [this]
  let perm : Finset Plane → Equiv.Perm E := fun D =>
    if hD : D ∈ clsC then
      { toFun := fun x => ⟨iso D x.1, hiso_memE D hD x⟩
        invFun := fun y => ⟨(iso D).symm y.1, hiso_symm_memE D hD y⟩
        left_inv := fun x => Subtype.ext ((iso D).symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext ((iso D).apply_symm_apply y.1) }
    else Equiv.refl E
  set S_E : Finset (Equiv.Perm E) :=
    Finset.univ.filter (fun σ : Equiv.Perm E =>
      ∃ f : Plane ≃ᵢ Plane, ∀ x : E, (σ x : Plane) = f x.1)
  have hperm_mem : ∀ D ∈ clsC, perm D ∈ S_E := by
    intro D hD
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, iso D, fun x => ?_⟩
    dsimp only [perm]
    rw [dite_eq_left hD]
    rfl
  have hperm_inj : Set.InjOn perm (clsC : Set (Finset Plane)) := by
    intro D₁ hD₁ D₂ hD₂ heq
    have hagree : ∀ x ∈ E, iso D₁ x = iso D₂ x := fun x hx => by
      have h1 : (perm D₁ ⟨x, hx⟩ : Plane) = iso D₁ x := by
        dsimp only [perm]; rw [dite_eq_left (Finset.mem_coe.1 hD₁)]; rfl
      have h2 : (perm D₂ ⟨x, hx⟩ : Plane) = iso D₂ x := by
        dsimp only [perm]; rw [dite_eq_left (Finset.mem_coe.1 hD₂)]; rfl
      rw [← h1, ← h2, heq]
    have hiso_eq : iso D₁ = iso D₂ := isometry_eq_of_eq_on_noncollinear_hc hcolE hagree
    have h1 := hiso_spec D₁ hD₁
    have h2 := hiso_spec D₂ hD₂
    rw [hiso_eq] at h1
    exact Finset.coe_injective (h1.symm.trans h2)
  calc clsC.card = (clsC.image perm).card := (Finset.card_image_of_injOn hperm_inj).symm
    _ ≤ S_E.card := Finset.card_le_card fun σ hσ => by
        rcases Finset.mem_image.1 hσ with ⟨D, hD, rfl⟩
        exact hperm_mem D hD
    _ = hullIsoCard E := rfl

/-! ### 5. `12 * g`-Fold Polycrystalline Quotient Theorem (Without Hull-Centroid-in-Lattice Assumption) -/

/-- Exact 6-element set of unit integer lattice coordinates in `A₂`. -/
private def a2UnitCoords : Finset (ℤ × ℤ) :=
  {(1, 0), (-1, 0), (0, 1), (0, -1), (1, -1), (-1, 1)}

/-- Exact 12-element set of ordered unit-triangle basis coordinate pairs `(q₁, q₂)` in `A₂`. -/
private def a2BasisPairs : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (a2UnitCoords ×ˢ a2UnitCoords).filter (fun pq =>
    (pq.1.1 - pq.2.1) ^ 2 + (pq.1.1 - pq.2.1) * (pq.1.2 - pq.2.2) + (pq.1.2 - pq.2.2) ^ 2 = 1)

private lemma card_a2BasisPairs : a2BasisPairs.card = 12 := by decide

private lemma a2Vec_add_hc (p q : ℤ × ℤ) :
    a2Vec (p.1 + q.1, p.2 + q.2) = a2Vec p + a2Vec q := by
  apply plane_ext_hc <;>
    simp only [a2Vec, PiLp.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_add] <;> ring

private lemma a2Vec_sub_hc (p q : ℤ × ℤ) :
    a2Vec (p.1 - q.1, p.2 - q.2) = a2Vec p - a2Vec q := by
  apply plane_ext_hc <;>
    simp only [a2Vec, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_sub] <;> ring

private lemma a2Vec_zsmul_hc (k : ℤ) (p : ℤ × ℤ) :
    a2Vec (k * p.1, k * p.2) = (k : ℝ) • a2Vec p := by
  apply plane_ext_hc <;>
    simp only [a2Vec, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_mul] <;> ring

private lemma norm_sq_a2Vec_hc (p : ℤ × ℤ) :
    ‖a2Vec p‖ ^ 2 = ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : ℤ) : ℝ) := by
  rw [norm_sq_plane_hc]
  simp only [a2Vec, Matrix.cons_val_zero, Matrix.cons_val_one]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  push_cast
  linear_combination ((p.2 : ℝ) ^ 2 / 4) * h3

private lemma det2_a2Vec_hc (p q : ℤ × ℤ) :
    det2 (a2Vec p) (a2Vec q) = ((p.1 * q.2 - p.2 * q.1 : ℤ) : ℝ) * (Real.sqrt 3 / 2) := by
  simp only [det2, a2Vec, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

private lemma a2Vec_norm_one_mem_a2UnitCoords {p : ℤ × ℤ} (hn : ‖a2Vec p‖ = 1) :
    p ∈ a2UnitCoords := by
  have hsqR : ((p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
    rw [← norm_sq_a2Vec_hc, hn]; norm_num
  have hsq : p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 = 1 := Int.cast_injective hsqR
  have h4 : (2 * p.1 + p.2) ^ 2 + 3 * p.2 ^ 2 = 4 := by linarith
  have hb_lo : -1 ≤ p.2 := by nlinarith [sq_nonneg (2 * p.1 + p.2)]
  have hb_hi : p.2 ≤ 1 := by nlinarith [sq_nonneg (2 * p.1 + p.2)]
  have ha_lo : -1 ≤ p.1 := by nlinarith [sq_nonneg (p.1 + 2 * p.2), sq_nonneg (p.2)]
  have ha_hi : p.1 ≤ 1 := by nlinarith [sq_nonneg (p.1 + 2 * p.2), sq_nonneg (p.2)]
  rcases p with ⟨a, b⟩
  dsimp only at hb_lo hb_hi ha_lo ha_hi hsq
  interval_cases a <;> interval_cases b <;> simp [a2UnitCoords] at hsq ⊢

/-- Any planar isometry mapping one unit equilateral triangle in `a2Lattice` into `a2Lattice`
has its linear part uniquely determined by an ordered pair in `a2BasisPairs` (cardinality `12`). -/
private lemma linear_maps_e1_e2_to_a2BasisPairs {h : Plane ≃ᵢ Plane} {τ : Finset Plane}
    (hτ_card : τ.card = 3)
    (hτ_dist : ∀ x ∈ τ, ∀ y ∈ τ, x ≠ y → dist x y = 1)
    (hτ_a2 : (τ : Set Plane) ⊆ a2Lattice)
    (himg_a2 : h '' (τ : Set Plane) ⊆ a2Lattice) :
    ∃ pq ∈ a2BasisPairs,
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
  have hp1_eq : a2Vec p1 = y - x := by rw [a2Vec_sub_hc, hpy, hpx]
  have hp2_eq : a2Vec p2 = z - x := by rw [a2Vec_sub_hc, hpz, hpx]
  have hr1_eq : L (a2Vec p1) = a2Vec r1 := by rw [hp1_eq, hL_sub, a2Vec_sub_hc, hqy, hqx]
  have hr2_eq : L (a2Vec p2) = a2Vec r2 := by rw [hp2_eq, hL_sub, a2Vec_sub_hc, hqz, hqx]
  -- Prove `p1.1 * p2.2 - p1.2 * p2.1 = ±1` from the equilateral triangle area.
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
    rw [inner_plane_hc, norm_sq_plane_hc, norm_sq_plane_hc, det2]
    ring
  rw [hinner12, hn1, hn2, det2_a2Vec_hc] at hlag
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
  -- Cramer's rule expresses `e₁ = a2Vec (1, 0)` and `e₂ = a2Vec (0, 1)` as `ℤ`-combinations of `a2Vec p1, a2Vec p2`.
  have he1_comb : a2Vec (1, 0) = ((Δ * p2.2 : ℤ) : ℝ) • a2Vec p1 + ((-(Δ * p1.2) : ℤ) : ℝ) • a2Vec p2 := by
    rw [← a2Vec_zsmul_hc, ← a2Vec_zsmul_hc, ← a2Vec_add_hc]
    congr 1; apply Prod.ext
    · change (1 : ℤ) = Δ * p2.2 * p1.1 + -(Δ * p1.2) * p2.1
      have : Δ * p2.2 * p1.1 + -(Δ * p1.2) * p2.1 = Δ * (p1.1 * p2.2 - p1.2 * p2.1) := by ring
      rw [this]; exact hΔ_sq.symm
    · change (0 : ℤ) = Δ * p2.2 * p1.2 + -(Δ * p1.2) * p2.2; ring
  have he2_comb : a2Vec (0, 1) = ((-(Δ * p2.1) : ℤ) : ℝ) • a2Vec p1 + ((Δ * p1.1 : ℤ) : ℝ) • a2Vec p2 := by
    rw [← a2Vec_zsmul_hc, ← a2Vec_zsmul_hc, ← a2Vec_add_hc]
    congr 1; apply Prod.ext
    · change (0 : ℤ) = -(Δ * p2.1) * p1.1 + Δ * p1.1 * p2.1; ring
    · change (1 : ℤ) = -(Δ * p2.1) * p1.2 + Δ * p1.1 * p2.2
      have : -(Δ * p2.1) * p1.2 + Δ * p1.1 * p2.2 = Δ * (p1.1 * p2.2 - p1.2 * p2.1) := by ring
      rw [this]; exact hΔ_sq.symm
  let q1 : ℤ × ℤ := (Δ * p2.2 * r1.1 + -(Δ * p1.2) * r2.1, Δ * p2.2 * r1.2 + -(Δ * p1.2) * r2.2)
  let q2 : ℤ × ℤ := (-(Δ * p2.1) * r1.1 + Δ * p1.1 * r2.1, -(Δ * p2.1) * r1.2 + Δ * p1.1 * r2.2)
  have hLe1 : L (a2Vec (1, 0)) = a2Vec q1 := by
    rw [he1_comb, map_add, map_smul, map_smul, hr1_eq, hr2_eq,
      ← a2Vec_zsmul_hc, ← a2Vec_zsmul_hc, ← a2Vec_add_hc]
  have hLe2 : L (a2Vec (0, 1)) = a2Vec q2 := by
    rw [he2_comb, map_add, map_smul, map_smul, hr1_eq, hr2_eq,
      ← a2Vec_zsmul_hc, ← a2Vec_zsmul_hc, ← a2Vec_add_hc]
  have hq1_norm : ‖a2Vec q1‖ = 1 := by
    rw [← hLe1, L.norm_map]
    have hsq : ‖a2Vec (1, 0)‖ ^ 2 = 1 := by rw [norm_sq_a2Vec_hc]; norm_num
    nlinarith [norm_nonneg (a2Vec (1, 0))]
  have hq2_norm : ‖a2Vec q2‖ = 1 := by
    rw [← hLe2, L.norm_map]
    have hsq : ‖a2Vec (0, 1)‖ ^ 2 = 1 := by rw [norm_sq_a2Vec_hc]; norm_num
    nlinarith [norm_nonneg (a2Vec (0, 1))]
  have hq12_norm : ‖a2Vec (q1.1 - q2.1, q1.2 - q2.2)‖ = 1 := by
    rw [a2Vec_sub_hc, ← hLe1, ← hLe2, ← map_sub, L.norm_map, ← a2Vec_sub_hc]
    have hsq : ‖a2Vec (1 - 0, 0 - 1)‖ ^ 2 = 1 := by rw [norm_sq_a2Vec_hc]; norm_num
    nlinarith [norm_nonneg (a2Vec (1 - 0, 0 - 1))]
  have hq12_sq : (q1.1 - q2.1) ^ 2 + (q1.1 - q2.1) * (q1.2 - q2.2) + (q1.2 - q2.2) ^ 2 = 1 := by
    have hR : (((q1.1 - q2.1) ^ 2 + (q1.1 - q2.1) * (q1.2 - q2.2) + (q1.2 - q2.2) ^ 2 : ℤ) : ℝ) =
        ((1 : ℤ) : ℝ) := by
      rw [← norm_sq_a2Vec_hc (q1.1 - q2.1, q1.2 - q2.2), hq12_norm]; norm_num
    exact Int.cast_injective hR
  refine ⟨(q1, q2), Finset.mem_filter.2 ⟨Finset.mem_product.2
    ⟨a2Vec_norm_one_mem_a2UnitCoords hq1_norm, a2Vec_norm_one_mem_a2UnitCoords hq2_norm⟩, hq12_sq⟩,
    hLe1, hLe2⟩

private lemma linearIsometry_eq_of_eq_on_e1_e2 {L₁ L₂ : Plane ≃ₗᵢ[ℝ] Plane}
    (h1 : L₁ (a2Vec (1, 0)) = L₂ (a2Vec (1, 0)))
    (h2 : L₁ (a2Vec (0, 1)) = L₂ (a2Vec (0, 1))) : L₁ = L₂ := by
  ext x
  have h3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hx : x = (x 0 - x 1 / Real.sqrt 3) • a2Vec (1, 0) + (2 * x 1 / Real.sqrt 3) • a2Vec (0, 1) := by
    apply plane_ext_hc <;>
      simp only [a2Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_zero] <;>
      field_simp [h3_ne] <;> ring
  rw [hx, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, h2]

private lemma image_unitTriangle_mem {C D : Finset Plane} {f : Plane ≃ᵢ Plane}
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

private lemma unitTriangles_mono {X Y : Finset Plane} (hXY : X ⊆ Y) :
    unitTriangles X ⊆ unitTriangles Y := by
  intro t ht
  have h1 := Finset.mem_powersetCard.1 (Finset.mem_filter.1 ht).1
  exact Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2 ⟨h1.1.trans hXY, h1.2⟩,
    (Finset.mem_filter.1 ht).2⟩

/-- **`12 * g`-Fold Polycrystalline Quotient Theorem (`∀ n ≥ 3`, without assuming the hull centroid
lies in the lattice):**
If the frozen shell `B` contains an `A_2`-embeddable grain `K₀ ⊆ B` and `g` `A_2`-embeddable
grains `K : Fin g → Finset Plane` (`∀ j, K j ⊆ B`) satisfying
`2 * n - 2 ≤ (unitTriangles K₀).card + (Finset.univ.biUnion (fun j => unitTriangles (K j))).card`,
then at most `12 * g` pocket configurations can lie in any single congruence class:
`∏ i, (F i).card ≤ (12 * g) * h n`.
*(Note: this global `2n - 2` triangle floor is vacuous when `|T₁(B)| < n - 1` and is superseded by
the relative shell-defect quotient in `RelativeCrystalQuotientAndPocketLocalization`.)* -/
theorem prod_pocket_card_le_twelve_mul_grains_mul_h {n k g : ℕ} (hn : 3 ≤ n)
    {A B K₀ : Finset Plane} {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    {K : Fin g → Finset Plane}
    (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F)
    (hK₀_sub : K₀ ⊆ B) (hK₀_a2 : IsTriangularLatticeSubset K₀)
    (hK_sub : ∀ j : Fin g, K j ⊆ B) (hK_a2 : ∀ j : Fin g, IsTriangularLatticeSubset (K j))
    (hcover : 2 * n - 2 ≤ (unitTriangles K₀).card +
      (Finset.univ.biUnion (fun j : Fin g => unitTriangles (K j))).card) :
    (∏ i : Fin k, ((F i).card : ℕ∞)) ≤ ((12 * g : ℕ) : ℕ∞) * h n := by
  classical
  set E : Finset Plane := BezdekFodor8.extremePts A
  have hcolE : ¬ Collinear ℝ (E : Set Plane) := not_collinear_extremePts_of_isMinimiser_hc hn hA
  have hEne : E.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.1 hemp] at hcolE
    exact hcolE (by simp [collinear_empty])
  set c_E : Plane := (E.card : ℝ)⁻¹ • ∑ x ∈ E, x
  -- Fix ambient `A₂` embeddings `φ₀` for `K₀` and `ψ j` for each `K j`.
  obtain ⟨φ₀, hφ₀⟩ := hK₀_a2
  let ψ : Fin g → (Plane ≃ᵢ Plane) := fun j => (hK_a2 j).choose
  have hψ : ∀ j : Fin g, (ψ j) '' (K j : Set Plane) ⊆ a2Lattice := fun j => (hK_a2 j).choose_spec
  refine prod_pocket_card_le_of_class_bound hA hFam fun C hCT => ?_
  set T : Finset (Finset Plane) :=
    (Finset.univ : Finset (∀ i : Fin k, F i)).image (pocketConfig B)
  have hT_prop : ∀ D ∈ T,
      IsMinimiser n D ∧ BezdekFodor8.extremePts D = E ∧ B ⊆ D := by
    intro D hD
    rcases Finset.mem_image.1 hD with ⟨c, _, rfl⟩
    have hm := isMinimiser_and_extremePts_pocketConfig hA hFam c
    exact ⟨hm.1, hm.2, Finset.subset_union_left⟩
  have hEC : BezdekFodor8.extremePts C = E := (hT_prop C hCT).2.1
  have hBC : B ⊆ C := (hT_prop C hCT).2.2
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
    exact isometry_fixes_centroid_hc hEne himg
  -- For every `D ∈ clsC`, pigeonhole on `unitTriangles D` yields a grain `j` and `pq ∈ a2BasisPairs`.
  set U : Finset (Finset Plane) := Finset.univ.biUnion (fun j : Fin g => unitTriangles (K j))
  let combLin : Fin g → (Plane ≃ᵢ Plane) → (Plane ≃ₗᵢ[ℝ] Plane) := fun j f =>
    (φ₀.symm.toRealAffineIsometryEquiv.linearIsometryEquiv.trans
      f.toRealAffineIsometryEquiv.linearIsometryEquiv).trans
      (ψ j).toRealAffineIsometryEquiv.linearIsometryEquiv
  have hex_code : ∀ D ∈ clsC, ∃ code : Fin g × ((ℤ × ℤ) × (ℤ × ℤ)),
      code ∈ (Finset.univ : Finset (Fin g)) ×ˢ a2BasisPairs ∧
      combLin code.1 (iso D) (a2Vec (1, 0)) = a2Vec code.2.1 ∧
      combLin code.1 (iso D) (a2Vec (0, 1)) = a2Vec code.2.2 := by
    intro D hD
    have hDT : D ∈ T := (Finset.mem_filter.1 hD).1
    have hDmin : IsMinimiser n D := (hT_prop D hDT).1
    have hBD : B ⊆ D := (hT_prop D hDT).2.2
    have hD_card : D.card = n := hDmin.1.1
    have hD_sep : IsSeparated' 1 (D : Set Plane) := hDmin.1.2
    have hD_tri_bound : (unitTriangles D).card + 3 ≤ 2 * n := by
      have h := card_unitTriangles_add_three_le_two_mul_card hD_sep (by omega : 3 ≤ D.card)
      omega
    -- `imgT₀` and `U` both sit inside `unitTriangles D`; their sum exceeds `|unitTriangles D|`, so they intersect.
    set imgT₀ : Finset (Finset Plane) := (unitTriangles K₀).image (Finset.image (iso D))
    have himgT₀_card : imgT₀.card = (unitTriangles K₀).card := by
      refine Finset.card_image_of_injective _ fun t₁ t₂ heq => ?_
      exact Finset.image_injective (iso D).injective heq
    have himgT₀_sub : imgT₀ ⊆ unitTriangles D := by
      intro t' ht'
      rcases Finset.mem_image.1 ht' with ⟨t, ht, rfl⟩
      exact image_unitTriangle_mem (hiso_spec D hD)
        (unitTriangles_mono (hK₀_sub.trans hBC) ht)
    have hU_sub : U ⊆ unitTriangles D := by
      intro t ht
      rcases Finset.mem_biUnion.1 ht with ⟨j, _, htj⟩
      exact unitTriangles_mono ((hK_sub j).trans hBD) htj
    have hinter_ne : (imgT₀ ∩ U).Nonempty := by
      by_contra hnot
      have hdisj : Disjoint imgT₀ U := Finset.disjoint_iff_inter_eq_empty.2
        (Finset.not_nonempty_iff_eq_empty.1 hnot)
      have hunion_le : (imgT₀ ∪ U).card ≤ (unitTriangles D).card :=
        Finset.card_le_card (Finset.union_subset himgT₀_sub hU_sub)
      rw [Finset.card_union_of_disjoint hdisj, himgT₀_card] at hunion_le
      omega
    obtain ⟨t', ht'⟩ := hinter_ne
    rcases Finset.mem_image.1 (Finset.mem_inter.1 ht').1 with ⟨t, htK₀, rfl⟩
    rcases Finset.mem_biUnion.1 (Finset.mem_inter.1 ht').2 with ⟨j, _, htKj⟩
    -- Lift `t` to `τ = t.image φ₀ ⊆ a2Lattice`; then `h = ψ j ∘ iso D ∘ φ₀⁻¹` maps `τ` into `a2Lattice`!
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
    obtain ⟨pq, hpq, h1, h2⟩ := linear_maps_e1_e2_to_a2BasisPairs hτ_card hτ_dist hτ_a2 himg_a2
    -- Match `h.toRealAffineIsometryEquiv.linearIsometryEquiv` with `combLin j (iso D)`.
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
  -- Define coding map `clsC → Fin g × ((ℤ × ℤ) × (ℤ × ℤ))` and show it is injective on `clsC`!
  by_cases hcls_ne : clsC.Nonempty
  · obtain ⟨D₀, hD₀⟩ := hcls_ne
    obtain ⟨code₀, _, _, _⟩ := hex_code D₀ hD₀
    let encode : Finset Plane → Fin g × ((ℤ × ℤ) × (ℤ × ℤ)) := fun D =>
      if hD : D ∈ clsC then (hex_code D hD).choose else code₀
    have henc_spec : ∀ D ∈ clsC,
        encode D ∈ (Finset.univ : Finset (Fin g)) ×ˢ a2BasisPairs ∧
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
        linearIsometry_eq_of_eq_on_e1_e2 (h1a.trans h2a.symm) (h1b.trans h2b.symm)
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
        isometry_eq_of_linear_and_fixed_hc
          (hiso_fixes_cE D₁ (Finset.mem_coe.1 hD₁))
          (hiso_fixes_cE D₂ (Finset.mem_coe.1 hD₂))
          hiso_lin_eq
      have h1 := hiso_spec D₁ (Finset.mem_coe.1 hD₁)
      have h2 := hiso_spec D₂ (Finset.mem_coe.1 hD₂)
      rw [hiso_eq] at h1
      exact Finset.coe_injective (h1.symm.trans h2)
    calc clsC.card
        = (clsC.image encode).card := (Finset.card_image_of_injOn henc_inj).symm
      _ ≤ ((Finset.univ : Finset (Fin g)) ×ˢ a2BasisPairs).card :=
          Finset.card_le_card fun z hz => by
            rcases Finset.mem_image.1 hz with ⟨D, hD, rfl⟩
            exact (henc_spec D hD).1
      _ = g * 12 := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_a2BasisPairs]
      _ = 12 * g := mul_comm g 12
  · rw [Finset.not_nonempty_iff_eq_empty.1 hcls_ne, Finset.card_empty]
    omega

/-- **`12`-Fold Single-Crystal Quotient Corollary (`g = 1`, `n - 1 ≤ |T_1(K₀)|`):** -/
theorem prod_pocket_card_le_twelve_mul_h {n k : ℕ} (hn : 3 ≤ n)
    {A B K₀ : Finset Plane} {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F)
    (hK₀_sub : K₀ ⊆ B) (hK₀_a2 : IsTriangularLatticeSubset K₀)
    (htri : n - 1 ≤ (unitTriangles K₀).card) :
    (∏ i : Fin k, ((F i).card : ℕ∞)) ≤ (12 : ℕ∞) * h n := by
  have hcover : 2 * n - 2 ≤ (unitTriangles K₀).card +
      (Finset.univ.biUnion (fun _ : Fin 1 => unitTriangles K₀)).card := by
    have huniv : (Finset.univ.biUnion (fun _ : Fin 1 => unitTriangles K₀)) = unitTriangles K₀ := by
      ext t; simp
    rw [huniv]; omega
  simpa using prod_pocket_card_le_twelve_mul_grains_mul_h (g := 1) hn hA hFam
    hK₀_sub hK₀_a2 (fun _ => hK₀_sub) (fun _ => hK₀_a2) hcover

end Erdos103
