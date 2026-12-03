/-
Copyright (c) 2026 Mingyu Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.BezdekFodor8
public import Erdos103.Caging
public import Erdos103.UnifiedCaging
public import Erdos103.Tensegrity
public import Erdos103.HullDefectScaling
public import Erdos103.UnitContactAndDegreeBounds
public import Erdos103.K3DomainsAndCrystallinity
public import Erdos103.CutVerticesAndBridges
public import Erdos103.InteriorSparsityAndDegreeLaws
import Mathlib.Tactic

/-!
# Zero-Topology Triangle–Boundary Conservation & Straight-Chain Obstructions

This module bridges crystal-domain geometry (`K3DomainsAndCrystallinity`), interior sparsity
(`InteriorSparsityAndDegreeLaws`), and cut/bridge obstructions (`CutVerticesAndBridges`):

1. **Zero-Topology Crystal–Boundary Conservation (`∀ A` / `IsMinimiser n A`; cf. Harborth 1974,
   Heitmann–Radin 1980, Pollack 1985, Kupitz 1994, De Luca–Friesecke 2018):**
   - `card_unitTriangles_containing_edge_le_two`: every unit strut lies in at most `2` unit triangles.
   - `six_mul_degSix_add_sdiff_le_three_mul_unitTriangles` and
     `two_mul_card_degSix_le_card_unitTriangles`: vertex–triangle double counting from `A₆`.
   - `three_mul_card_unitTriangles_eq_two_mul_unitEdges` and `unitTriangle_degree_conservation`:
     exact truncation-free `ℕ` identity
     `3|T₁| + ∑ (6 - d₁(p)) + |E_∂(T₁)| + 2|E₀| = 6|A|`.
   - `card_unitTriangles_lt_two_mul_sub_diam_of_isMinimiser`: unconditional Harborth-type triangle
     cap `|T₁(A)| < 2n - (π/(3√3))(1 + 2 c_n) D(n) + 2/3` (`∀ n ≥ 3`; note that at `η = 0`,
     `(2/3)` times Harborth 1974 gives the sharper universal `√n`-constant `≈ 2.309 √n` vs.
     `≈ 0.635 √n` at `c_n = 0` here, while this zero-topology route requires no planar Euler
     formula).

2. **Straight-Chain & Extreme-Point Cable Obstructions Under `h n < ⊤`:**
   - `exists_pos_inner_unitNeighbor_of_not_mem_extremePts_of_h_lt_top`: positive-span master lemma.
   - `no_collinear_unitNeighbors_of_mem_interiorDegThree_of_h_lt_top` &
     `h_eq_top_of_interiorDegThree_collinear_pair`: no interior degree-3 T-junctions under `h < ⊤`.
   - `opposite_sides_of_mem_interiorDegFour_antipodal_of_h_lt_top`: antipodal interior degree-4
     vertices must be strictly X-braced on opposite sides.
   - `mem_extremePts_iff_diamPartners_nonempty_of_h_lt_top` (`∀ n ≥ 2`) and
     `card_extremePts_add_degOne_le_two_mul_diamEdges_of_h_lt_top` (`∀ n ≥ 3`).
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

open BezdekFodor8

/-! ### 0. Public Definitions & Local Private Helpers -/

/-- Vertices belonging to at least one unit equilateral triangle of `A`. -/
noncomputable def triangleVertices (A : Finset Plane) : Finset Plane :=
  (unitTriangles A).biUnion id

/-- Unit struts of `A` belonging to exactly `1` unit equilateral triangle (grain-boundary edges). -/
noncomputable def boundaryTriangleEdges (A : Finset Plane) : Finset (Sym2 Plane) :=
  (incidentUnitEdges A A).filter (fun e =>
    ((unitTriangles A).filter (fun T => ∃ p ∈ T, ∃ q ∈ T, s(p, q) = e)).card = 1)

/-- Unit struts of `A` belonging to `0` unit equilateral triangles. -/
noncomputable def nonTriangleUnitEdges (A : Finset Plane) : Finset (Sym2 Plane) :=
  (incidentUnitEdges A A).filter (fun e =>
    ((unitTriangles A).filter (fun T => ∃ p ∈ T, ∃ q ∈ T, s(p, q) = e)).card = 0)

/-- Strictly non-extreme vertices of `A` having exact unit-distance degree `4`. -/
noncomputable def interiorDegFour (A : Finset Plane) : Finset Plane :=
  (A \ BezdekFodor8.extremePts A).filter (fun p => (unitNeighbors A p).card = 4)

private lemma plane_ext_tc {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma inner_plane_tc (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_plane_tc (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  have h := real_inner_self_eq_norm_sq u
  rw [inner_plane_tc] at h
  linarith

private lemma mem_unitTriangles_tc {A T : Finset Plane} :
    T ∈ unitTriangles A ↔
      T ⊆ A ∧ T.card = 3 ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → dist x y = 1 := by
  simp [unitTriangles, Finset.mem_powersetCard, and_assoc]

private lemma rot60Vec_neg_tc (u : Plane) : rot60Vec (-u) = -rot60Vec u := by
  apply plane_ext_tc <;>
    simp only [rot60Vec, PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

private lemma rot60Vec_iterate_three_tc (u : Plane) : (rot60Vec^[3]) u = -u := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply plane_ext_tc <;>
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, rot60Vec,
      PiLp.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination (-3 / 8 * u 0 + 1 / 8 * Real.sqrt 3 * u 1) * hsq
  · linear_combination (-1 / 8 * Real.sqrt 3 * u 0 - 3 / 8 * u 1) * hsq

private lemma rot60Vec_iterate_six_tc (u : Plane) : (rot60Vec^[6]) u = u := by
  change (rot60Vec^[3 + 3]) u = u
  rw [Function.iterate_add_apply, rot60Vec_iterate_three_tc, rot60Vec_iterate_three_tc, neg_neg]

private lemma rot60Vec_iterate_inj_tc {u : Plane} (hu : u ≠ 0) :
    Function.Injective (fun j : Fin 6 => (rot60Vec^[j.1]) u) := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hnorm : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := (norm_sq_plane_tc u).symm
  have hne1 : rot60Vec u ≠ u := by
    intro h
    have h0 : (rot60Vec u) 0 = u 0 := congrArg (fun v => v 0) h
    have h1 : (rot60Vec u) 1 = u 1 := congrArg (fun v => v 1) h
    simp only [rot60Vec, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have hcomb : (u 0) ^ 2 + (u 1) ^ 2 = 0 := by
      have h0' : u 0 + Real.sqrt 3 * u 1 = 0 := by linarith
      have h1' : Real.sqrt 3 * u 0 - u 1 = 0 := by linarith
      nlinarith only [h0', h1', hsq]
    nlinarith only [hcomb, hnorm, hu_pos]
  have hne2 : (rot60Vec^[2]) u ≠ u := by
    intro h
    have h0 : ((rot60Vec^[2]) u) 0 = u 0 := congrArg (fun v => v 0) h
    have h1 : ((rot60Vec^[2]) u) 1 = u 1 := congrArg (fun v => v 1) h
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, rot60Vec,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    have h0' : 3 * u 0 + Real.sqrt 3 * u 1 = 0 := by linear_combination -2 * h0 - (1 / 2 * u 0) * hsq
    have h1' : -Real.sqrt 3 * u 0 + 3 * u 1 = 0 := by linear_combination -2 * h1 - (1 / 2 * u 1) * hsq
    have hcomb : (3 * u 0 + Real.sqrt 3 * u 1) ^ 2 + (-Real.sqrt 3 * u 0 + 3 * u 1) ^ 2 = 0 := by
      rw [h0', h1']; norm_num
    nlinarith only [hcomb, hsq, hnorm, hu_pos]
  have hne3 : (rot60Vec^[3]) u ≠ u := by
    intro h
    rw [rot60Vec_iterate_three_tc] at h
    have hu0 : u = 0 := by
      apply plane_ext_tc
      · have := congrArg (fun v => v 0) h; simp only [PiLp.neg_apply, PiLp.zero_apply] at this ⊢; linarith
      · have := congrArg (fun v => v 1) h; simp only [PiLp.neg_apply, PiLp.zero_apply] at this ⊢; linarith
    exact hu hu0
  have hne_zero : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → (rot60Vec^[k]) u ≠ u := by
    intro k hk1 hk5 heq
    interval_cases k
    · exact hne1 heq
    · exact hne2 heq
    · exact hne3 heq
    · have h2 := congrArg (rot60Vec^[2]) heq
      rw [← Function.iterate_add_apply, show 2 + 4 = 6 by rfl, rot60Vec_iterate_six_tc] at h2
      exact hne2 h2.symm
    · have h1 := congrArg rot60Vec heq
      change (rot60Vec^[6]) u = rot60Vec u at h1
      rw [rot60Vec_iterate_six_tc] at h1
      exact hne1 h1.symm
  intro j₁ j₂ heq
  by_contra hne
  have hlt_or : j₁.1 < j₂.1 ∨ j₂.1 < j₁.1 := Nat.lt_or_gt.1 (Fin.val_ne_of_ne hne)
  rcases hlt_or with hlt | hlt
  · set d := j₂.1 - j₁.1
    have hd1 : 1 ≤ d := by omega
    have hd5 : d ≤ 5 := by omega
    have hshift : (rot60Vec^[d]) ((rot60Vec^[j₁.1]) u) = (rot60Vec^[j₁.1]) u := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
      exact heq.symm
    have hback := congrArg (rot60Vec^[6 - j₁.1]) hshift
    have hlhs : (rot60Vec^[6 - j₁.1]) ((rot60Vec^[d]) ((rot60Vec^[j₁.1]) u)) = (rot60Vec^[d]) u := by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        show 6 - j₁.1 + d + j₁.1 = d + 6 by omega, Function.iterate_add_apply,
        rot60Vec_iterate_six_tc]
    have hrhs : (rot60Vec^[6 - j₁.1]) ((rot60Vec^[j₁.1]) u) = u := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : j₁.1 ≤ 6),
        rot60Vec_iterate_six_tc]
    rw [hlhs, hrhs] at hback
    exact hne_zero d hd1 hd5 hback
  · set d := j₁.1 - j₂.1
    have hd1 : 1 ≤ d := by omega
    have hd5 : d ≤ 5 := by omega
    have hshift : (rot60Vec^[d]) ((rot60Vec^[j₂.1]) u) = (rot60Vec^[j₂.1]) u := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
      exact heq
    have hback := congrArg (rot60Vec^[6 - j₂.1]) hshift
    have hlhs : (rot60Vec^[6 - j₂.1]) ((rot60Vec^[d]) ((rot60Vec^[j₂.1]) u)) = (rot60Vec^[d]) u := by
      rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
        show 6 - j₂.1 + d + j₂.1 = d + 6 by omega, Function.iterate_add_apply,
        rot60Vec_iterate_six_tc]
    have hrhs : (rot60Vec^[6 - j₂.1]) ((rot60Vec^[j₂.1]) u) = u := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : j₂.1 ≤ 6),
        rot60Vec_iterate_six_tc]
    rw [hlhs, hrhs] at hback
    exact hne_zero d hd1 hd5 hback

private lemma two_mul_card_unitEdges_eq_sum_deg_tc (A : Finset Plane) :
    2 * (incidentUnitEdges A A).card = ∑ p ∈ A, (unitNeighbors A p).card := by
  set D_in : Finset (Plane × Plane) := (A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 = 1)
  have hD_card : D_in.card = ∑ p ∈ A, (unitNeighbors A p).card := by
    have hbij : D_in.card = ∑ p ∈ A, (D_in.filter (fun e => e.1 = p)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨a, b⟩
        simp only [D_in, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
        constructor
        · intro h; exact ⟨a, h.1.1, h, rfl⟩
        · rintro ⟨p, _, h, _⟩; exact h
      · intro p _ q _ hpq
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e hep heq
        exact hpq ((Finset.mem_filter.1 hep).2.symm.trans (Finset.mem_filter.1 heq).2)
    rw [hbij]
    refine Finset.sum_congr rfl fun p hp => ?_
    refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
    · intro ⟨a, b⟩ he
      rcases Finset.mem_filter.1 he with ⟨heD, rfl⟩
      rcases Finset.mem_filter.1 heD with ⟨hab, hne, hd⟩
      exact mem_unitNeighbors.2 ⟨(Finset.mem_product.1 hab).2, hne.symm, hd⟩
    · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hbe
      have ha₁ : a₁ = p := (Finset.mem_filter.1 h₁).2
      have ha₂ : a₂ = p := (Finset.mem_filter.1 h₂).2
      exact Prod.ext (ha₁.trans ha₂.symm) hbe
    · intro q hq
      rcases mem_unitNeighbors.1 hq with ⟨hqA, hqp, hd⟩
      refine ⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨hp, hqA⟩, hqp.symm, hd⟩, rfl⟩, rfl⟩
  have hfiber : D_in.card = 2 * (incidentUnitEdges A A).card := by
    have hmap := Finset.card_eq_sum_card_fiberwise (s := D_in) (t := incidentUnitEdges A A)
      (f := fun e : Plane × Plane => s(e.1, e.2)) (by
        intro ⟨p, q⟩ he
        rcases Finset.mem_filter.1 he with ⟨hpq, hne, hd⟩
        rcases Finset.mem_product.1 hpq with ⟨hpA, hqA⟩
        exact mem_incidentUnitEdges_iff.2 ⟨hpA, hqA, hne, hd, Or.inl hpA⟩)
    rw [hmap]
    have hconst : ∀ e ∈ incidentUnitEdges A A,
        ({x ∈ D_in | s(x.1, x.2) = e} : Finset (Plane × Plane)).card = 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ p q =>
        rcases mem_incidentUnitEdges_iff.1 he with ⟨hpA, hqA, hpq, hd, _⟩
        have heq_set : ({x ∈ D_in | s(x.1, x.2) = s(p, q)} : Finset (Plane × Plane)) =
            {(p, q), (q, p)} := by
          ext ⟨a, b⟩
          simp only [D_in, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
          constructor
          · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨⟨⟨hpA, hqA⟩, hpq, hd⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨⟨hqA, hpA⟩, hpq.symm, by rwa [dist_comm]⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [heq_set, Finset.card_pair]
        intro hswap
        exact hpq (Prod.mk.inj hswap).1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-! ### 1. Zero-Topology Triangle–Boundary Conservation Laws -/

/-- **Shared-Edge Cap (`≤ 2` Triangles per Unit Strut):**
Every unit strut `e ∈ incidentUnitEdges A A` belongs to at most `2` unit equilateral triangles. -/
theorem card_unitTriangles_containing_edge_le_two {A : Finset Plane} {e : Sym2 Plane}
    (he : e ∈ incidentUnitEdges A A) :
    ((unitTriangles A).filter (fun T => ∃ p ∈ T, ∃ q ∈ T, s(p, q) = e)).card ≤ 2 := by
  classical
  set S := (unitTriangles A).filter (fun T => ∃ p ∈ T, ∃ q ∈ T, s(p, q) = e)
  by_cases hS : S.Nonempty
  · induction e using Sym2.ind with
    | _ p q =>
      rcases mem_incidentUnitEdges_iff.1 he with ⟨_, _, hpq, _, _⟩
      have hrep : ∀ T ∈ S, ∃ r : Plane, T = {p, q, r} := by
        intro T hTS
        rcases Finset.mem_filter.1 hTS with ⟨hT_tri, a, haT, b, hbT, hab⟩
        have hTcard := (mem_unitTriangles_tc.1 hT_tri).2.1
        have hpT : p ∈ T := by
          rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact haT
          · exact hbT
        have hqT : q ∈ T := by
          rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hbT
          · exact haT
        have hsub : ({p, q} : Finset Plane) ⊆ T := by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx'
          · exact hpT
          · rw [Finset.mem_singleton.1 hx']; exact hqT
        have hcard_pq : ({p, q} : Finset Plane).card = 2 := Finset.card_pair hpq
        have hsdiff_card : (T \ {p, q}).card = 1 := by
          have := Finset.card_sdiff_add_card_eq_card hsub
          omega
        rcases Finset.card_eq_one.1 hsdiff_card with ⟨r, hr⟩
        have hrT : r ∈ T := (Finset.mem_sdiff.1 (by rw [hr]; exact Finset.mem_singleton_self r)).1
        refine ⟨r, ?_⟩
        ext x
        constructor
        · intro hxT
          by_cases hxp : x = p
          · simp [hxp]
          · by_cases hxq : x = q
            · simp [hxq]
            · have hxs : x ∈ T \ {p, q} := Finset.mem_sdiff.2 ⟨hxT, by simp [hxp, hxq]⟩
              rw [hr] at hxs
              simp [Finset.mem_singleton.1 hxs]
        · intro hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hpT
          · exact hqT
          · exact hrT
      obtain ⟨T₀, hT₀S⟩ := hS
      obtain ⟨r₀, hT₀_eq⟩ := hrep T₀ hT₀S
      have hT₀_tri : T₀ ∈ unitTriangles A := (Finset.mem_filter.1 hT₀S).1
      have hsub_pair : S ⊆ {T₀, {p, q, p + q - r₀}} := by
        intro T hTS
        by_cases hTT₀ : T = T₀
        · rw [hTT₀]; exact Finset.mem_insert_self _ _
        · obtain ⟨r, hT_eq⟩ := hrep T hTS
          have hT_tri : T ∈ unitTriangles A := (Finset.mem_filter.1 hTS).1
          have hrefl := (eq_add_sub_of_shared_unitEdge_triangles hT₀_tri hT_tri (Ne.symm hTT₀)
            hT₀_eq hT_eq).1
          have hr_eq : r = p + q - r₀ := eq_sub_of_add_eq' hrefl
          rw [hT_eq, hr_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      calc S.card
          ≤ ({T₀, {p, q, p + q - r₀}} : Finset (Finset Plane)).card := Finset.card_le_card hsub_pair
        _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty.1 hS, Finset.card_empty]
    omega

/-- **Vertex–Triangle Incidence Lower Bound from `A₆`:**
Every degree-`6` vertex belongs to `6` distinct unit triangles and every other vertex of
`triangleVertices A` belongs to at least `1`, yielding
`6 * |A₆| + |triangleVertices A \ A₆| ≤ 3 * |unitTriangles A|`. -/
theorem six_mul_degSix_add_sdiff_le_three_mul_unitTriangles {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) :
    6 * (A.filter (fun p => (unitNeighbors A p).card = 6)).card +
      (triangleVertices A \ A.filter (fun p => (unitNeighbors A p).card = 6)).card ≤
      3 * (unitTriangles A).card := by
  classical
  set A6 : Finset Plane := A.filter (fun p => (unitNeighbors A p).card = 6)
  set V : Finset Plane := triangleVertices A
  set I : Finset (Plane × Finset Plane) :=
    (A ×ˢ unitTriangles A).filter (fun p => p.1 ∈ p.2)
  -- Count `I` by triangles: each `T ∈ unitTriangles A` has `T ⊆ A` and `T.card = 3`.
  have hI_tri : I.card = 3 * (unitTriangles A).card := by
    have hmap := Finset.card_eq_sum_card_fiberwise (s := I) (t := unitTriangles A)
      (f := Prod.snd) (fun x hx => (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).2)
    rw [hmap]
    have hfib : ∀ T ∈ unitTriangles A,
        ({x ∈ I | x.2 = T} : Finset (Plane × Finset Plane)).card = 3 := by
      intro T hT
      rcases mem_unitTriangles_tc.1 hT with ⟨hTA, hTcard, _⟩
      have hbij : ({x ∈ I | x.2 = T} : Finset (Plane × Finset Plane)).card = T.card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro ⟨p, T'⟩ hx
          rcases Finset.mem_filter.1 hx with ⟨hxI, rfl⟩
          exact (Finset.mem_filter.1 hxI).2
        · intro ⟨p₁, T₁⟩ h₁ ⟨p₂, T₂⟩ h₂ hp
          have hT₁ := (Finset.mem_filter.1 h₁).2
          have hT₂ := (Finset.mem_filter.1 h₂).2
          exact Prod.ext hp (hT₁.trans hT₂.symm)
        · intro p hpT
          exact ⟨(p, T), Finset.mem_filter.2 ⟨Finset.mem_filter.2
            ⟨Finset.mem_product.2 ⟨hTA hpT, hT⟩, hpT⟩, rfl⟩, rfl⟩
      rw [hbij, hTcard]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Count `I` by vertices: `I.card = ∑ p ∈ A, |{T ∈ unitTriangles A | p ∈ T}|`.
  have hI_vert : I.card = ∑ p ∈ A, ((unitTriangles A).filter (fun T => p ∈ T)).card := by
    have hmap := Finset.card_eq_sum_card_fiberwise (s := I) (t := A)
      (f := Prod.fst) (fun x hx => (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).1)
    rw [hmap]
    refine Finset.sum_congr rfl fun p hpA => ?_
    refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
    · intro ⟨p', T⟩ hx
      rcases Finset.mem_filter.1 hx with ⟨hxI, rfl⟩
      exact Finset.mem_filter.2 ⟨(Finset.mem_product.1 (Finset.mem_filter.1 hxI).1).2,
        (Finset.mem_filter.1 hxI).2⟩
    · intro ⟨p₁, T₁⟩ h₁ ⟨p₂, T₂⟩ h₂ hT
      have hp₁ := (Finset.mem_filter.1 h₁).2
      have hp₂ := (Finset.mem_filter.1 h₂).2
      exact Prod.ext (hp₁.trans hp₂.symm) hT
    · intro T hT
      rcases Finset.mem_filter.1 hT with ⟨hTtri, hpT⟩
      exact ⟨(p, T), Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨hpA, hTtri⟩, hpT⟩, rfl⟩, rfl⟩
  -- Every `p ∈ A6` lies in at least `6` unit triangles.
  have hA6_six : ∀ p ∈ A6, 6 ≤ ((unitTriangles A).filter (fun T => p ∈ T)).card := by
    intro p hp6
    rcases Finset.mem_filter.1 hp6 with ⟨hpA, hdeg6⟩
    have hneN : (unitNeighbors A p).Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨q₀, hq₀⟩ := hneN
    rcases unitNeighbors_degSix_eq_rot60_orbit hsep (by omega) hq₀ with ⟨_, horb, hconsec⟩
    set u : Plane := q₀ - p
    have hu_norm : ‖u‖ = 1 := by
      have hq₀' := (mem_unitNeighbors.1 hq₀).2.2
      rw [← dist_eq_norm, dist_comm]; exact hq₀'
    have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; linarith
    let v : Fin 6 → Plane := fun j => p + (rot60Vec^[j.1]) u
    have hv_inj : Function.Injective v := fun j₁ j₂ h =>
      rot60Vec_iterate_inj_tc hu_ne (add_left_cancel h)
    have hv_memN : ∀ j : Fin 6, v j ∈ unitNeighbors A p := fun j => by
      rw [horb]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
    let nxt : Fin 6 → Fin 6 := fun j => ⟨(j.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩
    have hv_nxt : ∀ j : Fin 6, v (nxt j) = p + (rot60Vec^[j.1 + 1]) u := by
      intro j
      dsimp only [v, nxt]
      fin_cases j <;> simp [rot60Vec_iterate_six_tc]
    let tri : Fin 6 → Finset Plane := fun j => {p, v j, v (nxt j)}
    have htri_mem : ∀ j : Fin 6, tri j ∈ (unitTriangles A).filter (fun T => p ∈ T) := by
      intro j
      have hv1 := mem_unitNeighbors.1 (hv_memN j)
      have hv2 := mem_unitNeighbors.1 (hv_memN (nxt j))
      have hd12 : dist (v j) (v (nxt j)) = 1 := by
        rw [hv_nxt j]; exact hconsec j
      have hne12 : v j ≠ v (nxt j) := by
        intro h; rw [h, dist_self] at hd12; linarith
      refine Finset.mem_filter.2 ⟨mem_unitTriangles_tc.2 ⟨?_, ?_, ?_⟩, Finset.mem_insert_self _ _⟩
      · intro x hx
        simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hpA
        · exact hv1.1
        · exact hv2.1
      · dsimp only [tri]
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne12]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        push Not
        exact ⟨hv1.2.1.symm, hv2.2.1.symm⟩
      · intro x hx y hy hxy
        simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact absurd rfl hxy
        · exact hv1.2.2
        · exact hv2.2.2
        · rw [dist_comm]; exact hv1.2.2
        · exact absurd rfl hxy
        · exact hd12
        · rw [dist_comm]; exact hv2.2.2
        · rw [dist_comm]; exact hd12
        · exact absurd rfl hxy
    have htri_inj : Function.Injective tri := by
      intro j₁ j₂ heq
      -- Both `v j₁` and `v (nxt j₁)` lie in `{v j₂, v (nxt j₂)}`, forcing `{j₁, nxt j₁} = {j₂, nxt j₂}` in `Fin 6`.
      have hpair_eq : ({v j₁, v (nxt j₁)} : Finset Plane) = {v j₂, v (nxt j₂)} := by
        have h1 : (tri j₁).erase p = {v j₁, v (nxt j₁)} := by
          dsimp only [tri]
          rw [Finset.erase_insert]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          push Not
          exact ⟨(mem_unitNeighbors.1 (hv_memN j₁)).2.1.symm,
            (mem_unitNeighbors.1 (hv_memN (nxt j₁))).2.1.symm⟩
        have h2 : (tri j₂).erase p = {v j₂, v (nxt j₂)} := by
          dsimp only [tri]
          rw [Finset.erase_insert]
          simp only [Finset.mem_insert, Finset.mem_singleton]
          push Not
          exact ⟨(mem_unitNeighbors.1 (hv_memN j₂)).2.1.symm,
            (mem_unitNeighbors.1 (hv_memN (nxt j₂))).2.1.symm⟩
        rw [← h1, ← h2, heq]
      have hm1 : v j₁ ∈ ({v j₂, v (nxt j₂)} : Finset Plane) := by
        rw [← hpair_eq]; exact Finset.mem_insert_self _ _
      have hm2 : v (nxt j₁) ∈ ({v j₂, v (nxt j₂)} : Finset Plane) := by
        rw [← hpair_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h1 | h1
      · exact hv_inj h1
      · have h1' : j₁ = nxt j₂ := hv_inj h1
        rcases hm2 with h2 | h2
        · have h2' : nxt j₁ = j₂ := hv_inj h2
          -- In `Fin 6`, `nxt (nxt j₂) = j₂` is impossible (`(j₂ + 2) % 6 ≠ j₂`).
          exfalso
          have hval := congrArg Fin.val h2'
          rw [h1'] at hval
          dsimp only [nxt] at hval
          omega
        · have h2' : nxt j₁ = nxt j₂ := hv_inj h2
          exfalso
          have hval1 := congrArg Fin.val h1'
          have hval2 := congrArg Fin.val h2'
          dsimp only [nxt] at hval1 hval2
          omega
    calc 6 = (Finset.univ : Finset (Fin 6)).card := by simp
      _ ≤ ((unitTriangles A).filter (fun T => p ∈ T)).card :=
            Finset.card_le_card_of_injOn tri (fun j _ => htri_mem j) (fun _ _ _ _ h => htri_inj h)
  -- Every `p ∈ V \ A6` lies in `A` and in at least `1` unit triangle.
  have hVA : V ⊆ A := by
    intro p hp
    rcases Finset.mem_biUnion.1 hp with ⟨T, hT, hpT⟩
    exact (mem_unitTriangles_tc.1 hT).1 hpT
  have hV_one : ∀ p ∈ V \ A6, 1 ≤ ((unitTriangles A).filter (fun T => p ∈ T)).card := by
    intro p hp
    rcases Finset.mem_biUnion.1 (Finset.mem_sdiff.1 hp).1 with ⟨T, hT, hpT⟩
    exact Finset.card_pos.2 ⟨T, Finset.mem_filter.2 ⟨hT, hpT⟩⟩
  have hdisj : Disjoint A6 (V \ A6) := Finset.disjoint_sdiff
  have hunion_sub : A6 ∪ (V \ A6) ⊆ A :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.Subset.trans Finset.sdiff_subset hVA)
  calc 6 * A6.card + (V \ A6).card
      = (∑ _p ∈ A6, 6) + (∑ _p ∈ V \ A6, 1) := by simp [mul_comm]
    _ ≤ (∑ p ∈ A6, ((unitTriangles A).filter (fun T => p ∈ T)).card) +
          (∑ p ∈ V \ A6, ((unitTriangles A).filter (fun T => p ∈ T)).card) :=
          Nat.add_le_add (Finset.sum_le_sum hA6_six) (Finset.sum_le_sum hV_one)
    _ = ∑ p ∈ A6 ∪ (V \ A6), ((unitTriangles A).filter (fun T => p ∈ T)).card :=
          (Finset.sum_union hdisj).symm
    _ ≤ ∑ p ∈ A, ((unitTriangles A).filter (fun T => p ∈ T)).card :=
          Finset.sum_le_sum_of_subset hunion_sub
    _ = 3 * (unitTriangles A).card := by rw [← hI_vert, hI_tri]

/-- **Degree-`6` Triangle Lower Bound (`2 |A₆| ≤ |T₁(A)|`):** -/
theorem two_mul_card_degSix_le_card_unitTriangles {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) :
    2 * (A.filter (fun p => (unitNeighbors A p).card = 6)).card ≤ (unitTriangles A).card := by
  have h := six_mul_degSix_add_sdiff_le_three_mul_unitTriangles hsep
  omega

/-- **Exact Edge–Triangle Incidence Conservation Identity (`∀ A : Finset Plane`):**
`3 |T₁(A)| + |E_∂(T₁)| + 2 |E₀(A)| = 2 |E_unit(A)|`. -/
theorem three_mul_card_unitTriangles_eq_two_mul_unitEdges {A : Finset Plane} :
    3 * (unitTriangles A).card + (boundaryTriangleEdges A).card +
      2 * (nonTriangleUnitEdges A).card = 2 * (incidentUnitEdges A A).card := by
  classical
  set E := incidentUnitEdges A A
  set J : Finset (Sym2 Plane × Finset Plane) :=
    (E ×ˢ unitTriangles A).filter (fun x => ∃ p ∈ x.2, ∃ q ∈ x.2, s(p, q) = x.1)
  -- Count `J` by triangles: every `T ∈ unitTriangles A` has exactly `3` edges in `E`.
  have hJ_tri : J.card = 3 * (unitTriangles A).card := by
    have hmap := Finset.card_eq_sum_card_fiberwise (s := J) (t := unitTriangles A)
      (f := Prod.snd) (fun x hx => (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).2)
    rw [hmap]
    have hfib : ∀ T ∈ unitTriangles A,
        ({x ∈ J | x.2 = T} : Finset (Sym2 Plane × Finset Plane)).card = 3 := by
      intro T hT
      rcases mem_unitTriangles_tc.1 hT with ⟨hTA, hTcard, hTdist⟩
      rcases Finset.card_eq_three.1 hTcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
      have he_mem : ∀ {x y : Plane}, x ∈ ({a, b, c} : Finset Plane) → y ∈ ({a, b, c} : Finset Plane) →
          x ≠ y → s(x, y) ∈ E := by
        intro x y hx hy hxy
        exact mem_incidentUnitEdges_iff.2 ⟨hTA hx, hTA hy, hxy, hTdist x hx y hy hxy, Or.inl (hTA hx)⟩
      have ha_in : a ∈ ({a, b, c} : Finset Plane) := by simp
      have hb_in : b ∈ ({a, b, c} : Finset Plane) := by simp
      have hc_in : c ∈ ({a, b, c} : Finset Plane) := by simp
      have hset : ({x ∈ J | x.2 = {a, b, c}} : Finset (Sym2 Plane × Finset Plane)) =
          {(s(a, b), {a, b, c}), (s(a, c), {a, b, c}), (s(b, c), {a, b, c})} := by
        ext ⟨e, T'⟩
        simp only [J, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨heE, _⟩, p, hp, q, hq, rfl⟩, rfl⟩
          have hpq : p ≠ q := by
            rcases mem_incidentUnitEdges_iff.1 heE with ⟨_, _, hne, _, _⟩
            exact hne
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
          rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
          · exact absurd rfl hpq
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inl ⟨Sym2.eq_swap, rfl⟩
          · exact absurd rfl hpq
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨Sym2.eq_swap, rfl⟩)
          · exact Or.inr (Or.inr ⟨Sym2.eq_swap, rfl⟩)
          · exact absurd rfl hpq
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨he_mem ha_in hb_in hab, hT⟩, a, ha_in, b, hb_in, rfl⟩, rfl⟩
          · exact ⟨⟨⟨he_mem ha_in hc_in hac, hT⟩, a, ha_in, c, hc_in, rfl⟩, rfl⟩
          · exact ⟨⟨⟨he_mem hb_in hc_in hbc, hT⟩, b, hb_in, c, hc_in, rfl⟩, rfl⟩
      rw [hset, Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h
        have hs := (Prod.mk.inj h).1
        rcases Sym2.eq_iff.1 hs with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact hab h1
        · exact hac h1
      · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, and_true]
        push Not
        refine ⟨?_, ?_⟩
        · intro hs; rcases Sym2.eq_iff.1 hs with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hbc h2
          · exact hac h1
        · intro hs; rcases Sym2.eq_iff.1 hs with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hab h1
          · exact hac h1
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
  -- Count `J` by edges: `J.card = ∑ e ∈ E, t(e)`.
  have hJ_edge : J.card =
      ∑ e ∈ E, ((unitTriangles A).filter (fun T => ∃ p ∈ T, ∃ q ∈ T, s(p, q) = e)).card := by
    have hmap := Finset.card_eq_sum_card_fiberwise (s := J) (t := E)
      (f := Prod.fst) (fun x hx => (Finset.mem_product.1 (Finset.mem_filter.1 hx).1).1)
    rw [hmap]
    refine Finset.sum_congr rfl fun e he => ?_
    refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
    · intro ⟨e', T⟩ hx
      rcases Finset.mem_filter.1 hx with ⟨hxJ, rfl⟩
      exact Finset.mem_filter.2 ⟨(Finset.mem_product.1 (Finset.mem_filter.1 hxJ).1).2,
        (Finset.mem_filter.1 hxJ).2⟩
    · intro ⟨e₁, T₁⟩ h₁ ⟨e₂, T₂⟩ h₂ hT
      have he₁ := (Finset.mem_filter.1 h₁).2
      have he₂ := (Finset.mem_filter.1 h₂).2
      exact Prod.ext (he₁.trans he₂.symm) hT
    · intro T hT
      rcases Finset.mem_filter.1 hT with ⟨hTtri, hinc⟩
      exact ⟨(e, T), Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨he, hTtri⟩, hinc⟩, rfl⟩, rfl⟩
  -- Pointwise conservation on `e ∈ E`: `t(e) + (if t(e)=1 then 1 else 0) + 2*(if t(e)=0 then 1 else 0) = 2`.
  have hpoint : ∑ e ∈ E,
      (((unitTriangles A).filter (fun T => ∃ p ∈ T, ∃ q ∈ T, s(p, q) = e)).card +
        (if ((unitTriangles A).filter (fun T => ∃ p ∈ T, ∃ q ∈ T, s(p, q) = e)).card = 1
          then 1 else 0) +
        2 * (if ((unitTriangles A).filter (fun T => ∃ p ∈ T, ∃ q ∈ T, s(p, q) = e)).card = 0
          then 1 else 0)) = ∑ _e ∈ E, 2 := by
    refine Finset.sum_congr rfl fun e he => ?_
    have hle2 := card_unitTriangles_containing_edge_le_two he
    split_ifs <;> omega
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, smul_eq_mul, mul_comm E.card 2] at hpoint
  have hbd : (∑ e ∈ E, if ((unitTriangles A).filter (fun T => ∃ p ∈ T, ∃ q ∈ T, s(p, q) = e)).card = 1
      then 1 else 0) = (boundaryTriangleEdges A).card := by
    simp [boundaryTriangleEdges, E, Finset.sum_boole]
  have hnt : (∑ e ∈ E, if ((unitTriangles A).filter (fun T => ∃ p ∈ T, ∃ q ∈ T, s(p, q) = e)).card = 0
      then 1 else 0) = (nonTriangleUnitEdges A).card := by
    simp [nonTriangleUnitEdges, E, Finset.sum_boole]
  rw [← hJ_edge, hJ_tri, hbd, hnt] at hpoint
  exact hpoint

/-- **Exact Zero-Topology Triangle–Degree–Boundary Conservation Law (`IsSeparated' 1 A`):**
`3 |T₁(A)| + ∑_{p ∈ A} (6 - d₁(p)) + |E_∂(T₁)| + 2 |E₀(A)| = 6 |A|`. -/
theorem unitTriangle_degree_conservation {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) :
    3 * (unitTriangles A).card + (∑ p ∈ A, (6 - (unitNeighbors A p).card)) +
      (boundaryTriangleEdges A).card + 2 * (nonTriangleUnitEdges A).card = 6 * A.card := by
  have htri := three_mul_card_unitTriangles_eq_two_mul_unitEdges (A := A)
  have hhand := two_mul_card_unitEdges_eq_sum_deg_tc A
  have hsum6 : ∑ p ∈ A, (unitNeighbors A p).card + ∑ p ∈ A, (6 - (unitNeighbors A p).card) =
      6 * A.card := by
    rw [← Finset.sum_add_distrib]
    have hcongr : ∑ p ∈ A, ((unitNeighbors A p).card + (6 - (unitNeighbors A p).card)) =
        ∑ _p ∈ A, 6 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      have hd6 : (unitNeighbors A p).card ≤ 6 := unitNeighbor_card_le_six hsep
      omega
    rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- **Unconditional Harborth-Type Triangle Upper Bound (`∀ n ≥ 3`, ZERO `h n < ⊤`):**
Every `n`-minimiser (`n ≥ 3`) has strictly fewer than
`2 n - (π / (3 √3)) * (1 + 2 c_n) * minDiam n + 2 / 3` unit equilateral triangles.
*(Note: at exact unit distance `η = 0`, `(2 / 3)` times Harborth 1974 gives a sharper universal
`√n`-subtraction constant `≈ 2.309 √n` vs. `≈ 0.635 √n` at `c_n = 0` here.)* -/
theorem card_unitTriangles_lt_two_mul_sub_diam_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((unitTriangles A).card : ℝ) <
      2 * (n : ℝ) - (Real.pi / (3 * Real.sqrt 3)) * (1 + 2 * secondOrderDefect n) * minDiam n + 2 / 3 := by
  have hle_nat : 3 * (unitTriangles A).card ≤ 2 * (incidentUnitEdges A A).card := by
    have h := three_mul_card_unitTriangles_eq_two_mul_unitEdges (A := A)
    omega
  have hle_real : 3 * ((unitTriangles A).card : ℝ) ≤ 2 * ((incidentUnitEdges A A).card : ℝ) := by
    exact_mod_cast hle_nat
  have hed := card_unitEdges_lt_three_mul_sub_diam_of_isMinimiser hn hA
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hcoef : (2 / 3 : ℝ) * (Real.pi / (2 * Real.sqrt 3)) = Real.pi / (3 * Real.sqrt 3) := by
    field_simp [hrt3.ne']
  have hscaled : (2 / 3 : ℝ) * ((Real.pi / (2 * Real.sqrt 3)) * (1 + 2 * secondOrderDefect n) * minDiam n) =
      (Real.pi / (3 * Real.sqrt 3)) * (1 + 2 * secondOrderDefect n) * minDiam n := by
    rw [← mul_assoc, ← mul_assoc, hcoef]
  linarith

/-! ### 2. Straight-Chain & Extreme-Point Cable Obstructions Under `h n < ⊤` -/

/-- **Positive-Span Master Lemma for Non-Extreme Vertices (`∀ n ≥ 4`, `h n < ⊤`):**
Every strictly non-extreme vertex `p ∈ A \ extremePts A` of an `n`-minimiser under `h n < ⊤`
has a unit neighbor strictly in every open half-space `{q | 0 < ⟨q - p, w⟩}` (`w ≠ 0`). -/
theorem exists_pos_inner_unitNeighbor_of_not_mem_extremePts_of_h_lt_top {n : ℕ}
    (hn : 4 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p w : Plane} (hp : p ∈ A \ BezdekFodor8.extremePts A) (hw : w ≠ 0) :
    ∃ q ∈ unitNeighbors A p, 0 < inner ℝ (q - p) w := by
  classical
  by_contra hno
  push Not at hno
  set S : Finset Plane := {p}
  have hS : S ⊆ A \ BezdekFodor8.extremePts A := Finset.singleton_subset_iff.2 hp
  let v : Plane → Plane := fun x => if x = p then w else 0
  have hzero : ∀ x, x ∉ S → v x = 0 := fun x hx => by
    have hxp : x ≠ p := fun h => hx (Finset.mem_singleton.2 h)
    dsimp only [v]
    rw [ite_eq_right hxp]
  have hnonneg : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dist x y = 1 → (x ∈ S ∨ y ∈ S) →
      (0 : ℝ) ≤ inner ℝ (x - y) (v x - v y) := by
    intro x hx y hy hxy hd1 hmem
    rcases hmem with hxS | hyS
    · have hxp : x = p := Finset.mem_singleton.1 hxS
      subst hxp
      have hyN : y ∈ unitNeighbors A x := mem_unitNeighbors.2 ⟨hy, hxy.symm, hd1⟩
      have hvx : v x = w := by dsimp only [v]; rw [ite_eq_left rfl]
      have hvy : v y = 0 := by dsimp only [v]; rw [ite_eq_right hxy.symm]
      rw [hvx, hvy, sub_zero]
      have hle := hno y hyN
      have hneg : inner ℝ (x - y) w = -inner ℝ (y - x) w := by
        rw [← inner_neg_left, neg_sub]
      linarith
    · have hyp : y = p := Finset.mem_singleton.1 hyS
      subst hyp
      have hxN : x ∈ unitNeighbors A y :=
        mem_unitNeighbors.2 ⟨hx, hxy, by rwa [dist_comm]⟩
      have hvx : v x = 0 := by dsimp only [v]; rw [ite_eq_right hxy]
      have hvy : v y = w := by dsimp only [v]; rw [ite_eq_left rfl]
      rw [hvx, hvy, zero_sub, inner_neg_right]
      have hle := hno x hxN
      linarith
  have hvp0 := pinned_interior_no_nonneg_mode hn hh hA hS v hzero hnonneg p (Finset.mem_singleton_self p)
  dsimp only [v] at hvp0
  rw [ite_eq_left rfl] at hvp0
  exact hw hvp0

private lemma inner_perp_eq_det2_tc (u v : Plane) :
    inner ℝ v (!₂[-u 1, u 0] : Plane) = BezdekFodor8.det2 u v := by
  rw [inner_plane_tc]
  simp only [BezdekFodor8.det2, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma perp_ne_zero_tc {u : Plane} (hu : u ≠ 0) : (!₂[-u 1, u 0] : Plane) ≠ 0 := by
  intro h
  apply hu
  apply plane_ext_tc
  · have h1 := congrArg (fun z : Plane => z 1) h
    simpa using h1
  · have h0 := congrArg (fun z : Plane => z 0) h
    simp only [Matrix.cons_val_zero, PiLp.zero_apply, neg_eq_zero] at h0
    exact h0

/-- **No Interior Degree-`3` Collinear Unit-Neighbor Pair Under `h n < ⊤` (`∀ n ≥ 4`):** -/
theorem no_collinear_unitNeighbors_of_mem_interiorDegThree_of_h_lt_top {n : ℕ}
    (hn : 4 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ : Plane} (hp : p ∈ interiorDegThree A)
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p) (hne : q₁ ≠ q₂) :
    BezdekFodor8.det2 (q₁ - p) (q₂ - p) ≠ 0 := by
  classical
  intro hdet
  rcases Finset.mem_filter.1 hp with ⟨hp_int, hdeg3⟩
  have hsub : ({q₁, q₂} : Finset Plane) ⊆ unitNeighbors A p := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · exact hq₁
    · rw [Finset.mem_singleton.1 hx']; exact hq₂
  have hcard12 : ({q₁, q₂} : Finset Plane).card = 2 := Finset.card_pair hne
  have hsdiff : ((unitNeighbors A p) \ {q₁, q₂}).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card hsub
    omega
  rcases Finset.card_eq_one.1 hsdiff with ⟨q₃, hq₃_eq⟩
  have hq₃_in : q₃ ∈ unitNeighbors A p := by
    have hmem : q₃ ∈ (unitNeighbors A p) \ {q₁, q₂} := by rw [hq₃_eq]; exact Finset.mem_singleton_self q₃
    exact (Finset.mem_sdiff.1 hmem).1
  have hN_eq : unitNeighbors A p = {q₁, q₂, q₃} := by
    ext x
    constructor
    · intro hx
      by_cases hx1 : x = q₁
      · simp [hx1]
      · by_cases hx2 : x = q₂
        · simp [hx2]
        · have hxs : x ∈ (unitNeighbors A p) \ {q₁, q₂} :=
            Finset.mem_sdiff.2 ⟨hx, by simp [hx1, hx2]⟩
          rw [hq₃_eq] at hxs
          simp [Finset.mem_singleton.1 hxs]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hq₁
      · exact hq₂
      · exact hq₃_in
  have hu1_ne : q₁ - p ≠ 0 := sub_ne_zero.2 (mem_unitNeighbors.1 hq₁).2.1
  set w₀ : Plane := !₂[-(q₁ - p) 1, (q₁ - p) 0]
  have hw₀_ne : w₀ ≠ 0 := perp_ne_zero_tc hu1_ne
  set w : Plane := if 0 ≤ BezdekFodor8.det2 (q₁ - p) (q₃ - p) then -w₀ else w₀
  have hw_ne : w ≠ 0 := by
    dsimp only [w]; split_ifs
    · exact neg_ne_zero.2 hw₀_ne
    · exact hw₀_ne
  obtain ⟨q, hqN, hq_pos⟩ :=
    exists_pos_inner_unitNeighbor_of_not_mem_extremePts_of_h_lt_top hn hh hA hp_int hw_ne
  rw [hN_eq] at hqN
  simp only [Finset.mem_insert, Finset.mem_singleton] at hqN
  have hdet11 : BezdekFodor8.det2 (q₁ - p) (q₁ - p) = 0 := by simp [BezdekFodor8.det2]; ring
  rcases hqN with rfl | rfl | rfl
  · dsimp only [w, w₀] at hq_pos
    split_ifs at hq_pos
    · rw [inner_neg_right, inner_perp_eq_det2_tc, hdet11] at hq_pos; linarith
    · rw [inner_perp_eq_det2_tc, hdet11] at hq_pos; linarith
  · dsimp only [w, w₀] at hq_pos
    split_ifs at hq_pos
    · rw [inner_neg_right, inner_perp_eq_det2_tc, hdet] at hq_pos; linarith
    · rw [inner_perp_eq_det2_tc, hdet] at hq_pos; linarith
  · dsimp only [w, w₀] at hq_pos
    split_ifs at hq_pos with hsign
    · rw [inner_neg_right, inner_perp_eq_det2_tc] at hq_pos; linarith
    · rw [inner_perp_eq_det2_tc] at hq_pos; linarith

/-- **Contrapositive T-Junction Release Theorem (`∀ n ≥ 4`):**
Any interior degree-`3` vertex carrying two collinear unit neighbors immediately forces `h n = ⊤`. -/
theorem h_eq_top_of_interiorDegThree_collinear_pair {n : ℕ} (hn : 4 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ : Plane} (hp : p ∈ interiorDegThree A)
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p) (hne : q₁ ≠ q₂)
    (hdet : BezdekFodor8.det2 (q₁ - p) (q₂ - p) = 0) :
    h n = ⊤ := by
  by_contra hne_top
  exact no_collinear_unitNeighbors_of_mem_interiorDegThree_of_h_lt_top hn
    (lt_top_iff_ne_top.2 hne_top) hA hp hq₁ hq₂ hne hdet

/-- **Interior Degree-`4` Strict X-Bracing Theorem Under `h n < ⊤` (`∀ n ≥ 4`):**
Any interior degree-`4` vertex carrying a collinear/antipodal unit-neighbor pair `{q₁, q₂}` must
have its remaining two unit neighbors `q₃, q₄` strictly on opposite sides of the line `q₁ - p`. -/
theorem opposite_sides_of_mem_interiorDegFour_antipodal_of_h_lt_top {n : ℕ}
    (hn : 4 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ q₃ q₄ : Plane} (hp : p ∈ interiorDegFour A)
    (hN : unitNeighbors A p = {q₁, q₂, q₃, q₄})
    (hdet : BezdekFodor8.det2 (q₁ - p) (q₂ - p) = 0) :
    BezdekFodor8.det2 (q₁ - p) (q₃ - p) * BezdekFodor8.det2 (q₁ - p) (q₄ - p) < 0 := by
  rcases Finset.mem_filter.1 hp with ⟨hp_int, _⟩
  have hq₁ : q₁ ∈ unitNeighbors A p := by rw [hN]; simp
  have hu1_ne : q₁ - p ≠ 0 := sub_ne_zero.2 (mem_unitNeighbors.1 hq₁).2.1
  set w₀ : Plane := !₂[-(q₁ - p) 1, (q₁ - p) 0]
  have hw₀_ne : w₀ ≠ 0 := perp_ne_zero_tc hu1_ne
  have hdet11 : BezdekFodor8.det2 (q₁ - p) (q₁ - p) = 0 := by simp [BezdekFodor8.det2]; ring
  -- Apply master lemma to `+w₀`: some neighbor has `0 < det2 (q₁ - p) (q - p)`.
  obtain ⟨qa, hqa, hqa_pos⟩ :=
    exists_pos_inner_unitNeighbor_of_not_mem_extremePts_of_h_lt_top hn hh hA hp_int hw₀_ne
  rw [inner_perp_eq_det2_tc] at hqa_pos
  -- Apply master lemma to `-w₀`: some neighbor has `det2 (q₁ - p) (q - p) < 0`.
  obtain ⟨qb, hqb, hqb_pos⟩ :=
    exists_pos_inner_unitNeighbor_of_not_mem_extremePts_of_h_lt_top hn hh hA hp_int
      (neg_ne_zero.2 hw₀_ne)
  rw [inner_neg_right, inner_perp_eq_det2_tc] at hqb_pos
  rw [hN] at hqa hqb
  simp only [Finset.mem_insert, Finset.mem_singleton] at hqa hqb
  have hpos34 : 0 < BezdekFodor8.det2 (q₁ - p) (q₃ - p) ∨
      0 < BezdekFodor8.det2 (q₁ - p) (q₄ - p) := by
    rcases hqa with rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · exact Or.inl hqa_pos
    · exact Or.inr hqa_pos
  have hneg34 : BezdekFodor8.det2 (q₁ - p) (q₃ - p) < 0 ∨
      BezdekFodor8.det2 (q₁ - p) (q₄ - p) < 0 := by
    rcases hqb with rfl | rfl | rfl | rfl
    · linarith
    · linarith
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hpos34 with h3p | h4p <;> rcases hneg34 with h3n | h4n
  · linarith
  · nlinarith only [h3p, h4n]
  · nlinarith only [h4p, h3n]
  · linarith

/-- **Complete Extreme-Point ↔ Diametral-Partner Characterization Under `h n < ⊤` (`∀ n ≥ 2`):**
For every `n ≥ 2` with `h n < ⊤` and every `p ∈ A` of an `n`-minimiser `A`, `p ∈ extremePts A`
if and only if `p` has at least one diametral partner in `A`. -/
theorem mem_extremePts_iff_diamPartners_nonempty_of_h_lt_top {n : ℕ}
    (hn : 2 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p : Plane} (hpA : p ∈ A) :
    p ∈ BezdekFodor8.extremePts A ↔ (diamPartners A p).Nonempty := by
  classical
  constructor
  · intro hpE
    have hp_not : p ∉ convexHull ℝ ((A.erase p : Finset Plane) : Set Plane) :=
      (Finset.mem_filter.1 hpE).2
    have hK_closed : IsClosed (convexHull ℝ ((A.erase p : Finset Plane) : Set Plane)) :=
      ((A.erase p).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
    obtain ⟨L, u, hLp, hLu⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hK_closed hp_not
    set e0 : Plane := !₂[1, 0]
    set e1 : Plane := !₂[0, 1]
    set ν : Plane := !₂[L e0, L e1]
    have hL_inner : ∀ x : Plane, L x = inner ℝ x ν := by
      intro x
      have hx_decomp : x = x 0 • e0 + x 1 • e1 := by
        apply plane_ext_tc <;> simp [e0, e1]
      conv_lhs => rw [hx_decomp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, inner_plane_tc]
      simp [ν]
    set w : Plane := -ν
    have hpos_er : ∀ q ∈ A.erase p, 0 < inner ℝ (p - q) w := by
      intro q hq
      have hLq : L p < L q := lt_trans hLp (hLu q (subset_convexHull ℝ _ hq))
      rw [hL_inner p, hL_inner q] at hLq
      dsimp only [w]
      rw [inner_neg_right, inner_sub_left]
      linarith
    have her_ne : (A.erase p).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hc := Finset.card_erase_of_mem hpA
      rw [hemp, Finset.card_empty, hA.1.1] at hc
      omega
    obtain ⟨q₀, hq₀⟩ := her_ne
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hpos := hpos_er q₀ hq₀
      rw [hw0, inner_zero_right] at hpos
      exact lt_irrefl 0 hpos
    rcases no_strut_cable_cone_escape hn hh hA hpA hw_ne with ⟨q, hqN, hneg⟩ | ⟨q, hqD, _⟩
    · have hq_er : q ∈ A.erase p :=
        Finset.mem_erase.2 ⟨(mem_unitNeighbors.1 hqN).2.1, (mem_unitNeighbors.1 hqN).1⟩
      have hpos := hpos_er q hq_er
      linarith
    · exact ⟨q, hqD⟩
  · rintro ⟨q, hqD⟩
    rcases mem_diamPartners.1 hqD with ⟨hqA, _, hdD⟩
    exact mem_extremePts_of_diamPartner_nonempty hpA hqA hdD

/-- **Upgraded Extreme-Point + Degree-`1` Leaf Cable Lower Bound (`∀ n ≥ 3`, `h n < ⊤`):**
Combines `mem_extremePts_iff_diamPartners_nonempty_of_h_lt_top` (`d_D ≥ 1` on `extremePts A`)
with Cycle 23's `two_le_diamPartners_opposite_sides_of_degOne_of_h_lt_top` (`d_D ≥ 2` on
unit-degree-`1` leaves `A₁ ⊆ extremePts A`) to prove
`|extremePts A| + |A₁| ≤ 2 |diamEdges A|`. -/
theorem card_extremePts_add_degOne_le_two_mul_diamEdges_of_h_lt_top {n : ℕ}
    (hn : 3 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    (BezdekFodor8.extremePts A).card +
      (A.filter (fun p => (unitNeighbors A p).card = 1)).card ≤ 2 * (diamEdges A).card := by
  classical
  set E : Finset Plane := BezdekFodor8.extremePts A
  set A1 : Finset Plane := A.filter (fun p => (unitNeighbors A p).card = 1)
  -- Cable handshake: `∑ p ∈ A, (diamPartners A p).card = 2 * (diamEdges A).card`.
  set D_cab : Finset (Plane × Plane) :=
    (A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 = Metric.diam (A : Set Plane))
  have hD_sum : D_cab.card = ∑ p ∈ A, (diamPartners A p).card := by
    have hbij : D_cab.card = ∑ p ∈ A, (D_cab.filter (fun e => e.1 = p)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨a, b⟩
        simp only [D_cab, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
        constructor
        · intro h; exact ⟨a, h.1.1, h, rfl⟩
        · rintro ⟨p, _, h, _⟩; exact h
      · intro p _ q _ hpq
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e hep heq
        exact hpq ((Finset.mem_filter.1 hep).2.symm.trans (Finset.mem_filter.1 heq).2)
    rw [hbij]
    refine Finset.sum_congr rfl fun p hpA => ?_
    refine Finset.card_bij (fun e _ => e.2) ?_ ?_ ?_
    · intro ⟨a, b⟩ he
      rcases Finset.mem_filter.1 he with ⟨heD, rfl⟩
      rcases Finset.mem_filter.1 heD with ⟨hab, hne, hd⟩
      exact mem_diamPartners.2 ⟨(Finset.mem_product.1 hab).2, hne.symm, hd⟩
    · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hbe
      have ha₁ := (Finset.mem_filter.1 h₁).2
      have ha₂ := (Finset.mem_filter.1 h₂).2
      exact Prod.ext (ha₁.trans ha₂.symm) hbe
    · intro q hq
      rcases mem_diamPartners.1 hq with ⟨hqA, hqp, hd⟩
      refine ⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨hpA, hqA⟩, hqp.symm, hd⟩, rfl⟩, rfl⟩
  have hD_edges : D_cab.card = 2 * (diamEdges A).card := by
    have hmap := Finset.card_eq_sum_card_fiberwise (s := D_cab) (t := diamEdges A)
      (f := fun e : Plane × Plane => s(e.1, e.2)) (by
        intro ⟨p, q⟩ he
        unfold diamEdges
        exact Finset.mem_image_of_mem _ he)
    rw [hmap]
    have hconst : ∀ e ∈ diamEdges A,
        ({x ∈ D_cab | s(x.1, x.2) = e} : Finset (Plane × Plane)).card = 2 := by
      intro e he
      unfold diamEdges at he
      rcases Finset.mem_image.1 he with ⟨⟨p, q⟩, hpqD, rfl⟩
      rcases Finset.mem_filter.1 hpqD with ⟨hpqA, hpq_ne, hdD⟩
      rcases Finset.mem_product.1 hpqA with ⟨hpA, hqA⟩
      have heq_set : ({x ∈ D_cab | s(x.1, x.2) = s(p, q)} : Finset (Plane × Plane)) =
          {(p, q), (q, p)} := by
        ext ⟨a, b⟩
        simp only [D_cab, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨⟨⟨hpA, hqA⟩, hpq_ne, hdD⟩, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨⟨⟨hqA, hpA⟩, hpq_ne.symm, by rwa [dist_comm]⟩, Or.inr ⟨rfl, rfl⟩⟩
      rw [heq_set, Finset.card_pair]
      intro hswap
      exact hpq_ne (Prod.mk.inj hswap).1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  -- `A1 ⊆ E`, every `p ∈ E` has `d_D(p) ≥ 1`, and every `p ∈ A1` has `d_D(p) ≥ 2`.
  have hA1_prop : ∀ p ∈ A1, p ∈ E ∧ 2 ≤ (diamPartners A p).card := by
    intro p hp1
    rcases Finset.mem_filter.1 hp1 with ⟨hpA, hdeg1⟩
    rcases Finset.card_eq_one.1 hdeg1 with ⟨q, hq_eq⟩
    have hres := two_le_diamPartners_opposite_sides_of_degOne_of_h_lt_top hn hh hA hpA hq_eq
    exact ⟨hres.1, hres.2.2⟩
  have hA1_sub_E : A1 ⊆ E := fun p hp1 => (hA1_prop p hp1).1
  have hE_ge1 : ∀ p ∈ E, 1 ≤ (diamPartners A p).card := fun p hpE =>
    Finset.card_pos.2 ((mem_extremePts_iff_diamPartners_nonempty_of_h_lt_top (by omega) hh hA
      (BezdekFodor8.extremePts_subset A hpE)).1 hpE)
  have hsum_ge : E.card + A1.card ≤ ∑ p ∈ E, (diamPartners A p).card := by
    have hsplit : E.card + A1.card = ∑ p ∈ E, (1 + if p ∈ A1 then 1 else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_boole]
      have hfilt : E.filter (fun p => p ∈ A1) = A1 := by
        ext p; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨hA1_sub_E h, h⟩⟩
      rw [hfilt]
      simp
    rw [hsplit]
    refine Finset.sum_le_sum fun p hpE => ?_
    by_cases hp1 : p ∈ A1
    · rw [ite_eq_left hp1]; exact (hA1_prop p hp1).2
    · rw [ite_eq_right hp1]; exact hE_ge1 p hpE
  calc E.card + A1.card
      ≤ ∑ p ∈ E, (diamPartners A p).card := hsum_ge
    _ ≤ ∑ p ∈ A, (diamPartners A p).card :=
          Finset.sum_le_sum_of_subset (BezdekFodor8.extremePts_subset A)
    _ = 2 * (diamEdges A).card := by rw [← hD_sum, hD_edges]

end Erdos103
