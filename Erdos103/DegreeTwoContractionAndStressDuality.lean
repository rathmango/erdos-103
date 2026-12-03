/-
Copyright (c) 2026 Mingyu Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Tensegrity
public import Erdos103.GlobalRigidityAndHullSharp
public import Erdos103.InfinitesimalRigidityAndSharpMaxwell
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Low-Degree Stress/Flex Dichotomy & Virtual Length-2 Strut Midpoint Contraction (`DegreeTwoContractionAndStressDuality`)

Self-contained `sorry`-free formalization (Cycle 26 Track 26-1C; zero edits to any frozen module):

1. `IsValidSubTensegrity`, `subBilateralFlex`, `IsSubEquilibriumStress`, `subActiveNeighbors`:
   general planar sub-tensegrity definitions over symmetric irreflexive disjoint edge sets `(S, C)`
   (cf. Roth–Whiteley 1981, Connelly–Whiteley 1996).
2. `three_le_finrank_subBilateralFlex`: `3 ≤ finrank ℝ (subBilateralFlex V S C)` for `2 ≤ V.card`
   (classical planar rigid-motion kernel, cf. Maxwell 1864).
3. `low_degree_flex_or_zero_stress_dichotomy` (`3 ≤ V.card`):
   for any `p ∈ V` with `(subActiveNeighbors V S C p).card ≤ 2`,
   - collinear `insert p (subActiveNeighbors V S C p)` forces `4 ≤ finrank ℝ (subBilateralFlex V S C)`;
   - non-collinear `insert p (subActiveNeighbors V S C p)` forces every equilibrium stress `(s, c)`
     to vanish identically on all edges incident to `p`.
4. `midpoint_strut_contraction_equiv` (cf. Stiemke 1915, Connelly–Whiteley 1996): for an exact
   `180°` strut midpoint `q₁ + q₂ = 2 • p` with `N_S(p) = {q₁, q₂}`, `N_C(p) = ∅`, `(q₁, q₂) ∉ S ∪ C`:
   - positive equilibrium self-stresses biject with `(V.erase p, S_virt, C)` via `s_virt q₁ q₂ = s p q₁ / 2`;
   - `finrank ℝ (subBilateralFlex V S C) = finrank ℝ (subBilateralFlex (V.erase p) S_virt C) + 1`;
   - the strict Stiemke condition (`E_+ = ∅`) holds on `(V, S, C)` iff it holds on `(V.erase p, S_virt, C)`.
-/

open scoped BigOperators Classical

@[expose] public section

namespace Erdos103

/-! ### 0. Public Definitions -/

/-- Validity predicate for a general planar tensegrity `(V, S, C)` with symmetric irreflexive
disjoint strut and cable edge sets inside `V ×ˢ V`. -/
def IsValidSubTensegrity (V : Finset Plane) (S C : Finset (Plane × Plane)) : Prop :=
  S ⊆ V ×ˢ V ∧ C ⊆ V ×ˢ V ∧ Disjoint S C ∧
  (∀ e ∈ S, e.1 ≠ e.2 ∧ (e.2, e.1) ∈ S) ∧
  (∀ e ∈ C, e.1 ≠ e.2 ∧ (e.2, e.1) ∈ C)

/-- Bilateral infinitesimal flex subspace `v : V → Plane` of a general tensegrity `(V, S, C)`. -/
noncomputable def subBilateralFlex (V : Finset Plane) (S C : Finset (Plane × Plane)) :
    Submodule ℝ (V → Plane) where
  carrier := {v | ∀ e ∈ S ∪ C, ∀ (h1 : e.1 ∈ V) (h2 : e.2 ∈ V),
    inner ℝ (e.1 - e.2) (v ⟨e.1, h1⟩ - v ⟨e.2, h2⟩) = 0}
  zero_mem' := by
    intro e _ h1 h2
    simp
  add_mem' := by
    intro u v hu hv e he h1 h2
    have h1u := hu e he h1 h2
    have h1v := hv e he h1 h2
    change inner ℝ (e.1 - e.2) ((u ⟨e.1, h1⟩ + v ⟨e.1, h1⟩) - (u ⟨e.2, h2⟩ + v ⟨e.2, h2⟩)) = 0
    have hsub : (u ⟨e.1, h1⟩ + v ⟨e.1, h1⟩) - (u ⟨e.2, h2⟩ + v ⟨e.2, h2⟩) =
        (u ⟨e.1, h1⟩ - u ⟨e.2, h2⟩) + (v ⟨e.1, h1⟩ - v ⟨e.2, h2⟩) := by abel
    rw [hsub, inner_add_right, h1u, h1v, add_zero]
  smul_mem' := by
    intro r u hu e he h1 h2
    have h1u := hu e he h1 h2
    change inner ℝ (e.1 - e.2) (r • u ⟨e.1, h1⟩ - r • u ⟨e.2, h2⟩) = 0
    rw [← smul_sub, real_inner_smul_right, h1u, mul_zero]

/-- Symmetric equilibrium self-stress `(s, c)` supported strictly on `(S, C)` (with `s, c = 0` outside
`S, C` respectively and `∑ q ∈ V, (s p q - c p q) • (p - q) = 0` at every `p ∈ V`). -/
def IsSubEquilibriumStress (V : Finset Plane) (S C : Finset (Plane × Plane))
    (s c : Plane → Plane → ℝ) : Prop :=
  (∀ x y, s x y = s y x) ∧ (∀ x y, c x y = c y x) ∧
  (∀ x y, (x, y) ∉ S → s x y = 0) ∧ (∀ x y, (x, y) ∉ C → c x y = 0) ∧
  (∀ p ∈ V, ∑ q ∈ V, (s p q - c p q) • (p - q) = 0)

/-- Active neighbors of `p` in `S ∪ C` inside `V.erase p`. -/
noncomputable def subActiveNeighbors (V : Finset Plane) (S C : Finset (Plane × Plane))
    (p : Plane) : Finset Plane :=
  (V.erase p).filter (fun q => (p, q) ∈ S ∪ C ∨ (q, p) ∈ S ∪ C)

/-! ### 1. Private Planar Algebra Helpers -/

private lemma plane_ext_dt {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma inner_plane_dt (u v : Plane) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private def perp2DT (u : Plane) : Plane := !₂[-u 1, u 0]

private lemma inner_self_perp2DT (u : Plane) :
    inner ℝ u (perp2DT u) = 0 := by
  rw [inner_plane_dt]
  simp only [perp2DT, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma perp2DT_sub (p q : Plane) :
    perp2DT (p - q) = perp2DT p - perp2DT q := by
  apply plane_ext_dt
  · simp [perp2DT]; ring
  · simp [perp2DT]

private lemma perp2DT_ne_zero {u : Plane} (hu : u ≠ 0) : perp2DT u ≠ 0 := by
  intro h
  apply hu
  apply plane_ext_dt
  · have h1 := congrArg (fun v : Plane => v 1) h
    simpa [perp2DT] using h1
  · have h0 := congrArg (fun v : Plane => v 0) h
    have hu1 : -u 1 = 0 := by simpa [perp2DT] using h0
    simp only [PiLp.zero_apply]
    linarith

private lemma norm_sq_dt (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  have h := real_inner_self_eq_norm_sq u
  rw [inner_plane_dt] at h
  linarith

private lemma decomp_orth_dt {u w : Plane} (hu : u ≠ 0) (h0 : inner ℝ u w = 0) :
    w = (inner ℝ (perp2DT u) w / ‖u‖ ^ 2) • perp2DT u := by
  have hnsq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
  have hnsq_eq : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := (norm_sq_dt u).symm
  rw [inner_plane_dt] at h0
  apply plane_ext_dt
  · simp only [PiLp.smul_apply, smul_eq_mul, perp2DT, Matrix.cons_val_zero]
    rw [inner_plane_dt]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hnsq]
    linear_combination -w 0 * hnsq_eq + u 0 * h0
  · simp only [PiLp.smul_apply, smul_eq_mul, perp2DT, Matrix.cons_val_one]
    rw [inner_plane_dt]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hnsq]
    linear_combination -w 1 * hnsq_eq + u 1 * h0

private lemma inner_perp2DT_self_dt (u : Plane) :
    inner ℝ (perp2DT u) (perp2DT u) = ‖u‖ ^ 2 := by
  rw [inner_plane_dt, norm_sq_dt]
  simp only [perp2DT, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-! ### 2. Rigid `se(2)` Lower Bound (`2 ≤ V.card`) -/

/-- **Rigid `se(2)` Lower Bound for General Sub-Tensegrities (`2 ≤ V.card`):** -/
theorem three_le_finrank_subBilateralFlex {V : Finset Plane} {S C : Finset (Plane × Plane)}
    (hV : 2 ≤ V.card) :
    3 ≤ Module.finrank ℝ (subBilateralFlex V S C) := by
  have h1lt : 1 < V.card := by omega
  obtain ⟨p₀, hp₀, p₁, hp₁, hne⟩ := Finset.one_lt_card.1 h1lt
  let emb : (Plane × ℝ) →ₗ[ℝ] subBilateralFlex V S C :=
    { toFun := fun ⟨u₀, α⟩ =>
        ⟨fun x : V => u₀ + α • perp2DT (x.1 - p₀), by
          intro e _ h1 h2
          have hdiff : (u₀ + α • perp2DT (e.1 - p₀)) - (u₀ + α • perp2DT (e.2 - p₀)) =
              α • perp2DT (e.1 - e.2) := by
            have hsub : (e.1 - p₀) - (e.2 - p₀) = e.1 - e.2 := by abel
            rw [add_sub_add_left_eq_sub, ← smul_sub, ← perp2DT_sub, hsub]
          rw [hdiff, real_inner_smul_right, inner_self_perp2DT, mul_zero]⟩
      map_add' := fun ⟨u₀, α⟩ ⟨v₀, β⟩ => by
        apply Subtype.ext; ext x i
        simp only [Submodule.coe_add, Pi.add_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun r ⟨u₀, α⟩ => by
        apply Subtype.ext; ext x i
        simp only [SetLike.val_smul, Pi.smul_apply, Prod.smul_mk, RingHom.id_apply,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring }
  have hemb_inj : Function.Injective emb := by
    intro ⟨u₀, α⟩ ⟨v₀, β⟩ h
    have h0 : u₀ + α • perp2DT (p₀ - p₀) = v₀ + β • perp2DT (p₀ - p₀) :=
      congrFun (congrArg Subtype.val h) ⟨p₀, hp₀⟩
    have hp0_zero : perp2DT (p₀ - p₀) = 0 := by
      rw [sub_self]; apply plane_ext_dt <;> simp [perp2DT]
    have hu : u₀ = v₀ := by
      rw [hp0_zero, smul_zero, add_zero, smul_zero, add_zero] at h0
      exact h0
    have h1 : u₀ + α • perp2DT (p₁ - p₀) = v₀ + β • perp2DT (p₁ - p₀) :=
      congrFun (congrArg Subtype.val h) ⟨p₁, hp₁⟩
    rw [hu] at h1
    have hsmul : (α - β) • perp2DT (p₁ - p₀) = 0 := by
      have h1' : α • perp2DT (p₁ - p₀) = β • perp2DT (p₁ - p₀) := add_left_cancel h1
      rw [sub_smul, h1', sub_self]
    have hperp_ne : perp2DT (p₁ - p₀) ≠ 0 := perp2DT_ne_zero (sub_ne_zero.2 hne.symm)
    have hα : α = β := sub_eq_zero.1 ((smul_eq_zero.1 hsmul).resolve_right hperp_ne)
    exact Prod.ext hu hα
  have hdim_le : Module.finrank ℝ (Plane × ℝ) ≤ Module.finrank ℝ (subBilateralFlex V S C) :=
    LinearMap.finrank_le_finrank_of_injective hemb_inj
  have hdim_dom : Module.finrank ℝ (Plane × ℝ) = 3 := by
    rw [Module.finrank_prod, Module.finrank_self]
    have hP : Module.finrank ℝ Plane = 2 := by simp [Plane]
    omega
  omega

/-! ### 3. Exact Low-Degree Stress/Flex Dichotomy (`3 ≤ V.card`) -/

/-- **Exact Low-Degree Stress/Flex Dichotomy (`3 ≤ V.card`):**
For any valid tensegrity `(V, S, C)` (`3 ≤ V.card`) and `p ∈ V` with `(subActiveNeighbors V S C p).card ≤ 2`:
1. If `Collinear ℝ (insert p (subActiveNeighbors V S C p) : Set Plane)` (`deg = 0`, `deg = 1`, or
   collinear `deg = 2` including `180°` midpoints), then `4 ≤ Module.finrank ℝ (subBilateralFlex V S C)`.
2. If `¬ Collinear ℝ (insert p (subActiveNeighbors V S C p) : Set Plane)` (non-collinear `deg = 2`),
   then EVERY equilibrium stress `(s, c)` vanishes identically on all edges incident to `p`. -/
theorem low_degree_flex_or_zero_stress_dichotomy {V : Finset Plane}
    {S C : Finset (Plane × Plane)} (hvalid : IsValidSubTensegrity V S C) (hV : 3 ≤ V.card)
    {p : Plane} (hp : p ∈ V) (hdeg : (subActiveNeighbors V S C p).card ≤ 2) :
    (Collinear ℝ (insert p (subActiveNeighbors V S C p) : Set Plane) ∧
        4 ≤ Module.finrank ℝ (subBilateralFlex V S C)) ∨
      (¬ Collinear ℝ (insert p (subActiveNeighbors V S C p) : Set Plane) ∧
        ∀ s c : Plane → Plane → ℝ, IsSubEquilibriumStress V S C s c →
          ∀ q ∈ V, s p q = 0 ∧ s q p = 0 ∧ c p q = 0 ∧ c q p = 0) := by
  classical
  rcases hvalid with ⟨hS_sub, hC_sub, hdisj, hS_sym, hC_sym⟩
  set N := subActiveNeighbors V S C p
  by_cases hcol : Collinear ℝ (insert p (N : Set Plane))
  · left
    refine ⟨hcol, ?_⟩
    -- Obtain a nonzero vector `w` orthogonal to `p - q` for every `q ∈ N`.
    have hex_w : ∃ w : Plane, w ≠ 0 ∧ ∀ q ∈ N, inner ℝ (p - q) w = 0 := by
      rcases N.eq_empty_or_nonempty with hN_emp | ⟨q₀, hq₀⟩
      · refine ⟨!₂[1, 0], ?_, fun q hq => by rw [hN_emp] at hq; simp at hq⟩
        intro h0
        have := congrArg (fun v : Plane => v 0) h0
        simp at this
      · have hq0_ne : q₀ ≠ p := (Finset.mem_erase.1 (Finset.mem_filter.1 hq₀).1).1
        refine ⟨perp2DT (p - q₀), perp2DT_ne_zero (sub_ne_zero.2 hq0_ne.symm), fun q hq => ?_⟩
        -- Since `p, q₀, q ∈ insert p N` and `Collinear ℝ (insert p N)`, `p - q` is a scalar multiple of `p - q₀`.
        have hp_in : p ∈ insert p (N : Set Plane) := Set.mem_insert p _
        have hq0_in : q₀ ∈ insert p (N : Set Plane) := Set.mem_insert_of_mem p hq₀
        have hq_in : q ∈ insert p (N : Set Plane) := Set.mem_insert_of_mem p hq
        rcases (collinear_iff_of_mem hp_in).1 hcol with ⟨v, hv⟩
        obtain ⟨r0, hr0⟩ := hv q₀ hq0_in
        obtain ⟨rq, hrq⟩ := hv q hq_in
        have hr0_ne : r0 ≠ 0 := by
          intro h0
          rw [h0, zero_smul, zero_vadd] at hr0
          exact hq0_ne hr0
        have hr : p - q = (rq / r0) • (p - q₀) := by
          have h1 : q₀ - p = r0 • v := by rw [hr0, vadd_eq_add, add_sub_cancel_right]
          have h2 : q - p = rq • v := by rw [hrq, vadd_eq_add, add_sub_cancel_right]
          have h3 : p - q₀ = (-r0) • v := by rw [← neg_sub, h1, neg_smul]
          have h4 : p - q = (-rq) • v := by rw [← neg_sub, h2, neg_smul]
          rw [h4, h3, smul_smul]
          congr 1
          field_simp [hr0_ne]
        rw [hr, real_inner_smul_left, inner_self_perp2DT, mul_zero]
    obtain ⟨w, hw_ne, hw_orth⟩ := hex_w
    -- Pick two distinct points `p₀, p₁ ∈ V.erase p` (possible since `3 ≤ V.card`).
    have hcard_er : 2 ≤ (V.erase p).card := by
      rw [Finset.card_erase_of_mem hp]; omega
    obtain ⟨p₀, hp₀_er, p₁, hp₁_er, hp01⟩ := Finset.one_lt_card.1 (by omega : 1 < (V.erase p).card)
    have hp₀_V : p₀ ∈ V := Finset.mem_of_mem_erase hp₀_er
    have hp₁_V : p₁ ∈ V := Finset.mem_of_mem_erase hp₁_er
    have hp₀_ne : p₀ ≠ p := (Finset.mem_erase.1 hp₀_er).1
    have hp₁_ne : p₁ ≠ p := (Finset.mem_erase.1 hp₁_er).1
    -- Define a 4D linear embedding `(Plane × ℝ) × ℝ →ₗ[ℝ] subBilateralFlex V S C`.
    let emb : ((Plane × ℝ) × ℝ) →ₗ[ℝ] subBilateralFlex V S C :=
      { toFun := fun ⟨⟨u₀, α⟩, t⟩ =>
          ⟨fun x : V => u₀ + α • perp2DT (x.1 - p₀) + (if x.1 = p then t • w else 0), by
            intro e he h1 h2
            have hrigid : inner ℝ (e.1 - e.2)
                ((u₀ + α • perp2DT (e.1 - p₀)) - (u₀ + α • perp2DT (e.2 - p₀))) = 0 := by
              have hdiff : (u₀ + α • perp2DT (e.1 - p₀)) - (u₀ + α • perp2DT (e.2 - p₀)) =
                  α • perp2DT (e.1 - e.2) := by
                have hsub : (e.1 - p₀) - (e.2 - p₀) = e.1 - e.2 := by abel
                rw [add_sub_add_left_eq_sub, ← smul_sub, ← perp2DT_sub, hsub]
              rw [hdiff, real_inner_smul_right, inner_self_perp2DT, mul_zero]
            have hne_e : e.1 ≠ e.2 := by
              rcases Finset.mem_union.1 he with hS | hC
              · exact (hS_sym e hS).1
              · exact (hC_sym e hC).1
            have hsplit :
                (u₀ + α • perp2DT (e.1 - p₀) + (if e.1 = p then t • w else 0)) -
                (u₀ + α • perp2DT (e.2 - p₀) + (if e.2 = p then t • w else 0)) =
                ((u₀ + α • perp2DT (e.1 - p₀)) - (u₀ + α • perp2DT (e.2 - p₀))) +
                ((if e.1 = p then t • w else 0) - (if e.2 = p then t • w else 0)) := by abel
            rw [hsplit, inner_add_right, hrigid, zero_add]
            by_cases h1p : e.1 = p
            · have h2p : e.2 ≠ p := fun h => hne_e (h1p.trans h.symm)
              simp only [h1p, h2p, ↓reduceIte, sub_zero, real_inner_smul_right]
              have he2_N : e.2 ∈ N := by
                refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨h2p, h2⟩, Or.inl ?_⟩
                have he_eq : (p, e.2) = e := Prod.ext h1p.symm rfl
                rwa [he_eq]
              rw [hw_orth e.2 he2_N, mul_zero]
            · by_cases h2p : e.2 = p
              · simp only [h1p, h2p, ↓reduceIte, zero_sub, inner_neg_right, real_inner_smul_right]
                have he1_N : e.1 ∈ N := by
                  refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨h1p, h1⟩, Or.inr ?_⟩
                  have he_eq : (e.1, p) = e := Prod.ext rfl h2p.symm
                  rwa [he_eq]
                have hsym_orth : inner ℝ (e.1 - p) w = 0 := by
                  rw [show e.1 - p = -(p - e.1) by abel, inner_neg_left, hw_orth e.1 he1_N, neg_zero]
                rw [hsym_orth, mul_zero, neg_zero]
              · simp [h1p, h2p]⟩
        map_add' := fun ⟨⟨u₀, α⟩, t₁⟩ ⟨⟨v₀, β⟩, t₂⟩ => by
          apply Subtype.ext; ext x i
          by_cases hxp : x.1 = p
          · simp only [Submodule.coe_add, Pi.add_apply, hxp, ↓reduceIte,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          · simp only [Submodule.coe_add, Pi.add_apply, hxp, ↓reduceIte,
              PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
            ring
        map_smul' := fun r ⟨⟨u₀, α⟩, t⟩ => by
          apply Subtype.ext; ext x i
          by_cases hxp : x.1 = p
          · simp only [SetLike.val_smul, Pi.smul_apply, Prod.smul_mk, RingHom.id_apply, hxp,
              ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            ring
          · simp only [SetLike.val_smul, Pi.smul_apply, Prod.smul_mk, RingHom.id_apply, hxp,
              ↓reduceIte, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
            ring }
    have hemb_inj : Function.Injective emb := by
      intro ⟨⟨u₀, α⟩, t₁⟩ ⟨⟨v₀, β⟩, t₂⟩ h
      have h0 : u₀ + α • perp2DT (p₀ - p₀) = v₀ + β • perp2DT (p₀ - p₀) := by
        have := congrFun (congrArg Subtype.val h) ⟨p₀, hp₀_V⟩
        simpa [emb, hp₀_ne] using this
      have hp0_zero : perp2DT (p₀ - p₀) = 0 := by
        rw [sub_self]; apply plane_ext_dt <;> simp [perp2DT]
      have hu : u₀ = v₀ := by
        rw [hp0_zero, smul_zero, add_zero, smul_zero, add_zero] at h0
        exact h0
      have h1 : u₀ + α • perp2DT (p₁ - p₀) = v₀ + β • perp2DT (p₁ - p₀) := by
        have := congrFun (congrArg Subtype.val h) ⟨p₁, hp₁_V⟩
        simpa [emb, hp₁_ne] using this
      rw [hu] at h1
      have hα : α = β := by
        have hsmul : (α - β) • perp2DT (p₁ - p₀) = 0 := by
          have h1' : α • perp2DT (p₁ - p₀) = β • perp2DT (p₁ - p₀) := add_left_cancel h1
          rw [sub_smul, h1', sub_self]
        exact sub_eq_zero.1 ((smul_eq_zero.1 hsmul).resolve_right (perp2DT_ne_zero (sub_ne_zero.2 hp01.symm)))
      have hp_eq : u₀ + α • perp2DT (p - p₀) + t₁ • w = v₀ + β • perp2DT (p - p₀) + t₂ • w := by
        have := congrFun (congrArg Subtype.val h) ⟨p, hp⟩
        simpa [emb] using this
      rw [hu, hα] at hp_eq
      have ht : t₁ = t₂ := by
        have ht' : t₁ • w = t₂ • w := add_left_cancel hp_eq
        have hsmul : (t₁ - t₂) • w = 0 := by rw [sub_smul, ht', sub_self]
        exact sub_eq_zero.1 ((smul_eq_zero.1 hsmul).resolve_right hw_ne)
      exact Prod.ext (Prod.ext hu hα) ht
    have hdim_le : Module.finrank ℝ ((Plane × ℝ) × ℝ) ≤ Module.finrank ℝ (subBilateralFlex V S C) :=
      LinearMap.finrank_le_finrank_of_injective hemb_inj
    have hdim_dom : Module.finrank ℝ ((Plane × ℝ) × ℝ) = 4 := by
      rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
      have hP : Module.finrank ℝ Plane = 2 := by simp [Plane]
      omega
    omega
  · right
    refine ⟨hcol, ?_⟩
    -- Non-collinear `insert p N` with `N.card ≤ 2` forces `N.card = 2`, say `N = {q₁, q₂}`.
    have hN_card : N.card = 2 := by
      by_contra hne2
      have hle1 : N.card ≤ 1 := by omega
      have h1 := Finset.card_le_one.1 hle1
      have hcol_le2 : Collinear ℝ (insert p (N : Set Plane)) := by
        rcases N.eq_empty_or_nonempty with h0 | ⟨q₀, hq₀⟩
        · rw [h0]; simp [collinear_singleton]
        · have hNeq : N = {q₀} := by
            ext x; simp only [Finset.mem_singleton]
            exact ⟨fun hx => h1 x hx q₀ hq₀, fun hx => hx ▸ hq₀⟩
          rw [hNeq]; simp [collinear_pair]
      exact hcol hcol_le2
    obtain ⟨q₁, q₂, hq12, hN_eq⟩ := Finset.card_eq_two.1 hN_card
    have hq1_N : q₁ ∈ N := by rw [hN_eq]; simp
    have hq2_N : q₂ ∈ N := by rw [hN_eq]; simp
    have hq1_V : q₁ ∈ V := Finset.mem_of_mem_erase (Finset.mem_filter.1 hq1_N).1
    have hq2_V : q₂ ∈ V := Finset.mem_of_mem_erase (Finset.mem_filter.1 hq2_N).1
    have hq1_ne : q₁ ≠ p := (Finset.mem_erase.1 (Finset.mem_filter.1 hq1_N).1).1
    have hq2_ne : q₂ ≠ p := (Finset.mem_erase.1 (Finset.mem_filter.1 hq2_N).1).1
    -- Non-collinearity of `{p, q₁, q₂}` gives `det(p - q₁, p - q₂) ≠ 0`.
    have hdet_ne : (p - q₁) 0 * (p - q₂) 1 - (p - q₁) 1 * (p - q₂) 0 ≠ 0 := by
      intro hdet0
      apply hcol
      rw [hN_eq]
      rw [collinear_iff_of_mem (Set.mem_insert p _)]
      refine ⟨p - q₁, fun x hx => ?_⟩
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | hx | hx
      · rw [hx]; exact ⟨0, by simp⟩
      · rw [hx]; exact ⟨-1, by simp [vadd_eq_add]⟩
      · rw [hx]
        have hne0 : (p - q₁) 0 ≠ 0 ∨ (p - q₁) 1 ≠ 0 := by
          by_contra hall; push Not at hall
          exact hq1_ne.symm (sub_eq_zero.1 (plane_ext_dt hall.1 hall.2))
        rcases hne0 with h0 | h1
        · refine ⟨-(p - q₂) 0 / (p - q₁) 0, ?_⟩
          apply plane_ext_dt
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
            have h0' : p 0 - q₁ 0 ≠ 0 := by simpa [PiLp.sub_apply] using h0
            field_simp [h0']; ring
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
            have h0' : p 0 - q₁ 0 ≠ 0 := by simpa [PiLp.sub_apply] using h0
            simp only [PiLp.sub_apply] at hdet0
            field_simp [h0']
            linear_combination -hdet0
        · refine ⟨-(p - q₂) 1 / (p - q₁) 1, ?_⟩
          apply plane_ext_dt
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
            have h1' : p 1 - q₁ 1 ≠ 0 := by simpa [PiLp.sub_apply] using h1
            simp only [PiLp.sub_apply] at hdet0
            field_simp [h1']
            linear_combination hdet0
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
            have h1' : p 1 - q₁ 1 ≠ 0 := by simpa [PiLp.sub_apply] using h1
            field_simp [h1']; ring
    intro s c hstress
    rcases hstress with ⟨hs_sym, hc_sym, hs_supp, hc_supp, hbal⟩
    -- Every `q ∈ V \ {q₁, q₂}` has `s p q = 0` and `c p q = 0`.
    have hzero_out : ∀ q ∈ V, q ≠ q₁ → q ≠ q₂ → s p q = 0 ∧ c p q = 0 := by
      intro q hqV hq1 hq2
      by_cases hqp : q = p
      · subst hqp
        have hns : (q, q) ∉ S := fun h => (hS_sym _ h).1 rfl
        have hnc : (q, q) ∉ C := fun h => (hC_sym _ h).1 rfl
        exact ⟨hs_supp _ _ hns, hc_supp _ _ hnc⟩
      · have hnotN : q ∉ N := by rw [hN_eq]; simp [hq1, hq2]
        have hnotSC : (p, q) ∉ S ∪ C := by
          intro hmem
          exact hnotN (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hqp, hqV⟩, Or.inl hmem⟩)
        exact ⟨hs_supp _ _ (fun h => hnotSC (Finset.mem_union_left _ h)),
          hc_supp _ _ (fun h => hnotSC (Finset.mem_union_right _ h))⟩
    -- Reduce force balance at `p` to `{q₁, q₂}`.
    have hbal_p := hbal p hp
    have hpair_sub : ({q₁, q₂} : Finset Plane) ⊆ V := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hbal_pair : (s p q₁ - c p q₁) • (p - q₁) + (s p q₂ - c p q₂) • (p - q₂) = 0 := by
      have hsum_eq : ∑ q ∈ V, (s p q - c p q) • (p - q) =
          ∑ q ∈ ({q₁, q₂} : Finset Plane), (s p q - c p q) • (p - q) := by
        symm
        refine Finset.sum_subset hpair_sub fun q hqV hqnot => ?_
        have hq1 : q ≠ q₁ := fun h => hqnot (by simp [h])
        have hq2 : q ≠ q₂ := fun h => hqnot (by simp [h])
        rcases hzero_out q hqV hq1 hq2 with ⟨hs0, hc0⟩
        rw [hs0, hc0, sub_self, zero_smul]
      rw [hsum_eq, Finset.sum_pair hq12] at hbal_p
      exact hbal_p
    -- Linear independence forces `s p q₁ - c p q₁ = 0` and `s p q₂ - c p q₂ = 0`.
    have h0x := congrArg (fun v : Plane => v 0) hbal_pair
    have h0y := congrArg (fun v : Plane => v 1) hbal_pair
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0x h0y
    have ha1 : s p q₁ - c p q₁ = 0 := by
      have hmul : (s p q₁ - c p q₁) * ((p - q₁) 0 * (p - q₂) 1 - (p - q₁) 1 * (p - q₂) 0) = 0 := by
        linear_combination (p - q₂) 1 * h0x - (p - q₂) 0 * h0y
      exact (mul_eq_zero.1 hmul).resolve_right hdet_ne
    have ha2 : s p q₂ - c p q₂ = 0 := by
      have hmul : (s p q₂ - c p q₂) * ((p - q₁) 0 * (p - q₂) 1 - (p - q₁) 1 * (p - q₂) 0) = 0 := by
        linear_combination (p - q₁) 0 * h0y - (p - q₁) 1 * h0x
      exact (mul_eq_zero.1 hmul).resolve_right hdet_ne
    have hdisj_zero : ∀ q, s p q - c p q = 0 → s p q = 0 ∧ c p q = 0 := by
      intro q hdiff
      by_cases hS : (p, q) ∈ S
      · have hnotC : (p, q) ∉ C := Finset.disjoint_left.1 hdisj hS
        have hc0 : c p q = 0 := hc_supp _ _ hnotC
        exact ⟨by linarith, hc0⟩
      · have hs0 : s p q = 0 := hs_supp _ _ hS
        exact ⟨hs0, by linarith⟩
    have hz1 := hdisj_zero q₁ ha1
    have hz2 := hdisj_zero q₂ ha2
    intro q hqV
    have hsc : s p q = 0 ∧ c p q = 0 := by
      by_cases h1 : q = q₁
      · subst h1; exact hz1
      · by_cases h2 : q = q₂
        · subst h2; exact hz2
        · exact hzero_out q hqV h1 h2
    exact ⟨hsc.1, by rw [hs_sym, hsc.1], hsc.2, by rw [hc_sym, hsc.2]⟩

/-! ### 4. Virtual Length-2 Strut Midpoint Contraction (`q₁ + q₂ = 2 • p`) -/

private lemma midpoint_part1_stress {V : Finset Plane}
    {S C : Finset (Plane × Plane)} {p q₁ q₂ : Plane}
    (hvalid : IsValidSubTensegrity V S C)
    (hp : p ∈ V) (hq₁ : q₁ ∈ V.erase p) (hq₂ : q₂ ∈ V.erase p) (hq12 : q₁ ≠ q₂)
    (hmid : q₁ + q₂ = (2 : ℝ) • p)
    (hNS : ∀ x ∈ V, (p, x) ∈ S ↔ (x = q₁ ∨ x = q₂))
    (hNC : ∀ x ∈ V, (p, x) ∉ C)
    (hno12 : (q₁, q₂) ∉ S ∧ (q₁, q₂) ∉ C) :
    let S_erase := S.filter (fun e => e.1 ≠ p ∧ e.2 ≠ p)
    let S_virt := S_erase ∪ {(q₁, q₂), (q₂, q₁)}
    ((∃ s c, IsSubEquilibriumStress V S C s c ∧
        (∀ e ∈ S, 0 < s e.1 e.2) ∧ (∀ e ∈ C, 0 < c e.1 e.2)) ↔
      (∃ s' c', IsSubEquilibriumStress (V.erase p) S_virt C s' c' ∧
        (∀ e ∈ S_virt, 0 < s' e.1 e.2) ∧ (∀ e ∈ C, 0 < c' e.1 e.2))) := by
  classical
  rcases hvalid with ⟨hS_sub, hC_sub, hdisj, hS_sym, hC_sym⟩
  intro S_erase S_virt
  have hq1_ne : q₁ ≠ p := (Finset.mem_erase.1 hq₁).1
  have hq2_ne : q₂ ≠ p := (Finset.mem_erase.1 hq₂).1
  have hq1_V : q₁ ∈ V := (Finset.mem_erase.1 hq₁).2
  have hq2_V : q₂ ∈ V := (Finset.mem_erase.1 hq₂).2
  have hpq1_S : (p, q₁) ∈ S := (hNS q₁ hq1_V).2 (Or.inl rfl)
  have hpq2_S : (p, q₂) ∈ S := (hNS q₂ hq2_V).2 (Or.inr rfl)
  have hq1p_S : (q₁, p) ∈ S := (hS_sym _ hpq1_S).2
  have hq2p_S : (q₂, p) ∈ S := (hS_sym _ hpq2_S).2
  have hno21_S : (q₂, q₁) ∉ S := fun h => hno12.1 (hS_sym _ h).2
  have hS_er_iff : ∀ x y, (x, y) ∈ S_erase ↔ (x, y) ∈ S ∧ x ≠ p ∧ y ≠ p := by
    intro x y; simp [S_erase]
  have hS_virt_iff : ∀ x y, (x, y) ∈ S_virt ↔
      ((x, y) ∈ S ∧ x ≠ p ∧ y ≠ p) ∨ (x = q₁ ∧ y = q₂) ∨ (x = q₂ ∧ y = q₁) := by
    intro x y
    simp only [S_virt, Finset.mem_union, hS_er_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  have hmid0 : q₁ 0 + q₂ 0 = 2 * p 0 := by
    have := congrArg (fun v : Plane => v 0) hmid
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hmid1 : q₁ 1 + q₂ 1 = 2 * p 1 := by
    have := congrArg (fun v : Plane => v 1) hmid
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hu_eq : q₁ - p = p - q₂ := by
    apply plane_ext_dt <;> (simp only [PiLp.sub_apply]; linarith)
  have hq12_eq : q₁ - q₂ = (2 : ℝ) • (q₁ - p) := by
    apply plane_ext_dt <;> (simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linarith)
  have hq21_eq : q₂ - q₁ = (2 : ℝ) • (q₂ - p) := by
    apply plane_ext_dt <;> (simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linarith)
  have hu_ne : q₁ - p ≠ 0 := sub_ne_zero.2 hq1_ne
  constructor
  · rintro ⟨s, c, ⟨hs_sym, hc_sym, hs_supp, hc_supp, hbal⟩, hs_pos, hc_pos⟩
    -- Force balance at `p` forces `s p q₁ = s p q₂`.
    have hw_eq : s p q₁ = s p q₂ := by
      have hbal_p := hbal p hp
      have hpair_sub : ({q₁, q₂} : Finset Plane) ⊆ V := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hsum_p : ∑ q ∈ V, (s p q - c p q) • (p - q) =
          (s p q₁) • (p - q₁) + (s p q₂) • (p - q₂) := by
        have hsub : ∑ q ∈ V, (s p q - c p q) • (p - q) =
            ∑ q ∈ ({q₁, q₂} : Finset Plane), (s p q - c p q) • (p - q) := by
          symm
          refine Finset.sum_subset hpair_sub fun q hqV hqnot => ?_
          have hq1 : q ≠ q₁ := fun h => hqnot (by simp [h])
          have hq2 : q ≠ q₂ := fun h => hqnot (by simp [h])
          have hns : (p, q) ∉ S := fun h => by
            rcases (hNS q hqV).1 h with rfl | rfl
            · exact hq1 rfl
            · exact hq2 rfl
          rw [hs_supp _ _ hns, hc_supp _ _ (hNC q hqV), sub_self, zero_smul]
        rw [hsub, Finset.sum_pair hq12, hc_supp _ _ (hNC q₁ hq1_V), hc_supp _ _ (hNC q₂ hq2_V),
          sub_zero, sub_zero]
      rw [hsum_p] at hbal_p
      have hpq1_eq : p - q₁ = -(q₁ - p) := by abel
      have hpq2_eq : p - q₂ = q₁ - p := hu_eq.symm
      rw [hpq1_eq, hpq2_eq, smul_neg] at hbal_p
      have hdiff : (s p q₂ - s p q₁) • (q₁ - p) = 0 := by
        rw [sub_smul]; abel_nf at hbal_p ⊢; exact hbal_p
      exact (sub_eq_zero.1 ((smul_eq_zero.1 hdiff).resolve_right hu_ne)).symm
    let s' : Plane → Plane → ℝ := fun x y =>
      if (x = q₁ ∧ y = q₂) ∨ (x = q₂ ∧ y = q₁) then s p q₁ / 2
      else if x = p ∨ y = p then 0
      else s x y
    refine ⟨s', c, ⟨?_, hc_sym, ?_, hc_supp, ?_⟩, ?_, hc_pos⟩
    · intro x y
      dsimp only [s']
      by_cases h12 : (x = q₁ ∧ y = q₂) ∨ (x = q₂ ∧ y = q₁)
      · have h21 : (y = q₁ ∧ x = q₂) ∨ (y = q₂ ∧ x = q₁) := by tauto
        simp [h12, h21]
      · have h21 : ¬ ((y = q₁ ∧ x = q₂) ∨ (y = q₂ ∧ x = q₁)) := by tauto
        by_cases hp' : x = p ∨ y = p
        · have hp'' : y = p ∨ x = p := by tauto
          simp [h12, h21, hp', hp'']
        · have hp'' : ¬ (y = p ∨ x = p) := by tauto
          simp [h12, h21, hp', hp'', hs_sym x y]
    · intro x y hnot
      dsimp only [s']
      rw [hS_virt_iff] at hnot
      push Not at hnot
      have h12 : ¬ ((x = q₁ ∧ y = q₂) ∨ (x = q₂ ∧ y = q₁)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hnot.2.1 rfl rfl
        · exact hnot.2.2 rfl rfl
      simp only [h12, ↓reduceIte]
      by_cases hp' : x = p ∨ y = p
      · simp [hp']
      · push Not at hp'
        simp only [hp'.1, hp'.2, or_self, ↓reduceIte]
        exact hs_supp x y (fun hS => hp'.2 (hnot.1 hS hp'.1))
    · intro v hv
      have hv_ne : v ≠ p := (Finset.mem_erase.1 hv).1
      have hv_V : v ∈ V := (Finset.mem_erase.1 hv).2
      have hbal_v := hbal v hv_V
      rw [← Finset.add_sum_erase _ _ hp] at hbal_v
      have hc_vp : c v p = 0 := by rw [hc_sym]; exact hc_supp _ _ (hNC v hv_V)
      rw [hc_vp, sub_zero] at hbal_v
      by_cases hv1 : v = q₁
      · subst v
        have hs_q1q2 : s q₁ q₂ = 0 := hs_supp _ _ hno12.1
        have hsum_er : ∑ q ∈ V.erase p, (s' q₁ q - c q₁ q) • (q₁ - q) =
            (s p q₁ / 2) • (q₁ - q₂) + ∑ q ∈ V.erase p, (s q₁ q - c q₁ q) • (q₁ - q) := by
          rw [← Finset.add_sum_erase (V.erase p) (fun q => (s' q₁ q - c q₁ q) • (q₁ - q)) hq₂,
            ← Finset.add_sum_erase (V.erase p) (fun q => (s q₁ q - c q₁ q) • (q₁ - q)) hq₂]
          have hrest : ∑ q ∈ (V.erase p).erase q₂, (s' q₁ q - c q₁ q) • (q₁ - q) =
              ∑ q ∈ (V.erase p).erase q₂, (s q₁ q - c q₁ q) • (q₁ - q) := by
            refine Finset.sum_congr rfl fun q hq => ?_
            have hq_ne2 : q ≠ q₂ := (Finset.mem_erase.1 hq).1
            have hq_nep : q ≠ p := (Finset.mem_erase.1 (Finset.mem_erase.1 hq).2).1
            have h12 : ¬ ((q₁ = q₁ ∧ q = q₂) ∨ (q₁ = q₂ ∧ q = q₁)) := by
              rintro (⟨_, rfl⟩ | ⟨h, _⟩)
              · exact hq_ne2 rfl
              · exact hq12 h
            have hp_not : ¬ (q₁ = p ∨ q = p) := by tauto
            dsimp only [s']
            rw [ite_eq_right h12, ite_eq_right hp_not]
          rw [hrest]
          have hs'12 : s' q₁ q₂ = s p q₁ / 2 := by simp [s']
          rw [hs'12, hs_q1q2]
          module
        rw [hsum_er, hq12_eq, smul_smul]
        have hhalf : s p q₁ / 2 * 2 = s q₁ p := by rw [hs_sym q₁ p]; ring
        rw [hhalf]
        exact hbal_v
      · by_cases hv2 : v = q₂
        · subst v
          have hs_q2q1 : s q₂ q₁ = 0 := hs_supp _ _ hno21_S
          have hsum_er : ∑ q ∈ V.erase p, (s' q₂ q - c q₂ q) • (q₂ - q) =
              (s p q₁ / 2) • (q₂ - q₁) + ∑ q ∈ V.erase p, (s q₂ q - c q₂ q) • (q₂ - q) := by
            rw [← Finset.add_sum_erase (V.erase p) (fun q => (s' q₂ q - c q₂ q) • (q₂ - q)) hq₁,
              ← Finset.add_sum_erase (V.erase p) (fun q => (s q₂ q - c q₂ q) • (q₂ - q)) hq₁]
            have hrest : ∑ q ∈ (V.erase p).erase q₁, (s' q₂ q - c q₂ q) • (q₂ - q) =
                ∑ q ∈ (V.erase p).erase q₁, (s q₂ q - c q₂ q) • (q₂ - q) := by
              refine Finset.sum_congr rfl fun q hq => ?_
              have hq_ne1 : q ≠ q₁ := (Finset.mem_erase.1 hq).1
              have hq_nep : q ≠ p := (Finset.mem_erase.1 (Finset.mem_erase.1 hq).2).1
              have h12 : ¬ ((q₂ = q₁ ∧ q = q₂) ∨ (q₂ = q₂ ∧ q = q₁)) := by
                rintro (⟨h, _⟩ | ⟨_, rfl⟩)
                · exact hq12 h.symm
                · exact hq_ne1 rfl
              have hp_not : ¬ (q₂ = p ∨ q = p) := by tauto
              dsimp only [s']
              rw [ite_eq_right h12, ite_eq_right hp_not]
            rw [hrest]
            have hs'21 : s' q₂ q₁ = s p q₁ / 2 := by simp [s']
            rw [hs'21, hs_q2q1]
            module
          rw [hsum_er, hq21_eq, smul_smul]
          have hhalf : s p q₁ / 2 * 2 = s q₂ p := by rw [hs_sym q₂ p, hw_eq]; ring
          rw [hhalf]
          exact hbal_v
        · have hs_vp : s v p = 0 := by
            rw [hs_sym]
            exact hs_supp _ _ (fun h => by rcases (hNS v hv_V).1 h with rfl | rfl; exact hv1 rfl; exact hv2 rfl)
          rw [hs_vp, zero_smul, zero_add] at hbal_v
          have hsum_er : ∑ q ∈ V.erase p, (s' v q - c v q) • (v - q) =
              ∑ q ∈ V.erase p, (s v q - c v q) • (v - q) := by
            refine Finset.sum_congr rfl fun q hq => ?_
            have hq_nep : q ≠ p := (Finset.mem_erase.1 hq).1
            have h12 : ¬ ((v = q₁ ∧ q = q₂) ∨ (v = q₂ ∧ q = q₁)) := by
              rintro (⟨rfl, _⟩ | ⟨rfl, _⟩); exact hv1 rfl; exact hv2 rfl
            simp [s', h12, hv_ne, hq_nep]
          rw [hsum_er]
          exact hbal_v
    · intro e he
      rcases (hS_virt_iff e.1 e.2).1 (by simpa using he) with ⟨hS, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hnot12 : ¬ ((e.1 = q₁ ∧ e.2 = q₂) ∨ (e.1 = q₂ ∧ e.2 = q₁)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hno12.1 hS
          · exact hno21_S hS
        simp only [s', hnot12, h1, h2, or_self, ↓reduceIte]
        exact hs_pos e hS
      · simp only [s', h1, h2, true_and, true_or, ↓reduceIte]
        linarith [hs_pos (p, q₁) hpq1_S]
      · simp only [s', h1, h2, true_and, or_true, ↓reduceIte]
        linarith [hs_pos (p, q₁) hpq1_S]
  · rintro ⟨s', c', ⟨hs'_sym, hc'_sym, hs'_supp, hc'_supp, hbal'⟩, hs'_pos, hc'_pos⟩
    have hq12_Sv : (q₁, q₂) ∈ S_virt := (hS_virt_iff q₁ q₂).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    let s : Plane → Plane → ℝ := fun x y =>
      if (x = p ∧ y = q₁) ∨ (x = q₁ ∧ y = p) ∨ (x = p ∧ y = q₂) ∨ (x = q₂ ∧ y = p) then
        2 * s' q₁ q₂
      else if (x = q₁ ∧ y = q₂) ∨ (x = q₂ ∧ y = q₁) then 0
      else s' x y
    refine ⟨s, c', ⟨?_, hc'_sym, ?_, hc'_supp, ?_⟩, ?_, hc'_pos⟩
    · intro x y
      dsimp only [s]
      by_cases hp' : (x = p ∧ y = q₁) ∨ (x = q₁ ∧ y = p) ∨ (x = p ∧ y = q₂) ∨ (x = q₂ ∧ y = p)
      · have hp'' : (y = p ∧ x = q₁) ∨ (y = q₁ ∧ x = p) ∨ (y = p ∧ x = q₂) ∨ (y = q₂ ∧ x = p) := by tauto
        simp [hp', hp'']
      · have hp'' : ¬ ((y = p ∧ x = q₁) ∨ (y = q₁ ∧ x = p) ∨ (y = p ∧ x = q₂) ∨ (y = q₂ ∧ x = p)) := by tauto
        by_cases h12 : (x = q₁ ∧ y = q₂) ∨ (x = q₂ ∧ y = q₁)
        · have h21 : (y = q₁ ∧ x = q₂) ∨ (y = q₂ ∧ x = q₁) := by tauto
          simp [hp', hp'', h12, h21]
        · have h21 : ¬ ((y = q₁ ∧ x = q₂) ∨ (y = q₂ ∧ x = q₁)) := by tauto
          simp [hp', hp'', h12, h21, hs'_sym x y]
    · intro x y hnot
      dsimp only [s]
      have hp' : ¬ ((x = p ∧ y = q₁) ∨ (x = q₁ ∧ y = p) ∨ (x = p ∧ y = q₂) ∨ (x = q₂ ∧ y = p)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hnot hpq1_S
        · exact hnot hq1p_S
        · exact hnot hpq2_S
        · exact hnot hq2p_S
      simp only [hp', ↓reduceIte]
      by_cases h12 : (x = q₁ ∧ y = q₂) ∨ (x = q₂ ∧ y = q₁)
      · simp [h12]
      · simp only [h12, ↓reduceIte]
        have hnot_v : (x, y) ∉ S_virt := by
          intro h
          rcases (hS_virt_iff x y).1 h with ⟨hS, _, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hnot hS
          · exact h12 (Or.inl ⟨h1, h2⟩)
          · exact h12 (Or.inr ⟨h1, h2⟩)
        exact hs'_supp x y hnot_v
    · intro v hv
      by_cases hvp : v = p
      · subst hvp
        have hpair_sub : ({q₁, q₂} : Finset Plane) ⊆ V := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hsum_p : ∑ q ∈ V, (s v q - c' v q) • (v - q) =
            ∑ q ∈ ({q₁, q₂} : Finset Plane), (s v q - c' v q) • (v - q) := by
          symm
          refine Finset.sum_subset hpair_sub fun q hqV hqnot => ?_
          have hq1 : q ≠ q₁ := fun h => hqnot (by simp [h])
          have hq2 : q ≠ q₂ := fun h => hqnot (by simp [h])
          have hns : (v, q) ∉ S := fun h => by
            rcases (hNS q hqV).1 h with rfl | rfl; exact hq1 rfl; exact hq2 rfl
          have hs0 : s v q = 0 := by
            dsimp only [s]
            have hp' : ¬ ((v = v ∧ q = q₁) ∨ (v = q₁ ∧ q = v) ∨ (v = v ∧ q = q₂) ∨ (v = q₂ ∧ q = v)) := by
              rintro (⟨_, rfl⟩ | ⟨h, _⟩ | ⟨_, rfl⟩ | ⟨h, _⟩)
              · exact hq1 rfl
              · exact hq1_ne h.symm
              · exact hq2 rfl
              · exact hq2_ne h.symm
            have h12 : ¬ ((v = q₁ ∧ q = q₂) ∨ (v = q₂ ∧ q = q₁)) := by
              rintro (⟨h, _⟩ | ⟨h, _⟩); exact hq1_ne h.symm; exact hq2_ne h.symm
            rw [ite_eq_right hp', ite_eq_right h12]
            have hnot_v : (v, q) ∉ S_virt := by
              intro h
              rcases (hS_virt_iff v q).1 h with ⟨_, hne, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hne rfl
              · exact hq1_ne h1.symm
              · exact hq2_ne h1.symm
            exact hs'_supp v q hnot_v
          rw [hs0, hc'_supp _ _ (hNC q hqV), sub_self, zero_smul]
        rw [hsum_p, Finset.sum_pair hq12, hc'_supp _ _ (hNC q₁ hq1_V), hc'_supp _ _ (hNC q₂ hq2_V),
          sub_zero, sub_zero]
        have hs1 : s v q₁ = 2 * s' q₁ q₂ := by simp [s]
        have hs2 : s v q₂ = 2 * s' q₁ q₂ := by simp [s]
        rw [hs1, hs2, show v - q₁ = -(q₁ - v) by abel, hu_eq.symm, smul_neg]
        abel
      · have hv_er : v ∈ V.erase p := Finset.mem_erase.2 ⟨hvp, hv⟩
        have hbal_v := hbal' v hv_er
        rw [← Finset.add_sum_erase _ _ hp]
        have hc_vp : c' v p = 0 := by rw [hc'_sym]; exact hc'_supp _ _ (hNC v hv)
        rw [hc_vp, sub_zero]
        by_cases hv1 : v = q₁
        · subst v
          have hs_q1p : s q₁ p = 2 * s' q₁ q₂ := by simp [s]
          have hsum_er : ∑ q ∈ V.erase p, (s q₁ q - c' q₁ q) • (q₁ - q) =
              -(s' q₁ q₂) • (q₁ - q₂) + ∑ q ∈ V.erase p, (s' q₁ q - c' q₁ q) • (q₁ - q) := by
            rw [← Finset.add_sum_erase (V.erase p) (fun q => (s q₁ q - c' q₁ q) • (q₁ - q)) hq₂,
              ← Finset.add_sum_erase (V.erase p) (fun q => (s' q₁ q - c' q₁ q) • (q₁ - q)) hq₂]
            have hrest : ∑ q ∈ (V.erase p).erase q₂, (s q₁ q - c' q₁ q) • (q₁ - q) =
                ∑ q ∈ (V.erase p).erase q₂, (s' q₁ q - c' q₁ q) • (q₁ - q) := by
              refine Finset.sum_congr rfl fun q hq => ?_
              have hq_ne2 : q ≠ q₂ := (Finset.mem_erase.1 hq).1
              have hq_nep : q ≠ p := (Finset.mem_erase.1 (Finset.mem_erase.1 hq).2).1
              have hp' : ¬ ((q₁ = p ∧ q = q₁) ∨ (q₁ = q₁ ∧ q = p) ∨ (q₁ = p ∧ q = q₂) ∨ (q₁ = q₂ ∧ q = p)) := by
                simp [hq1_ne, hq_nep]
              have h12 : ¬ ((q₁ = q₁ ∧ q = q₂) ∨ (q₁ = q₂ ∧ q = q₁)) := by
                simp [hq_ne2, hq12]
              dsimp only [s]
              rw [ite_eq_right hp', ite_eq_right h12]
            rw [hrest]
            have hs12 : s q₁ q₂ = 0 := by
              have hp' : ¬ ((q₁ = p ∧ q₂ = q₁) ∨ (q₁ = q₁ ∧ q₂ = p) ∨ (q₁ = p ∧ q₂ = q₂) ∨ (q₁ = q₂ ∧ q₂ = p)) := by
                simp [hq1_ne, hq2_ne]
              dsimp only [s]
              rw [ite_eq_right hp', ite_eq_left (Or.inl ⟨rfl, rfl⟩)]
            rw [hs12]
            module
          rw [hs_q1p, hsum_er, hbal_v, add_zero, hq12_eq]
          module
        · by_cases hv2 : v = q₂
          · subst v
            have hs_q2p : s q₂ p = 2 * s' q₁ q₂ := by simp [s]
            have hsum_er : ∑ q ∈ V.erase p, (s q₂ q - c' q₂ q) • (q₂ - q) =
                -(s' q₁ q₂) • (q₂ - q₁) + ∑ q ∈ V.erase p, (s' q₂ q - c' q₂ q) • (q₂ - q) := by
              rw [← Finset.add_sum_erase (V.erase p) (fun q => (s q₂ q - c' q₂ q) • (q₂ - q)) hq₁,
                ← Finset.add_sum_erase (V.erase p) (fun q => (s' q₂ q - c' q₂ q) • (q₂ - q)) hq₁]
              have hrest : ∑ q ∈ (V.erase p).erase q₁, (s q₂ q - c' q₂ q) • (q₂ - q) =
                  ∑ q ∈ (V.erase p).erase q₁, (s' q₂ q - c' q₂ q) • (q₂ - q) := by
                refine Finset.sum_congr rfl fun q hq => ?_
                have hq_ne1 : q ≠ q₁ := (Finset.mem_erase.1 hq).1
                have hq_nep : q ≠ p := (Finset.mem_erase.1 (Finset.mem_erase.1 hq).2).1
                have hp' : ¬ ((q₂ = p ∧ q = q₁) ∨ (q₂ = q₁ ∧ q = p) ∨ (q₂ = p ∧ q = q₂) ∨ (q₂ = q₂ ∧ q = p)) := by
                  simp [hq2_ne, hq_nep]
                have h12 : ¬ ((q₂ = q₁ ∧ q = q₂) ∨ (q₂ = q₂ ∧ q = q₁)) := by
                  simp [hq_ne1, hq12.symm]
                dsimp only [s]
                rw [ite_eq_right hp', ite_eq_right h12]
              rw [hrest]
              have hs21 : s q₂ q₁ = 0 := by
                have hp' : ¬ ((q₂ = p ∧ q₁ = q₁) ∨ (q₂ = q₁ ∧ q₁ = p) ∨ (q₂ = p ∧ q₁ = q₂) ∨ (q₂ = q₂ ∧ q₁ = p)) := by
                  simp [hq2_ne, hq1_ne]
                dsimp only [s]
                rw [ite_eq_right hp', ite_eq_left (Or.inr ⟨rfl, rfl⟩)]
              rw [hs21, hs'_sym q₂ q₁]
              module
            rw [hs_q2p, hsum_er, hbal_v, add_zero, hq21_eq]
            module
          · have hs_vp : s v p = 0 := by
              dsimp only [s]
              have hp' : ¬ ((v = p ∧ p = q₁) ∨ (v = q₁ ∧ p = p) ∨ (v = p ∧ p = q₂) ∨ (v = q₂ ∧ p = p)) := by
                simp [hvp, hv1, hv2]
              have h12 : ¬ ((v = q₁ ∧ p = q₂) ∨ (v = q₂ ∧ p = q₁)) := by simp [hv1, hv2]
              rw [ite_eq_right hp', ite_eq_right h12]
              have hnot_v : (v, p) ∉ S_virt := by
                intro h
                rcases (hS_virt_iff v p).1 h with ⟨_, _, hne⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
                · exact hne rfl
                · exact hv1 h1
                · exact hv2 h1
              exact hs'_supp v p hnot_v
            rw [hs_vp, zero_smul, zero_add]
            have hsum_er : ∑ q ∈ V.erase p, (s v q - c' v q) • (v - q) =
                ∑ q ∈ V.erase p, (s' v q - c' v q) • (v - q) := by
              refine Finset.sum_congr rfl fun q hq => ?_
              have hq_nep : q ≠ p := (Finset.mem_erase.1 hq).1
              have hp' : ¬ ((v = p ∧ q = q₁) ∨ (v = q₁ ∧ q = p) ∨ (v = p ∧ q = q₂) ∨ (v = q₂ ∧ q = p)) := by
                simp [hvp, hv1, hv2, hq_nep]
              have h12 : ¬ ((v = q₁ ∧ q = q₂) ∨ (v = q₂ ∧ q = q₁)) := by simp [hv1, hv2]
              simp [s, hp', h12]
            rw [hsum_er]
            exact hbal_v
    · intro e he
      by_cases hp' : (e.1 = p ∧ e.2 = q₁) ∨ (e.1 = q₁ ∧ e.2 = p) ∨ (e.1 = p ∧ e.2 = q₂) ∨ (e.1 = q₂ ∧ e.2 = p)
      · simp only [s, hp', ↓reduceIte]
        linarith [hs'_pos (q₁, q₂) hq12_Sv]
      · have hnot12 : ¬ ((e.1 = q₁ ∧ e.2 = q₂) ∨ (e.1 = q₂ ∧ e.2 = q₁)) := by
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact hno12.1 (by rwa [← h1, ← h2])
          · exact hno21_S (by rwa [← h1, ← h2])
        have h1p : e.1 ≠ p := by
          intro h1
          have heV := Finset.mem_product.1 (hS_sub he)
          rcases (hNS e.2 heV.2).1 (h1 ▸ he) with h2 | h2
          · exact hp' (Or.inl ⟨h1, h2⟩)
          · exact hp' (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))
        have h2p : e.2 ≠ p := by
          intro h2
          have heV := Finset.mem_product.1 (hS_sub he)
          rcases (hNS e.1 heV.1).1 (h2 ▸ (hS_sym e he).2) with h1 | h1
          · exact hp' (Or.inr (Or.inl ⟨h1, h2⟩))
          · exact hp' (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩)))
        have he_Sv : e ∈ S_virt := (hS_virt_iff e.1 e.2).2 (Or.inl ⟨he, h1p, h2p⟩)
        simp only [s, hp', hnot12, ↓reduceIte]
        exact hs'_pos e he_Sv

private lemma midpoint_part2_finrank {V : Finset Plane}
    {S C : Finset (Plane × Plane)} {p q₁ q₂ : Plane}
    (hvalid : IsValidSubTensegrity V S C)
    (hp : p ∈ V) (hq₁ : q₁ ∈ V.erase p) (hq₂ : q₂ ∈ V.erase p)
    (hmid : q₁ + q₂ = (2 : ℝ) • p)
    (hNS : ∀ x ∈ V, (p, x) ∈ S ↔ (x = q₁ ∨ x = q₂))
    (hNC : ∀ x ∈ V, (p, x) ∉ C) :
    let S_erase := S.filter (fun e => e.1 ≠ p ∧ e.2 ≠ p)
    let S_virt := S_erase ∪ {(q₁, q₂), (q₂, q₁)}
    Module.finrank ℝ (subBilateralFlex V S C) =
      Module.finrank ℝ (subBilateralFlex (V.erase p) S_virt C) + 1 := by
  classical
  rcases hvalid with ⟨_, hC_sub, _, hS_sym, hC_sym⟩
  intro S_erase S_virt
  have hq1_ne : q₁ ≠ p := (Finset.mem_erase.1 hq₁).1
  have hq2_ne : q₂ ≠ p := (Finset.mem_erase.1 hq₂).1
  have hq1_V : q₁ ∈ V := (Finset.mem_erase.1 hq₁).2
  have hq2_V : q₂ ∈ V := (Finset.mem_erase.1 hq₂).2
  have hpq1_S : (p, q₁) ∈ S := (hNS q₁ hq1_V).2 (Or.inl rfl)
  have hpq2_S : (p, q₂) ∈ S := (hNS q₂ hq2_V).2 (Or.inr rfl)
  have hq1p_S : (q₁, p) ∈ S := (hS_sym _ hpq1_S).2
  have hq2p_S : (q₂, p) ∈ S := (hS_sym _ hpq2_S).2
  have hC_no_p : ∀ e ∈ C, e.1 ≠ p ∧ e.2 ≠ p := by
    intro e he
    have heV := Finset.mem_product.1 (hC_sub he)
    refine ⟨fun h1 => hNC e.2 heV.2 (h1 ▸ he), fun h2 => ?_⟩
    exact hNC e.1 heV.1 (h2 ▸ (hC_sym e he).2)
  have hS_er_iff : ∀ x y, (x, y) ∈ S_erase ↔ (x, y) ∈ S ∧ x ≠ p ∧ y ≠ p := by
    intro x y; simp [S_erase]
  have hS_virt_iff : ∀ x y, (x, y) ∈ S_virt ↔
      ((x, y) ∈ S ∧ x ≠ p ∧ y ≠ p) ∨ (x = q₁ ∧ y = q₂) ∨ (x = q₂ ∧ y = q₁) := by
    intro x y
    simp only [S_virt, Finset.mem_union, hS_er_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  have hmid0 : q₁ 0 + q₂ 0 = 2 * p 0 := by
    have := congrArg (fun v : Plane => v 0) hmid
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hmid1 : q₁ 1 + q₂ 1 = 2 * p 1 := by
    have := congrArg (fun v : Plane => v 1) hmid
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hu_eq : q₁ - p = p - q₂ := by
    apply plane_ext_dt <;> (simp only [PiLp.sub_apply]; linarith)
  have hq12_eq : q₁ - q₂ = (2 : ℝ) • (q₁ - p) := by
    apply plane_ext_dt <;> (simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linarith)
  have hq21_eq : q₂ - q₁ = (2 : ℝ) • (q₂ - p) := by
    apply plane_ext_dt <;> (simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linarith)
  have hu_ne : q₁ - p ≠ 0 := sub_ne_zero.2 hq1_ne
  set u := q₁ - p
  let eLin : subBilateralFlex V S C ≃ₗ[ℝ] (subBilateralFlex (V.erase p) S_virt C × ℝ) :=
    { toFun := fun v =>
        (⟨fun x => v.1 ⟨x.1, Finset.mem_of_mem_erase x.2⟩, by
            intro e he h1 h2
            rcases Finset.mem_union.1 he with hSv | hC
            · rcases (hS_virt_iff e.1 e.2).1 (by simpa using hSv) with ⟨hS, _, _⟩ | ⟨he1, he2⟩ | ⟨he1, he2⟩
              · exact v.2 e (Finset.mem_union_left _ hS)
                  (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2)
              · have h1p := v.2 (q₁, p) (Finset.mem_union_left _ hq1p_S) hq1_V hp
                have h2p := v.2 (q₂, p) (Finset.mem_union_left _ hq2p_S) hq2_V hp
                have hq2p_eq : q₂ - p = -(q₁ - p) := by rw [← neg_sub, ← hu_eq]
                rw [hq2p_eq, inner_neg_left, neg_eq_zero] at h2p
                have hsub : v.1 ⟨q₁, hq1_V⟩ - v.1 ⟨q₂, hq2_V⟩ =
                    (v.1 ⟨q₁, hq1_V⟩ - v.1 ⟨p, hp⟩) - (v.1 ⟨q₂, hq2_V⟩ - v.1 ⟨p, hp⟩) := by abel
                have hcast1 : (⟨e.1, Finset.mem_of_mem_erase h1⟩ : V) = ⟨q₁, hq1_V⟩ := Subtype.ext he1
                have hcast2 : (⟨e.2, Finset.mem_of_mem_erase h2⟩ : V) = ⟨q₂, hq2_V⟩ := Subtype.ext he2
                have he_diff : e.1 - e.2 = q₁ - q₂ := by rw [he1, he2]
                dsimp only
                rw [hcast1, hcast2, he_diff, hq12_eq, real_inner_smul_left, hsub, inner_sub_right,
                  h1p, h2p, sub_self, mul_zero]
              · have h1p := v.2 (q₁, p) (Finset.mem_union_left _ hq1p_S) hq1_V hp
                have h2p := v.2 (q₂, p) (Finset.mem_union_left _ hq2p_S) hq2_V hp
                have hq2p_eq : q₂ - p = -(q₁ - p) := by rw [← neg_sub, ← hu_eq]
                rw [hq2p_eq, inner_neg_left, neg_eq_zero] at h2p
                have hsub : v.1 ⟨q₂, hq2_V⟩ - v.1 ⟨q₁, hq1_V⟩ =
                    (v.1 ⟨q₂, hq2_V⟩ - v.1 ⟨p, hp⟩) - (v.1 ⟨q₁, hq1_V⟩ - v.1 ⟨p, hp⟩) := by abel
                have hcast1 : (⟨e.1, Finset.mem_of_mem_erase h1⟩ : V) = ⟨q₂, hq2_V⟩ := Subtype.ext he1
                have hcast2 : (⟨e.2, Finset.mem_of_mem_erase h2⟩ : V) = ⟨q₁, hq1_V⟩ := Subtype.ext he2
                have he_diff : e.1 - e.2 = q₂ - q₁ := by rw [he1, he2]
                dsimp only
                rw [hcast1, hcast2, he_diff, hq21_eq, hq2p_eq, smul_neg, inner_neg_left,
                  real_inner_smul_left, hsub, inner_sub_right, h2p, h1p, sub_self, mul_zero, neg_zero]
            · exact v.2 e (Finset.mem_union_right _ hC)
                (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2)⟩,
         inner ℝ (perp2DT u) (v.1 ⟨p, hp⟩ - (1 / 2 : ℝ) • (v.1 ⟨q₁, hq1_V⟩ + v.1 ⟨q₂, hq2_V⟩)) / ‖u‖ ^ 2)
      invFun := fun ⟨v', t⟩ =>
        ⟨fun x =>
          if hx : x.1 = p then
            (1 / 2 : ℝ) • (v'.1 ⟨q₁, hq₁⟩ + v'.1 ⟨q₂, hq₂⟩) + t • perp2DT u
          else
            v'.1 ⟨x.1, Finset.mem_erase.2 ⟨hx, x.2⟩⟩, by
          intro e he h1 h2
          rcases Finset.mem_union.1 he with hS | hC
          · by_cases h1p : e.1 = p
            · have h2p : e.2 ≠ p := fun h => (hS_sym e hS).1 (h1p.trans h.symm)
              have h12_v := v'.2 (q₁, q₂) (Finset.mem_union_left _
                ((hS_virt_iff q₁ q₂).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hq₁ hq₂
              rw [hq12_eq, real_inner_smul_left] at h12_v
              have hu12 : inner ℝ u (v'.1 ⟨q₁, hq₁⟩ - v'.1 ⟨q₂, hq₂⟩) = 0 :=
                (mul_eq_zero.1 h12_v).resolve_left (by norm_num)
              rcases (hNS e.2 h2).1 (h1p ▸ hS) with h2q | h2q
              · have he_sub : e.1 - e.2 = -u := by rw [h1p, h2q]; dsimp only [u]; abel
                have hcast2 : (⟨e.2, Finset.mem_erase.2 ⟨h2p, h2⟩⟩ : V.erase p) = ⟨q₁, hq₁⟩ := Subtype.ext h2q
                rw [he_sub, inner_neg_left, neg_eq_zero]
                simp only [h1p, h2p, ↓reduceDIte, hcast2]
                have hdiff : ((1 / 2 : ℝ) • (v'.1 ⟨q₁, hq₁⟩ + v'.1 ⟨q₂, hq₂⟩) + t • perp2DT u) - v'.1 ⟨q₁, hq₁⟩ =
                    (-(1 / 2 : ℝ)) • (v'.1 ⟨q₁, hq₁⟩ - v'.1 ⟨q₂, hq₂⟩) + t • perp2DT u := by module
                rw [hdiff, inner_add_right, real_inner_smul_right, hu12, mul_zero, zero_add,
                  real_inner_smul_right, inner_self_perp2DT, mul_zero]
              · have he_sub : e.1 - e.2 = u := by rw [h1p, h2q]; exact hu_eq.symm
                have hcast2 : (⟨e.2, Finset.mem_erase.2 ⟨h2p, h2⟩⟩ : V.erase p) = ⟨q₂, hq₂⟩ := Subtype.ext h2q
                rw [he_sub]
                simp only [h1p, h2p, ↓reduceDIte, hcast2]
                have hdiff : ((1 / 2 : ℝ) • (v'.1 ⟨q₁, hq₁⟩ + v'.1 ⟨q₂, hq₂⟩) + t • perp2DT u) - v'.1 ⟨q₂, hq₂⟩ =
                    (1 / 2 : ℝ) • (v'.1 ⟨q₁, hq₁⟩ - v'.1 ⟨q₂, hq₂⟩) + t • perp2DT u := by module
                rw [hdiff, inner_add_right, real_inner_smul_right, hu12, mul_zero, zero_add,
                  real_inner_smul_right, inner_self_perp2DT, mul_zero]
            · by_cases h2p : e.2 = p
              · have h12_v := v'.2 (q₁, q₂) (Finset.mem_union_left _
                  ((hS_virt_iff q₁ q₂).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hq₁ hq₂
                rw [hq12_eq, real_inner_smul_left] at h12_v
                have hu12 : inner ℝ u (v'.1 ⟨q₁, hq₁⟩ - v'.1 ⟨q₂, hq₂⟩) = 0 :=
                  (mul_eq_zero.1 h12_v).resolve_left (by norm_num)
                rcases (hNS e.1 h1).1 (h2p ▸ (hS_sym e hS).2) with h1q | h1q
                · have he_sub : e.1 - e.2 = u := by rw [h1q, h2p]
                  have hcast1 : (⟨e.1, Finset.mem_erase.2 ⟨h1p, h1⟩⟩ : V.erase p) = ⟨q₁, hq₁⟩ := Subtype.ext h1q
                  rw [he_sub]
                  simp only [h1p, h2p, ↓reduceDIte, hcast1]
                  have hdiff : v'.1 ⟨q₁, hq₁⟩ - ((1 / 2 : ℝ) • (v'.1 ⟨q₁, hq₁⟩ + v'.1 ⟨q₂, hq₂⟩) + t • perp2DT u) =
                      (1 / 2 : ℝ) • (v'.1 ⟨q₁, hq₁⟩ - v'.1 ⟨q₂, hq₂⟩) + (-t) • perp2DT u := by module
                  rw [hdiff, inner_add_right, real_inner_smul_right, hu12, mul_zero, zero_add,
                    real_inner_smul_right, inner_self_perp2DT, mul_zero]
                · have he_sub : e.1 - e.2 = -u := by
                    rw [h1q, h2p]
                    have : q₂ - p = -(p - q₂) := by abel
                    rw [this, ← hu_eq]
                  have hcast1 : (⟨e.1, Finset.mem_erase.2 ⟨h1p, h1⟩⟩ : V.erase p) = ⟨q₂, hq₂⟩ := Subtype.ext h1q
                  rw [he_sub, inner_neg_left, neg_eq_zero]
                  simp only [h1p, h2p, ↓reduceDIte, hcast1]
                  have hdiff : v'.1 ⟨q₂, hq₂⟩ - ((1 / 2 : ℝ) • (v'.1 ⟨q₁, hq₁⟩ + v'.1 ⟨q₂, hq₂⟩) + t • perp2DT u) =
                      (-(1 / 2 : ℝ)) • (v'.1 ⟨q₁, hq₁⟩ - v'.1 ⟨q₂, hq₂⟩) + (-t) • perp2DT u := by module
                  rw [hdiff, inner_add_right, real_inner_smul_right, hu12, mul_zero, zero_add,
                    real_inner_smul_right, inner_self_perp2DT, mul_zero]
              · simp only [h1p, h2p, ↓reduceDIte]
                exact v'.2 e (Finset.mem_union_left _ ((hS_virt_iff e.1 e.2).2 (Or.inl ⟨hS, h1p, h2p⟩)))
                  (Finset.mem_erase.2 ⟨h1p, h1⟩) (Finset.mem_erase.2 ⟨h2p, h2⟩)
          · obtain ⟨h1p, h2p⟩ := hC_no_p e hC
            simp only [h1p, h2p, ↓reduceDIte]
            exact v'.2 e (Finset.mem_union_right _ hC)
              (Finset.mem_erase.2 ⟨h1p, h1⟩) (Finset.mem_erase.2 ⟨h2p, h2⟩)⟩
      map_add' := fun v₁ v₂ => by
        apply Prod.ext
        · apply Subtype.ext; ext x; rfl
        · simp only [Prod.snd_add, Submodule.coe_add, Pi.add_apply]
          have hrew : (v₁.1 ⟨p, hp⟩ + v₂.1 ⟨p, hp⟩) -
              (1 / 2 : ℝ) • ((v₁.1 ⟨q₁, hq1_V⟩ + v₂.1 ⟨q₁, hq1_V⟩) + (v₁.1 ⟨q₂, hq2_V⟩ + v₂.1 ⟨q₂, hq2_V⟩)) =
              (v₁.1 ⟨p, hp⟩ - (1 / 2 : ℝ) • (v₁.1 ⟨q₁, hq1_V⟩ + v₁.1 ⟨q₂, hq2_V⟩)) +
              (v₂.1 ⟨p, hp⟩ - (1 / 2 : ℝ) • (v₂.1 ⟨q₁, hq1_V⟩ + v₂.1 ⟨q₂, hq2_V⟩)) := by module
          rw [hrew, inner_add_right, add_div]
      map_smul' := fun r v => by
        apply Prod.ext
        · apply Subtype.ext; ext x; rfl
        · change inner ℝ (perp2DT u)
            (r • v.1 ⟨p, hp⟩ - (1 / 2 : ℝ) • (r • v.1 ⟨q₁, hq1_V⟩ + r • v.1 ⟨q₂, hq2_V⟩)) / ‖u‖ ^ 2 =
            r * (inner ℝ (perp2DT u)
              (v.1 ⟨p, hp⟩ - (1 / 2 : ℝ) • (v.1 ⟨q₁, hq1_V⟩ + v.1 ⟨q₂, hq2_V⟩)) / ‖u‖ ^ 2)
          have hrew : r • v.1 ⟨p, hp⟩ -
              (1 / 2 : ℝ) • (r • v.1 ⟨q₁, hq1_V⟩ + r • v.1 ⟨q₂, hq2_V⟩) =
              r • (v.1 ⟨p, hp⟩ - (1 / 2 : ℝ) • (v.1 ⟨q₁, hq1_V⟩ + v.1 ⟨q₂, hq2_V⟩)) := by module
          rw [hrew, real_inner_smul_right, mul_div_assoc]
      left_inv := fun v => by
        apply Subtype.ext
        funext x
        by_cases hxp : x.1 = p
        · have hx_eq : x = ⟨p, hp⟩ := Subtype.ext hxp
          subst hx_eq
          simp only [↓reduceDIte]
          have h1p := v.2 (q₁, p) (Finset.mem_union_left _ hq1p_S) hq1_V hp
          have h2p := v.2 (q₂, p) (Finset.mem_union_left _ hq2p_S) hq2_V hp
          have hq2p_eq : q₂ - p = -u := by
            have : q₂ - p = -(p - q₂) := by abel
            rw [this, ← hu_eq]
          rw [hq2p_eq, inner_neg_left, neg_eq_zero] at h2p
          have horth : inner ℝ u (v.1 ⟨p, hp⟩ - (1 / 2 : ℝ) • (v.1 ⟨q₁, hq1_V⟩ + v.1 ⟨q₂, hq2_V⟩)) = 0 := by
            have hrew : v.1 ⟨p, hp⟩ - (1 / 2 : ℝ) • (v.1 ⟨q₁, hq1_V⟩ + v.1 ⟨q₂, hq2_V⟩) =
                (-(1 / 2 : ℝ)) • (v.1 ⟨q₁, hq1_V⟩ - v.1 ⟨p, hp⟩) +
                (-(1 / 2 : ℝ)) • (v.1 ⟨q₂, hq2_V⟩ - v.1 ⟨p, hp⟩) := by module
            rw [hrew, inner_add_right, real_inner_smul_right, real_inner_smul_right, h1p, h2p]
            ring
          have hdec := decomp_orth_dt hu_ne horth
          have hadd := congrArg (fun z => (1 / 2 : ℝ) • (v.1 ⟨q₁, hq1_V⟩ + v.1 ⟨q₂, hq2_V⟩) + z) hdec.symm
          rw [add_sub_cancel] at hadd
          exact hadd
        · simp only [hxp, ↓reduceDIte]
      right_inv := fun ⟨v', t⟩ => by
        have hnsq : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu_ne)
        apply Prod.ext
        · apply Subtype.ext; ext x
          have hxp : x.1 ≠ p := (Finset.mem_erase.1 x.2).1
          simp only [hxp, ↓reduceDIte]
        · simp only [hq1_ne, hq2_ne, ↓reduceDIte, add_sub_cancel_left,
            real_inner_smul_right, inner_perp2DT_self_dt, mul_div_cancel_right₀ _ hnsq] }
  rw [eLin.finrank_eq, Module.finrank_prod, Module.finrank_self]

private lemma midpoint_part3_stiemke {V : Finset Plane}
    {S C : Finset (Plane × Plane)} {p q₁ q₂ : Plane}
    (hvalid : IsValidSubTensegrity V S C)
    (hp : p ∈ V) (hq₁ : q₁ ∈ V.erase p) (hq₂ : q₂ ∈ V.erase p)
    (hmid : q₁ + q₂ = (2 : ℝ) • p)
    (hNS : ∀ x ∈ V, (p, x) ∈ S ↔ (x = q₁ ∨ x = q₂))
    (hNC : ∀ x ∈ V, (p, x) ∉ C) :
    let S_erase := S.filter (fun e => e.1 ≠ p ∧ e.2 ≠ p)
    let S_virt := S_erase ∪ {(q₁, q₂), (q₂, q₁)}
    ((∀ v : V → Plane,
        (∀ e ∈ S, ∀ h1 : e.1 ∈ V, ∀ h2 : e.2 ∈ V,
          0 ≤ inner ℝ (e.1 - e.2) (v ⟨e.1, h1⟩ - v ⟨e.2, h2⟩)) →
        (∀ e ∈ C, ∀ h1 : e.1 ∈ V, ∀ h2 : e.2 ∈ V,
          inner ℝ (e.1 - e.2) (v ⟨e.1, h1⟩ - v ⟨e.2, h2⟩) ≤ 0) →
        v ∈ subBilateralFlex V S C) ↔
      (∀ v' : V.erase p → Plane,
        (∀ e ∈ S_virt, ∀ h1 : e.1 ∈ V.erase p, ∀ h2 : e.2 ∈ V.erase p,
          0 ≤ inner ℝ (e.1 - e.2) (v' ⟨e.1, h1⟩ - v' ⟨e.2, h2⟩)) →
        (∀ e ∈ C, ∀ h1 : e.1 ∈ V.erase p, ∀ h2 : e.2 ∈ V.erase p,
          inner ℝ (e.1 - e.2) (v' ⟨e.1, h1⟩ - v' ⟨e.2, h2⟩) ≤ 0) →
        v' ∈ subBilateralFlex (V.erase p) S_virt C)) := by
  classical
  rcases hvalid with ⟨_, hC_sub, _, hS_sym, hC_sym⟩
  intro S_erase S_virt
  have hq1_ne : q₁ ≠ p := (Finset.mem_erase.1 hq₁).1
  have hq1_V : q₁ ∈ V := (Finset.mem_erase.1 hq₁).2
  have hq2_V : q₂ ∈ V := (Finset.mem_erase.1 hq₂).2
  have hpq1_S : (p, q₁) ∈ S := (hNS q₁ hq1_V).2 (Or.inl rfl)
  have hpq2_S : (p, q₂) ∈ S := (hNS q₂ hq2_V).2 (Or.inr rfl)
  have hq1p_S : (q₁, p) ∈ S := (hS_sym _ hpq1_S).2
  have hC_no_p : ∀ e ∈ C, e.1 ≠ p ∧ e.2 ≠ p := by
    intro e he
    have heV := Finset.mem_product.1 (hC_sub he)
    refine ⟨fun h1 => hNC e.2 heV.2 (h1 ▸ he), fun h2 => ?_⟩
    exact hNC e.1 heV.1 (h2 ▸ (hC_sym e he).2)
  have hS_er_iff : ∀ x y, (x, y) ∈ S_erase ↔ (x, y) ∈ S ∧ x ≠ p ∧ y ≠ p := by
    intro x y; simp [S_erase]
  have hS_virt_iff : ∀ x y, (x, y) ∈ S_virt ↔
      ((x, y) ∈ S ∧ x ≠ p ∧ y ≠ p) ∨ (x = q₁ ∧ y = q₂) ∨ (x = q₂ ∧ y = q₁) := by
    intro x y
    simp only [S_virt, Finset.mem_union, hS_er_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  have hmid0 : q₁ 0 + q₂ 0 = 2 * p 0 := by
    have := congrArg (fun v : Plane => v 0) hmid
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hmid1 : q₁ 1 + q₂ 1 = 2 * p 1 := by
    have := congrArg (fun v : Plane => v 1) hmid
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using this
  have hu_eq : q₁ - p = p - q₂ := by
    apply plane_ext_dt <;> (simp only [PiLp.sub_apply]; linarith)
  have hq12_eq : q₁ - q₂ = (2 : ℝ) • (q₁ - p) := by
    apply plane_ext_dt <;> (simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; linarith)
  set u := q₁ - p
  constructor
  · intro horig v' hSv_nn hC_np
    -- Lift `v'` to `v` via midpoint velocity `v p = (1/2) • (v' q₁ + v' q₂)`.
    let v : V → Plane := fun x =>
      if hx : x.1 = p then (1 / 2 : ℝ) • (v' ⟨q₁, hq₁⟩ + v' ⟨q₂, hq₂⟩)
      else v' ⟨x.1, Finset.mem_erase.2 ⟨hx, x.2⟩⟩
    have hv12_nn : 0 ≤ inner ℝ u (v' ⟨q₁, hq₁⟩ - v' ⟨q₂, hq₂⟩) := by
      have h := hSv_nn (q₁, q₂) ((hS_virt_iff q₁ q₂).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))) hq₁ hq₂
      rw [hq12_eq, real_inner_smul_left] at h
      linarith
    have hv_S : ∀ e ∈ S, ∀ h1 : e.1 ∈ V, ∀ h2 : e.2 ∈ V,
        0 ≤ inner ℝ (e.1 - e.2) (v ⟨e.1, h1⟩ - v ⟨e.2, h2⟩) := by
      intro e he h1 h2
      by_cases h1p : e.1 = p
      · have h2p : e.2 ≠ p := fun h => (hS_sym e he).1 (h1p.trans h.symm)
        rcases (hNS e.2 h2).1 (h1p ▸ he) with h2q | h2q
        · have hcast2 : (⟨e.2, Finset.mem_erase.2 ⟨h2p, h2⟩⟩ : V.erase p) = ⟨q₁, hq₁⟩ := Subtype.ext h2q
          have he_sub : e.1 - e.2 = -u := by rw [h1p, h2q]; dsimp only [u]; abel
          dsimp only [v]; rw [he_sub]; simp only [h1p, h2p, ↓reduceDIte, hcast2]
          have hrew : (1 / 2 : ℝ) • (v' ⟨q₁, hq₁⟩ + v' ⟨q₂, hq₂⟩) - v' ⟨q₁, hq₁⟩ =
              (-(1 / 2 : ℝ)) • (v' ⟨q₁, hq₁⟩ - v' ⟨q₂, hq₂⟩) := by module
          rw [hrew, inner_neg_left, real_inner_smul_right]; linarith
        · have hcast2 : (⟨e.2, Finset.mem_erase.2 ⟨h2p, h2⟩⟩ : V.erase p) = ⟨q₂, hq₂⟩ := Subtype.ext h2q
          have he_sub : e.1 - e.2 = u := by rw [h1p, h2q]; exact hu_eq.symm
          dsimp only [v]; rw [he_sub]; simp only [h1p, h2p, ↓reduceDIte, hcast2]
          have hrew : (1 / 2 : ℝ) • (v' ⟨q₁, hq₁⟩ + v' ⟨q₂, hq₂⟩) - v' ⟨q₂, hq₂⟩ =
              (1 / 2 : ℝ) • (v' ⟨q₁, hq₁⟩ - v' ⟨q₂, hq₂⟩) := by module
          rw [hrew, real_inner_smul_right]; linarith
      · by_cases h2p : e.2 = p
        · rcases (hNS e.1 h1).1 (h2p ▸ (hS_sym e he).2) with h1q | h1q
          · have hcast1 : (⟨e.1, Finset.mem_erase.2 ⟨h1p, h1⟩⟩ : V.erase p) = ⟨q₁, hq₁⟩ := Subtype.ext h1q
            have he_sub : e.1 - e.2 = u := by rw [h1q, h2p]
            dsimp only [v]; rw [he_sub]; simp only [h1p, h2p, ↓reduceDIte, hcast1]
            have hrew : v' ⟨q₁, hq₁⟩ - (1 / 2 : ℝ) • (v' ⟨q₁, hq₁⟩ + v' ⟨q₂, hq₂⟩) =
                (1 / 2 : ℝ) • (v' ⟨q₁, hq₁⟩ - v' ⟨q₂, hq₂⟩) := by module
            rw [hrew, real_inner_smul_right]; linarith
          · have hcast1 : (⟨e.1, Finset.mem_erase.2 ⟨h1p, h1⟩⟩ : V.erase p) = ⟨q₂, hq₂⟩ := Subtype.ext h1q
            have he_sub : e.1 - e.2 = -u := by
              rw [h1q, h2p]
              have : q₂ - p = -(p - q₂) := by abel
              rw [this, ← hu_eq]
            dsimp only [v]; rw [he_sub]; simp only [h1p, h2p, ↓reduceDIte, hcast1]
            have hrew : v' ⟨q₂, hq₂⟩ - (1 / 2 : ℝ) • (v' ⟨q₁, hq₁⟩ + v' ⟨q₂, hq₂⟩) =
                (-(1 / 2 : ℝ)) • (v' ⟨q₁, hq₁⟩ - v' ⟨q₂, hq₂⟩) := by module
            rw [hrew, inner_neg_left, real_inner_smul_right]; linarith
        · dsimp only [v]; simp only [h1p, h2p, ↓reduceDIte]
          exact hSv_nn e ((hS_virt_iff e.1 e.2).2 (Or.inl ⟨he, h1p, h2p⟩))
            (Finset.mem_erase.2 ⟨h1p, h1⟩) (Finset.mem_erase.2 ⟨h2p, h2⟩)
    have hv_C : ∀ e ∈ C, ∀ h1 : e.1 ∈ V, ∀ h2 : e.2 ∈ V,
        inner ℝ (e.1 - e.2) (v ⟨e.1, h1⟩ - v ⟨e.2, h2⟩) ≤ 0 := by
      intro e he h1 h2
      obtain ⟨h1p, h2p⟩ := hC_no_p e he
      dsimp only [v]; simp only [h1p, h2p, ↓reduceDIte]
      exact hC_np e he (Finset.mem_erase.2 ⟨h1p, h1⟩) (Finset.mem_erase.2 ⟨h2p, h2⟩)
    have hv_bil := horig v hv_S hv_C
    intro e he h1 h2
    rcases Finset.mem_union.1 he with hSv | hC
    · rcases (hS_virt_iff e.1 e.2).1 (by simpa using hSv) with ⟨hS, h1p, h2p⟩ | ⟨he1, he2⟩ | ⟨he1, he2⟩
      · have hb := hv_bil e (Finset.mem_union_left _ hS)
          (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2)
        dsimp only [v] at hb; simp only [h1p, h2p, ↓reduceDIte] at hb
        exact hb
      · have hb1 := hv_bil (q₁, p) (Finset.mem_union_left _ hq1p_S) hq1_V hp
        dsimp only [v] at hb1; simp only [hq1_ne, ↓reduceDIte] at hb1
        have hrew : v' ⟨q₁, hq₁⟩ - (1 / 2 : ℝ) • (v' ⟨q₁, hq₁⟩ + v' ⟨q₂, hq₂⟩) =
            (1 / 2 : ℝ) • (v' ⟨q₁, hq₁⟩ - v' ⟨q₂, hq₂⟩) := by module
        rw [hrew, real_inner_smul_right] at hb1
        have hu0 : inner ℝ u (v' ⟨q₁, hq₁⟩ - v' ⟨q₂, hq₂⟩) = 0 := by linarith
        have hcast1 : (⟨e.1, h1⟩ : V.erase p) = ⟨q₁, hq₁⟩ := Subtype.ext he1
        have hcast2 : (⟨e.2, h2⟩ : V.erase p) = ⟨q₂, hq₂⟩ := Subtype.ext he2
        have he_diff : e.1 - e.2 = q₁ - q₂ := by rw [he1, he2]
        rw [hcast1, hcast2, he_diff, hq12_eq, real_inner_smul_left, hu0, mul_zero]
      · have hb1 := hv_bil (q₁, p) (Finset.mem_union_left _ hq1p_S) hq1_V hp
        dsimp only [v] at hb1; simp only [hq1_ne, ↓reduceDIte] at hb1
        have hrew : v' ⟨q₁, hq₁⟩ - (1 / 2 : ℝ) • (v' ⟨q₁, hq₁⟩ + v' ⟨q₂, hq₂⟩) =
            (1 / 2 : ℝ) • (v' ⟨q₁, hq₁⟩ - v' ⟨q₂, hq₂⟩) := by module
        rw [hrew, real_inner_smul_right] at hb1
        have hu0 : inner ℝ u (v' ⟨q₁, hq₁⟩ - v' ⟨q₂, hq₂⟩) = 0 := by linarith
        have hcast1 : (⟨e.1, h1⟩ : V.erase p) = ⟨q₂, hq₂⟩ := Subtype.ext he1
        have hcast2 : (⟨e.2, h2⟩ : V.erase p) = ⟨q₁, hq₁⟩ := Subtype.ext he2
        have he_diff : e.1 - e.2 = q₂ - q₁ := by rw [he1, he2]
        rw [hcast1, hcast2, he_diff, show q₂ - q₁ = -(q₁ - q₂) by abel, hq12_eq,
          inner_neg_left, real_inner_smul_left, show v' ⟨q₂, hq₂⟩ - v' ⟨q₁, hq₁⟩ = -(v' ⟨q₁, hq₁⟩ - v' ⟨q₂, hq₂⟩) by abel,
          inner_neg_right, hu0, neg_zero, mul_zero, neg_zero]
    · obtain ⟨h1p, h2p⟩ := hC_no_p e hC
      have hb := hv_bil e (Finset.mem_union_right _ hC)
        (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2)
      dsimp only [v] at hb; simp only [h1p, h2p, ↓reduceDIte] at hb
      exact hb
  · intro hred v hS_nn hC_np
    -- Restrict `v` to `V.erase p` and apply `hred`.
    let v' : V.erase p → Plane := fun x => v ⟨x.1, Finset.mem_of_mem_erase x.2⟩
    have h1p_nn : 0 ≤ inner ℝ u (v ⟨q₁, hq1_V⟩ - v ⟨p, hp⟩) :=
      hS_nn (q₁, p) hq1p_S hq1_V hp
    have h2p_nn : 0 ≤ inner ℝ u (v ⟨p, hp⟩ - v ⟨q₂, hq2_V⟩) := by
      have h := hS_nn (p, q₂) hpq2_S hp hq2_V
      rwa [hu_eq.symm] at h
    have hv'_S : ∀ e ∈ S_virt, ∀ h1 : e.1 ∈ V.erase p, ∀ h2 : e.2 ∈ V.erase p,
        0 ≤ inner ℝ (e.1 - e.2) (v' ⟨e.1, h1⟩ - v' ⟨e.2, h2⟩) := by
      intro e he h1 h2
      rcases (hS_virt_iff e.1 e.2).1 (by simpa using he) with ⟨hS, _, _⟩ | ⟨he1, he2⟩ | ⟨he1, he2⟩
      · exact hS_nn e hS (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2)
      · have hcast1 : (⟨e.1, Finset.mem_of_mem_erase h1⟩ : V) = ⟨q₁, hq1_V⟩ := Subtype.ext he1
        have hcast2 : (⟨e.2, Finset.mem_of_mem_erase h2⟩ : V) = ⟨q₂, hq2_V⟩ := Subtype.ext he2
        have he_diff : e.1 - e.2 = q₁ - q₂ := by rw [he1, he2]
        dsimp only [v']; rw [hcast1, hcast2, he_diff, hq12_eq, real_inner_smul_left]
        have hadd : v ⟨q₁, hq1_V⟩ - v ⟨q₂, hq2_V⟩ =
            (v ⟨q₁, hq1_V⟩ - v ⟨p, hp⟩) + (v ⟨p, hp⟩ - v ⟨q₂, hq2_V⟩) := by abel
        rw [hadd, inner_add_right]; linarith
      · have hcast1 : (⟨e.1, Finset.mem_of_mem_erase h1⟩ : V) = ⟨q₂, hq2_V⟩ := Subtype.ext he1
        have hcast2 : (⟨e.2, Finset.mem_of_mem_erase h2⟩ : V) = ⟨q₁, hq1_V⟩ := Subtype.ext he2
        have he_diff : e.1 - e.2 = q₂ - q₁ := by rw [he1, he2]
        dsimp only [v']; rw [hcast1, hcast2, he_diff, show q₂ - q₁ = -(q₁ - q₂) by abel, hq12_eq,
          inner_neg_left, real_inner_smul_left,
          show v ⟨q₂, hq2_V⟩ - v ⟨q₁, hq1_V⟩ = -((v ⟨q₁, hq1_V⟩ - v ⟨p, hp⟩) + (v ⟨p, hp⟩ - v ⟨q₂, hq2_V⟩)) by abel,
          inner_neg_right, inner_add_right]
        linarith
    have hv'_C : ∀ e ∈ C, ∀ h1 : e.1 ∈ V.erase p, ∀ h2 : e.2 ∈ V.erase p,
        inner ℝ (e.1 - e.2) (v' ⟨e.1, h1⟩ - v' ⟨e.2, h2⟩) ≤ 0 := fun e he h1 h2 =>
      hC_np e he (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2)
    have hv'_bil := hred v' hv'_S hv'_C
    have h12_zero : inner ℝ u (v ⟨q₁, hq1_V⟩ - v ⟨p, hp⟩) + inner ℝ u (v ⟨p, hp⟩ - v ⟨q₂, hq2_V⟩) = 0 := by
      have hb := hv'_bil (q₁, q₂) (Finset.mem_union_left _
        ((hS_virt_iff q₁ q₂).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hq₁ hq₂
      dsimp only [v'] at hb
      rw [hq12_eq, real_inner_smul_left,
        show v ⟨q₁, hq1_V⟩ - v ⟨q₂, hq2_V⟩ = (v ⟨q₁, hq1_V⟩ - v ⟨p, hp⟩) + (v ⟨p, hp⟩ - v ⟨q₂, hq2_V⟩) by abel,
        inner_add_right] at hb
      linarith
    have h1p_zero : inner ℝ u (v ⟨q₁, hq1_V⟩ - v ⟨p, hp⟩) = 0 := by linarith
    have h2p_zero : inner ℝ u (v ⟨p, hp⟩ - v ⟨q₂, hq2_V⟩) = 0 := by linarith
    intro e he h1 h2
    rcases Finset.mem_union.1 he with hS | hC
    · by_cases h1p : e.1 = p
      · rcases (hNS e.2 h2).1 (h1p ▸ hS) with h2q | h2q
        · have hcast1 : (⟨e.1, h1⟩ : V) = ⟨p, hp⟩ := Subtype.ext h1p
          have hcast2 : (⟨e.2, h2⟩ : V) = ⟨q₁, hq1_V⟩ := Subtype.ext h2q
          have he_diff : e.1 - e.2 = p - q₁ := by rw [h1p, h2q]
          rw [hcast1, hcast2, he_diff, show p - q₁ = -u by dsimp only [u]; abel,
            show v ⟨p, hp⟩ - v ⟨q₁, hq1_V⟩ = -(v ⟨q₁, hq1_V⟩ - v ⟨p, hp⟩) by abel,
            inner_neg_left, inner_neg_right, neg_neg, h1p_zero]
        · have hcast1 : (⟨e.1, h1⟩ : V) = ⟨p, hp⟩ := Subtype.ext h1p
          have hcast2 : (⟨e.2, h2⟩ : V) = ⟨q₂, hq2_V⟩ := Subtype.ext h2q
          have he_diff : e.1 - e.2 = p - q₂ := by rw [h1p, h2q]
          rw [hcast1, hcast2, he_diff, hu_eq.symm, h2p_zero]
      · by_cases h2p : e.2 = p
        · rcases (hNS e.1 h1).1 (h2p ▸ (hS_sym e hS).2) with h1q | h1q
          · have hcast1 : (⟨e.1, h1⟩ : V) = ⟨q₁, hq1_V⟩ := Subtype.ext h1q
            have hcast2 : (⟨e.2, h2⟩ : V) = ⟨p, hp⟩ := Subtype.ext h2p
            have he_diff : e.1 - e.2 = q₁ - p := by rw [h1q, h2p]
            rw [hcast1, hcast2, he_diff, h1p_zero]
          · have hcast1 : (⟨e.1, h1⟩ : V) = ⟨q₂, hq2_V⟩ := Subtype.ext h1q
            have hcast2 : (⟨e.2, h2⟩ : V) = ⟨p, hp⟩ := Subtype.ext h2p
            have he_diff : e.1 - e.2 = q₂ - p := by rw [h1q, h2p]
            have hq2p_eq : q₂ - p = -u := by
              have : q₂ - p = -(p - q₂) := by abel
              rw [this, ← hu_eq]
            rw [hcast1, hcast2, he_diff, hq2p_eq,
              show v ⟨q₂, hq2_V⟩ - v ⟨p, hp⟩ = -(v ⟨p, hp⟩ - v ⟨q₂, hq2_V⟩) by abel,
              inner_neg_left, inner_neg_right, neg_neg, h2p_zero]
        · exact hv'_bil e (Finset.mem_union_left _ ((hS_virt_iff e.1 e.2).2 (Or.inl ⟨hS, h1p, h2p⟩)))
            (Finset.mem_erase.2 ⟨h1p, h1⟩) (Finset.mem_erase.2 ⟨h2p, h2⟩)
    · obtain ⟨h1p, h2p⟩ := hC_no_p e hC
      exact hv'_bil e (Finset.mem_union_right _ hC)
        (Finset.mem_erase.2 ⟨h1p, h1⟩) (Finset.mem_erase.2 ⟨h2p, h2⟩)

/-- **Virtual Length-2 Strut Midpoint Contraction (`q₁ + q₂ = 2 • p`, `N_S(p) = {q₁, q₂}`, `N_C(p) = ∅`, `(q₁, q₂) ∉ S ∪ C`):**
1. Strict positive equilibrium stresses biject with `(V.erase p, S_virt, C)` via `s_virt q₁ q₂ = s p q₁ / 2`;
2. `Module.finrank ℝ (subBilateralFlex V S C) = Module.finrank ℝ (subBilateralFlex (V.erase p) S_virt C) + 1`;
3. Strict Stiemke condition (`E_+ = ∅`, every unilateral flex is bilateral on all edges) holds on
 `(V, S, C)` **if and only if** it holds on `(V.erase p, S_virt, C)`. -/
theorem midpoint_strut_contraction_equiv {V : Finset Plane}
    {S C : Finset (Plane × Plane)} {p q₁ q₂ : Plane}
    (hvalid : IsValidSubTensegrity V S C)
    (hp : p ∈ V) (hq₁ : q₁ ∈ V.erase p) (hq₂ : q₂ ∈ V.erase p) (hq12 : q₁ ≠ q₂)
    (hmid : q₁ + q₂ = (2 : ℝ) • p)
    (hNS : ∀ x ∈ V, (p, x) ∈ S ↔ (x = q₁ ∨ x = q₂))
    (hNC : ∀ x ∈ V, (p, x) ∉ C)
    (hno12 : (q₁, q₂) ∉ S ∧ (q₁, q₂) ∉ C) :
    let S_erase := S.filter (fun e => e.1 ≠ p ∧ e.2 ≠ p)
    let S_virt := S_erase ∪ {(q₁, q₂), (q₂, q₁)}
    ((∃ s c, IsSubEquilibriumStress V S C s c ∧
        (∀ e ∈ S, 0 < s e.1 e.2) ∧ (∀ e ∈ C, 0 < c e.1 e.2)) ↔
      (∃ s' c', IsSubEquilibriumStress (V.erase p) S_virt C s' c' ∧
        (∀ e ∈ S_virt, 0 < s' e.1 e.2) ∧ (∀ e ∈ C, 0 < c' e.1 e.2))) ∧
    Module.finrank ℝ (subBilateralFlex V S C) =
      Module.finrank ℝ (subBilateralFlex (V.erase p) S_virt C) + 1 ∧
    ((∀ v : V → Plane,
        (∀ e ∈ S, ∀ h1 : e.1 ∈ V, ∀ h2 : e.2 ∈ V,
          0 ≤ inner ℝ (e.1 - e.2) (v ⟨e.1, h1⟩ - v ⟨e.2, h2⟩)) →
        (∀ e ∈ C, ∀ h1 : e.1 ∈ V, ∀ h2 : e.2 ∈ V,
          inner ℝ (e.1 - e.2) (v ⟨e.1, h1⟩ - v ⟨e.2, h2⟩) ≤ 0) →
        v ∈ subBilateralFlex V S C) ↔
      (∀ v' : V.erase p → Plane,
        (∀ e ∈ S_virt, ∀ h1 : e.1 ∈ V.erase p, ∀ h2 : e.2 ∈ V.erase p,
          0 ≤ inner ℝ (e.1 - e.2) (v' ⟨e.1, h1⟩ - v' ⟨e.2, h2⟩)) →
        (∀ e ∈ C, ∀ h1 : e.1 ∈ V.erase p, ∀ h2 : e.2 ∈ V.erase p,
          inner ℝ (e.1 - e.2) (v' ⟨e.1, h1⟩ - v' ⟨e.2, h2⟩) ≤ 0) →
        v' ∈ subBilateralFlex (V.erase p) S_virt C)) :=
  ⟨midpoint_part1_stress hvalid hp hq₁ hq₂ hq12 hmid hNS hNC hno12,
   midpoint_part2_finrank hvalid hp hq₁ hq₂ hmid hNS hNC,
   midpoint_part3_stiemke hvalid hp hq₁ hq₂ hmid hNS hNC⟩

end Erdos103
