module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.SmallN
public import Erdos103.BezdekFodor8
public import Erdos103.VoronoiPacking
public import Erdos103.SharpOler
public import Erdos103.HullDefectScaling
public import Erdos103.Caging
public import Erdos103.Release
public import Erdos103.Tensegrity
public import Erdos103.PlateauCollapse
public import Erdos103.GlobalRigidityAndHullSharp
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Planar Unit-Contact Non-Crossing, Degree Bounds, and Harborth-Type Edge Upper Bounds (`UnitContactAndDegreeBounds`)

Self-contained `sorry`-free formalization building strictly on already-compiled public modules
(zero edits to any frozen module):

1. **Planar Non-Crossing of Unit-Distance Struts (`disjoint_openSegment_of_unitEdges`,
   `disjoint_segment_of_disjoint_unitEdges`; classical penny-graph planarity, Pollack 1985;
   cf. Harborth 1974, Kupitz 1994, De Luca–Friesecke 2018):**
   Any two distinct unit-distance segments of a unit-separated planar set have disjoint open
   interiors (and disjoint closed segments when vertex-disjoint), proved universally via inner
   products with zero trigonometry or topology.
2. **Unified Zero-Trig `S¹` Bucket Architecture & Boundary Degree Bounds (cf. Harborth 1974,
   Pollack 1985, Kupitz 1994):**
   - `card_unitNeighbors_le_three_of_mem_extremePts`: Every extreme point of a non-collinear
     unit-separated planar set has `≤ 3` unit neighbors.
   - `card_unitNeighbors_le_four_of_mem_frontier`: Every frontier point of `convexHull ℝ A` has
     `≤ 4` unit neighbors (reusing `Release.exists_support_vector`).
   - `two_mul_card_unitEdges_le_six_mul_sub_three_mul_extremePts`:
     `2 * |E_unit| ≤ 6 * |A| - 3 * |extremePts A|`.
3. **Directional Neighbor & Diameter-Shrinking Theorems (`A_{≥5}`, `A_6`):**
   - `diam_degFive_le_sub_one`: `∀ p₁, p₂ ∈ A_{≥5}, dist p₁ p₂ ≤ D - 1`.
   - `diam_degSix_le_sub_sqrt_three`: `∀ p₁, p₂ ∈ A_6, dist p₁ p₂ ≤ D - √3`.
4. **Universal `SharpOler` `diam ≤ D` Helpers & Unconditional Harborth-Type Upper Bounds (`∀ n ≥ 3`):**
   - `card_le_sharp_oler_of_diam_le` (`0 ≤ D`) and strict `card_lt_sharp_oler_of_diam_le` (`1 ≤ D`),
     reusable across downstream modules (e.g. `WeylEquidistributionAndCavities`).
   - `card_degSix_le_of_isMinimiser`: `|A_6| ≤ n - (π/2 + (π/√3) c_n) D + 1`.
   - `card_degLeFour_ge_of_isMinimiser`: `π (1/√3 - 1/2 + c_n/√3) D - 1 < |A_{≤4}|`.
   - `card_unitEdges_lt_three_mul_sub_diam_of_isMinimiser`:
     `|E_unit| < 3n - (π/(2√3))(1 + 2 c_n) D + 1` (unconditional, zero `h n < ⊤`).
     *Comparison with Harborth (1974):* At exact unit distance `η = 0`, Harborth (1974) gives the
     strictly sharper universal upper bound `|E_unit| ≤ ⌊3n - √(12n - 3)⌋ ≈ 3n - 3.464 √n` for
     every unit-separated planar set (whereas the `√n`-subtraction constant here is `≈ 0.952` at
     `c_n = 0` and `≤ 2.602` at `c_n ≤ √3 / 2`). The value of this zero-topology route is deriving
     the unconditional `|A_{≤4}| = Ω(√n)` defect layer and generalizing to micro-gap-immune
     `(1 + η)`-near-contact graphs (`NearPlanarityAndHarborthStability`, `BulkCrystallinityAndDefectScaling`),
     where exact-contact Harborth does not apply.
   - `card_unitEdges_sandwich_of_h_lt_top`: Two-sided Maxwell–Harborth sandwich combining the
     above upper bound with Cycle 20's `two_mul_card_sub_two_pi_diam_le_unitEdges_of_h_lt_top`.
-/

open scoped BigOperators Classical

@[expose] public section

namespace Erdos103

open Erdos103.BezdekFodor8
open Erdos103.VoronoiPacking

/-! ### 1. Universal Inner-Product Proof of Planar Non-Crossing for Unit Struts -/

/-- Exact 2D Euclidean inner product expanded in coordinates. -/
private lemma inner_plane_u (u v : Plane) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

/-- Exact 2D Euclidean squared norm expanded in coordinates. -/
private lemma norm_sq_plane_u (u : Plane) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Orthonormal frame coordinates `(⟪w, e₁⟫, ⟪w, e₂⟫)` satisfy Parseval `‖w‖² = x² + y²` and
preserve inner products when `‖e₁‖ = 1` and `e₂ = !₂[-e₁ 1, e₁ 0]`. -/
private lemma frame_ortho_identities {e₁ : Plane} (he₁ : ‖e₁‖ = 1) (w₁ w₂ : Plane) :
    let e₂ : Plane := !₂[-e₁ 1, e₁ 0]
    inner ℝ w₁ e₁ ^ 2 + inner ℝ w₁ e₂ ^ 2 = ‖w₁‖ ^ 2 ∧
    inner ℝ w₁ e₁ * inner ℝ w₂ e₁ + inner ℝ w₁ e₂ * inner ℝ w₂ e₂ = inner ℝ w₁ w₂ := by
  intro e₂
  have h1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by rw [← norm_sq_plane_u, he₁]; norm_num
  rw [norm_sq_plane_u, inner_plane_u, inner_plane_u, inner_plane_u, inner_plane_u, inner_plane_u]
  simp only [e₂, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · linear_combination (w₁ 0 ^ 2 + w₁ 1 ^ 2) * h1
  · linear_combination (w₁ 0 * w₂ 0 + w₁ 1 * w₂ 1) * h1

/-- Helper for shared-endpoint non-crossing: if `p₁ = p₂` and `z ∈ openSegment p₁ q₁ ∩ openSegment p₁ q₂`
with `dist p₁ q₁ = 1 = dist p₁ q₂`, then `q₁ = q₂`. -/
private lemma eq_of_mem_openSegment_shared_left {p q₁ q₂ z : Plane}
    (hd1 : dist p q₁ = 1) (hd2 : dist p q₂ = 1)
    (hz1 : z ∈ openSegment ℝ p q₁) (hz2 : z ∈ openSegment ℝ p q₂) : q₁ = q₂ := by
  rcases hz1 with ⟨a₁, b₁, _, hb₁, hab₁, hzeq₁⟩
  rcases hz2 with ⟨a₂, b₂, _, hb₂, hab₂, hzeq₂⟩
  have hdiff1 : z - p = b₁ • (q₁ - p) := by
    rw [← hzeq₁, show a₁ = 1 - b₁ by linarith]; module
  have hdiff2 : z - p = b₂ • (q₂ - p) := by
    rw [← hzeq₂, show a₂ = 1 - b₂ by linarith]; module
  have heq : b₁ • (q₁ - p) = b₂ • (q₂ - p) := hdiff1.symm.trans hdiff2
  have hn1 : ‖q₁ - p‖ = 1 := by rw [← dist_eq_norm, dist_comm, hd1]
  have hn2 : ‖q₂ - p‖ = 1 := by rw [← dist_eq_norm, dist_comm, hd2]
  have hb_eq : b₁ = b₂ := by
    have hnorm := congrArg (fun w : Plane => ‖w‖) heq
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hb₁, abs_of_pos hb₂,
      hn1, hn2, mul_one, mul_one] at hnorm
    exact hnorm
  rw [hb_eq] at heq
  have hsub : q₁ - p = q₂ - p := smul_right_injective Plane hb₂.ne' heq
  exact sub_left_inj.1 hsub

/-- **Planar Non-Crossing of Unit-Distance Struts (`openSegment`):**
For any unit-separated planar set `A`, any two distinct unit edges of `A` have disjoint open
segments. -/
theorem disjoint_openSegment_of_unitEdges {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane))
    {e₁ e₂ : Sym2 Plane} (he₁ : e₁ ∈ incidentUnitEdges A A) (he₂ : e₂ ∈ incidentUnitEdges A A)
    (hne : e₁ ≠ e₂) {p₁ q₁ p₂ q₂ : Plane}
    (hs₁ : s(p₁, q₁) = e₁) (hs₂ : s(p₂, q₂) = e₂) :
    Disjoint (openSegment ℝ p₁ q₁) (openSegment ℝ p₂ q₂) := by
  rw [← hs₁] at he₁
  rw [← hs₂] at he₂
  rcases mem_incidentUnitEdges_iff.1 he₁ with ⟨hp₁, hq₁, _, hd₁, _⟩
  rcases mem_incidentUnitEdges_iff.1 he₂ with ⟨hp₂, hq₂, _, hd₂, _⟩
  rw [Set.disjoint_left]
  intro z hz1 hz2
  -- Eliminate all four shared-endpoint cases first.
  by_cases h11 : p₁ = p₂
  · subst h11
    have hq := eq_of_mem_openSegment_shared_left hd₁ hd₂ hz1 hz2
    exact hne (by rw [← hs₁, ← hs₂, hq])
  by_cases h12 : p₁ = q₂
  · subst h12
    have hd₂' : dist p₁ p₂ = 1 := by rw [dist_comm]; exact hd₂
    have hz2' : z ∈ openSegment ℝ p₁ p₂ := by rw [openSegment_symm]; exact hz2
    have hq := eq_of_mem_openSegment_shared_left hd₁ hd₂' hz1 hz2'
    exact hne (by rw [← hs₁, ← hs₂, hq, Sym2.eq_swap])
  by_cases h21 : q₁ = p₂
  · subst h21
    have hd₁' : dist q₁ p₁ = 1 := by rw [dist_comm]; exact hd₁
    have hz1' : z ∈ openSegment ℝ q₁ p₁ := by rw [openSegment_symm]; exact hz1
    have hp := eq_of_mem_openSegment_shared_left hd₁' hd₂ hz1' hz2
    exact hne (by rw [← hs₁, ← hs₂, hp, Sym2.eq_swap])
  by_cases h22 : q₁ = q₂
  · subst h22
    have hd₁' : dist q₁ p₁ = 1 := by rw [dist_comm]; exact hd₁
    have hd₂' : dist q₁ p₂ = 1 := by rw [dist_comm]; exact hd₂
    have hz1' : z ∈ openSegment ℝ q₁ p₁ := by rw [openSegment_symm]; exact hz1
    have hz2' : z ∈ openSegment ℝ q₁ p₂ := by rw [openSegment_symm]; exact hz2
    have hp := eq_of_mem_openSegment_shared_left hd₁' hd₂' hz1' hz2'
    exact hne (by rw [← hs₁, ← hs₂, hp])
  -- Four distinct endpoints: triangle tightness + `a₂ • v₊ + b₂ • v₋ = 0`.
  rcases hz1 with ⟨a₁, b₁, ha₁, hb₁, hab₁, hzeq₁⟩
  rcases hz2 with ⟨a₂, b₂, ha₂, hb₂, hab₂, hzeq₂⟩
  set u : Plane := p₁ - z
  set w : Plane := z - q₁
  set vp : Plane := z - p₂
  set vm : Plane := z - q₂
  have hu_eq : u = b₁ • (p₁ - q₁) := by
    dsimp only [u]; rw [← hzeq₁, show a₁ = 1 - b₁ by linarith]; module
  have hw_eq : w = a₁ • (p₁ - q₁) := by
    dsimp only [w]; rw [← hzeq₁, show b₁ = 1 - a₁ by linarith]; module
  have hvp_eq : vp = -b₂ • (p₂ - q₂) := by
    dsimp only [vp]; rw [← hzeq₂, show a₂ = 1 - b₂ by linarith]; module
  have hvm_eq : vm = a₂ • (p₂ - q₂) := by
    dsimp only [vm]; rw [← hzeq₂, show b₂ = 1 - a₂ by linarith]; module
  have hnorm1 : ‖p₁ - q₁‖ = 1 := by rw [← dist_eq_norm, hd₁]
  have hnorm2 : ‖p₂ - q₂‖ = 1 := by rw [← dist_eq_norm, hd₂]
  have hnu : ‖u‖ = b₁ := by
    rw [hu_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hb₁, hnorm1, mul_one]
  have hnw : ‖w‖ = a₁ := by
    rw [hw_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ha₁, hnorm1, mul_one]
  have hnvp : ‖vp‖ = b₂ := by
    rw [hvp_eq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hb₂, hnorm2, mul_one]
  have hnvm : ‖vm‖ = a₂ := by
    rw [hvm_eq, norm_smul, Real.norm_eq_abs, abs_of_pos ha₂, hnorm2, mul_one]
  have hopp : a₂ • vp + b₂ • vm = 0 := by rw [hvp_eq, hvm_eq]; module
  have hs11 : 1 ≤ ‖u + vp‖ := by
    have : u + vp = p₁ - p₂ := by dsimp only [u, vp]; abel
    rw [this, ← dist_eq_norm]
    exact (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep hp₁ hp₂ h11
  have hs22 : 1 ≤ ‖w - vm‖ := by
    have : w - vm = q₂ - q₁ := by dsimp only [w, vm]; abel
    rw [this, ← dist_eq_norm]
    exact (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep hq₂ hq₁ (Ne.symm h22)
  have hs12 : 1 ≤ ‖u + vm‖ := by
    have : u + vm = p₁ - q₂ := by dsimp only [u, vm]; abel
    rw [this, ← dist_eq_norm]
    exact (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep hp₁ hq₂ h12
  have hs21 : 1 ≤ ‖w - vp‖ := by
    have : w - vp = p₂ - q₁ := by dsimp only [w, vp]; abel
    rw [this, ← dist_eq_norm]
    exact (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep hp₂ hq₁ (Ne.symm h21)
  have ht11 : ‖u + vp‖ ≤ b₁ + b₂ := by simpa [hnu, hnvp] using norm_add_le u vp
  have ht22 : ‖w - vm‖ ≤ a₁ + a₂ := by simpa [hnw, hnvm] using norm_sub_le w vm
  have ht12 : ‖u + vm‖ ≤ b₁ + a₂ := by simpa [hnu, hnvm] using norm_add_le u vm
  have ht21 : ‖w - vp‖ ≤ a₁ + b₂ := by simpa [hnw, hnvp] using norm_sub_le w vp
  have heq_p : ‖u + vp‖ = b₁ + b₂ := by linarith only [hs11, hs22, ht11, ht22, hab₁, hab₂]
  have heq_m : ‖u + vm‖ = b₁ + a₂ := by linarith only [hs12, hs21, ht12, ht21, hab₁, hab₂]
  have hin_p : inner ℝ u vp = b₁ * b₂ := by
    have hsq := norm_add_sq_real u vp
    rw [heq_p, hnu, hnvp] at hsq; linarith
  have hin_m : inner ℝ u vm = b₁ * a₂ := by
    have hsq := norm_add_sq_real u vm
    rw [heq_m, hnu, hnvm] at hsq; linarith
  have hzero : inner ℝ u (a₂ • vp + b₂ • vm) = 0 := by rw [hopp, inner_zero_right]
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hin_p, hin_m] at hzero
  have hpos : 0 < 2 * a₂ * b₁ * b₂ := by positivity
  linarith

/-- **Closed-Segment Non-Crossing Corollary for Vertex-Disjoint Unit Struts:** -/
theorem disjoint_segment_of_disjoint_unitEdges {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane))
    {p₁ q₁ p₂ q₂ : Plane} (hp₁ : p₁ ∈ A) (hq₁ : q₁ ∈ A) (hp₂ : p₂ ∈ A) (hq₂ : q₂ ∈ A)
    (hd₁ : dist p₁ q₁ = 1) (hd₂ : dist p₂ q₂ = 1)
    (hdisj : ({p₁, q₁} : Finset Plane) ∩ {p₂, q₂} = ∅) :
    Disjoint (segment ℝ p₁ q₁) (segment ℝ p₂ q₂) := by
  have hnot_mem : ∀ x ∈ ({p₁, q₁} : Finset Plane), x ∉ ({p₂, q₂} : Finset Plane) := by
    intro x hx1 hx2
    have : x ∈ ({p₁, q₁} : Finset Plane) ∩ {p₂, q₂} := Finset.mem_inter.2 ⟨hx1, hx2⟩
    rw [hdisj] at this; exact Finset.notMem_empty x this
  have h11 : p₁ ≠ p₂ := fun h => hnot_mem p₁ (by simp) (by simp [h])
  have h12 : p₁ ≠ q₂ := fun h => hnot_mem p₁ (by simp) (by simp [h])
  have h21 : q₁ ≠ p₂ := fun h => hnot_mem q₁ (by simp) (by simp [h])
  have h22 : q₁ ≠ q₂ := fun h => hnot_mem q₁ (by simp) (by simp [h])
  have hpq₁ : p₁ ≠ q₁ := fun h => by subst h; rw [dist_self] at hd₁; norm_num at hd₁
  have hpq₂ : p₂ ≠ q₂ := fun h => by subst h; rw [dist_self] at hd₂; norm_num at hd₂
  -- No third point `x ∈ A \ {a, b}` can lie on the unit segment `[a, b]`.
  have hno_end : ∀ {x a b : Plane}, x ∈ A → a ∈ A → b ∈ A → x ≠ a → x ≠ b →
      dist a b = 1 → x ∉ segment ℝ a b := by
    intro x a b hx ha hb hxa hxb hab hseg
    rcases hseg with ⟨r, t, hr, ht, hrt, hxeq⟩
    have hxa_d : 1 ≤ dist x a := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep hx ha hxa
    have hxb_d : 1 ≤ dist x b := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep hx hb hxb
    have hda : dist x a = t := by
      rw [← hxeq, dist_eq_norm, show r • a + t • b - a = t • (b - a) by
        rw [show r = 1 - t by linarith]; module,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, ← dist_eq_norm, dist_comm, hab, mul_one]
    have hdb : dist x b = r := by
      rw [← hxeq, dist_eq_norm, show r • a + t • b - b = r • (a - b) by
        rw [show t = 1 - r by linarith]; module,
        norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, ← dist_eq_norm, hab, mul_one]
    linarith
  rw [Set.disjoint_left]
  intro z hz1 hz2
  have hopen1 : z ∈ openSegment ℝ p₁ q₁ := by
    rcases hz1 with ⟨a, b, ha, hb, hab, hzeq⟩
    have ha_pos : 0 < a := lt_of_le_of_ne ha fun h0 => by
      have hb1 : b = 1 := by linarith
      have hzq : z = q₁ := by rw [← hzeq, ← h0, hb1, zero_smul, one_smul, zero_add]
      rw [hzq] at hz2
      exact hno_end hq₁ hp₂ hq₂ h21 h22 hd₂ hz2
    have hb_pos : 0 < b := lt_of_le_of_ne hb fun h0 => by
      have ha1 : a = 1 := by linarith
      have hzp : z = p₁ := by rw [← hzeq, ← h0, ha1, zero_smul, one_smul, add_zero]
      rw [hzp] at hz2
      exact hno_end hp₁ hp₂ hq₂ h11 h12 hd₂ hz2
    exact ⟨a, b, ha_pos, hb_pos, hab, hzeq⟩
  have hopen2 : z ∈ openSegment ℝ p₂ q₂ := by
    rcases hz2 with ⟨a, b, ha, hb, hab, hzeq⟩
    have ha_pos : 0 < a := lt_of_le_of_ne ha fun h0 => by
      have hb1 : b = 1 := by linarith
      have hzq : z = q₂ := by rw [← hzeq, ← h0, hb1, zero_smul, one_smul, zero_add]
      rw [hzq] at hz1
      exact hno_end hq₂ hp₁ hq₁ h12.symm h22.symm hd₁ hz1
    have hb_pos : 0 < b := lt_of_le_of_ne hb fun h0 => by
      have ha1 : a = 1 := by linarith
      have hzp : z = p₂ := by rw [← hzeq, ← h0, ha1, zero_smul, one_smul, add_zero]
      rw [hzp] at hz1
      exact hno_end hp₂ hp₁ hq₁ h11.symm h21.symm hd₁ hz1
    exact ⟨a, b, ha_pos, hb_pos, hab, hzeq⟩
  have he1 : s(p₁, q₁) ∈ incidentUnitEdges A A :=
    mem_incidentUnitEdges_iff.2 ⟨hp₁, hq₁, hpq₁, hd₁, Or.inl hp₁⟩
  have he2 : s(p₂, q₂) ∈ incidentUnitEdges A A :=
    mem_incidentUnitEdges_iff.2 ⟨hp₂, hq₂, hpq₂, hd₂, Or.inl hp₂⟩
  have hne : s(p₁, q₁) ≠ s(p₂, q₂) := fun hs => by
    rcases Sym2.eq_iff.1 hs with ⟨h, _⟩ | ⟨h, _⟩
    · exact h11 h
    · exact h12 h
  exact Set.disjoint_left.1 (disjoint_openSegment_of_unitEdges hsep he1 he2 hne rfl rfl) hopen1 hopen2

/-! ### 2. Unified Single-Lemma Zero-Trig `S¹` Bucket Architecture -/

/-- Canonical `[0°, 60°)` bucket lemma: any two unit vectors in `{(u, v) | u² + v² = 1, 1/2 < u, 0 ≤ v}`
have inner product strictly greater than `1 / 2` (distance `< 1`). -/
private lemma s_lower_dot_gt_half {u₁ v₁ u₂ v₂ : ℝ}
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

/-- Master 3-bucket map on the upper half-circle `[0°, 180°)`:
`0` on `x > 1/2`, `1` on `-1/2 < x ≤ 1/2`, `2` on `x ≤ -1/2`. -/
private noncomputable def bucket3Upper (x : ℝ) : Fin 3 :=
  if 1 / 2 < x then 0 else if -1 / 2 < x then 1 else 2

/-- Any two unit vectors in the upper half-circle `[0°, 180°)` landing in the same `bucket3Upper`
bucket have inner product strictly greater than `1 / 2`. -/
private lemma bucket3Upper_dot_gt_half {x₁ y₁ x₂ y₂ : ℝ}
    (h1 : x₁ ^ 2 + y₁ ^ 2 = 1) (h2 : x₂ ^ 2 + y₂ ^ 2 = 1)
    (hu₁ : 0 < y₁ ∨ (y₁ = 0 ∧ 0 < x₁)) (hu₂ : 0 < y₂ ∨ (y₂ = 0 ∧ 0 < x₂))
    (hb : bucket3Upper x₁ = bucket3Upper x₂) :
    1 / 2 < x₁ * x₂ + y₁ * y₂ := by
  have hs_pos : 0 < Real.sqrt 3 / 2 := by positivity
  have hs_sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set s : ℝ := Real.sqrt 3 / 2
  have hy1_nn : 0 ≤ y₁ := by rcases hu₁ with h | ⟨h, _⟩ <;> linarith
  have hy2_nn : 0 ≤ y₂ := by rcases hu₂ with h | ⟨h, _⟩ <;> linarith
  unfold bucket3Upper at hb
  by_cases h1a : 1 / 2 < x₁ <;> by_cases h2a : 1 / 2 < x₂
  · exact s_lower_dot_gt_half h1 h2 h1a hy1_nn h2a hy2_nn
  · rw [ite_eq_left h1a, ite_eq_right h2a] at hb
    split_ifs at hb <;> exact absurd (congrArg Fin.val hb) (by decide)
  · rw [ite_eq_right h1a, ite_eq_left h2a] at hb
    split_ifs at hb <;> exact absurd (congrArg Fin.val hb) (by decide)
  · rw [ite_eq_right h1a, ite_eq_right h2a] at hb
    push Not at h1a h2a
    by_cases h1b : -1 / 2 < x₁ <;> by_cases h2b : -1 / 2 < x₂
    · -- Bucket 1 (`R_{-60}`): `(u, v) = ((1/2) x + s y, -s x + (1/2) y)`
      have hrot : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → (0 < y ∨ (y = 0 ∧ 0 < x)) →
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
      have hdot := s_lower_dot_gt_half hn1 hn2 hu1' hv1' hu2' hv2'
      have heq : ((1 / 2) * x₁ + s * y₁) * ((1 / 2) * x₂ + s * y₂) +
          (-s * x₁ + (1 / 2) * y₁) * (-s * x₂ + (1 / 2) * y₂) = x₁ * x₂ + y₁ * y₂ := by
        linear_combination (x₁ * x₂ + y₁ * y₂) * hs_sq
      linarith
    · rw [ite_eq_left h1b, ite_eq_right h2b] at hb
      exact absurd (congrArg Fin.val hb) (by decide)
    · rw [ite_eq_right h1b, ite_eq_left h2b] at hb
      exact absurd (congrArg Fin.val hb) (by decide)
    · -- Bucket 2 (`R_{-120}`): `(u, v) = (-(1/2) x + s y, -s x - (1/2) y)`
      push Not at h1b h2b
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
      have hdot := s_lower_dot_gt_half hn1 hn2 hu1' hv1' hu2' hv2'
      have heq : ((-1 / 2) * x₁ + s * y₁) * ((-1 / 2) * x₂ + s * y₂) +
          (-s * x₁ - (1 / 2) * y₁) * (-s * x₂ - (1 / 2) * y₂) = x₁ * x₂ + y₁ * y₂ := by
        linear_combination (x₁ * x₂ + y₁ * y₂) * hs_sq
      linarith

/-- Helper: two distinct unit neighbors `q₁, q₂ ∈ unitNeighbors A p` of a unit-separated set `A`
have inner product `⟪q₁ - p, q₂ - p⟫ ≤ 1 / 2`. -/
private lemma inner_unitNeighbors_le_half {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p q₁ q₂ : Plane}
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p) (hne : q₁ ≠ q₂) :
    inner ℝ (q₁ - p) (q₂ - p) ≤ 1 / 2 := by
  rcases mem_unitNeighbors.1 hq₁ with ⟨hq₁A, _, hd₁⟩
  rcases mem_unitNeighbors.1 hq₂ with ⟨hq₂A, _, hd₂⟩
  have h12 : 1 ≤ dist q₁ q₂ := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep hq₁A hq₂A hne
  have hn1 : ‖q₁ - p‖ = 1 := by rw [← dist_eq_norm, dist_comm, hd₁]
  have hn2 : ‖q₂ - p‖ = 1 := by rw [← dist_eq_norm, dist_comm, hd₂]
  have hsq : 1 ≤ ‖(q₁ - p) - (q₂ - p)‖ ^ 2 := by
    have : (q₁ - p) - (q₂ - p) = q₁ - q₂ := by abel
    rw [this, ← dist_eq_norm]; nlinarith only [h12]
  rw [norm_sub_sq_real, hn1, hn2] at hsq
  linarith

/-- **Extreme-Vertex Unit-Degree Bound (`≤ 3`):**
Every extreme point of a non-collinear unit-separated planar set `A` has at most `3` unit
neighbors in `A`. -/
theorem card_unitNeighbors_le_three_of_mem_extremePts {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hncol : ¬ Collinear ℝ (A : Set Plane))
    {v : Plane} (hv : v ∈ extremePts A) :
    (unitNeighbors A v).card ≤ 3 := by
  classical
  have hm3 : 3 ≤ (extremePts A).card := three_le_card_extremePts_of_not_collinear hncol
  set m : ℕ := (extremePts A).card
  have hm0 : 0 < m := by omega
  obtain ⟨P⟩ := exists_cyclicPoly hm3 rfl (fun x hx => notMem_convexHull_erase_of_mem_extremePts hx)
  obtain ⟨i, hi_eq⟩ := P.v_surj v hv
  subst hi_eq
  set nxt := cyclicNext hm0 i
  have hne : i ≠ nxt := (cyclicNext_ne_self (by omega) i).symm
  have hvn_ne : P.v nxt ≠ P.v i := fun h => hne (P.v_inj h).symm
  set L : ℝ := ‖P.v nxt - P.v i‖
  have hL_pos : 0 < L := norm_pos_iff.2 (sub_ne_zero.2 hvn_ne)
  set e₁ : Plane := L⁻¹ • (P.v nxt - P.v i)
  have he₁ : ‖e₁‖ = 1 := by
    dsimp only [e₁]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hL_pos), inv_mul_cancel₀ hL_pos.ne']
  set e₂ : Plane := !₂[-e₁ 1, e₁ 0]
  -- Every `q ∈ unitNeighbors A (P.v i)` has coordinates `(x, y)` in `[0°, 180°)`.
  have hcoord : ∀ q ∈ unitNeighbors A (P.v i),
      inner ℝ (q - P.v i) e₁ ^ 2 + inner ℝ (q - P.v i) e₂ ^ 2 = 1 ∧
      (0 < inner ℝ (q - P.v i) e₂ ∨ (inner ℝ (q - P.v i) e₂ = 0 ∧ 0 < inner ℝ (q - P.v i) e₁)) := by
    intro q hq
    rcases mem_unitNeighbors.1 hq with ⟨hqA, hq_ne, hqd⟩
    have hn1 : ‖q - P.v i‖ = 1 := by rw [← dist_eq_norm, dist_comm, hqd]
    have hnorm_eq : inner ℝ (q - P.v i) e₁ ^ 2 + inner ℝ (q - P.v i) e₂ ^ 2 = 1 := by
      have h := (frame_ortho_identities he₁ (q - P.v i) (q - P.v i)).1
      rw [hn1, one_pow] at h; exact h
    have hy_nn : 0 ≤ inner ℝ (q - P.v i) e₂ := by
      have hdet : inner ℝ (q - P.v i) e₂ = L⁻¹ * det2 (P.v nxt - P.v i) (q - P.v i) := by
        rw [inner_plane_u]
        simp only [e₂, e₁, det2, Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hdet]
      have hsupp : 0 ≤ det2 (P.v nxt - P.v i) (q - P.v i) := by
        have hq_hull : q ∈ convexHull ℝ ((extremePts A : Finset Plane) : Set Plane) := by
          rw [← convexHull_extremePts A]; exact subset_convexHull ℝ _ hqA
        exact P.support_nonneg i q hq_hull
      exact mul_nonneg (inv_nonneg.2 hL_pos.le) hsupp
    refine ⟨hnorm_eq, ?_⟩
    rcases lt_or_eq_of_le hy_nn with hy_pos | hy_zero
    · exact Or.inl hy_pos
    · right
      refine ⟨hy_zero.symm, ?_⟩
      have hx_sq : inner ℝ (q - P.v i) e₁ ^ 2 = 1 := by rw [← hy_zero] at hnorm_eq; linarith
      rcases sq_eq_one_iff.1 hx_sq with hx1 | hxneg
      · linarith
      · -- `x = -1, y = 0` means `q - P.v i = -e₁`, putting `P.v i ∈ convexHull (A.erase (P.v i))`!
        exfalso
        have hq_eq : q - P.v i = -e₁ := by
          have hnorm_diff : ‖(q - P.v i) + e₁‖ ^ 2 = 0 := by
            rw [norm_add_sq_real, hn1, he₁, hxneg]; ring
          have h0 : (q - P.v i) + e₁ = 0 := norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_diff)
          exact eq_neg_of_add_eq_zero_left h0
        have hvn_A : P.v nxt ∈ A := extremePts_subset A (P.v_mem nxt)
        have hq_er : q ∈ (A.erase (P.v i) : Set Plane) :=
          Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hq_ne, hqA⟩)
        have hvn_er : P.v nxt ∈ (A.erase (P.v i) : Set Plane) :=
          Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hvn_ne, hvn_A⟩)
        have hL1 : L + 1 ≠ 0 := by linarith
        have hsum : L / (L + 1) + 1 / (L + 1) = 1 := by field_simp [hL1]
        have hcomb : (L / (L + 1)) • q + (1 / (L + 1)) • P.v nxt = P.v i := by
          have hq' : q = P.v i - L⁻¹ • (P.v nxt - P.v i) := by
            calc q = (q - P.v i) + P.v i := by abel
              _ = -e₁ + P.v i := by rw [hq_eq]
              _ = P.v i - L⁻¹ • (P.v nxt - P.v i) := by dsimp only [e₁]; abel
          rw [hq', smul_sub, smul_smul, show L / (L + 1) * L⁻¹ = 1 / (L + 1) by
            field_simp [hL_pos.ne', hL1]]
          calc (L / (L + 1)) • P.v i - (1 / (L + 1)) • (P.v nxt - P.v i) + (1 / (L + 1)) • P.v nxt
              = (L / (L + 1) + 1 / (L + 1)) • P.v i := by module
            _ = P.v i := by rw [hsum, one_smul]
        have hmem_hull : P.v i ∈ convexHull ℝ ((A.erase (P.v i) : Finset Plane) : Set Plane) := by
          have hmem' := convex_convexHull ℝ _ (subset_convexHull ℝ _ hq_er)
            (subset_convexHull ℝ _ hvn_er) (by positivity) (by positivity) hsum
          rwa [hcomb] at hmem'
        exact (Finset.mem_filter.1 (P.v_mem i)).2 hmem_hull
  -- Inject `unitNeighbors A (P.v i)` into `Fin 3` via `bucket3Upper`.
  have hinj : Set.InjOn (fun q => bucket3Upper (inner ℝ (q - P.v i) e₁))
      (unitNeighbors A (P.v i) : Set Plane) := by
    intro q₁ hq₁ q₂ hq₂ hbeq
    by_contra hqne
    rcases hcoord q₁ hq₁ with ⟨hn1, hu1⟩
    rcases hcoord q₂ hq₂ with ⟨hn2, hu2⟩
    have hgt := bucket3Upper_dot_gt_half hn1 hn2 hu1 hu2 hbeq
    have hdot := (frame_ortho_identities he₁ (q₁ - P.v i) (q₂ - P.v i)).2
    have hle := inner_unitNeighbors_le_half hsep hq₁ hq₂ hqne
    linarith
  calc (unitNeighbors A (P.v i)).card
      ≤ (Finset.univ : Finset (Fin 3)).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
    _ = 3 := by simp

/-- **Frontier-Vertex Unit-Degree Bound (`≤ 4`):**
Every point `q ∈ A` lying on `frontier (convexHull ℝ A)` of a non-collinear unit-separated planar
set `A` has at most `4` unit neighbors in `A`. -/
theorem card_unitNeighbors_le_four_of_mem_frontier {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hncol : ¬ Collinear ℝ (A : Set Plane))
    {p : Plane} (_hp : p ∈ A) (hfr : p ∈ frontier (convexHull ℝ (A : Set Plane))) :
    (unitNeighbors A p).card ≤ 4 := by
  classical
  obtain ⟨ν, hν_ne, hν_supp⟩ := exists_support_vector hncol hfr
  have hν_pos : 0 < ‖ν‖ := norm_pos_iff.2 hν_ne
  set e₂ : Plane := (‖ν‖⁻¹) • (-ν)
  have he₂ : ‖e₂‖ = 1 := by
    dsimp only [e₂]
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hν_pos), inv_mul_cancel₀ hν_pos.ne']
  set e₁ : Plane := !₂[e₂ 1, -e₂ 0]
  have he₁ : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by
      have h2 : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1 := by rw [← norm_sq_plane_u, he₂]; norm_num
      rw [norm_sq_plane_u]; simp only [e₁, Matrix.cons_val_zero, Matrix.cons_val_one]; nlinarith only [h2]
    nlinarith only [hsq, norm_nonneg e₁]
  have he₂_eq : (!₂[-e₁ 1, e₁ 0] : Plane) = e₂ := by
    ext i; fin_cases i <;> simp [e₁]
  let buck : Plane → Fin 4 := fun q =>
    if inner ℝ (q - p) e₂ = 0 ∧ inner ℝ (q - p) e₁ ≤ 0 then 3
    else Fin.castSucc (bucket3Upper (inner ℝ (q - p) e₁))
  have hinj : Set.InjOn buck (unitNeighbors A p : Set Plane) := by
    intro q₁ hq₁ q₂ hq₂ hbeq
    by_contra hqne
    have hprop : ∀ q ∈ unitNeighbors A p,
        inner ℝ (q - p) e₁ ^ 2 + inner ℝ (q - p) e₂ ^ 2 = 1 ∧ 0 ≤ inner ℝ (q - p) e₂ := by
      intro q hq
      rcases mem_unitNeighbors.1 hq with ⟨hqA, _, hqd⟩
      have hn1 : ‖q - p‖ = 1 := by rw [← dist_eq_norm, dist_comm, hqd]
      have h1 := (frame_ortho_identities he₁ (q - p) (q - p)).1
      rw [he₂_eq, hn1, one_pow] at h1
      have hy : 0 ≤ inner ℝ (q - p) e₂ := by
        dsimp only [e₂]
        rw [real_inner_smul_right, inner_neg_right, inner_sub_left]
        have hle := hν_supp q hqA
        rw [← real_inner_comm q ν, ← real_inner_comm p ν]
        exact mul_nonneg (inv_nonneg.2 hν_pos.le) (by linarith)
      exact ⟨h1, hy⟩
    rcases hprop q₁ hq₁ with ⟨hn1, hy1⟩
    rcases hprop q₂ hq₂ with ⟨hn2, hy2⟩
    have hdot := (frame_ortho_identities he₁ (q₁ - p) (q₂ - p)).2
    rw [he₂_eq] at hdot
    have hle := inner_unitNeighbors_le_half hsep hq₁ hq₂ hqne
    dsimp only [buck] at hbeq
    by_cases hc1 : inner ℝ (q₁ - p) e₂ = 0 ∧ inner ℝ (q₁ - p) e₁ ≤ 0 <;>
    by_cases hc2 : inner ℝ (q₂ - p) e₂ = 0 ∧ inner ℝ (q₂ - p) e₁ ≤ 0
    · -- Both equal `(-1, 0)`, so inner product is `+1 > 1/2`.
      have hx1 : inner ℝ (q₁ - p) e₁ = -1 := by
        rw [hc1.1] at hn1; nlinarith only [hn1, hc1.2]
      have hx2 : inner ℝ (q₂ - p) e₁ = -1 := by
        rw [hc2.1] at hn2; nlinarith only [hn2, hc2.2]
      rw [hx1, hx2, hc1.1, hc2.1] at hdot; linarith
    · simp only [ite_eq_left hc1, ite_eq_right hc2] at hbeq
      have hne3 : (Fin.castSucc (bucket3Upper (inner ℝ (q₂ - p) e₁))).1 < 3 :=
        (bucket3Upper _).2
      have hval := congrArg Fin.val hbeq
      change 3 = _ at hval; omega
    · simp only [ite_eq_right hc1, ite_eq_left hc2] at hbeq
      have hne3 : (Fin.castSucc (bucket3Upper (inner ℝ (q₁ - p) e₁))).1 < 3 :=
        (bucket3Upper _).2
      have hval := congrArg Fin.val hbeq
      change _ = 3 at hval; omega
    · simp only [ite_eq_right hc1, ite_eq_right hc2] at hbeq
      have hb3 : bucket3Upper (inner ℝ (q₁ - p) e₁) = bucket3Upper (inner ℝ (q₂ - p) e₁) :=
        Fin.castSucc_injective 3 hbeq
      have hu1 : 0 < inner ℝ (q₁ - p) e₂ ∨ (inner ℝ (q₁ - p) e₂ = 0 ∧ 0 < inner ℝ (q₁ - p) e₁) := by
        rcases lt_or_eq_of_le hy1 with h | h
        · exact Or.inl h
        · right; refine ⟨h.symm, lt_of_not_ge fun hle' => hc1 ⟨h.symm, hle'⟩⟩
      have hu2 : 0 < inner ℝ (q₂ - p) e₂ ∨ (inner ℝ (q₂ - p) e₂ = 0 ∧ 0 < inner ℝ (q₂ - p) e₁) := by
        rcases lt_or_eq_of_le hy2 with h | h
        · exact Or.inl h
        · right; refine ⟨h.symm, lt_of_not_ge fun hle' => hc2 ⟨h.symm, hle'⟩⟩
      have hgt := bucket3Upper_dot_gt_half hn1 hn2 hu1 hu2 hb3
      linarith
  calc (unitNeighbors A p).card
      ≤ (Finset.univ : Finset (Fin 4)).card :=
        Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
    _ = 4 := by simp

/-! ### 3. Handshaking Identity & Extreme-Vertex Edge Bound -/

/-- Exact handshaking identity: `2 * |incidentUnitEdges A A| = ∑ p ∈ A, |unitNeighbors A p|`. -/
private lemma two_mul_card_unitEdges_eq_sum_deg (A : Finset Plane) :
    2 * (incidentUnitEdges A A).card = ∑ p ∈ A, (unitNeighbors A p).card := by
  classical
  set P : Finset (Plane × Plane) := (A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 = 1)
  have hP_sum : P.card = ∑ p ∈ A, (unitNeighbors A p).card := by
    have hbij : P.card = (A.sigma fun p => unitNeighbors A p).card := by
      refine Finset.card_bij (fun e _ => ⟨e.1, e.2⟩) ?_ ?_ ?_
      · intro ⟨a, b⟩ hab
        rcases Finset.mem_filter.1 hab with ⟨hprod, hne, hd⟩
        rcases Finset.mem_product.1 hprod with ⟨ha, hb⟩
        exact Finset.mem_sigma.2 ⟨ha, mem_unitNeighbors.2 ⟨hb, hne.symm, hd⟩⟩
      · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
        cases heq; rfl
      · intro ⟨a, b⟩ hab
        rcases Finset.mem_sigma.1 hab with ⟨ha, hb⟩
        rcases mem_unitNeighbors.1 hb with ⟨hbA, hba, hd⟩
        exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hbA⟩, hba.symm, hd⟩, rfl⟩
    rw [hbij, Finset.card_sigma]
  have hfib : P.card = 2 * (incidentUnitEdges A A).card := by
    have himg : P.image (fun e => s(e.1, e.2)) = incidentUnitEdges A A := by
      ext e
      simp only [Finset.mem_image, P, incidentUnitEdges, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hne, hd⟩, rfl⟩
        exact ⟨(a, b), ⟨⟨ha, hb⟩, hne, hd, Or.inl ha⟩, rfl⟩
      · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hne, hd, _⟩, rfl⟩
        exact ⟨(a, b), ⟨⟨ha, hb⟩, hne, hd⟩, rfl⟩
    rw [← himg]
    calc P.card
        = ∑ e ∈ P.image (fun x => s(x.1, x.2)), (P.filter (fun x => s(x.1, x.2) = e)).card :=
          Finset.card_eq_sum_card_image (fun x => s(x.1, x.2)) P
      _ = ∑ _e ∈ P.image (fun x => s(x.1, x.2)), 2 := by
          refine Finset.sum_congr rfl fun e he => ?_
          rcases Finset.mem_image.1 he with ⟨⟨a, b⟩, hab, rfl⟩
          rcases Finset.mem_filter.1 hab with ⟨hprod, hne, hd⟩
          rcases Finset.mem_product.1 hprod with ⟨ha, hb⟩
          have hfilt : P.filter (fun x => s(x.1, x.2) = s(a, b)) = {(a, b), (b, a)} := by
            ext ⟨u, v⟩
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
              Sym2.eq_iff, P, Finset.mem_product]
            constructor
            · rintro ⟨_, h⟩; exact h
            · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact ⟨⟨⟨ha, hb⟩, hne, hd⟩, Or.inl ⟨rfl, rfl⟩⟩
              · exact ⟨⟨⟨hb, ha⟩, hne.symm, by rwa [dist_comm]⟩, Or.inr ⟨rfl, rfl⟩⟩
          rw [hfilt, Finset.card_pair]
          intro hpair
          exact hne (Prod.mk.inj hpair).1
      _ = 2 * (P.image (fun x => s(x.1, x.2))).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- **Extreme-Point Degree-Deficit Edge Bound:**
For every non-collinear unit-separated planar set `A`,
`2 * |incidentUnitEdges A A| ≤ 6 * |A| - 3 * |extremePts A|`. -/
theorem two_mul_card_unitEdges_le_six_mul_sub_three_mul_extremePts {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hncol : ¬ Collinear ℝ (A : Set Plane)) :
    2 * (incidentUnitEdges A A).card ≤ 6 * A.card - 3 * (extremePts A).card := by
  classical
  have hsub : extremePts A ⊆ A := fun x hx => extremePts_subset A hx
  have hsplit := (Finset.sum_sdiff hsub (f := fun p => (unitNeighbors A p).card)).symm
  rw [two_mul_card_unitEdges_eq_sum_deg, hsplit]
  have h1 : ∑ p ∈ extremePts A, (unitNeighbors A p).card ≤ 3 * (extremePts A).card := by
    calc ∑ p ∈ extremePts A, (unitNeighbors A p).card
        ≤ ∑ _p ∈ extremePts A, 3 :=
          Finset.sum_le_sum fun p hp => card_unitNeighbors_le_three_of_mem_extremePts hsep hncol hp
      _ = 3 * (extremePts A).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ p ∈ A \ extremePts A, (unitNeighbors A p).card ≤ 6 * (A \ extremePts A).card := by
    calc ∑ p ∈ A \ extremePts A, (unitNeighbors A p).card
        ≤ ∑ _p ∈ A \ extremePts A, 6 :=
          Finset.sum_le_sum fun p _ => unitNeighbor_card_le_six hsep
      _ = 6 * (A \ extremePts A).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcard : (A \ extremePts A).card + (extremePts A).card = A.card :=
    Finset.card_sdiff_add_card_eq_card hsub
  omega

/-! ### 4. Directional Neighbor Lemmas (`deg ≥ 5`, `deg ≥ 6`) & Diameter Shrinking -/

/-- Any vertex `p` with `≥ 5` unit neighbors in a unit-separated set `A` has a unit neighbor with
projection `≥ 1 / 2` along ANY unit vector `u`. -/
private lemma exists_unitNeighbor_inner_ge_half {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p u : Plane} (hu : ‖u‖ = 1)
    (hdeg : 5 ≤ (unitNeighbors A p).card) :
    ∃ q ∈ unitNeighbors A p, 1 / 2 ≤ inner ℝ (q - p) u := by
  classical
  by_contra hnone
  push Not at hnone
  set e₂ : Plane := !₂[-u 1, u 0]
  -- Cover `{x < 1/2}` by 4 buckets (`Fin 4`): `y > 0` hits `{1, 2}` of `bucket3Upper (x, y)`,
  -- and `y ≤ 0` hits `{0, 1}` of `bucket3Upper (-x, -y)`.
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
      have h := (frame_ortho_identities hu (q₁ - p) (q₁ - p)).1
      rw [← dist_eq_norm, dist_comm, hd, one_pow] at h; exact h
    have hn2 : inner ℝ (q₂ - p) u ^ 2 + inner ℝ (q₂ - p) e₂ ^ 2 = 1 := by
      have hd := (mem_unitNeighbors.1 hq₂).2.2
      have h := (frame_ortho_identities hu (q₂ - p) (q₂ - p)).1
      rw [← dist_eq_norm, dist_comm, hd, one_pow] at h; exact h
    have hdot := (frame_ortho_identities hu (q₁ - p) (q₂ - p)).2
    have hle := inner_unitNeighbors_le_half hsep hq₁ hq₂ hqne
    have hx1 : inner ℝ (q₁ - p) u < 1 / 2 := hnone q₁ hq₁
    have hx2 : inner ℝ (q₂ - p) u < 1 / 2 := hnone q₂ hq₂
    set x₁ := inner ℝ (q₁ - p) u; set y₁ := inner ℝ (q₁ - p) e₂
    set x₂ := inner ℝ (q₂ - p) u; set y₂ := inner ℝ (q₂ - p) e₂
    dsimp only [buck] at hbeq
    by_cases hy1 : 0 < y₁ <;> by_cases hy2 : 0 < y₂
    · rw [ite_eq_left hy1, ite_eq_left hy2] at hbeq
      have hb3 : bucket3Upper x₁ = bucket3Upper x₂ := by
        unfold bucket3Upper
        rw [ite_eq_right (not_lt.2 hx1.le), ite_eq_right (not_lt.2 hx2.le)]
        by_cases a1 : -1 / 2 < x₁ <;> by_cases a2 : -1 / 2 < x₂
        · rw [ite_eq_left a1, ite_eq_left a2]
        · rw [ite_eq_left a1, ite_eq_right a2] at hbeq
          exact absurd (congrArg Fin.val hbeq) (by decide)
        · rw [ite_eq_right a1, ite_eq_left a2] at hbeq
          exact absurd (congrArg Fin.val hbeq) (by decide)
        · rw [ite_eq_right a1, ite_eq_right a2]
      have hgt := bucket3Upper_dot_gt_half hn1 hn2 (Or.inl hy1) (Or.inl hy2) hb3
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
      have hb3 : bucket3Upper (-x₁) = bucket3Upper (-x₂) := by
        unfold bucket3Upper
        have hlo1 : -1 / 2 < -x₁ := by linarith
        have hlo2 : -1 / 2 < -x₂ := by linarith
        by_cases a1 : 1 / 2 < -x₁ <;> by_cases a2 : 1 / 2 < -x₂
        · rw [ite_eq_left a1, ite_eq_left a2]
        · rw [ite_eq_left a1, ite_eq_right a2] at hbeq
          exact absurd (congrArg Fin.val hbeq) (by decide)
        · rw [ite_eq_right a1, ite_eq_left a2] at hbeq
          exact absurd (congrArg Fin.val hbeq) (by decide)
        · rw [ite_eq_right a1, ite_eq_right a2, ite_eq_left hlo1, ite_eq_left hlo2]
      have hgt := bucket3Upper_dot_gt_half hneg1 hneg2 hu1 hu2 hb3
      linarith
  have hle4 : (unitNeighbors A p).card ≤ 4 := by
    calc (unitNeighbors A p).card
        ≤ (Finset.univ : Finset (Fin 4)).card :=
          Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
      _ = 4 := by simp
  omega

/-- Any vertex `p` with `≥ 6` unit neighbors in a unit-separated set `A` has a unit neighbor with
projection `≥ √3 / 2` along ANY unit vector `u`. -/
private lemma exists_unitNeighbor_inner_ge_sqrt_three_div_two {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p u : Plane} (hu : ‖u‖ = 1)
    (hdeg : 6 ≤ (unitNeighbors A p).card) :
    ∃ q ∈ unitNeighbors A p, Real.sqrt 3 / 2 ≤ inner ℝ (q - p) u := by
  classical
  by_contra hnone
  push Not at hnone
  set s : ℝ := Real.sqrt 3 / 2
  have hs_pos : 0 < s := by positivity
  have hs_sq : s ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  set e₂ : Plane := !₂[-u 1, u 0]
  -- Rotate by `-30°`: `x₀ = s x + (1/2) y`, `y₀ = -(1/2) x + s y`.
  let x0 : Plane → ℝ := fun q => s * inner ℝ (q - p) u + (1 / 2) * inner ℝ (q - p) e₂
  let y0 : Plane → ℝ := fun q => -(1 / 2) * inner ℝ (q - p) u + s * inner ℝ (q - p) e₂
  let buck : Plane → Fin 5 := fun q =>
    if 0 < y0 q then
      ⟨(bucket3Upper (x0 q)).1, by omega⟩
    else
      if 1 / 2 < -x0 q then 3 else 4
  have hrot_props : ∀ q ∈ unitNeighbors A p,
      x0 q ^ 2 + y0 q ^ 2 = 1 ∧ (y0 q ≤ 0 → -1 / 2 < -x0 q) := by
    intro q hq
    have hd := (mem_unitNeighbors.1 hq).2.2
    have hxy : inner ℝ (q - p) u ^ 2 + inner ℝ (q - p) e₂ ^ 2 = 1 := by
      have h := (frame_ortho_identities hu (q - p) (q - p)).1
      rw [← dist_eq_norm, dist_comm, hd, one_pow] at h; exact h
    have hx_lt : inner ℝ (q - p) u < s := hnone q hq
    set x := inner ℝ (q - p) u; set y := inner ℝ (q - p) e₂
    have hn0 : (s * x + (1 / 2) * y) ^ 2 + (-(1 / 2) * x + s * y) ^ 2 = 1 := by
      linear_combination (x ^ 2 + y ^ 2) * hs_sq + hxy
    refine ⟨hn0, fun hy0 => ?_⟩
    -- Prove `s * x + (1/2) * y < 1 / 2` from `x < s` and `-(1/2) * x + s * y ≤ 0`.
    by_contra hge
    push Not at hge
    have hx0_ge : 1 / 2 ≤ s * x + (1 / 2) * y := by dsimp only [x0] at hge; linarith
    have hy0_le : -(1 / 2) * x + s * y ≤ 0 := hy0
    by_cases hy_nn : 0 ≤ y
    · have h1 : s * y ≤ (1 / 2) * x := by linarith
      have hsy_nn : 0 ≤ s * y := mul_nonneg hs_pos.le hy_nn
      have hx_nn : 0 ≤ x := by linarith
      have hsq : (s * y) ^ 2 ≤ ((1 / 2) * x) ^ 2 := by nlinarith only [h1, hsy_nn]
      have hx_ge : s ^ 2 ≤ x ^ 2 := by
        have hident' : x ^ 2 - s ^ 2 = ((1 / 2) * x) ^ 2 - (s * y) ^ 2 +
            (3 / 4) * (x ^ 2 + y ^ 2 - 1) + (y ^ 2 - 1) * (s ^ 2 - 3 / 4) := by ring
        nlinarith only [hident', hsq, hxy, hs_sq]
      nlinarith only [hx_ge, hx_lt, hx_nn, hs_pos]
    · push Not at hy_nn
      have h1 : 1 - y ≤ 2 * s * x := by linarith
      have hx_pos : 0 < x := by nlinarith only [h1, hy_nn, hs_pos]
      have hsq : (1 - y) ^ 2 ≤ (2 * s * x) ^ 2 := by nlinarith only [h1, hy_nn, hs_pos, hx_pos]
      have hy_ge : -1 / 2 ≤ y := by
        have hfact : 2 * (1 - y) * (1 + 2 * y) = (2 * s * x) ^ 2 - (1 - y) ^ 2 := by
          linear_combination -4 * x ^ 2 * hs_sq - 3 * hxy
        nlinarith only [hfact, hsq, hy_nn]
      have hysq : y ^ 2 ≤ 1 / 4 := by nlinarith only [hy_ge, hy_nn]
      have hxsq : s ^ 2 ≤ x ^ 2 := by nlinarith only [hxy, hysq, hs_sq]
      nlinarith only [hxsq, hx_lt, hx_pos, hs_pos]
  have hinj : Set.InjOn buck (unitNeighbors A p : Set Plane) := by
    intro q₁ hq₁ q₂ hq₂ hbeq
    by_contra hqne
    rcases hrot_props q₁ hq₁ with ⟨hn1, hlo1⟩
    rcases hrot_props q₂ hq₂ with ⟨hn2, hlo2⟩
    have hdot_rot : x0 q₁ * x0 q₂ + y0 q₁ * y0 q₂ = inner ℝ (q₁ - p) (q₂ - p) := by
      have h := (frame_ortho_identities hu (q₁ - p) (q₂ - p)).2
      dsimp only [x0, y0]
      linear_combination (inner ℝ (q₁ - p) u * inner ℝ (q₂ - p) u +
        inner ℝ (q₁ - p) e₂ * inner ℝ (q₂ - p) e₂) * hs_sq + h
    have hle := inner_unitNeighbors_le_half hsep hq₁ hq₂ hqne
    dsimp only [buck] at hbeq
    by_cases hy1 : 0 < y0 q₁ <;> by_cases hy2 : 0 < y0 q₂
    · rw [ite_eq_left hy1, ite_eq_left hy2] at hbeq
      have hb3 : bucket3Upper (x0 q₁) = bucket3Upper (x0 q₂) :=
        Fin.ext (by simpa using congrArg Fin.val hbeq)
      have hgt := bucket3Upper_dot_gt_half hn1 hn2 (Or.inl hy1) (Or.inl hy2) hb3
      linarith
    · rw [ite_eq_left hy1, ite_eq_right hy2] at hbeq
      have hlt3 : (bucket3Upper (x0 q₁)).1 < 3 := (bucket3Upper _).2
      have hval := congrArg Fin.val hbeq
      by_cases a2 : 1 / 2 < -x0 q₂
      · rw [ite_eq_left a2] at hval; change (bucket3Upper (x0 q₁)).1 = 3 at hval; omega
      · rw [ite_eq_right a2] at hval; change (bucket3Upper (x0 q₁)).1 = 4 at hval; omega
    · rw [ite_eq_right hy1, ite_eq_left hy2] at hbeq
      have hlt3 : (bucket3Upper (x0 q₂)).1 < 3 := (bucket3Upper _).2
      have hval := congrArg Fin.val hbeq
      by_cases a1 : 1 / 2 < -x0 q₁
      · rw [ite_eq_left a1] at hval; change 3 = (bucket3Upper (x0 q₂)).1 at hval; omega
      · rw [ite_eq_right a1] at hval; change 4 = (bucket3Upper (x0 q₂)).1 at hval; omega
    · rw [ite_eq_right hy1, ite_eq_right hy2] at hbeq
      push Not at hy1 hy2
      have hneg1 : (-x0 q₁) ^ 2 + (-y0 q₁) ^ 2 = 1 := by nlinarith only [hn1]
      have hneg2 : (-x0 q₂) ^ 2 + (-y0 q₂) ^ 2 = 1 := by nlinarith only [hn2]
      have hlo1' := hlo1 hy1
      have hlo2' := hlo2 hy2
      have hu1 : 0 < -y0 q₁ ∨ (-y0 q₁ = 0 ∧ 0 < -x0 q₁) := by
        rcases lt_or_eq_of_le hy1 with h | h
        · exact Or.inl (by linarith)
        · right; rw [h] at hn1; exact ⟨by linarith, by nlinarith only [hn1, hlo1']⟩
      have hu2 : 0 < -y0 q₂ ∨ (-y0 q₂ = 0 ∧ 0 < -x0 q₂) := by
        rcases lt_or_eq_of_le hy2 with h | h
        · exact Or.inl (by linarith)
        · right; rw [h] at hn2; exact ⟨by linarith, by nlinarith only [hn2, hlo2']⟩
      have hb3 : bucket3Upper (-x0 q₁) = bucket3Upper (-x0 q₂) := by
        unfold bucket3Upper
        by_cases a1 : 1 / 2 < -x0 q₁ <;> by_cases a2 : 1 / 2 < -x0 q₂
        · rw [ite_eq_left a1, ite_eq_left a2]
        · rw [ite_eq_left a1, ite_eq_right a2] at hbeq
          exact absurd (congrArg Fin.val hbeq) (by decide)
        · rw [ite_eq_right a1, ite_eq_left a2] at hbeq
          exact absurd (congrArg Fin.val hbeq) (by decide)
        · rw [ite_eq_right a1, ite_eq_right a2, ite_eq_left hlo1', ite_eq_left hlo2']
      have hgt := bucket3Upper_dot_gt_half hneg1 hneg2 hu1 hu2 hb3
      linarith
  have hle5 : (unitNeighbors A p).card ≤ 5 := by
    calc (unitNeighbors A p).card
        ≤ (Finset.univ : Finset (Fin 5)).card :=
          Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
      _ = 5 := by simp
  omega

/-- **Diameter Bound for Degree-`≥ 5` Vertices (`diam(A_{≥5}) ≤ D - 1`):** -/
theorem diam_degFive_le_sub_one {A : Finset Plane} {D : ℝ}
    (hsep : IsSeparated' 1 (A : Set Plane))
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D)
    {p₁ p₂ : Plane} (_hp₁ : p₁ ∈ A) (_hp₂ : p₂ ∈ A)
    (hdeg₁ : 5 ≤ (unitNeighbors A p₁).card) (hdeg₂ : 5 ≤ (unitNeighbors A p₂).card) :
    dist p₁ p₂ ≤ D - 1 := by
  by_cases heq : p₁ = p₂
  · set u : Plane := !₂[1, 0]
    have hu : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by rw [norm_sq_plane_u]; simp [u]
      nlinarith only [hsq, norm_nonneg u]
    have hnu : ‖-u‖ = 1 := by rwa [norm_neg]
    obtain ⟨q₂, hq₂, h2⟩ := exists_unitNeighbor_inner_ge_half hsep hu hdeg₂
    obtain ⟨q₁, hq₁, h1⟩ := exists_unitNeighbor_inner_ge_half hsep hnu hdeg₁
    have h1' : 1 / 2 ≤ inner ℝ (p₁ - q₁) u := by
      rw [inner_neg_right, ← inner_neg_left, neg_sub] at h1; exact h1
    have hproj : 1 ≤ inner ℝ (q₂ - q₁) u := by
      have hsub : q₂ - q₁ = (q₂ - p₂) + (p₁ - q₁) := by rw [heq]; abel
      rw [hsub, inner_add_left]; linarith
    have hcs : inner ℝ (q₂ - q₁) u ≤ dist q₂ q₁ := by
      calc inner ℝ (q₂ - q₁) u ≤ ‖q₂ - q₁‖ * ‖u‖ := real_inner_le_norm _ _
        _ = dist q₂ q₁ := by rw [hu, mul_one, ← dist_eq_norm]
    have hD : dist q₂ q₁ ≤ D := hdiam q₂ (mem_unitNeighbors.1 hq₂).1 q₁ (mem_unitNeighbors.1 hq₁).1
    rw [heq, dist_self]; linarith
  · have hd_pos : 0 < dist p₁ p₂ := dist_pos.2 heq
    set u : Plane := (dist p₁ p₂)⁻¹ • (p₂ - p₁)
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hd_pos), ← dist_eq_norm, dist_comm p₂ p₁,
        inv_mul_cancel₀ hd_pos.ne']
    have hnu : ‖-u‖ = 1 := by rwa [norm_neg]
    obtain ⟨q₂, hq₂, h2⟩ := exists_unitNeighbor_inner_ge_half hsep hu hdeg₂
    obtain ⟨q₁, hq₁, h1⟩ := exists_unitNeighbor_inner_ge_half hsep hnu hdeg₁
    have h1' : 1 / 2 ≤ inner ℝ (p₁ - q₁) u := by
      rw [inner_neg_right, ← inner_neg_left, neg_sub] at h1; exact h1
    have hmid : inner ℝ (p₂ - p₁) u = dist p₁ p₂ := by
      dsimp only [u]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm p₂ p₁, sq,
        ← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
    have hproj : dist p₁ p₂ + 1 ≤ inner ℝ (q₂ - q₁) u := by
      have hsub : q₂ - q₁ = (q₂ - p₂) + (p₂ - p₁) + (p₁ - q₁) := by abel
      rw [hsub, inner_add_left, inner_add_left, hmid]; linarith
    have hcs : inner ℝ (q₂ - q₁) u ≤ dist q₂ q₁ := by
      calc inner ℝ (q₂ - q₁) u ≤ ‖q₂ - q₁‖ * ‖u‖ := real_inner_le_norm _ _
        _ = dist q₂ q₁ := by rw [hu, mul_one, ← dist_eq_norm]
    have hD : dist q₂ q₁ ≤ D := hdiam q₂ (mem_unitNeighbors.1 hq₂).1 q₁ (mem_unitNeighbors.1 hq₁).1
    linarith

/-- **Diameter Bound for Degree-`6` Vertices (`diam(A_6) ≤ D - √3`):** -/
theorem diam_degSix_le_sub_sqrt_three {A : Finset Plane} {D : ℝ}
    (hsep : IsSeparated' 1 (A : Set Plane))
    (hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D)
    {p₁ p₂ : Plane} (_hp₁ : p₁ ∈ A) (_hp₂ : p₂ ∈ A)
    (hdeg₁ : 6 ≤ (unitNeighbors A p₁).card) (hdeg₂ : 6 ≤ (unitNeighbors A p₂).card) :
    dist p₁ p₂ ≤ D - Real.sqrt 3 := by
  by_cases heq : p₁ = p₂
  · set u : Plane := !₂[1, 0]
    have hu : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by rw [norm_sq_plane_u]; simp [u]
      nlinarith only [hsq, norm_nonneg u]
    have hnu : ‖-u‖ = 1 := by rwa [norm_neg]
    obtain ⟨q₂, hq₂, h2⟩ := exists_unitNeighbor_inner_ge_sqrt_three_div_two hsep hu hdeg₂
    obtain ⟨q₁, hq₁, h1⟩ := exists_unitNeighbor_inner_ge_sqrt_three_div_two hsep hnu hdeg₁
    have h1' : Real.sqrt 3 / 2 ≤ inner ℝ (p₁ - q₁) u := by
      rw [inner_neg_right, ← inner_neg_left, neg_sub] at h1; exact h1
    have hproj : Real.sqrt 3 ≤ inner ℝ (q₂ - q₁) u := by
      have hsub : q₂ - q₁ = (q₂ - p₂) + (p₁ - q₁) := by rw [heq]; abel
      rw [hsub, inner_add_left]; linarith
    have hcs : inner ℝ (q₂ - q₁) u ≤ dist q₂ q₁ := by
      calc inner ℝ (q₂ - q₁) u ≤ ‖q₂ - q₁‖ * ‖u‖ := real_inner_le_norm _ _
        _ = dist q₂ q₁ := by rw [hu, mul_one, ← dist_eq_norm]
    have hD : dist q₂ q₁ ≤ D := hdiam q₂ (mem_unitNeighbors.1 hq₂).1 q₁ (mem_unitNeighbors.1 hq₁).1
    rw [heq, dist_self]; linarith
  · have hd_pos : 0 < dist p₁ p₂ := dist_pos.2 heq
    set u : Plane := (dist p₁ p₂)⁻¹ • (p₂ - p₁)
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hd_pos), ← dist_eq_norm, dist_comm p₂ p₁,
        inv_mul_cancel₀ hd_pos.ne']
    have hnu : ‖-u‖ = 1 := by rwa [norm_neg]
    obtain ⟨q₂, hq₂, h2⟩ := exists_unitNeighbor_inner_ge_sqrt_three_div_two hsep hu hdeg₂
    obtain ⟨q₁, hq₁, h1⟩ := exists_unitNeighbor_inner_ge_sqrt_three_div_two hsep hnu hdeg₁
    have h1' : Real.sqrt 3 / 2 ≤ inner ℝ (p₁ - q₁) u := by
      rw [inner_neg_right, ← inner_neg_left, neg_sub] at h1; exact h1
    have hmid : inner ℝ (p₂ - p₁) u = dist p₁ p₂ := by
      dsimp only [u]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm p₂ p₁, sq,
        ← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
    have hproj : dist p₁ p₂ + Real.sqrt 3 ≤ inner ℝ (q₂ - q₁) u := by
      have hsub : q₂ - q₁ = (q₂ - p₂) + (p₂ - p₁) + (p₁ - q₁) := by abel
      rw [hsub, inner_add_left, inner_add_left, hmid]; linarith
    have hcs : inner ℝ (q₂ - q₁) u ≤ dist q₂ q₁ := by
      calc inner ℝ (q₂ - q₁) u ≤ ‖q₂ - q₁‖ * ‖u‖ := real_inner_le_norm _ _
        _ = dist q₂ q₁ := by rw [hu, mul_one, ← dist_eq_norm]
    have hD : dist q₂ q₁ ≤ D := hdiam q₂ (mem_unitNeighbors.1 hq₂).1 q₁ (mem_unitNeighbors.1 hq₁).1
    linarith

/-! ### 5. Universal `SharpOler` `diam ≤ D` Packing Helpers (Reusable Public API) -/

/-- 1D packing helper: if `t : S → ℝ` satisfies `|t x - t y| ≥ 1` for distinct `x, y ∈ S`,
then `∃ x, y ∈ S, (S.card - 1 : ℝ) ≤ t y - t x` (for nonempty `S`). -/
private lemma exists_span_ge_card_sub_one {α : Type*} [DecidableEq α] (t : α → ℝ) :
    ∀ (n : ℕ) (S : Finset α), S.card = n → 1 ≤ n →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |t x - t y|) →
      ∃ x ∈ S, ∃ y ∈ S, ((n : ℝ) - 1) ≤ t y - t x := by
  intro n
  induction n with
  | zero => intro _ _ h1; omega
  | succ k ih =>
    intro S hcard _ hsep
    by_cases hk : k = 0
    · subst hk
      obtain ⟨x, hx⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
      exact ⟨x, hx, x, hx, by simp⟩
    · have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
      obtain ⟨x₀, hx₀, hmin⟩ := Finset.exists_min_image S t hSne
      set S' := S.erase x₀
      have hS'card : S'.card = k := by rw [Finset.card_erase_of_mem hx₀, hcard]; omega
      have hS'sep : ∀ x ∈ S', ∀ y ∈ S', x ≠ y → 1 ≤ |t x - t y| :=
        fun x hx y hy hxy => hsep x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
      obtain ⟨x₁, hx₁, y₁, hy₁, hspan⟩ := ih S' hS'card (by omega) hS'sep
      have hx₁S : x₁ ∈ S := Finset.mem_of_mem_erase hx₁
      have hy₁S : y₁ ∈ S := Finset.mem_of_mem_erase hy₁
      have hx₁_ne : x₁ ≠ x₀ := (Finset.mem_erase.1 hx₁).1
      have hgap : 1 ≤ t x₁ - t x₀ := by
        have hle := hmin x₁ hx₁S
        have habs := hsep x₁ hx₁S x₀ hx₀ hx₁_ne
        rw [abs_of_nonneg (by linarith)] at habs; exact habs
      refine ⟨x₀, hx₀, y₁, hy₁S, ?_⟩
      push_cast; linarith

/-- Collinear unit-separated sets of pairwise diameter `≤ D` satisfy `|S| ≤ D + 1`. -/
private lemma card_le_diam_add_one_of_collinear {S : Finset Plane} {D : ℝ} (hD : 0 ≤ D)
    (hsep : IsSeparated' 1 (S : Set Plane))
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D)
    (hcol : Collinear ℝ (S : Set Plane)) :
    (S.card : ℝ) ≤ D + 1 := by
  by_cases hc : S.card ≤ 1
  · have : (S.card : ℝ) ≤ 1 := by exact_mod_cast hc
    linarith
  · push Not at hc
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hc
    have hdist_pos : 0 < dist a b := dist_pos.2 hab
    set u : Plane := (dist a b)⁻¹ • (b - a)
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hdist_pos), ← dist_eq_norm, dist_comm b a,
        inv_mul_cancel₀ hdist_pos.ne']
    let t : Plane → ℝ := fun x => inner ℝ (x - a) u
    -- Every `x ∈ S` lies on the line `a + ℝ • u`, so `|t x - t y| = dist x y`.
    have hline : ∀ x ∈ S, x - a = t x • u := by
      intro x hx
      obtain ⟨r, hr⟩ := (collinear_iff_of_mem (Finset.mem_coe.2 ha)).1 hcol
      obtain ⟨r_b, hr_b⟩ := hr b (Finset.mem_coe.2 hb)
      obtain ⟨r_x, hr_x⟩ := hr x (Finset.mem_coe.2 hx)
      have hba : b - a = r_b • r := by
        rw [hr_b, vadd_eq_add, add_sub_cancel_right]
      have hxa : x - a = r_x • r := by
        rw [hr_x, vadd_eq_add, add_sub_cancel_right]
      have hrb_ne : r_b ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hba; exact hab (sub_eq_zero.1 hba).symm
      have hx_par : x - a = (r_x / r_b * dist a b) • u := by
        dsimp only [u]
        rw [smul_smul, hba, smul_smul, hxa]
        congr 1; field_simp [hrb_ne, hdist_pos.ne']
      have ht_eq : t x = r_x / r_b * dist a b := by
        dsimp only [t]
        rw [hx_par, real_inner_smul_left, real_inner_self_eq_norm_sq, hu]; ring
      rwa [← ht_eq] at hx_par
    have ht_dist : ∀ x ∈ S, ∀ y ∈ S, |t x - t y| = dist x y := by
      intro x hx y hy
      have hsub : x - y = (t x - t y) • u := by
        have : x - y = (x - a) - (y - a) := by abel
        rw [this, hline x hx, hline y hy, sub_smul]
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, hu, mul_one]
    have ht_sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 1 ≤ |t x - t y| := fun x hx y hy hxy => by
      rw [ht_dist x hx y hy]
      exact (isSeparated'_one_iff_dist (S : Set Plane)).1 hsep hx hy hxy
    obtain ⟨x, hx, y, hy, hspan⟩ := exists_span_ge_card_sub_one t S.card S rfl (by omega) ht_sep
    have hle : t y - t x ≤ D := by
      calc t y - t x ≤ |t y - t x| := le_abs_self _
        _ = dist y x := ht_dist y hy x hx
        _ ≤ D := hdiam y hy x hx
    linarith

/-- **Universal `SharpOler` Upper Bound for Any Unit-Separated Set of Pairwise Diameter `≤ D` (`0 ≤ D`):** -/
theorem card_le_sharp_oler_of_diam_le {S : Finset Plane} {D : ℝ} (hD : 0 ≤ D)
    (hsep : IsSeparated' 1 (S : Set Plane))
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    (S.card : ℝ) ≤ (Real.pi / (2 * Real.sqrt 3)) * D ^ 2 + (Real.pi / 2) * D + 1 := by
  by_cases hcol : Collinear ℝ (S : Set Plane)
  · have hlin := card_le_diam_add_one_of_collinear hD hsep hdiam hcol
    have hpi2 : (1 : ℝ) ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hquad : 0 ≤ (Real.pi / (2 * Real.sqrt 3)) * D ^ 2 := by positivity
    nlinarith only [hlin, hpi2, hD, hquad]
  · have hm3 : 3 ≤ (extremePts S).card := three_le_card_extremePts_of_not_collinear hcol
    obtain ⟨P⟩ := exists_cyclicPoly hm3 rfl (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
    have hdiamE : ∀ x ∈ extremePts S, ∀ y ∈ extremePts S, dist x y ≤ D :=
      fun x hx y hy => hdiam x (extremePts_subset S hx) y (extremePts_subset S hy)
    have holer := SharpOler.card_le_sharp_oler hsep P
    have harea := polyArea_le_isodiametric_deficit P hD hdiamE
    have hperim := polyPerim_le_pi_mul_diam P hD hdiamE
    have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hm_pos : (0 : ℝ) < ((extremePts S).card : ℝ) := by exact_mod_cast (by omega : 0 < (extremePts S).card)
    have harea' : polyArea P ≤ (Real.pi / 4) * D ^ 2 := by
      have hpos : 0 ≤ (Real.pi ^ 3 / (32 * ((extremePts S).card : ℝ) ^ 2)) * D ^ 2 := by positivity
      linarith
    have h1 : (2 / Real.sqrt 3) * polyArea P ≤ (Real.pi / (2 * Real.sqrt 3)) * D ^ 2 := by
      have := mul_le_mul_of_nonneg_left harea' (by positivity : (0 : ℝ) ≤ 2 / Real.sqrt 3)
      have heq : (2 / Real.sqrt 3) * ((Real.pi / 4) * D ^ 2) = (Real.pi / (2 * Real.sqrt 3)) * D ^ 2 := by
        field_simp [hrt3.ne']; ring
      linarith
    linarith

/-- **Strict Universal `SharpOler` Upper Bound for Any Unit-Separated Set of Pairwise Diameter `≤ D` (`1 ≤ D`):** -/
theorem card_lt_sharp_oler_of_diam_le {S : Finset Plane} {D : ℝ} (hD : 1 ≤ D)
    (hsep : IsSeparated' 1 (S : Set Plane))
    (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    (S.card : ℝ) < (Real.pi / (2 * Real.sqrt 3)) * D ^ 2 + (Real.pi / 2) * D + 1 := by
  have hD_pos : 0 < D := by linarith
  by_cases hcol : Collinear ℝ (S : Set Plane)
  · have hlin := card_le_diam_add_one_of_collinear hD_pos.le hsep hdiam hcol
    have hpi2 : (1 : ℝ) < Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hquad : 0 < (Real.pi / (2 * Real.sqrt 3)) * D ^ 2 := by positivity
    nlinarith only [hlin, hpi2, hD, hquad]
  · have hm3 : 3 ≤ (extremePts S).card := three_le_card_extremePts_of_not_collinear hcol
    obtain ⟨P⟩ := exists_cyclicPoly hm3 rfl (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
    have hdiamE : ∀ x ∈ extremePts S, ∀ y ∈ extremePts S, dist x y ≤ D :=
      fun x hx y hy => hdiam x (extremePts_subset S hx) y (extremePts_subset S hy)
    have holer := SharpOler.card_le_sharp_oler hsep P
    have harea := polyArea_le_isodiametric_deficit P hD_pos.le hdiamE
    have hperim := polyPerim_le_pi_mul_diam P hD_pos.le hdiamE
    have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hm_pos : (0 : ℝ) < ((extremePts S).card : ℝ) := by exact_mod_cast (by omega : 0 < (extremePts S).card)
    have harea' : polyArea P < (Real.pi / 4) * D ^ 2 := by
      have hpos : 0 < (Real.pi ^ 3 / (32 * ((extremePts S).card : ℝ) ^ 2)) * D ^ 2 := by positivity
      linarith
    have h1 : (2 / Real.sqrt 3) * polyArea P < (Real.pi / (2 * Real.sqrt 3)) * D ^ 2 := by
      have := mul_lt_mul_of_pos_left harea' (by positivity : (0 : ℝ) < 2 / Real.sqrt 3)
      have heq : (2 / Real.sqrt 3) * ((Real.pi / 4) * D ^ 2) = (Real.pi / (2 * Real.sqrt 3)) * D ^ 2 := by
        field_simp [hrt3.ne']; ring
      linarith
    linarith

/-! ### 6. Unconditional Degree-Distribution & Harborth-Type Unit-Edge Upper Bounds (`∀ n ≥ 3`) -/

/-- Exact identity relating `n`, `minDiam n`, and `secondOrderDefect n`. -/
private lemma nat_eq_thue_expand (n : ℕ) :
    (n : ℝ) = (Real.pi / (2 * Real.sqrt 3)) * (minDiam n + secondOrderDefect n) ^ 2 := by
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsum : minDiam n + secondOrderDefect n = Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) := by
    unfold secondOrderDefect; ring
  rw [hsum, Real.sq_sqrt (by positivity)]
  field_simp [hpi.ne', hrt3.ne']

/-- **Unconditional Upper Bound on Degree-`6` Vertices (`∀ n ≥ 3`, ZERO `h n < ⊤`):** -/
theorem card_degSix_le_of_isMinimiser {n : ℕ} (_hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((A.filter (fun p => (unitNeighbors A p).card = 6)).card : ℝ) ≤
      (n : ℝ) - (Real.pi / 2 + (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n + 1 := by
  classical
  set D : ℝ := minDiam n
  set c : ℝ := secondOrderDefect n
  set A6 : Finset Plane := A.filter (fun p => (unitNeighbors A p).card = 6)
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn_eq : (n : ℝ) = (Real.pi / (2 * Real.sqrt 3)) * (D + c) ^ 2 := nat_eq_thue_expand n
  have hdiamA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D := fun x hx y hy => by
    dsimp only [D]; rw [← hA.diam_eq]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy
  have hdiam6 : ∀ x ∈ A6, ∀ y ∈ A6, dist x y ≤ D - Real.sqrt 3 := by
    intro x hx y hy
    rcases Finset.mem_filter.1 hx with ⟨hxA, hdx⟩
    rcases Finset.mem_filter.1 hy with ⟨hyA, hdy⟩
    exact diam_degSix_le_sub_sqrt_three hA.1.2 hdiamA hxA hyA (by omega) (by omega)
  by_cases hD : Real.sqrt 3 ≤ D
  · have hsep6 : IsSeparated' 1 (A6 : Set Plane) :=
      hA.1.2.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
    have holer := card_le_sharp_oler_of_diam_le (sub_nonneg.2 hD) hsep6 hdiam6
    have halg : (Real.pi / (2 * Real.sqrt 3)) * (D - Real.sqrt 3) ^ 2 +
        (Real.pi / 2) * (D - Real.sqrt 3) + 1 =
        (Real.pi / (2 * Real.sqrt 3)) * D ^ 2 - (Real.pi / 2) * D + 1 := by
      have h1 : (Real.pi / (2 * Real.sqrt 3)) * (D - Real.sqrt 3) ^ 2 =
          (Real.pi / (2 * Real.sqrt 3)) * D ^ 2 - Real.pi * D + (Real.pi * Real.sqrt 3 / 2) := by
        field_simp [hrt3.ne']; nlinarith only [hrt3_sq]
      linarith
    have hdiff : (n : ℝ) - (Real.pi / 2 + (Real.pi / Real.sqrt 3) * c) * D + 1 -
        ((Real.pi / (2 * Real.sqrt 3)) * D ^ 2 - (Real.pi / 2) * D + 1) =
        (Real.pi / (2 * Real.sqrt 3)) * c ^ 2 := by
      rw [hn_eq]; field_simp [hrt3.ne']; ring
    have hc2 : 0 ≤ (Real.pi / (2 * Real.sqrt 3)) * c ^ 2 := by positivity
    linarith
  · push Not at hD
    have hA6_empty : A6 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have hle := hdiam6 x hx x hx
      rw [dist_self] at hle; linarith
    rw [hA6_empty, Finset.card_empty, Nat.cast_zero]
    -- Complete the square: RHS = (π/(2√3)) * (D - √3/2)^2 + (1 - π√3/8) + (π/(2√3)) * c^2 > 0.
    have hsq_id : (n : ℝ) - (Real.pi / 2 + (Real.pi / Real.sqrt 3) * c) * D + 1 =
        (Real.pi / (2 * Real.sqrt 3)) * (D - Real.sqrt 3 / 2) ^ 2 +
        (1 - Real.pi * Real.sqrt 3 / 8) + (Real.pi / (2 * Real.sqrt 3)) * c ^ 2 := by
      rw [hn_eq]; field_simp [hrt3.ne']; nlinarith only [hrt3_sq]
    have hpi_lt : Real.pi < (315 / 100 : ℝ) := by linarith [Real.pi_lt_d2]
    have hrt3_lt : Real.sqrt 3 < (174 / 100 : ℝ) := by nlinarith only [hrt3_sq, hrt3]
    have hconst : 0 < 1 - Real.pi * Real.sqrt 3 / 8 := by nlinarith only [hpi_lt, hrt3_lt, hpi, hrt3]
    have ht1 : 0 ≤ (Real.pi / (2 * Real.sqrt 3)) * (D - Real.sqrt 3 / 2) ^ 2 := by positivity
    have ht2 : 0 ≤ (Real.pi / (2 * Real.sqrt 3)) * c ^ 2 := by positivity
    linarith

/-- Sharp upper bound on `|A_{≥5}|` (`∀ n ≥ 3`, ZERO `h n < ⊤`). -/
private lemma card_degGeFive_le_sharp {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((A.filter (fun p => 5 ≤ (unitNeighbors A p).card)).card : ℝ) ≤
      (n : ℝ) - Real.pi * (1 / Real.sqrt 3 - 1 / 2 + secondOrderDefect n / Real.sqrt 3) * minDiam n +
        (1 + Real.pi / (2 * Real.sqrt 3) - Real.pi / 2) := by
  classical
  set D : ℝ := minDiam n
  set c : ℝ := secondOrderDefect n
  set A5 : Finset Plane := A.filter (fun p => 5 ≤ (unitNeighbors A p).card)
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hD_ge1 : 1 ≤ D := by
    have h2 : minDiam 2 ≤ minDiam n := minDiam_mono (by omega)
    rw [minDiam_two] at h2; exact h2
  have hn_eq : (n : ℝ) = (Real.pi / (2 * Real.sqrt 3)) * (D + c) ^ 2 := nat_eq_thue_expand n
  have hdiamA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D := fun x hx y hy => by
    dsimp only [D]; rw [← hA.diam_eq]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy
  have hdiam5 : ∀ x ∈ A5, ∀ y ∈ A5, dist x y ≤ D - 1 := by
    intro x hx y hy
    rcases Finset.mem_filter.1 hx with ⟨hxA, hdx⟩
    rcases Finset.mem_filter.1 hy with ⟨hyA, hdy⟩
    exact diam_degFive_le_sub_one hA.1.2 hdiamA hxA hyA hdx hdy
  have hsep5 : IsSeparated' 1 (A5 : Set Plane) :=
    hA.1.2.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
  have holer := card_le_sharp_oler_of_diam_le (sub_nonneg.2 hD_ge1) hsep5 hdiam5
  have hdiff : (n : ℝ) - Real.pi * (1 / Real.sqrt 3 - 1 / 2 + c / Real.sqrt 3) * D +
      (1 + Real.pi / (2 * Real.sqrt 3) - Real.pi / 2) -
      ((Real.pi / (2 * Real.sqrt 3)) * (D - 1) ^ 2 + (Real.pi / 2) * (D - 1) + 1) =
      (Real.pi / (2 * Real.sqrt 3)) * c ^ 2 := by
    rw [hn_eq]; field_simp [hrt3.ne']; ring
  have hc2 : 0 ≤ (Real.pi / (2 * Real.sqrt 3)) * c ^ 2 := by positivity
  linarith

/-- **Unconditional Lower Bound on Degree-`≤ 4` Vertices (`∀ n ≥ 3`, ZERO `h n < ⊤`):**
Every `n`-minimiser (`n ≥ 3`) has strictly more than `π (1/√3 - 1/2 + c_n/√3) D - 1` vertices
of unit degree `≤ 4` (an unconditional `Ω(√n)` boundary-defect layer!). -/
theorem card_degLeFour_ge_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    Real.pi * (1 / Real.sqrt 3 - 1 / 2 + secondOrderDefect n / Real.sqrt 3) * minDiam n - 1 <
      ((A.filter (fun p => (unitNeighbors A p).card ≤ 4)).card : ℝ) := by
  classical
  have hpart : (A.filter (fun p => (unitNeighbors A p).card ≤ 4)).card +
      (A.filter (fun p => 5 ≤ (unitNeighbors A p).card)).card = n := by
    have hdisj : Disjoint (A.filter (fun p => (unitNeighbors A p).card ≤ 4))
        (A.filter (fun p => 5 ≤ (unitNeighbors A p).card)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have a1 := (Finset.mem_filter.1 h1).2
      have a2 := (Finset.mem_filter.1 h2).2
      omega
    have hunion : A.filter (fun p => (unitNeighbors A p).card ≤ 4) ∪
        A.filter (fun p => 5 ≤ (unitNeighbors A p).card) = A := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases h4 : (unitNeighbors A p).card ≤ 4
        · exact Or.inl ⟨h, h4⟩
        · exact Or.inr ⟨h, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hA.1.1]
  have hpartR : ((A.filter (fun p => (unitNeighbors A p).card ≤ 4)).card : ℝ) +
      ((A.filter (fun p => 5 ≤ (unitNeighbors A p).card)).card : ℝ) = (n : ℝ) := by
    exact_mod_cast hpart
  have h5 := card_degGeFive_le_sharp hn hA
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_gt : (1 : ℝ) < Real.sqrt 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hrt3]
  have hconst_lt : 1 + Real.pi / (2 * Real.sqrt 3) - Real.pi / 2 < 1 := by
    have hdiv : Real.pi / (2 * Real.sqrt 3) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hrt3_gt, Real.pi_pos]
    linarith
  linarith

/-- **Unconditional Harborth-Type Unit-Edge Upper Bound (`∀ n ≥ 3`, ZERO `h n < ⊤`):**
Every `n`-minimiser (`n ≥ 3`) has strictly fewer than
`3 * n - (π / (2 * √3)) * (1 + 2 * c_n) * minDiam n + 1` unordered unit-distance struts.
*(Note: at exact unit distance `η = 0`, Harborth 1974 gives the sharper universal bound
`⌊3n - √(12n - 3)⌋ ≈ 3n - 3.464 √n` for every unit-separated set; this zero-topology bound
extends directly to `(1 + η)`-near-contact graphs in `NearPlanarityAndHarborthStability` and
`BulkCrystallinityAndDefectScaling`.)* -/
theorem card_unitEdges_lt_three_mul_sub_diam_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((incidentUnitEdges A A).card : ℝ) <
      3 * (n : ℝ) - (Real.pi / (2 * Real.sqrt 3)) * (1 + 2 * secondOrderDefect n) * minDiam n + 1 := by
  classical
  have hhand : 2 * (incidentUnitEdges A A).card ≤
      4 * n + (A.filter (fun p => 5 ≤ (unitNeighbors A p).card)).card +
        (A.filter (fun p => (unitNeighbors A p).card = 6)).card := by
    rw [two_mul_card_unitEdges_eq_sum_deg]
    have hstep : ∑ p ∈ A, (unitNeighbors A p).card ≤
        ∑ p ∈ A, (4 + (if 5 ≤ (unitNeighbors A p).card then 1 else 0) +
          (if (unitNeighbors A p).card = 6 then 1 else 0)) := by
      refine Finset.sum_le_sum fun p _ => ?_
      have hd6 : (unitNeighbors A p).card ≤ 6 := unitNeighbor_card_le_six hA.1.2
      split_ifs <;> omega
    calc ∑ p ∈ A, (unitNeighbors A p).card
        ≤ ∑ p ∈ A, (4 + (if 5 ≤ (unitNeighbors A p).card then 1 else 0) +
            (if (unitNeighbors A p).card = 6 then 1 else 0)) := hstep
      _ = (∑ _p ∈ A, 4) +
            (∑ p ∈ A, if 5 ≤ (unitNeighbors A p).card then 1 else 0) +
            (∑ p ∈ A, if (unitNeighbors A p).card = 6 then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = 4 * n + (A.filter (fun p => 5 ≤ (unitNeighbors A p).card)).card +
            (A.filter (fun p => (unitNeighbors A p).card = 6)).card := by
          simp [Finset.sum_const, Finset.sum_boole, hA.1.1, mul_comm]
  have hhandR : 2 * ((incidentUnitEdges A A).card : ℝ) ≤
      4 * (n : ℝ) + ((A.filter (fun p => 5 ≤ (unitNeighbors A p).card)).card : ℝ) +
        ((A.filter (fun p => (unitNeighbors A p).card = 6)).card : ℝ) := by
    exact_mod_cast hhand
  have h5 := card_degGeFive_le_sharp hn hA
  have h6 := card_degSix_le_of_isMinimiser hn hA
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_gt : (1 : ℝ) < Real.sqrt 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hrt3]
  have hconst_lt : Real.pi / (2 * Real.sqrt 3) - Real.pi / 2 < 0 := by
    have hdiv : Real.pi / (2 * Real.sqrt 3) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hrt3_gt, Real.pi_pos]
    linarith
  have hcancel : Real.pi * (1 / Real.sqrt 3 - 1 / 2 + secondOrderDefect n / Real.sqrt 3) * minDiam n +
      (Real.pi / 2 + (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n =
      2 * ((Real.pi / (2 * Real.sqrt 3)) * (1 + 2 * secondOrderDefect n) * minDiam n) := by
    field_simp [hrt3.ne']; ring
  linarith

/-- **Two-Sided Maxwell–Harborth Unit-Edge Sandwich (`∀ n ≥ 3`, `h n < ⊤`):**
Combines Cycle 20's `two_mul_card_sub_two_pi_diam_le_unitEdges_of_h_lt_top` with
`card_unitEdges_lt_three_mul_sub_diam_of_isMinimiser`, bracketing the active unit-strut count
between `2n - 2πD - 2` and `3n - (π/(2√3))(1 + 2 c_n) D + 1`. -/
theorem card_unitEdges_sandwich_of_h_lt_top {n : ℕ} (hn : 3 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    2 * (n : ℝ) - 2 * Real.pi * minDiam n - 2 ≤ ((incidentUnitEdges A A).card : ℝ) ∧
    ((incidentUnitEdges A A).card : ℝ) <
      3 * (n : ℝ) - (Real.pi / (2 * Real.sqrt 3)) * (1 + 2 * secondOrderDefect n) * minDiam n + 1 :=
  ⟨two_mul_card_sub_two_pi_diam_le_unitEdges_of_h_lt_top hn hh hA,
   card_unitEdges_lt_three_mul_sub_diam_of_isMinimiser hn hA⟩

end Erdos103
