module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Release
public import Erdos103.Caging
public import Erdos103.SmallN
public import Erdos103.BezdekFodor8
public import Erdos103.UnifiedCaging
public import Erdos103.Eleven
public import Erdos103.Tensegrity
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Erdős Problem 103 — Sharp Structural Collapse of Diameter Plateaus (`∀ n ≥ 4`)

Self-contained `sorry`-free formalization sharpening `Plateau.lean` via `UnifiedCaging`,
`Eleven.diam_chords_alternate_of_disjoint`, and `Tensegrity`:

Assume `n ≥ 4`, `minDiam n = minDiam (n + 1)` (a diameter plateau), `h n < ⊤`, and
`IsMinimiser (n + 1) Y` with extreme set `E := extremePts Y` (`m := E.card`) and interior
`I := Y \ E`. Applying `UnifiedCaging` simultaneously to all `n + 1` single-point deletion
sub-minimisers `Y.erase y` (`y ∈ Y`) forces:

1. **Frontier Extremality (`frontier_eq_extremePts_of_plateau`):**
   `Y ∩ frontier (convexHull ℝ Y) = E` (zero collinear boundary points).
2. **Exact 2-Regular Odd Reuleaux Star-Cycle (`cyclicPoly_diam_star_cycle_of_plateau`,
   `diamPartner_card_eq_two_and_odd_of_plateau`):**
   Every `v ∈ E` has `c_deg(v) = 2`, `m = 2s + 1` is strictly **odd**, and the diametral graph
   `G_D(Y)` is the exact single odd star-cycle connecting `v_i` to `v_{i + s}` and `v_{i + s + 1}`.
3. **Exact Extreme Unit-Degree `3` & `7 ≤ m` (`unitNeighbor_card_eq_three_of_plateau_extreme`,
   `seven_le_card_extremePts_of_plateau`):**
   Every `v ∈ E` has **`u_deg(v) = 3` identically** (eliminating `u_deg = 2` via the `< 60°`
   cable-cone polynomial identity!) and **`7 ≤ m`** (eliminating `m = 3` and `m = 5`).
4. **Nonempty Interior, Robust Positive Span, `5 ≤ u_deg(I) ≤ 6`, & Odd Degree-5 Parity
   (`interior_nonempty_of_plateau`, `robust_positive_span_of_plateau_interior`,
    `five_le_unitNeighbor_card_of_plateau_interior`, `unitNeighbor_card_le_six`,
    `odd_card_deg_five_interior_of_plateau`):**
   `I` is nonempty; every `z ∈ I` remains strictly interior after deleting ANY `q ∈ Y \ {z}` and
   satisfies `5 ≤ u_deg(z) ≤ 6` (with strict robust positive span after deleting any single unit
   neighbor); and the number of degree-5 interior points is **odd (hence `≥ 1`)**.
5. **No `m`-Fold Rotational Symmetry (`not_rotational_sym_of_plateau`):**
   No planar configuration with rotational symmetry of order `m = |E|` around any center `c` can
   realize a plateau `(1)–(4)`.
6. **Combined Deletion-Maxwell Bound (`pinned_interior_maxwell_erase_of_plateau`):**
   For every `y ∈ Y` and nonempty `S ⊆ (Y \ E).erase y`,
   `2 * S.card + 1 ≤ (incidentUnitEdges (Y.erase y) S).card`.
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

open Erdos103.BezdekFodor8 Erdos103.Eleven

/-! ### 0. Rotation & Planar Kissing Number (`u_deg ≤ 6`) Helpers -/

/-- Counterclockwise rotation by angle `θ` in `Plane`. -/
noncomputable def rot2 (θ : ℝ) (x : Plane) : Plane :=
  !₂[Real.cos θ * x 0 - Real.sin θ * x 1, Real.sin θ * x 0 + Real.cos θ * x 1]

lemma rot2_zero (x : Plane) : rot2 0 x = x := by
  ext i; fin_cases i <;> simp [rot2]

lemma rot2_add (θ₁ θ₂ : ℝ) (x : Plane) : rot2 (θ₁ + θ₂) x = rot2 θ₁ (rot2 θ₂ x) := by
  ext i; fin_cases i <;>
    simp [rot2, Real.cos_add, Real.sin_add] <;> ring

lemma rot2_norm (θ : ℝ) (x : Plane) : ‖rot2 θ x‖ = ‖x‖ := by
  have hsq : ‖rot2 θ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq_plane, norm_sq_plane]
    simp only [rot2, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcs := Real.sin_sq_add_cos_sq θ
    nlinarith only [hcs, sq_nonneg (x 0), sq_nonneg (x 1)]
  nlinarith only [hsq, norm_nonneg (rot2 θ x), norm_nonneg x]

lemma rot2_sub (θ : ℝ) (x y : Plane) : rot2 θ (x - y) = rot2 θ x - rot2 θ y := by
  ext i; fin_cases i <;> simp [rot2] <;> ring

lemma dist_rot2 (θ : ℝ) (x y : Plane) : dist (rot2 θ x) (rot2 θ y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← rot2_sub, rot2_norm]

/-- Isometry of `Plane` rotating by angle `θ` around center `c`. -/
noncomputable def rotAroundEquiv (c : Plane) (θ : ℝ) : Plane ≃ᵢ Plane where
  toFun p := c + rot2 θ (p - c)
  invFun p := c + rot2 (-θ) (p - c)
  left_inv p := by
    simp only [add_sub_cancel_left, ← rot2_add, neg_add_cancel, rot2_zero]
    abel
  right_inv p := by
    simp only [add_sub_cancel_left, ← rot2_add, add_neg_cancel, rot2_zero]
    abel
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro x y
    rw [dist_add_left, dist_rot2, dist_sub_right]

/-- `Y` is invariant under counterclockwise rotation by `2π / m` around center `c`.
Note: `m = 0` and `m = 1` are trivially satisfied (rotation by `0` / `2π`); in
`not_rotational_sym_of_plateau` we apply this with `m = (extremePts Y).card ≥ 7`. -/
def HasRotationalSym (Y : Finset Plane) (c : Plane) (m : ℕ) : Prop :=
  ∀ p ∈ Y, c + rot2 (2 * Real.pi / (m : ℝ)) (p - c) ∈ Y

/-- Universal planar kissing number (`≤ 6`): any point `z ∈ A` of a unit-separated planar set `A`
has at most `6` unit-distance neighbors in `A` (zero trigonometry: two 3-bucket half-circles). -/
theorem unitNeighbor_card_le_six {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {z : Plane} :
    (unitNeighbors A z).card ≤ 6 := by
  classical
  set U : Finset Plane := unitNeighbors A z
  have hunit : ∀ q ∈ U, (q - z) 0 ^ 2 + (q - z) 1 ^ 2 = 1 := fun q hq => by
    have hq_mem := Finset.mem_filter.1 hq
    have h1 : ‖q - z‖ ^ 2 = 1 := by rw [← dist_eq_norm, dist_comm, hq_mem.2.2, one_pow]
    rwa [← norm_sq_plane]
  have hdist : ∀ q₁ ∈ U, ∀ q₂ ∈ U, q₁ ≠ q₂ →
      1 ≤ ((q₁ - z) 0 - (q₂ - z) 0) ^ 2 + ((q₁ - z) 1 - (q₂ - z) 1) ^ 2 := by
    intro q₁ hq₁ q₂ hq₂ hne
    have h1 : 1 ≤ dist q₁ q₂ := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep
      (Finset.mem_filter.1 hq₁).1 (Finset.mem_filter.1 hq₂).1 hne
    have hsq : 1 ≤ ‖q₁ - q₂‖ ^ 2 := by rw [← dist_eq_norm]; nlinarith only [h1]
    have hdiff : (q₁ - q₂) 0 = (q₁ - z) 0 - (q₂ - z) 0 ∧ (q₁ - q₂) 1 = (q₁ - z) 1 - (q₂ - z) 1 := by
      constructor <;> simp [PiLp.sub_apply]
    rw [norm_sq_plane, hdiff.1, hdiff.2] at hsq
    exact hsq
  -- Half-circle 3-bucket bound: any unit-separated subset `V` on `{x^2+y^2=1, x > 0 ∨ (x = 0 ∧ y > 0)}` has `card ≤ 3`.
  have hhalf_pts : ∀ (V : Finset Plane) (o : Plane),
      (∀ q ∈ V, (q - o) 0 ^ 2 + (q - o) 1 ^ 2 = 1) →
      (∀ q₁ ∈ V, ∀ q₂ ∈ V, q₁ ≠ q₂ →
        1 ≤ ((q₁ - o) 0 - (q₂ - o) 0) ^ 2 + ((q₁ - o) 1 - (q₂ - o) 1) ^ 2) →
      (∀ q ∈ V, 0 < (q - o) 0 ∨ ((q - o) 0 = 0 ∧ 0 < (q - o) 1)) → V.card ≤ 3 := by
    intro V o hVunit hVdist hpos
    let bucket : Plane → Fin 3 := fun q =>
      if (q - o) 1 ≤ -(1 / 2 : ℝ) then 0
      else if (q - o) 1 ≤ (1 / 2 : ℝ) then 1
      else 2
    have hinj : Set.InjOn bucket (V : Set Plane) := by
      intro q₁ hq₁ q₂ hq₂ hbeq
      by_contra hne
      have hq₁V : q₁ ∈ V := hq₁
      have hq₂V : q₂ ∈ V := hq₂
      have hd := hVdist q₁ hq₁V q₂ hq₂V hne
      have hu₁ := hVunit q₁ hq₁V
      have hu₂ := hVunit q₂ hq₂V
      have hx₁_nn : 0 ≤ (q₁ - o) 0 := by rcases hpos q₁ hq₁V with h | ⟨h, _⟩ <;> linarith
      have hx₂_nn : 0 ≤ (q₂ - o) 0 := by rcases hpos q₂ hq₂V with h | ⟨h, _⟩ <;> linarith
      have hy₁_gt : -1 < (q₁ - o) 1 := by
        rcases hpos q₁ hq₁V with h | ⟨_, h⟩
        · nlinarith only [h, hu₁]
        · linarith
      have hy₂_gt : -1 < (q₂ - o) 1 := by
        rcases hpos q₂ hq₂V with h | ⟨_, h⟩
        · nlinarith only [h, hu₂]
        · linarith
      have hy₁_le : (q₁ - o) 1 ≤ 1 := by nlinarith only [hu₁]
      have hy₂_le : (q₂ - o) 1 ≤ 1 := by nlinarith only [hu₂]
      by_cases h1a : (q₁ - o) 1 ≤ -(1 / 2 : ℝ)
      · have hb1 : bucket q₁ = 0 := by simp only [bucket, h1a, ↓reduceIte]
        rw [hb1] at hbeq
        have h2a : (q₂ - o) 1 ≤ -(1 / 2 : ℝ) := by
          by_contra hn2; simp only [bucket, hn2, ↓reduceIte] at hbeq
          split_ifs at hbeq <;> simp at hbeq
        have hx₁_pos : 0 < (q₁ - o) 0 := by rcases hpos q₁ hq₁V with h | ⟨_, h⟩ <;> linarith
        have hx₂_pos : 0 < (q₂ - o) 0 := by rcases hpos q₂ hq₂V with h | ⟨_, h⟩ <;> linarith
        have hxd : ((q₁ - o) 0 - (q₂ - o) 0) ^ 2 < 3 / 4 := by
          have hx1s : (q₁ - o) 0 ^ 2 ≤ 3 / 4 := by nlinarith only [hu₁, h1a]
          have hx2s : (q₂ - o) 0 ^ 2 ≤ 3 / 4 := by nlinarith only [hu₂, h2a]
          rcases le_total ((q₁ - o) 0) ((q₂ - o) 0) with hle | hle <;>
            nlinarith only [hx₁_pos, hx₂_pos, hx1s, hx2s, hle]
        have hyd : ((q₁ - o) 1 - (q₂ - o) 1) ^ 2 < 1 / 4 := by nlinarith only [h1a, h2a, hy₁_gt, hy₂_gt]
        linarith
      · by_cases h1b : (q₁ - o) 1 ≤ (1 / 2 : ℝ)
        · have hb1 : bucket q₁ = 1 := by simp only [bucket, h1a, h1b, ↓reduceIte]
          rw [hb1] at hbeq
          have h2a : ¬ ((q₂ - o) 1 ≤ -(1 / 2 : ℝ)) := by
            intro h; simp only [bucket, h, ↓reduceIte] at hbeq; simp at hbeq
          have h2b : (q₂ - o) 1 ≤ (1 / 2 : ℝ) := by
            by_contra hn2; simp only [bucket, h2a, hn2, ↓reduceIte] at hbeq; simp at hbeq
          push Not at h1a h2a
          have hx12 : 3 / 4 ≤ (q₁ - o) 0 * (q₂ - o) 0 := by
            have hx1s : 3 / 4 ≤ (q₁ - o) 0 ^ 2 := by nlinarith only [hu₁, h1a, h1b]
            have hx2s : 3 / 4 ≤ (q₂ - o) 0 ^ 2 := by nlinarith only [hu₂, h2a, h2b]
            have hprod_sq : (3 / 4 : ℝ) ^ 2 ≤ ((q₁ - o) 0 * (q₂ - o) 0) ^ 2 := by
              have : ((q₁ - o) 0 * (q₂ - o) 0) ^ 2 = (q₁ - o) 0 ^ 2 * (q₂ - o) 0 ^ 2 := by ring
              rw [this]; nlinarith only [hx1s, hx2s]
            have hprod_nn : 0 ≤ (q₁ - o) 0 * (q₂ - o) 0 := mul_nonneg hx₁_nn hx₂_nn
            nlinarith only [hprod_nn, hprod_sq]
          have hy12 : -(1 / 4 : ℝ) < (q₁ - o) 1 * (q₂ - o) 1 := by nlinarith only [h1a, h2a, h1b, h2b]
          have hexp : ((q₁ - o) 0 - (q₂ - o) 0) ^ 2 + ((q₁ - o) 1 - (q₂ - o) 1) ^ 2 =
              2 - 2 * ((q₁ - o) 0 * (q₂ - o) 0 + (q₁ - o) 1 * (q₂ - o) 1) := by
            nlinarith only [hu₁, hu₂]
          linarith
        · have hb1 : bucket q₁ = 2 := by simp only [bucket, h1a, h1b, ↓reduceIte]
          rw [hb1] at hbeq
          have h2a : ¬ ((q₂ - o) 1 ≤ -(1 / 2 : ℝ)) := by
            intro h; simp only [bucket, h, ↓reduceIte] at hbeq; simp at hbeq
          have h2b : ¬ ((q₂ - o) 1 ≤ (1 / 2 : ℝ)) := by
            intro h; simp only [bucket, h2a, h, ↓reduceIte] at hbeq; simp at hbeq
          push Not at h1b h2b
          have hxd : ((q₁ - o) 0 - (q₂ - o) 0) ^ 2 < 3 / 4 := by
            have hx1s : (q₁ - o) 0 ^ 2 < 3 / 4 := by nlinarith only [hu₁, h1b]
            have hx2s : (q₂ - o) 0 ^ 2 < 3 / 4 := by nlinarith only [hu₂, h2b]
            rcases le_total ((q₁ - o) 0) ((q₂ - o) 0) with hle | hle <;>
              nlinarith only [hx₁_nn, hx₂_nn, hx1s, hx2s, hle]
          have hyd : ((q₁ - o) 1 - (q₂ - o) 1) ^ 2 < 1 / 4 := by nlinarith only [h1b, h2b, hy₁_le, hy₂_le]
          linarith
    have hle := Finset.card_le_card_of_injOn bucket (fun _ _ => Finset.mem_univ _) hinj
    simpa using hle
  -- Partition `U` into right half-circle `UR` and left half-circle `UL`.
  let pR : Plane → Prop := fun q => 0 < (q - z) 0 ∨ ((q - z) 0 = 0 ∧ 0 < (q - z) 1)
  set UR : Finset Plane := U.filter pR
  set UL : Finset Plane := U.filter (fun q => ¬ pR q)
  have hsplit : UR.card + UL.card = U.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1)]
    congr 1; ext q; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hUR_le : UR.card ≤ 3 :=
    hhalf_pts UR z (fun q hq => hunit q (Finset.mem_filter.1 hq).1)
      (fun q₁ hq₁ q₂ hq₂ hne => hdist q₁ (Finset.mem_filter.1 hq₁).1 q₂ (Finset.mem_filter.1 hq₂).1 hne)
      (fun q hq => (Finset.mem_filter.1 hq).2)
  -- Reflect `UL` through `z` (`q ↦ (2 : ℝ) • z - q`) and reuse `hhalf_pts`!
  let ref : Plane → Plane := fun q => (2 : ℝ) • z - q
  have href_sub : ∀ q : Plane, ref q - z = -(q - z) := fun q => by dsimp only [ref]; module
  have href_inj : Function.Injective ref := fun a b h => by
    have h1 : ref a - z = ref b - z := congrArg (· - z) h
    rw [href_sub, href_sub] at h1
    have h2 : a - z = b - z := neg_inj.1 h1
    exact sub_left_inj.1 h2
  have hUL_le : UL.card ≤ 3 := by
    rw [← Finset.card_image_of_injective UL href_inj]
    refine hhalf_pts (UL.image ref) z ?_ ?_ ?_
    · intro x hx; rcases Finset.mem_image.1 hx with ⟨q, hq, rfl⟩
      rw [href_sub]; simp only [PiLp.neg_apply, neg_sq]
      exact hunit q (Finset.mem_filter.1 hq).1
    · intro x₁ hx₁ x₂ hx₂ hne
      rcases Finset.mem_image.1 hx₁ with ⟨q₁, hq₁, rfl⟩
      rcases Finset.mem_image.1 hx₂ with ⟨q₂, hq₂, rfl⟩
      have hqne : q₁ ≠ q₂ := fun h => hne (by rw [h])
      rw [href_sub, href_sub]; simp only [PiLp.neg_apply]
      have h1 := hdist q₁ (Finset.mem_filter.1 hq₁).1 q₂ (Finset.mem_filter.1 hq₂).1 hqne
      nlinarith only [h1]
    · intro x hx; rcases Finset.mem_image.1 hx with ⟨q, hq, rfl⟩
      rw [href_sub]; simp only [PiLp.neg_apply]
      have hnp := (Finset.mem_filter.1 hq).2
      have huq := hunit q (Finset.mem_filter.1 hq).1
      dsimp only [pR] at hnp; push Not at hnp
      rcases lt_or_eq_of_le hnp.1 with hlt | heq
      · left; linarith
      · right; refine ⟨by linarith, ?_⟩
        have hle0 := hnp.2 heq
        have hyne : (q - z) 1 ≠ 0 := by intro hy0; rw [heq, hy0] at huq; norm_num at huq
        linarith [lt_of_le_of_ne hle0 hyne]
  omega

/-! ### 1. Universal Deletion Reduction & Frontier Extremality (`(a)`) -/

/-- On a diameter plateau `minDiam n = minDiam (n + 1)`, every single-point deletion `Y.erase y`
of an `(n + 1)`-minimiser `Y` is an `n`-minimiser with the exact same diameter. -/
theorem isMinimiser_erase_of_plateau {n : ℕ} (hplat : minDiam n = minDiam (n + 1))
    {Y : Finset Plane} (hY : IsMinimiser (n + 1) Y) {y : Plane} (hy : y ∈ Y) :
    IsMinimiser n (Y.erase y) ∧
      Metric.diam ((Y.erase y : Finset Plane) : Set Plane) = Metric.diam (Y : Set Plane) := by
  have hcard : (Y.erase y).card = n := by rw [Finset.card_erase_of_mem hy, hY.1.1]; omega
  have hsub : ((Y.erase y : Finset Plane) : Set Plane) ⊆ (Y : Set Plane) :=
    Finset.coe_subset.2 (Finset.erase_subset y Y)
  have hsep : IsSeparated' 1 ((Y.erase y : Finset Plane) : Set Plane) :=
    hY.1.2.mono hsub
  have hmem : Y.erase y ∈ separatedSets n := ⟨hcard, hsep⟩
  have hdiam_le : Metric.diam ((Y.erase y : Finset Plane) : Set Plane) ≤
      Metric.diam (Y : Set Plane) :=
    Metric.diam_mono hsub Y.finite_toSet.isBounded
  have hdiam_ge : minDiam n ≤ Metric.diam ((Y.erase y : Finset Plane) : Set Plane) :=
    minDiam_le_of_mem hmem
  have hdiam_eq : Metric.diam ((Y.erase y : Finset Plane) : Set Plane) =
      Metric.diam (Y : Set Plane) := by
    have hYeq : Metric.diam (Y : Set Plane) = minDiam (n + 1) := hY.diam_eq
    linarith
  refine ⟨⟨hmem, fun B hB => ?_⟩, hdiam_eq⟩
  change Metric.diam ((Y.erase y : Finset Plane) : Set Plane) ≤ Metric.diam (B : Set Plane)
  rw [hdiam_eq, hY.diam_eq, ← hplat]
  exact minDiam_le_of_mem hB

/-- Deleting any point `y ≠ v` preserves extreme-point membership of `v`. -/
lemma mem_extremePts_erase_of_mem_extremePts {Y : Finset Plane} {v y : Plane}
    (hv : v ∈ extremePts Y) (hyv : y ≠ v) : v ∈ extremePts (Y.erase y) := by
  have hvY : v ∈ Y := extremePts_subset Y hv
  have hv_not : v ∉ convexHull ℝ ((Y.erase v : Finset Plane) : Set Plane) :=
    (Finset.mem_filter.1 hv).2
  refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hyv.symm, hvY⟩, fun hmem => hv_not ?_⟩
  exact convexHull_mono (Finset.coe_subset.2 fun x hx => by
    rcases Finset.mem_erase.1 hx with ⟨hxv, hxy⟩
    exact Finset.mem_erase.2 ⟨hxv, Finset.mem_of_mem_erase hxy⟩) hmem

/-- Every extreme point of `Y` lies on `frontier (convexHull ℝ Y)`. -/
private lemma mem_frontier_of_mem_extremePts_finset {Y : Finset Plane} {v : Plane}
    (hv : v ∈ extremePts Y) : v ∈ frontier (convexHull ℝ (Y : Set Plane)) := by
  have hvY : v ∈ Y := extremePts_subset Y hv
  by_contra hnotfr
  have hvint : v ∈ interior (convexHull ℝ (Y : Set Plane)) :=
    (mem_interior_convexHull_iff_not_mem_frontier hvY).2 hnotfr
  obtain ⟨r, hr_pos, hr_sub0⟩ := Metric.isOpen_iff.1 isOpen_interior v hvint
  have hr_sub : Metric.ball v r ⊆ convexHull ℝ (Y : Set Plane) := hr_sub0.trans interior_subset
  set e : Plane := !₂[r / 2, 0]
  have he_norm : ‖e‖ = r / 2 := by
    have hsq : ‖e‖ ^ 2 = (r / 2) ^ 2 := by rw [norm_sq_plane]; simp [e]
    nlinarith only [hsq, norm_nonneg e, hr_pos]
  have hp_plus : v + e ∈ convexHull ℝ (Y : Set Plane) := hr_sub (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, he_norm]; linarith)
  have hp_minus : v - e ∈ convexHull ℝ (Y : Set Plane) := hr_sub (by
    rw [Metric.mem_ball, dist_eq_norm, show v - e - v = -e by abel, norm_neg, he_norm]; linarith)
  obtain ⟨a, ha0, ha1, hap⟩ := mem_convexHull_finset_iff.1 hp_plus
  obtain ⟨b, hb0, hb1, hbm⟩ := mem_convexHull_finset_iff.1 hp_minus
  have hap_lt1 : a v < 1 := by
    refine lt_of_le_of_ne ?_ ?_
    · calc a v ≤ ∑ x ∈ Y, a x := Finset.single_le_sum ha0 hvY
        _ = 1 := ha1
    · intro hap1
      have hzero : ∀ x ∈ Y, x ≠ v → a x = 0 := fun x hx hne => by
        have hsum_er : ∑ y ∈ Y.erase v, a y = 0 := by
          have := Finset.add_sum_erase Y a hvY; linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun y hy => ha0 y (Finset.mem_of_mem_erase hy))).1
          hsum_er x (Finset.mem_erase.2 ⟨hne, hx⟩)
      have hveq : v + e = v := by
        rw [← hap, Finset.sum_eq_single v (fun x hx hne => by rw [hzero x hx hne, zero_smul])
          (fun h => (h hvY).elim), hap1, one_smul]
      have he0 : e = 0 := by have := sub_eq_zero.2 hveq; simpa using this
      rw [he0, norm_zero] at he_norm; linarith
  have hbp_le1 : b v ≤ 1 := by
    calc b v ≤ ∑ x ∈ Y, b x := Finset.single_le_sum hb0 hvY
      _ = 1 := hb1
  set c : Plane → ℝ := fun x => (a x + b x) / 2
  have hdenom : 0 < 1 - c v := by dsimp [c]; linarith
  have hcp_sum : ∑ x ∈ Y, c x • x = v := by
    have havg : (1 / 2 : ℝ) • (v + e) + (1 / 2 : ℝ) • (v - e) = v := by
      rw [smul_add, smul_sub]; module
    rw [← havg, ← hap, ← hbm, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp [c]; rw [smul_smul, smul_smul, ← add_smul]; congr 1; ring
  have hmem_erase : v ∈ convexHull ℝ ((Y.erase v : Finset Plane) : Set Plane) := by
    rw [mem_convexHull_finset_iff]
    refine ⟨fun x => c x / (1 - c v), fun x hx => ?_, ?_, ?_⟩
    · exact div_nonneg (by dsimp [c]; linarith [ha0 x (Finset.mem_of_mem_erase hx), hb0 x (Finset.mem_of_mem_erase hx)]) hdenom.le
    · rw [← Finset.sum_div]
      have hctot : ∑ x ∈ Y, c x = 1 := by
        dsimp [c]; simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]; linarith
      have her := Finset.add_sum_erase Y c hvY
      have hnum : ∑ x ∈ Y.erase v, c x = 1 - c v := by linarith
      rw [hnum, div_self hdenom.ne']
    · have her := Finset.add_sum_erase Y (fun x => c x • x) hvY
      have hvec : ∑ x ∈ Y.erase v, c x • x = (1 - c v) • v := by
        rw [sub_smul, one_smul]; rw [hcp_sum] at her
        exact eq_sub_of_add_eq' her
      calc ∑ x ∈ Y.erase v, (c x / (1 - c v)) • x
          = (1 - c v)⁻¹ • ∑ x ∈ Y.erase v, c x • x := by
              rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
              rw [div_eq_inv_mul, mul_smul]
        _ = (1 - c v)⁻¹ • ((1 - c v) • v) := by rw [hvec]
        _ = v := by rw [smul_smul, inv_mul_cancel₀ hdenom.ne', one_smul]
  exact (Finset.mem_filter.1 hv).2 hmem_erase

/-- **Plateau Claim (a) — Frontier Extremality (`∀ n ≥ 4`):**
On a diameter plateau `minDiam n = minDiam (n + 1)` with `h n < ⊤`, every boundary point of an
`(n + 1)`-minimiser `Y` is an extreme point (`Y ∩ frontier(conv Y) = extremePts Y`). -/
theorem frontier_eq_extremePts_of_plateau {n : ℕ} (hn : 4 ≤ n)
    (hplat : minDiam n = minDiam (n + 1)) (hh : h n < ⊤)
    {Y : Finset Plane} (hY : IsMinimiser (n + 1) Y) :
    Y.filter (fun p => p ∈ frontier (convexHull ℝ (Y : Set Plane))) = extremePts Y := by
  classical
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hpY, hpfr⟩
    by_contra hpnotE
    have hp_hull : p ∈ convexHull ℝ ((Y.erase p : Finset Plane) : Set Plane) := by
      by_contra hnot; exact hpnotE (Finset.mem_filter.2 ⟨hpY, hnot⟩)
    have hncol : ¬ Collinear ℝ (Y : Set Plane) := not_collinear_of_isMinimiser (by omega) hY
    obtain ⟨ν, hν0, hνsup⟩ := exists_support_vector hncol hpfr
    -- Restrict the convex representation of `p` to points of `Y.erase p` lying on the supporting line.
    obtain ⟨w, hw0, hw1, hwp⟩ := mem_convexHull_finset_iff.1 hp_hull
    set L : Finset Plane := (Y.erase p).filter (fun x => inner ℝ ν x = inner ℝ ν p)
    have hw_zero_off : ∀ x ∈ Y.erase p, x ∉ L → w x = 0 := by
      intro x hx hxL
      have hlt : inner ℝ ν x < inner ℝ ν p :=
        lt_of_le_of_ne (hνsup x (Finset.mem_of_mem_erase hx)) (fun heq => hxL (Finset.mem_filter.2 ⟨hx, heq⟩))
      have hsum_eq : ∑ y ∈ Y.erase p, w y * (inner ℝ ν p - inner ℝ ν y) = 0 := by
        have hdot := congrArg (fun z : Plane => inner ℝ ν z) hwp
        rw [inner_sum] at hdot
        simp_rw [real_inner_smul_right] at hdot
        have h1 : ∑ y ∈ Y.erase p, w y * inner ℝ ν p = inner ℝ ν p := by
          rw [← Finset.sum_mul, hw1, one_mul]
        have h2 : ∑ y ∈ Y.erase p, w y * (inner ℝ ν p - inner ℝ ν y) =
            (∑ y ∈ Y.erase p, w y * inner ℝ ν p) - ∑ y ∈ Y.erase p, w y * inner ℝ ν y := by
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun y _ => by ring
        rw [h2, h1, hdot, sub_self]
      have hnn : ∀ y ∈ Y.erase p, 0 ≤ w y * (inner ℝ ν p - inner ℝ ν y) := fun y hy =>
        mul_nonneg (hw0 y hy) (sub_nonneg.2 (hνsup y (Finset.mem_of_mem_erase hy)))
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hsum_eq x hx
      exact (mul_eq_zero.1 hterm0).resolve_right (by linarith)
    have hL_ne : L.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : ∑ x ∈ Y.erase p, w x = 0 :=
        Finset.sum_eq_zero fun x hx => hw_zero_off x hx (by simp [hemp])
      linarith
    -- Project the 1D line `L` onto `u := !₂[-ν 1, ν 0]` to pick extreme endpoints `a, b ∈ L` spanning `p`.
    set u : Plane := !₂[-ν 1, ν 0]
    have hνu_ortho : inner ℝ ν u = 0 := by
      rw [inner_plane_eq]; simp [u]; ring
    have hν_sq : ν 0 ^ 2 + ν 1 ^ 2 > 0 := by
      have : 0 < ‖ν‖ ^ 2 := by have := norm_pos_iff.2 hν0; positivity
      rwa [norm_sq_plane] at this
    obtain ⟨a, haL, ha_min⟩ := Finset.exists_min_image L (fun x => inner ℝ u x) hL_ne
    obtain ⟨b, hbL, hb_max⟩ := Finset.exists_max_image L (fun x => inner ℝ u x) hL_ne
    have hp_between : inner ℝ u a ≤ inner ℝ u p ∧ inner ℝ u p ≤ inner ℝ u b := by
      have hdot_u : inner ℝ u p = ∑ x ∈ L, w x * inner ℝ u x := by
        have h1 := congrArg (fun z : Plane => inner ℝ u z) hwp
        rw [inner_sum] at h1
        simp_rw [real_inner_smul_right] at h1
        rw [← h1, ← Finset.sum_subset (Finset.filter_subset _ (Y.erase p) : L ⊆ Y.erase p)]
        intro x hx hnot; rw [hw_zero_off x hx hnot, zero_mul]
      have hwL_sum : ∑ x ∈ L, w x = 1 := by
        rw [← hw1, ← Finset.sum_subset (Finset.filter_subset _ (Y.erase p) : L ⊆ Y.erase p)]
        intro x hx hnot; exact hw_zero_off x hx hnot
      constructor
      · calc inner ℝ u a = (∑ x ∈ L, w x) * inner ℝ u a := by rw [hwL_sum, one_mul]
          _ = ∑ x ∈ L, w x * inner ℝ u a := Finset.sum_mul _ _ _
          _ ≤ ∑ x ∈ L, w x * inner ℝ u x := Finset.sum_le_sum fun x hx =>
              mul_le_mul_of_nonneg_left (ha_min x hx) (hw0 x (Finset.mem_filter.1 hx).1)
          _ = inner ℝ u p := hdot_u.symm
      · calc inner ℝ u p = ∑ x ∈ L, w x * inner ℝ u x := hdot_u
          _ ≤ ∑ x ∈ L, w x * inner ℝ u b := Finset.sum_le_sum fun x hx =>
              mul_le_mul_of_nonneg_left (hb_max x hx) (hw0 x (Finset.mem_filter.1 hx).1)
          _ = (∑ x ∈ L, w x) * inner ℝ u b := (Finset.sum_mul _ _ _).symm
          _ = inner ℝ u b := by rw [hwL_sum, one_mul]
    -- `a, b ∈ Y.erase p`, so `p ∈ convexHull ℝ {a, b}`. Since `|Y| = n + 1 ≥ 5`, pick `z ∈ Y \ {p, a, b}`!
    have hp_ab : p ∈ convexHull ℝ ({a, b} : Set Plane) := by
      have ha_eq : inner ℝ ν a = inner ℝ ν p := (Finset.mem_filter.1 haL).2
      have hb_eq : inner ℝ ν b = inner ℝ ν p := (Finset.mem_filter.1 hbL).2
      by_cases hab_u : inner ℝ u a = inner ℝ u b
      · have hap_u : inner ℝ u a = inner ℝ u p := by linarith
        have ha_eq_p : a = p := by
          have h1 : inner ℝ ν (a - p) = 0 := by rw [inner_sub_right, ha_eq, sub_self]
          have h2 : inner ℝ u (a - p) = 0 := by rw [inner_sub_right, hap_u, sub_self]
          rw [inner_plane_eq] at h1 h2
          simp only [u, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
          have hx0 : (ν 0 ^ 2 + ν 1 ^ 2) * (a 0 - p 0) = 0 := by linear_combination ν 0 * h1 - ν 1 * h2
          have hx1 : (ν 0 ^ 2 + ν 1 ^ 2) * (a 1 - p 1) = 0 := by linear_combination ν 1 * h1 + ν 0 * h2
          ext i; fin_cases i
          · change a 0 = p 0; nlinarith only [hx0, hν_sq]
          · change a 1 = p 1; nlinarith only [hx1, hν_sq]
        exact absurd ha_eq_p (Finset.ne_of_mem_erase (Finset.mem_filter.1 haL).1)
      · have hlt : inner ℝ u a < inner ℝ u b := lt_of_le_of_ne (hp_between.1.trans hp_between.2) hab_u
        set t : ℝ := (inner ℝ u p - inner ℝ u a) / (inner ℝ u b - inner ℝ u a)
        have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
        have ht1 : t ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        have hp_comb : (1 - t) • a + t • b = p := by
          have hden : inner ℝ u b - inner ℝ u a ≠ 0 := by linarith
          set q := (1 - t) • a + t • b
          have h1 : inner ℝ ν (q - p) = 0 := by
            dsimp only [q]; rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
              ha_eq, hb_eq]; ring
          have h2 : inner ℝ u (q - p) = 0 := by
            dsimp only [q]; rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
            dsimp only [t]; field_simp [hden]; ring
          rw [inner_plane_eq] at h1 h2
          simp only [u, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
          have hx0 : (ν 0 ^ 2 + ν 1 ^ 2) * (q 0 - p 0) = 0 := by linear_combination ν 0 * h1 - ν 1 * h2
          have hx1 : (ν 0 ^ 2 + ν 1 ^ 2) * (q 1 - p 1) = 0 := by linear_combination ν 1 * h1 + ν 0 * h2
          change q = p
          ext i; fin_cases i
          · change q 0 = p 0; nlinarith only [hx0, hν_sq]
          · change q 1 = p 1; nlinarith only [hx1, hν_sq]
        have hmem_seg : p ∈ segment ℝ a b := ⟨1 - t, t, by linarith, ht0, by ring, hp_comb⟩
        rw [← convexHull_pair] at hmem_seg
        exact hmem_seg
    have hrem_ne : (Y \ ({p, a, b} : Finset Plane)).Nonempty := by
      apply Finset.card_pos.1
      have hcard3 : ({p, a, b} : Finset Plane).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
      have hsdiff : Y.card - ({p, a, b} : Finset Plane).card ≤ (Y \ {p, a, b}).card :=
        Finset.le_card_sdiff _ _
      rw [hY.1.1] at hsdiff
      omega
    obtain ⟨z, hz_sdiff⟩ := hrem_ne
    have hzY : z ∈ Y := (Finset.mem_sdiff.1 hz_sdiff).1
    have hz_not : z ∉ ({p, a, b} : Finset Plane) := (Finset.mem_sdiff.1 hz_sdiff).2
    have hzp : z ≠ p := fun h => hz_not (by simp [h])
    have hza : z ≠ a := fun h => hz_not (by simp [h])
    have hzb : z ≠ b := fun h => hz_not (by simp [h])
    have hXz := (isMinimiser_erase_of_plateau hplat hY hzY).1
    have hpXz : p ∈ Y.erase z := Finset.mem_erase.2 ⟨hzp.symm, hpY⟩
    have haXz : a ∈ (Y.erase z).erase p :=
      Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase (Finset.mem_filter.1 haL).1,
        Finset.mem_erase.2 ⟨hza.symm, Finset.mem_of_mem_erase (Finset.mem_filter.1 haL).1⟩⟩
    have hbXz : b ∈ (Y.erase z).erase p :=
      Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase (Finset.mem_filter.1 hbL).1,
        Finset.mem_erase.2 ⟨hzb.symm, Finset.mem_of_mem_erase (Finset.mem_filter.1 hbL).1⟩⟩
    have hp_not_ext_Xz : p ∉ extremePts (Y.erase z) := by
      intro hE
      have hsub : ({a, b} : Set Plane) ⊆ (((Y.erase z).erase p : Finset Plane) : Set Plane) := by
        intro x hx; rcases hx with rfl | rfl
        · exact haXz
        · exact hbXz
      exact (Finset.mem_filter.1 hE).2 (convexHull_mono hsub hp_ab)
    have hp_fr_Xz : p ∈ frontier (convexHull ℝ ((Y.erase z : Finset Plane) : Set Plane)) := by
      by_contra hnotfr
      have hintXz := (mem_interior_convexHull_iff_not_mem_frontier hpXz).2 hnotfr
      have hsub : convexHull ℝ ((Y.erase z : Finset Plane) : Set Plane) ⊆ convexHull ℝ (Y : Set Plane) :=
        convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset z Y))
      exact hpfr.2 (interior_mono hsub hintXz)
    have hfr_eq := frontier_eq_extremePts_of_h_lt_top hn hh hXz
    have hp_in : p ∈ (Y.erase z).filter (fun x => x ∈ frontier (convexHull ℝ ((Y.erase z : Finset Plane) : Set Plane))) :=
      Finset.mem_filter.2 ⟨hpXz, hp_fr_Xz⟩
    rw [hfr_eq] at hp_in
    exact hp_not_ext_Xz hp_in
  · intro hpE
    exact ⟨extremePts_subset Y hpE, mem_frontier_of_mem_extremePts_finset hpE⟩

/-! ### 2. Exact 2-Regular Odd Star-Cycle of Diametral Cables (`(b)`) -/

/-- Every extreme point of a plateau `(n + 1)`-minimiser has at least `2` diametral partners. -/
lemma two_le_diamPartner_card_of_plateau {n : ℕ} (hn : 4 ≤ n)
    (hplat : minDiam n = minDiam (n + 1)) (hh : h n < ⊤)
    {Y : Finset Plane} (hY : IsMinimiser (n + 1) Y) {v : Plane} (hv : v ∈ extremePts Y) :
    2 ≤ (diamPartners Y v).card := by
  by_contra hlt
  push Not at hlt
  have hvY : v ∈ Y := extremePts_subset Y hv
  have hex_del : ∃ y ∈ Y, y ≠ v ∧ ∀ w ∈ diamPartners Y v, w = y := by
    by_cases hemp : (diamPartners Y v).Nonempty
    · obtain ⟨w, hw⟩ := hemp
      have hcard1 : (diamPartners Y v).card = 1 := by
        have := Finset.card_pos.2 ⟨w, hw⟩; omega
      obtain ⟨hwY, hwv, _⟩ := mem_diamPartners.1 hw
      refine ⟨w, hwY, hwv, fun z hz => ?_⟩
      have hsub : ({w, z} : Finset Plane) ⊆ diamPartners Y v := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      by_contra hzw
      have h2 : 2 ≤ ({w, z} : Finset Plane).card := by rw [Finset.card_pair (Ne.symm hzw)]
      have := (Finset.card_le_card hsub).trans (le_of_eq hcard1)
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hne : (Y.erase v).Nonempty := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hvY, hY.1.1]; omega)
      obtain ⟨y, hy⟩ := hne
      exact ⟨y, Finset.mem_of_mem_erase hy, Finset.ne_of_mem_erase hy, fun w hw => by simp [hemp] at hw⟩
  obtain ⟨y, hyY, hyv, hkill⟩ := hex_del
  obtain ⟨hXy, hdiam_eq⟩ := isMinimiser_erase_of_plateau hplat hY hyY
  have hv_ext_Xy : v ∈ extremePts (Y.erase y) := mem_extremePts_erase_of_mem_extremePts hv hyv
  have hv_fr_Xy : v ∈ frontier (convexHull ℝ ((Y.erase y : Finset Plane) : Set Plane)) :=
    mem_frontier_of_mem_extremePts_finset hv_ext_Xy
  have hncol := not_collinear_of_isMinimiser hn hXy
  obtain ⟨w, hwXy, hdist_w⟩ := exists_diam_partner_of_frontier (by omega) hh hXy hncol
    (Finset.mem_erase.2 ⟨hyv.symm, hvY⟩) hv_fr_Xy
  have hwy : w ≠ y := Finset.ne_of_mem_erase hwXy
  have hwY : w ∈ Y := Finset.mem_of_mem_erase hwXy
  have hdist_Y : dist v w = Metric.diam (Y : Set Plane) := by rw [← hdiam_eq]; exact hdist_w
  have hwv : w ≠ v := by
    intro heq
    rw [heq, dist_self] at hdist_Y
    have hD_pos : 0 < Metric.diam (Y : Set Plane) := by
      have h1 : 1 ≤ dist v y := (isSeparated'_one_iff_dist (Y : Set Plane)).1 hY.1.2 hvY hyY hyv.symm
      have hle : dist v y ≤ Metric.diam (Y : Set Plane) :=
        Metric.dist_le_diam_of_mem Y.finite_toSet.isBounded hvY hyY
      linarith
    linarith
  exact hwy (hkill w (mem_diamPartners.2 ⟨hwY, hwv, hdist_Y⟩))

/-- Clean direct proof that `card ≤ 2` implies `Collinear ℝ`. -/
private lemma collinear_of_card_le_two {E : Finset Plane} (h : E.card ≤ 2) :
    Collinear ℝ (E : Set Plane) := by
  rcases Nat.eq_zero_or_pos E.card with h0 | hpos
  · rw [Finset.card_eq_zero.1 h0]; simpa using collinear_empty ℝ Plane
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hpos) with h1 | hgt1
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1.symm
      simpa using collinear_singleton ℝ a
    · have h2 : E.card = 2 := by omega
      obtain ⟨a, b, _, rfl⟩ := Finset.card_eq_two.1 h2
      simpa using collinear_pair ℝ a b

/-- Any `(n + 1)`-minimiser (`n ≥ 4`) has at least `3` extreme points (no plateau assumption needed). -/
lemma three_le_card_extremePts_of_plateau {n : ℕ} (hn : 4 ≤ n)
    {Y : Finset Plane} (hY : IsMinimiser (n + 1) Y) :
    3 ≤ (extremePts Y).card := by
  by_contra hlt
  push Not at hlt
  have hncol : ¬ Collinear ℝ (Y : Set Plane) := not_collinear_of_isMinimiser (by omega) hY
  have hcolE : Collinear ℝ ((extremePts Y : Finset Plane) : Set Plane) :=
    collinear_of_card_le_two (by omega)
  obtain ⟨p₀, v, hline⟩ := (collinear_iff_exists_forall_eq_smul_vadd (s := ((extremePts Y : Finset Plane) : Set Plane))).1 hcolE
  refine hncol ((collinear_iff_exists_forall_eq_smul_vadd (s := (Y : Set Plane))).2 ⟨p₀, v, fun p hp => ?_⟩)
  have hp_hull : p ∈ convexHull ℝ ((extremePts Y : Finset Plane) : Set Plane) := by
    rw [← convexHull_extremePts Y]; exact subset_convexHull ℝ _ hp
  obtain ⟨c, _, hc1, hcp⟩ := mem_convexHull_finset_iff.1 hp_hull
  classical
  let r : Plane → ℝ := fun x => if hx : x ∈ extremePts Y then (hline x hx).choose else 0
  have hr : ∀ x ∈ extremePts Y, x = r x • v +ᵥ p₀ := fun x hx => by
    dsimp only [r]; simp only [hx, ↓reduceDIte]; exact (hline x hx).choose_spec
  refine ⟨∑ x ∈ extremePts Y, c x * r x, ?_⟩
  rw [← hcp, vadd_eq_add, Finset.sum_smul]
  have hsum_p0 : (∑ x ∈ extremePts Y, c x • p₀) = p₀ := by
    rw [← Finset.sum_smul, hc1, one_smul]
  rw [← hsum_p0, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  calc c x • x = c x • (r x • v + p₀) := by rw [← vadd_eq_add, ← hr x hx]
    _ = (c x * r x) • v + c x • p₀ := by rw [smul_add, smul_smul]

/-- **Plateau Claim (b) — Exact 2-Regular Odd Star-Cycle (`∀ n ≥ 4`):**
On any `CyclicPoly (extremePts Y) m` of a plateau `(n + 1)`-minimiser with `h n < ⊤`,
there exists `s : ℕ` such that `m = 2 * s + 1` (hence `Odd m`) and for every `i : Fin m`,
the diametral partners of `P.v i` in `Y` are precisely the two adjacent opposite vertices
`P.v ⟨(i + s) % m⟩` and `P.v ⟨(i + s + 1) % m⟩`. -/
theorem cyclicPoly_diam_star_cycle_of_plateau {n m : ℕ} (hn : 4 ≤ n)
    (hplat : minDiam n = minDiam (n + 1)) (hh : h n < ⊤)
    {Y : Finset Plane} (hY : IsMinimiser (n + 1) Y)
    (P : CyclicPoly (extremePts Y) m) :
    ∃ s : ℕ, m = 2 * s + 1 ∧ ∀ i : Fin m,
      diamPartners Y (P.v i) =
        {P.v ⟨(i.1 + s) % m, Nat.mod_lt _ (by have := P.hm; omega)⟩,
         P.v ⟨(i.1 + s + 1) % m, Nat.mod_lt _ (by have := P.hm; omega)⟩} := by
  classical
  have hm3 : 3 ≤ m := P.hm
  have hm0 : 0 < m := by omega
  set D : ℝ := Metric.diam (Y : Set Plane)
  have hdiamE : ∀ u ∈ extremePts Y, ∀ v ∈ extremePts Y, dist u v ≤ D := fun u hu v hv =>
    Metric.dist_le_diam_of_mem Y.finite_toSet.isBounded (extremePts_subset Y hu) (extremePts_subset Y hv)
  -- Helper: cyclic distance `step i j = (j - i) mod m`.
  let step : Fin m → Fin m → ℕ := fun i j => (j.1 + m - i.1) % m
  have hstep_add : ∀ (i : Fin m) (d : ℕ), d < m →
      step i ⟨(i.1 + d) % m, Nat.mod_lt _ hm0⟩ = d := by
    intro i d hd
    dsimp only [step]
    by_cases hlt : i.1 + d < m
    · rw [Nat.mod_eq_of_lt hlt]
      have : i.1 + d + m - i.1 = d + m := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hd]
    · have h1 : (i.1 + d) % m = i.1 + d - m := by
        have := i.2; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [h1]
      have : i.1 + d - m + m - i.1 = d := by have := i.2; omega
      rw [this, Nat.mod_eq_of_lt hd]
  have hstep_mod : ∀ a b : Fin m, (a.1 + step a b) % m = b.1 := by
    intro a b; dsimp only [step]; rw [Nat.add_mod_mod]
    have h1 : a.1 + (b.1 + m - a.1) = b.1 + m := by have := a.2; omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
  have hstep_uniq : ∀ (a b : Fin m) (d : ℕ), d < m → (a.1 + d) % m = b.1 → step a b = d := by
    intro a b d hd hmod
    have hb : b = ⟨(a.1 + d) % m, Nat.mod_lt _ hm0⟩ := Fin.ext hmod.symm
    rw [hb, hstep_add a d hd]
  have hstep_inj : ∀ i j₁ j₂ : Fin m, step i j₁ = step i j₂ → j₁ = j₂ := by
    intro i j₁ j₂ heq
    have hshift : ∀ x : Fin m, (⟨(i.1 + step i x) % m, Nat.mod_lt _ hm0⟩ : Fin m) = x := fun x =>
      Fin.ext (hstep_mod i x)
    rw [← hshift j₁, ← hshift j₂, heq]
  have hstep_eq_zero : ∀ i j : Fin m, step i j = 0 ↔ i = j := by
    intro i j
    constructor
    · intro h0
      have hself : step i i = 0 := by
        dsimp only [step]; rw [show i.1 + m - i.1 = m by omega, Nat.mod_self]
      exact (hstep_inj i j i (h0.trans hself.symm)).symm
    · rintro rfl
      dsimp only [step]; rw [show i.1 + m - i.1 = m by omega, Nat.mod_self]
  -- Every diametral partner of `P.v i` in `Y` is `P.v j` for some `j ≠ i`.
  let adj : Fin m → Fin m → Prop := fun i j => i ≠ j ∧ dist (P.v i) (P.v j) = D
  have hadj_symm : ∀ i j, adj i j → adj j i := fun i j ⟨hne, hd⟩ =>
    ⟨hne.symm, by rwa [dist_comm]⟩
  have hpartners_mem : ∀ i : Fin m, ∀ w ∈ diamPartners Y (P.v i), ∃ j : Fin m, P.v j = w ∧ adj i j := by
    intro i w hw
    obtain ⟨hwY, hwi, hdw⟩ := mem_diamPartners.1 hw
    have hwE : w ∈ extremePts Y :=
      mem_extremePts_of_diamPartner_nonempty hwY (extremePts_subset Y (P.v_mem i)) (by rwa [dist_comm])
    obtain ⟨j, rfl⟩ := P.v_surj w hwE
    exact ⟨j, rfl, fun h => hwi (by rw [h]), hdw⟩
  have hdeg_ge2 : ∀ i : Fin m, 2 ≤ (Finset.univ.filter (fun j : Fin m => adj i j)).card := by
    intro i
    have h2 := two_le_diamPartner_card_of_plateau hn hplat hh hY (P.v_mem i)
    have hcard_eq : (diamPartners Y (P.v i)).card =
        (Finset.univ.filter (fun j : Fin m => adj i j)).card := by
      have himg : diamPartners Y (P.v i) = (Finset.univ.filter (fun j : Fin m => adj i j)).image P.v := by
        ext w; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hw; obtain ⟨j, rfl, hadj⟩ := hpartners_mem i w hw; exact ⟨j, hadj, rfl⟩
        · rintro ⟨j, ⟨hne, hd⟩, rfl⟩
          exact mem_diamPartners.2 ⟨extremePts_subset Y (P.v_mem j), fun h => hne (P.v_inj h).symm, hd⟩
      rw [himg, Finset.card_image_of_injective _ P.v_inj]
    omega
  -- Key Thrackle Lemma: no vertex `r` can lie strictly between two diametral partners `j, k` of `i`!
  have hno_between : ∀ i j k : Fin m, adj i j → adj i k →
      step i j < step i k → step i k ≤ step i j + 1 := by
    intro i j k hij hik hlt
    by_contra hgap
    push Not at hgap
    set d_r : ℕ := step i j + 1
    have hdr_lt : d_r < m := by have hkm : step i k < m := Nat.mod_lt _ hm0; omega
    let r : Fin m := ⟨(i.1 + d_r) % m, Nat.mod_lt _ hm0⟩
    have hstep_r : step i r = d_r := hstep_add i d_r hdr_lt
    have hri : r ≠ i := fun h => by
      have := (hstep_eq_zero i r).2 h.symm
      have hjpos : 0 < step i j := Nat.pos_of_ne_zero fun h0 => hij.1 ((hstep_eq_zero i j).1 h0)
      omega
    have hrj : r ≠ j := fun h => by have := congrArg (step i) h; omega
    have hrk : r ≠ k := fun h => by have := congrArg (step i) h; omega
    -- Every diametral partner `s` of `r` MUST equal `i`!
    have hall_eq_i : ∀ s : Fin m, adj r s → s = i := by
      intro s hrs
      by_contra hsi
      have hsr : s ≠ r := hrs.1.symm
      -- `s ≠ j`: otherwise `(r, j)` and `(i, k)` are disjoint non-crossing chords!
      have hsj : s ≠ j := by
        intro h
        rw [h] at hrs
        have halt := diam_chords_alternate_of_disjoint P hdiamE hik.2 hrs.2
          hik.1 hrs.1 (Ne.symm hri) hij.1 hrk.symm (fun heq => by
            have := congrArg (step i) heq; omega)
        dsimp only at halt
        change (step i r < step i k ∧ step i k < step i j) ∨
               (step i j < step i k ∧ step i k < step i r) at halt
        omega
      -- `s ≠ k`: otherwise `(r, k)` and `(i, j)` are disjoint non-crossing chords!
      have hsk : s ≠ k := by
        intro h
        rw [h] at hrs
        have halt := diam_chords_alternate_of_disjoint P hdiamE hij.2 hrs.2
          hij.1 hrs.1 (Ne.symm hri) hik.1 hrj.symm (fun heq => by
            have := congrArg (step i) heq; omega)
        dsimp only at halt
        change (step i r < step i j ∧ step i j < step i k) ∨
               (step i k < step i j ∧ step i j < step i r) at halt
        omega
      -- Now `(r, s)` is disjoint from BOTH `(i, j)` and `(i, k)`!
      have halt1 := diam_chords_alternate_of_disjoint P hdiamE hij.2 hrs.2
        hij.1 hrs.1 (Ne.symm hri) (Ne.symm hsi) hrj.symm hsj.symm
      have halt2 := diam_chords_alternate_of_disjoint P hdiamE hik.2 hrs.2
        hik.1 hrs.1 (Ne.symm hri) (Ne.symm hsi) hrk.symm hsk.symm
      dsimp only at halt1 halt2
      change (step i r < step i j ∧ step i j < step i s) ∨
             (step i s < step i j ∧ step i j < step i r) at halt1
      change (step i r < step i k ∧ step i k < step i s) ∨
             (step i s < step i k ∧ step i k < step i r) at halt2
      omega
    -- Contradiction: `r` has `≥ 2` diametral partners, yet all of them equal `i`!
    have hsub : Finset.univ.filter (fun s : Fin m => adj r s) ⊆ {i} := fun s hs =>
      Finset.mem_singleton.2 (hall_eq_i s (Finset.mem_filter.1 hs).2)
    have hle1 : (Finset.univ.filter (fun s : Fin m => adj r s)).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    have hge2 := hdeg_ge2 r
    omega
  -- Consequently, for every `i : Fin m`, there exists a unique step `f i ∈ {1, ..., m - 2}` such that
  -- the diametral partners of `i` are EXACTLY `i + f i` and `i + f i + 1` (mod `m`)!
  have hex_f : ∀ i : Fin m, ∃ d : ℕ, 1 ≤ d ∧ d + 1 < m ∧
      ∀ j : Fin m, adj i j ↔ step i j = d ∨ step i j = d + 1 := by
    intro i
    set N_i : Finset (Fin m) := Finset.univ.filter (fun j => adj i j)
    have hN_ge2 : 2 ≤ N_i.card := hdeg_ge2 i
    have hN_ne : N_i.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨j₀, hj₀N, hj₀_min⟩ := Finset.exists_min_image N_i (step i) hN_ne
    obtain ⟨j₁, hj₁N, hj₁_max⟩ := Finset.exists_max_image N_i (step i) hN_ne
    have hj₀ : adj i j₀ := (Finset.mem_filter.1 hj₀N).2
    have hj₁ : adj i j₁ := (Finset.mem_filter.1 hj₁N).2
    have hne01 : j₀ ≠ j₁ := by
      intro heq
      have hall0 : ∀ x ∈ N_i, x = j₀ := fun x hx => by
        have h1 := hj₀_min x hx
        have h2 := hj₁_max x hx
        rw [← heq] at h2
        exact hstep_inj i x j₀ (by omega)
      have hle1 : N_i.card ≤ 1 := (Finset.card_le_card (show N_i ⊆ {j₀} from fun x hx =>
        Finset.mem_singleton.2 (hall0 x hx))).trans (by simp)
      omega
    have hlt01 : step i j₀ < step i j₁ :=
      lt_of_le_of_ne (hj₀_min j₁ hj₁N) (fun h => hne01 (hstep_inj i j₀ j₁ h))
    have hle01 : step i j₁ ≤ step i j₀ + 1 := hno_between i j₀ j₁ hj₀ hj₁ hlt01
    have hstep1 : step i j₁ = step i j₀ + 1 := by omega
    have hd_pos : 1 ≤ step i j₀ := Nat.pos_of_ne_zero fun h0 => hj₀.1 ((hstep_eq_zero i j₀).1 h0)
    have hd_lt : step i j₀ + 1 < m := by
      have h1m : step i j₁ < m := Nat.mod_lt _ hm0; omega
    refine ⟨step i j₀, hd_pos, hd_lt, fun j => ⟨fun hij => ?_, fun hor => ?_⟩⟩
    · have hjN : j ∈ N_i := Finset.mem_filter.2 ⟨Finset.mem_univ j, hij⟩
      have h1 := hj₀_min j hjN
      have h2 := hj₁_max j hjN
      omega
    · rcases hor with h0 | h1
      · rwa [hstep_inj i j j₀ h0]
      · rwa [hstep_inj i j j₁ (h1.trans hstep1.symm)]
  choose f hf1 hfm hf_iff using hex_f
  -- Show `f` is constant around the cycle: `f (next i) = f i`!
  let next : Fin m → Fin m := fun i => ⟨(i.1 + 1) % m, Nat.mod_lt _ hm0⟩
  have hf_const : ∀ i : Fin m, f (next i) = f i := by
    intro i
    -- Let `p₀ = i + f i`, `p₁ = i + f i + 1` (mod `m`). Both are partners of `i`.
    let p₀ : Fin m := ⟨(i.1 + f i) % m, Nat.mod_lt _ hm0⟩
    let p₁ : Fin m := ⟨(i.1 + (f i + 1)) % m, Nat.mod_lt _ hm0⟩
    have hp₀ : adj i p₀ := (hf_iff i p₀).2 (Or.inl (hstep_add i (f i) (by have := hfm i; omega)))
    have hp₁ : adj i p₁ := (hf_iff i p₁).2 (Or.inr (hstep_add i (f i + 1) (hfm i)))
    -- Compute `step (next i) p₁ = f i`!
    have hstep_ni_p₁ : step (next i) p₁ = f i := by
      apply hstep_uniq (next i) p₁ (f i) (by have := hfm i; omega)
      dsimp only [next, p₁]; rw [Nat.mod_add_mod]; congr 1; ring
    -- Show `adj (next i) p₁`! Look at `p₁`'s two adjacent partners: one is `i`, so the other is
    -- either `next i` or `prev i` (`step p₁ i ± 1`). Check that `prev i` fails crossing with `(i, p₀)`!
    have hstep_p1_ni : step p₁ (next i) = (step p₁ i + 1) % m := by
      apply hstep_uniq p₁ (next i) ((step p₁ i + 1) % m) (Nat.mod_lt _ hm0)
      dsimp only [next]
      rw [Nat.add_mod_mod, ← add_assoc, ← Nat.mod_add_mod (p₁.1 + step p₁ i), hstep_mod p₁ i]
    have hp₁_i : adj p₁ i := hadj_symm i p₁ hp₁
    have hfp1 := (hf_iff p₁ i).1 hp₁_i
    -- Either `step p₁ i = f p₁` (so `next i` has `step p₁ (next i) = f p₁ + 1`, hence `adj p₁ (next i)`)
    -- OR `step p₁ i = f p₁ + 1` (so `prev i` has `step p₁ (prev i) = f p₁`, hence `adj p₁ (prev i)` — impossible!).
    have hadj_ni_p1 : adj (next i) p₁ := by
      rcases hfp1 with h_first | h_second
      · apply hadj_symm
        apply (hf_iff p₁ (next i)).2
        right
        rw [hstep_p1_ni, h_first, Nat.mod_eq_of_lt (hfm p₁)]
      · -- Derive contradiction from `adj p₁ prev_i` vs `adj i p₀`!
        let prev_i : Fin m := ⟨(p₁.1 + f p₁) % m, Nat.mod_lt _ hm0⟩
        have hstep_p1_prev : step p₁ prev_i = f p₁ := hstep_add p₁ (f p₁) (by have := hfm p₁; omega)
        have hadj_p1_prev : adj p₁ prev_i := (hf_iff p₁ prev_i).2 (Or.inl hstep_p1_prev)
        -- Notice `step i prev_i = m - 1`!
        have hstep_i_prev : step i prev_i = m - 1 := by
          have h1 : (prev_i.1 + 1) % m = i.1 := by
            have hshift : (p₁.1 + step p₁ i) % m = i.1 := hstep_mod p₁ i
            rw [← hshift, h_second]
            dsimp only [prev_i]
            rw [Nat.mod_add_mod, add_assoc]
          apply hstep_uniq i prev_i (m - 1) (by omega)
          rw [← h1, Nat.mod_add_mod, show prev_i.1 + 1 + (m - 1) = prev_i.1 + m by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt prev_i.2]
        have hprev_ne_i : prev_i ≠ i := fun h => by
          have := (hstep_eq_zero i prev_i).2 h.symm; omega
        have hprev_ne_p0 : prev_i ≠ p₀ := fun h => by
          have h1 : step i prev_i = step i p₀ := congrArg (step i) h
          have h2 : step i p₀ = f i := hstep_add i (f i) (by have := hfm i; omega)
          have := hfm i; omega
        have hp1_ne_p0 : p₁ ≠ p₀ := fun h => by
          have h1 : step i p₁ = step i p₀ := congrArg (step i) h
          rw [hstep_add i (f i + 1) (hfm i), hstep_add i (f i) (by have := hfm i; omega)] at h1
          omega
        have halt := diam_chords_alternate_of_disjoint P hdiamE hp₀.2 hadj_p1_prev.2
          hp₀.1 hadj_p1_prev.1 hp₁.1 hprev_ne_i.symm hp1_ne_p0.symm hprev_ne_p0.symm
        dsimp only at halt
        change (step i p₁ < step i p₀ ∧ step i p₀ < step i prev_i) ∨
               (step i prev_i < step i p₀ ∧ step i p₀ < step i p₁) at halt
        rw [hstep_add i (f i) (by have := hfm i; omega), hstep_add i (f i + 1) (hfm i),
            hstep_i_prev] at halt
        have := hfm i; omega
    -- Also show `¬ adj (next i) p₀` (if `adj (next i) p₀`, then `(next i, p₀)` and `(i, p₁)` fail crossing!).
    have hnot_adj_ni_p0 : ¬ adj (next i) p₀ := by
      intro hbad
      have hni_ne_i : next i ≠ i := by
        intro h; have h1 : step i (next i) = 0 := (hstep_eq_zero i (next i)).2 h.symm
        have h2 : step i (next i) = 1 := hstep_add i 1 (by omega)
        omega
      have hni_ne_p1 : next i ≠ p₁ := fun h => by
        have h1 : step i (next i) = step i p₁ := congrArg (step i) h
        rw [hstep_add i 1 (by omega), hstep_add i (f i + 1) (hfm i)] at h1
        have := hf1 i; omega
      have hp0_ne_p1 : p₀ ≠ p₁ := fun h => by
        have h1 : step i p₀ = step i p₁ := congrArg (step i) h
        rw [hstep_add i (f i) (by have := hfm i; omega), hstep_add i (f i + 1) (hfm i)] at h1
        omega
      have halt := diam_chords_alternate_of_disjoint P hdiamE hp₁.2 hbad.2
        hp₁.1 hbad.1 hni_ne_i.symm hp₀.1 hni_ne_p1.symm hp0_ne_p1.symm
      dsimp only at halt
      change (step i (next i) < step i p₁ ∧ step i p₁ < step i p₀) ∨
             (step i p₀ < step i p₁ ∧ step i p₁ < step i (next i)) at halt
      rw [hstep_add i 1 (by omega), hstep_add i (f i) (by have := hfm i; omega),
          hstep_add i (f i + 1) (hfm i)] at halt
      have := hf1 i; omega
    -- Now `step (next i) p₁ = f i` is in `{f (next i), f (next i) + 1}`, while `p₀` has
    -- `step (next i) p₀ = f i - 1` (if `f i ≥ 2`) or `0` (if `f i = 1`) and is NOT adjacent to `next i`!
    have hmem_ni := (hf_iff (next i) p₁).1 hadj_ni_p1
    rw [hstep_ni_p₁] at hmem_ni
    rcases hmem_ni with heq | hplus
    · exact heq.symm
    · -- If `f i = f (next i) + 1`, then `f (next i) = f i - 1 ≥ 1`, so `p₀` has `step (next i) p₀ = f (next i)`!
      have hfi_ge2 : 2 ≤ f i := by have := hf1 (next i); omega
      have hstep_ni_p0 : step (next i) p₀ = f i - 1 := by
        apply hstep_uniq (next i) p₀ (f i - 1) (by have := hfm i; omega)
        dsimp only [next, p₀]
        rw [Nat.mod_add_mod, show i.1 + 1 + (f i - 1) = i.1 + f i by omega]
      have hadj_ni_p0 : adj (next i) p₀ := (hf_iff (next i) p₀).2 (Or.inl (by omega))
      exact absurd hadj_ni_p0 hnot_adj_ni_p0
  -- By induction on `k`, `f ⟨k, _⟩ = f ⟨0, hm0⟩` for all `k < m`!
  set s : ℕ := f ⟨0, hm0⟩
  have hf_all : ∀ i : Fin m, f i = s := by
    have hind : ∀ k : ℕ, (hk : k < m) → f ⟨k, hk⟩ = s := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hk' : k < m := by omega
        have hstep := hf_const ⟨k, hk'⟩
        have hnext : next ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := by
          apply Fin.ext; simp [next, Nat.mod_eq_of_lt hk]
        rw [hnext] at hstep
        rw [hstep, ih hk']
    intro i; exact hind i.1 i.2
  -- Show `m = 2 * s + 1` by symmetry on `0` and `s` and `s + 1`!
  have hs1 : 1 ≤ s := hf1 ⟨0, hm0⟩
  have hsm : s + 1 < m := hfm ⟨0, hm0⟩
  let z0 : Fin m := ⟨0, hm0⟩
  let zs : Fin m := ⟨s, by omega⟩
  let zs1 : Fin m := ⟨s + 1, hsm⟩
  have hadj_0_s : adj z0 zs := (hf_iff z0 zs).2 (Or.inl (by
    rw [hf_all z0]; dsimp only [step, z0, zs]; simp [Nat.mod_eq_of_lt (by omega : s < m)]))
  have hadj_0_s1 : adj z0 zs1 := (hf_iff z0 zs1).2 (Or.inr (by
    rw [hf_all z0]; dsimp only [step, z0, zs1]; simp [Nat.mod_eq_of_lt hsm]))
  have hsym_s := (hf_iff zs z0).1 (hadj_symm z0 zs hadj_0_s)
  have hsym_s1 := (hf_iff zs1 z0).1 (hadj_symm z0 zs1 hadj_0_s1)
  rw [hf_all zs] at hsym_s
  rw [hf_all zs1] at hsym_s1
  have hst_s : step zs z0 = m - s := by
    dsimp only [step, zs, z0]; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
  have hst_s1 : step zs1 z0 = m - (s + 1) := by
    dsimp only [step, zs1, z0]; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
  rw [hst_s] at hsym_s
  rw [hst_s1] at hsym_s1
  have hm_eq : m = 2 * s + 1 := by omega
  refine ⟨s, hm_eq, fun i => ?_⟩
  ext w
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hw
    obtain ⟨j, rfl, hij⟩ := hpartners_mem i w hw
    have hst := (hf_iff i j).1 hij
    rw [hf_all i] at hst
    rcases hst with h1 | h2
    · left; congr 1
      exact hstep_inj i j ⟨(i.1 + s) % m, Nat.mod_lt _ hm0⟩ (h1.trans (hstep_add i s (by omega)).symm)
    · right; congr 1
      have hfin_eq : (⟨(i.1 + s + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) =
          ⟨(i.1 + (s + 1)) % m, Nat.mod_lt _ hm0⟩ := Fin.ext (by rw [add_assoc])
      exact hstep_inj i j ⟨(i.1 + s + 1) % m, Nat.mod_lt _ hm0⟩
        (by rw [h2, hfin_eq, hstep_add i (s + 1) hsm])
  · rintro (rfl | rfl)
    · have hij : adj i ⟨(i.1 + s) % m, Nat.mod_lt _ hm0⟩ :=
        (hf_iff i _).2 (Or.inl (by rw [hf_all i, hstep_add i s (by omega)]))
      exact mem_diamPartners.2 ⟨extremePts_subset Y (P.v_mem _),
        fun h => hij.1 (P.v_inj h).symm, hij.2⟩
    · have hij : adj i ⟨(i.1 + s + 1) % m, Nat.mod_lt _ hm0⟩ :=
        (hf_iff i _).2 (Or.inr (by
          rw [hf_all i, show i.1 + s + 1 = i.1 + (s + 1) by ring, hstep_add i (s + 1) hsm]))
      exact mem_diamPartners.2 ⟨extremePts_subset Y (P.v_mem _),
        fun h => hij.1 (P.v_inj h).symm, hij.2⟩

/-- **Plateau Claim (b), Cardinality & Parity Corollaries (`∀ n ≥ 4`):**
Every extreme point has `c_deg = 2`, and `(extremePts Y).card` is strictly odd. -/
theorem diamPartner_card_eq_two_and_odd_of_plateau {n : ℕ} (hn : 4 ≤ n)
    (hplat : minDiam n = minDiam (n + 1)) (hh : h n < ⊤)
    {Y : Finset Plane} (hY : IsMinimiser (n + 1) Y) :
    Odd (extremePts Y).card ∧ ∀ v ∈ extremePts Y, (diamPartners Y v).card = 2 := by
  set m := (extremePts Y).card
  have hm3 : 3 ≤ m := three_le_card_extremePts_of_plateau hn hY
  obtain ⟨P⟩ := exists_cyclicPoly hm3 rfl (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
  obtain ⟨s, hm_eq, hstar⟩ := cyclicPoly_diam_star_cycle_of_plateau hn hplat hh hY P
  refine ⟨⟨s, hm_eq⟩, fun v hv => ?_⟩
  obtain ⟨i, rfl⟩ := P.v_surj v hv
  rw [hstar i, Finset.card_pair]
  intro heq
  have hfin := P.v_inj heq
  have h1 : (i.1 + s) % m = (i.1 + s + 1) % m := congrArg Fin.val hfin
  have hm0 : 0 < m := by omega
  have : ((i.1 + s) % m + 1) % m = (i.1 + s + 1) % m := by rw [Nat.mod_add_mod]
  rw [h1] at this
  have hlt := Nat.mod_lt (i.1 + s + 1) hm0
  by_cases hlast : (i.1 + s + 1) % m + 1 < m
  · rw [Nat.mod_eq_of_lt hlast] at this; omega
  · have hm_last : (i.1 + s + 1) % m + 1 = m := by omega
    rw [hm_last, Nat.mod_self] at this; omega

/-! ### 3. Exact `u_deg(E) = 3`, Middle-Ray Cone Inclusion, & `7 ≤ m` (`(c)`) -/

/-- Pure-algebraic `< 60°` cone distance lemma (zero trigonometry!):
if `u₁, u₂` are unit vectors in the closed cone `ℝ≥0 a + ℝ≥0 b` of two vectors `a, b` with
`‖a‖ = ‖b‖ = D > 0` and `‖a - b‖ < D` (i.e. `⟪a, b⟫ > D² / 2`), then `‖u₁ - u₂‖ < 1`. -/
private lemma norm_sub_lt_one_of_mem_narrow_cone {a b u₁ u₂ : Plane} {D : ℝ} (hD : 0 < D)
    (ha : ‖a‖ = D) (hb : ‖b‖ = D) (hab : ‖a - b‖ < D)
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : 0 ≤ α₁) (hβ₁ : 0 ≤ β₁) (hα₂ : 0 ≤ α₂) (hβ₂ : 0 ≤ β₂)
    (heq₁ : u₁ = α₁ • a + β₁ • b) (heq₂ : u₂ = α₂ • a + β₂ • b) :
    ‖u₁ - u₂‖ < 1 := by
  have hab_sq : ‖a - b‖ ^ 2 < D ^ 2 := by nlinarith only [hab, hD, norm_nonneg (a - b)]
  have hinner_ab : D ^ 2 / 2 < inner ℝ a b := by
    have hexp := norm_sub_sq_real a b
    rw [ha, hb] at hexp
    linarith
  set c : ℝ := inner ℝ a b / D ^ 2
  have hc_gt : (1 / 2 : ℝ) < c := by
    dsimp only [c]; rw [lt_div_iff₀ (by positivity)]; linarith
  have hc_le : c ≤ 1 := by
    dsimp only [c]; rw [div_le_one (by positivity)]
    have hcs := real_inner_le_norm a b
    rw [ha, hb] at hcs; nlinarith only [hcs]
  have hab_eq : inner ℝ a b = c * D ^ 2 := by
    dsimp only [c]; field_simp [ne_of_gt hD]
  set x₁ := α₁ * D; set y₁ := β₁ * D; set x₂ := α₂ * D; set y₂ := β₂ * D
  have hx₁ : 0 ≤ x₁ := mul_nonneg hα₁ hD.le
  have hy₁ : 0 ≤ y₁ := mul_nonneg hβ₁ hD.le
  have hx₂ : 0 ≤ x₂ := mul_nonneg hα₂ hD.le
  have hy₂ : 0 ≤ y₂ := mul_nonneg hβ₂ hD.le
  have hnorm1 : x₁ ^ 2 + y₁ ^ 2 + 2 * c * x₁ * y₁ = 1 := by
    have h1 : ‖u₁‖ ^ 2 = 1 := by rw [hu₁, one_pow]
    rw [heq₁, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hα₁, abs_of_nonneg hβ₁, ha, hb, real_inner_smul_left, real_inner_smul_right,
      hab_eq] at h1
    dsimp only [x₁, y₁]; nlinarith only [h1]
  have hnorm2 : x₂ ^ 2 + y₂ ^ 2 + 2 * c * x₂ * y₂ = 1 := by
    have h2 : ‖u₂‖ ^ 2 = 1 := by rw [hu₂, one_pow]
    rw [heq₂, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hα₂, abs_of_nonneg hβ₂, ha, hb, real_inner_smul_left, real_inner_smul_right,
      hab_eq] at h2
    dsimp only [x₂, y₂]; nlinarith only [h2]
  have hdot : inner ℝ u₁ u₂ = x₁ * x₂ + y₁ * y₂ + c * (x₁ * y₂ + y₁ * x₂) := by
    rw [heq₁, heq₂, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm a b, ha, hb, hab_eq]
    dsimp only [x₁, y₁, x₂, y₂]; ring
  have hdot_nn : 0 ≤ inner ℝ u₁ u₂ := by
    rw [hdot]; positivity
  -- Exact polynomial identity: `⟪u₁, u₂⟫² - c² * ‖u₁‖² * ‖u₂‖² = (1 - c²) * (nonneg sum) ≥ 0`!
  have hid : (x₁ * x₂ + y₁ * y₂ + c * (x₁ * y₂ + y₁ * x₂)) ^ 2 -
      c ^ 2 * (x₁ ^ 2 + y₁ ^ 2 + 2 * c * x₁ * y₁) * (x₂ ^ 2 + y₂ ^ 2 + 2 * c * x₂ * y₂) =
      (1 - c ^ 2) * ((x₁ * x₂ + y₁ * y₂) ^ 2 +
        2 * c * (x₁ * x₂ + y₁ * y₂) * (x₁ * y₂ + y₁ * x₂) + 4 * c ^ 2 * x₁ * y₁ * x₂ * y₂) := by
    ring
  have hrhs_nn : 0 ≤ (1 - c ^ 2) * ((x₁ * x₂ + y₁ * y₂) ^ 2 +
      2 * c * (x₁ * x₂ + y₁ * y₂) * (x₁ * y₂ + y₁ * x₂) + 4 * c ^ 2 * x₁ * y₁ * x₂ * y₂) := by
    apply mul_nonneg (by nlinarith only [hc_gt, hc_le])
    positivity
  have hdot_sq : c ^ 2 ≤ inner ℝ u₁ u₂ ^ 2 := by
    rw [hdot]; rw [hnorm1, hnorm2] at hid; linarith
  have hdot_gt : (1 / 2 : ℝ) < inner ℝ u₁ u₂ := by
    nlinarith only [hdot_sq, hc_gt, hdot_nn]
  have hsub_sq : ‖u₁ - u₂‖ ^ 2 < 1 := by
    rw [norm_sub_sq_real, hu₁, hu₂]; linarith
  nlinarith only [hsub_sq, norm_nonneg (u₁ - u₂)]

/-- 2D Cramer's rule in `Plane`. -/
private lemma plane_cramer {a b x : Plane} (hdet : det2 a b ≠ 0) :
    x = (det2 x b / det2 a b) • a + (det2 a x / det2 a b) • b := by
  dsimp only [det2] at hdet ⊢
  ext i; fin_cases i
  · change x 0 = ((x 0 * b 1 - x 1 * b 0) / (a 0 * b 1 - a 1 * b 0)) * a 0 +
        ((a 0 * x 1 - a 1 * x 0) / (a 0 * b 1 - a 1 * b 0)) * b 0
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]; ring
  · change x 1 = ((x 0 * b 1 - x 1 * b 0) / (a 0 * b 1 - a 1 * b 0)) * a 1 +
        ((a 0 * x 1 - a 1 * x 0) / (a 0 * b 1 - a 1 * b 0)) * b 1
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hdet]; ring

/-- Pure-2D `det2` cone membership lemma (zero trigonometry, zero Hahn–Banach):
if `a, b : Plane` satisfy `0 < det2 a b` and no nonzero vector `w` satisfies
`0 ≤ ⟪-x, w⟫`, `0 < ⟪a, w⟫`, `0 < ⟪b, w⟫`, then `x ∈ cone(a, b)` (`∃ α ≥ 0, β ≥ 0, x = α a + β b`). -/
private lemma mem_cone_of_no_escape_two_cables {a b x : Plane} (hdet : 0 < det2 a b)
    (hno : ∀ w : Plane, w ≠ 0 → 0 ≤ inner ℝ (-x) w → 0 < inner ℝ a w → 0 < inner ℝ b w → False) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ x = α • a + β • b := by
  set α : ℝ := det2 x b / det2 a b
  set β : ℝ := det2 a x / det2 a b
  have hx_eq : x = α • a + β • b := plane_cramer (ne_of_gt hdet)
  have hα_nn : 0 ≤ α := by
    by_contra hlt; push Not at hlt
    have hxb : det2 x b < 0 := by
      by_contra hge; push Not at hge; exact not_le.2 hlt (div_nonneg hge hdet.le)
    set n_b : Plane := !₂[b 1, -b 0]
    have hnb_b : inner ℝ b n_b = 0 := by rw [inner_plane_eq]; simp [n_b]; ring
    have hnb_a : inner ℝ a n_b = det2 a b := by rw [inner_plane_eq]; simp [n_b, det2]; ring
    have hnb_nx : inner ℝ (-x) n_b = -det2 x b := by
      rw [inner_neg_left, inner_plane_eq]; simp [n_b, det2]; ring
    have hb_ne : b ≠ 0 := fun h => by rw [h] at hdet; simp [det2] at hdet
    have hb_sq : 0 < inner ℝ b b := by
      rw [real_inner_self_eq_norm_sq]; have := norm_pos_iff.2 hb_ne; positivity
    set ε : ℝ := min (det2 a b / (2 * (|inner ℝ a b| + 1))) ((-det2 x b) / (2 * (|inner ℝ x b| + 1)))
    have hε_pos : 0 < ε := lt_min (div_pos hdet (by positivity)) (div_pos (by linarith) (by positivity))
    set w : Plane := n_b + ε • b
    have hwb : 0 < inner ℝ b w := by
      dsimp only [w]; rw [inner_add_right, real_inner_smul_right, hnb_b, zero_add]
      exact mul_pos hε_pos hb_sq
    have hw_ne : w ≠ 0 := fun h => by rw [h, inner_zero_right] at hwb; linarith
    have hwa : 0 < inner ℝ a w := by
      dsimp only [w]; rw [inner_add_right, real_inner_smul_right, hnb_a]
      have h1 : ε ≤ det2 a b / (2 * (|inner ℝ a b| + 1)) := min_le_left _ _
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|inner ℝ a b| + 1))).1 h1
      have h3 : -|inner ℝ a b| ≤ inner ℝ a b := neg_abs_le _
      nlinarith only [h2, h3, hε_pos, hdet, abs_nonneg (inner ℝ a b)]
    have hwnx : 0 ≤ inner ℝ (-x) w := by
      dsimp only [w]; rw [inner_add_right, real_inner_smul_right, hnb_nx, inner_neg_left]
      have h1 : ε ≤ (-det2 x b) / (2 * (|inner ℝ x b| + 1)) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|inner ℝ x b| + 1))).1 h1
      have h3 : inner ℝ x b ≤ |inner ℝ x b| := le_abs_self _
      nlinarith only [h2, h3, hε_pos, hxb, abs_nonneg (inner ℝ x b)]
    exact hno w hw_ne hwnx hwa hwb
  have hβ_nn : 0 ≤ β := by
    by_contra hlt; push Not at hlt
    have hax : det2 a x < 0 := by
      by_contra hge; push Not at hge; exact not_le.2 hlt (div_nonneg hge hdet.le)
    set n_a : Plane := !₂[-a 1, a 0]
    have hna_a : inner ℝ a n_a = 0 := by rw [inner_plane_eq]; simp [n_a]; ring
    have hna_b : inner ℝ b n_a = det2 a b := by rw [inner_plane_eq]; simp [n_a, det2]; ring
    have hna_nx : inner ℝ (-x) n_a = -det2 a x := by
      rw [inner_neg_left, inner_plane_eq]; simp [n_a, det2]; ring
    have ha_ne : a ≠ 0 := fun h => by rw [h] at hdet; simp [det2] at hdet
    have ha_sq : 0 < inner ℝ a a := by
      rw [real_inner_self_eq_norm_sq]; have := norm_pos_iff.2 ha_ne; positivity
    set ε : ℝ := min (det2 a b / (2 * (|inner ℝ b a| + 1))) ((-det2 a x) / (2 * (|inner ℝ x a| + 1)))
    have hε_pos : 0 < ε := lt_min (div_pos hdet (by positivity)) (div_pos (by linarith) (by positivity))
    set w : Plane := n_a + ε • a
    have hwa : 0 < inner ℝ a w := by
      dsimp only [w]; rw [inner_add_right, real_inner_smul_right, hna_a, zero_add]
      exact mul_pos hε_pos ha_sq
    have hw_ne : w ≠ 0 := fun h => by rw [h, inner_zero_right] at hwa; linarith
    have hwb : 0 < inner ℝ b w := by
      dsimp only [w]; rw [inner_add_right, real_inner_smul_right, hna_b]
      have h1 : ε ≤ det2 a b / (2 * (|inner ℝ b a| + 1)) := min_le_left _ _
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|inner ℝ b a| + 1))).1 h1
      have h3 : -|inner ℝ b a| ≤ inner ℝ b a := neg_abs_le _
      nlinarith only [h2, h3, hε_pos, hdet, abs_nonneg (inner ℝ b a)]
    have hwnx : 0 ≤ inner ℝ (-x) w := by
      dsimp only [w]; rw [inner_add_right, real_inner_smul_right, hna_nx, inner_neg_left]
      have h1 : ε ≤ (-det2 a x) / (2 * (|inner ℝ x a| + 1)) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|inner ℝ x a| + 1))).1 h1
      have h3 : inner ℝ x a ≤ |inner ℝ x a| := le_abs_self _
      nlinarith only [h2, h3, hε_pos, hax, abs_nonneg (inner ℝ x a)]
    exact hno w hw_ne hwnx hwa hwb
  exact ⟨α, β, hα_nn, hβ_nn, hx_eq⟩

/-- **Plateau Claim (c), Part 1 (`u_deg(E) = 3` identically and `5 ≤ |E|`, `∀ n ≥ 4`):**
Every extreme vertex `v ∈ extremePts Y` of a plateau `(n + 1)`-minimiser with `h n < ⊤` has
unit-distance degree **exactly `3`** (`(unitNeighbors Y v).card = 3`), and `5 ≤ (extremePts Y).card`. -/
theorem unitNeighbor_card_eq_three_of_plateau_extreme {n : ℕ} (hn : 4 ≤ n)
    (hplat : minDiam n = minDiam (n + 1)) (hh : h n < ⊤)
    {Y : Finset Plane} (hY : IsMinimiser (n + 1) Y) :
    5 ≤ (extremePts Y).card ∧ ∀ v ∈ extremePts Y, (unitNeighbors Y v).card = 3 := by
  classical
  set m := (extremePts Y).card
  set D : ℝ := Metric.diam (Y : Set Plane)
  have hD_gt1 : 1 < D := by
    have hge : minDiam 4 ≤ minDiam n := minDiam_mono hn
    have h4 : minDiam 4 = Real.sqrt 2 := minDiam_four
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      have : (1 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith only [this, Real.sqrt_nonneg 2]
    have hD_eq : D = minDiam n := by dsimp only [D]; rw [hY.diam_eq, ← hplat]
    linarith
  have hm3 : 3 ≤ m := three_le_card_extremePts_of_plateau hn hY
  obtain ⟨P⟩ := exists_cyclicPoly hm3 rfl (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
  obtain ⟨s, hm_eq, hstar⟩ := cyclicPoly_diam_star_cycle_of_plateau hn hplat hh hY P
  -- Step 1: Every `v ∈ extremePts Y` satisfies `2 ≤ u_deg(v) ≤ 3`.
  have hu_ge2 : ∀ v ∈ extremePts Y, 2 ≤ (unitNeighbors Y v).card := by
    intro v hv
    have hvY : v ∈ Y := extremePts_subset Y hv
    obtain ⟨i, rfl⟩ := P.v_surj v hv
    set w₁ : Plane := P.v ⟨(i.1 + s) % m, Nat.mod_lt _ (by omega)⟩
    have hw₁_mem : w₁ ∈ diamPartners Y (P.v i) := by rw [hstar i]; simp [w₁]
    obtain ⟨hw₁Y, hw₁v, hdw₁⟩ := mem_diamPartners.1 hw₁_mem
    obtain ⟨hXw, hdiam_eq⟩ := isMinimiser_erase_of_plateau hplat hY hw₁Y
    have hact := three_le_active_deg_of_h_lt_top hn hh hXw (Finset.mem_erase.2 ⟨hw₁v.symm, hvY⟩)
    -- In `Y.erase w₁`, `diamPartners` loses `w₁` (so `c_deg ≤ 1`), while `unitNeighbors` is unchanged (`D > 1`).
    have hc_le1 : (diamPartners (Y.erase w₁) (P.v i)).card ≤ 1 := by
      have hsub : diamPartners (Y.erase w₁) (P.v i) ⊆ (diamPartners Y (P.v i)).erase w₁ := by
        intro q hq
        obtain ⟨hqE, hqv, hdq⟩ := mem_diamPartners.1 hq
        rw [hdiam_eq] at hdq
        exact Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hqE,
          mem_diamPartners.2 ⟨Finset.mem_of_mem_erase hqE, hqv, hdq⟩⟩
      have hcard2 := (diamPartner_card_eq_two_and_odd_of_plateau hn hplat hh hY).2 (P.v i) (P.v_mem i)
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hw₁_mem, hcard2] at this
      omega
    have hu_sub : unitNeighbors (Y.erase w₁) (P.v i) ⊆ unitNeighbors Y (P.v i) := fun q hq => by
      obtain ⟨hqE, hqv, hdq⟩ := mem_unitNeighbors.1 hq
      exact mem_unitNeighbors.2 ⟨Finset.mem_of_mem_erase hqE, hqv, hdq⟩
    have := Finset.card_le_card hu_sub
    omega
  have hu_le3 : ∀ v ∈ extremePts Y, (unitNeighbors Y v).card ≤ 3 := fun v hv =>
    unitNeighbor_card_le_three_of_extremePts hY.1.2 hv
  -- Step 2: Eliminate `m = 3` (an equilateral triangle of side `D > 1` with `frontier = ext` has `u_deg ≤ 1`!).
  have hm_ge5 : 5 ≤ m := by
    by_contra hm_lt5
    have hm3_eq : m = 3 := by omega
    have hs1 : s = 1 := by omega
    -- Take `v₀ = P.v 0`, `w₁ = P.v 1`, `w₂ = P.v 2` forming an equilateral triangle of side `D > 1`.
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    let i2 : Fin m := ⟨2, by omega⟩
    set v₀ := P.v i0; set w₁ := P.v i1; set w₂ := P.v i2
    have hE_eq : extremePts Y = {v₀, w₁, w₂} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx; obtain ⟨j, rfl⟩ := P.v_surj x hx
        have hj : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 := by omega
        rcases hj with h0 | h1 | h2
        · left; congr 1; exact Fin.ext h0
        · right; left; congr 1; exact Fin.ext h1
        · right; right; congr 1; exact Fin.ext h2
      · rintro (rfl | rfl | rfl) <;> exact P.v_mem _
    have hd01 : dist v₀ w₁ = D := by
      have hmem : w₁ ∈ diamPartners Y v₀ := by
        rw [hstar i0]; simp only [Finset.mem_insert, Finset.mem_singleton]
        left; dsimp only [w₁]; congr 1; apply Fin.ext; simp [i0, i1, hs1, hm3_eq]
      exact (mem_diamPartners.1 hmem).2.2
    have hd02 : dist v₀ w₂ = D := by
      have hmem : w₂ ∈ diamPartners Y v₀ := by
        rw [hstar i0]; simp only [Finset.mem_insert, Finset.mem_singleton]
        right; dsimp only [w₂]; congr 1; apply Fin.ext; simp [i0, i2, hs1, hm3_eq]
      exact (mem_diamPartners.1 hmem).2.2
    have hd12 : dist w₁ w₂ = D := by
      have hmem : w₂ ∈ diamPartners Y w₁ := by
        rw [hstar i1]; simp only [Finset.mem_insert, Finset.mem_singleton]
        left; dsimp only [w₂]; congr 1; apply Fin.ext; simp [i1, i2, hs1, hm3_eq]
      exact (mem_diamPartners.1 hmem).2.2
    -- Every unit neighbor `u ∈ unitNeighbors Y v₀` is strictly interior (since `u ∉ {v₀, w₁, w₂}` as `D > 1`
    -- and `frontier = ext`), hence `u - v₀ = α (w₁ - v₀) + β (w₂ - v₀)` with `α > 0, β > 0`!
    set a := w₁ - v₀; set b := w₂ - v₀
    have ha_norm : ‖a‖ = D := by rw [← dist_eq_norm, dist_comm, hd01]
    have hb_norm : ‖b‖ = D := by rw [← dist_eq_norm, dist_comm, hd02]
    have hab_inner : inner ℝ a b = D ^ 2 / 2 := by
      have h1 : ‖a - b‖ = D := by
        have : a - b = w₁ - w₂ := by dsimp [a, b]; abel
        rw [this, ← dist_eq_norm, hd12]
      have hexp := norm_sub_sq_real a b
      rw [ha_norm, hb_norm, h1] at hexp; linarith
    have hu_strict_cone : ∀ u ∈ unitNeighbors Y v₀,
        ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ u - v₀ = α • a + β • b := by
      intro u hu
      obtain ⟨huY, huv, hdu⟩ := mem_unitNeighbors.1 hu
      have hu_notE : u ∉ extremePts Y := by
        rw [hE_eq]; simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl | rfl)
        · exact huv rfl
        · rw [hd01] at hdu; linarith
        · rw [hd02] at hdu; linarith
      have hu_hull : u ∈ convexHull ℝ ((extremePts Y : Finset Plane) : Set Plane) := by
        rw [← convexHull_extremePts Y]; exact subset_convexHull ℝ _ huY
      obtain ⟨c, hc0, hc1, hcu⟩ := mem_convexHull_finset_iff.1 hu_hull
      have hv01 : v₀ ≠ w₁ := fun h => by rw [h, dist_self] at hd01; linarith
      have hv02 : v₀ ≠ w₂ := fun h => by rw [h, dist_self] at hd02; linarith
      have hw12 : w₁ ≠ w₂ := fun h => by rw [h, dist_self] at hd12; linarith
      have hc_sum : c v₀ + c w₁ + c w₂ = 1 := by
        rw [hE_eq, Finset.sum_insert (by simp [hv01, hv02]),
          Finset.sum_insert (by simp [hw12]), Finset.sum_singleton] at hc1; linarith
      have hu_comb : c v₀ • v₀ + c w₁ • w₁ + c w₂ • w₂ = u := by
        rw [hE_eq, Finset.sum_insert (by simp [hv01, hv02]),
          Finset.sum_insert (by simp [hw12]), Finset.sum_singleton] at hcu
        simpa [add_assoc] using hcu
      have hdiff : u - v₀ = c w₁ • a + c w₂ • b := by
        rw [← hu_comb]; dsimp [a, b]
        have h1 : (1 : ℝ) • v₀ = (c v₀ + c w₁ + c w₂) • v₀ := by rw [hc_sum]
        calc c v₀ • v₀ + c w₁ • w₁ + c w₂ • w₂ - v₀
            = c v₀ • v₀ + c w₁ • w₁ + c w₂ • w₂ - (c v₀ + c w₁ + c w₂) • v₀ := by rw [← h1, one_smul]
          _ = c w₁ • (w₁ - v₀) + c w₂ • (w₂ - v₀) := by module
      have hc1_nn : 0 ≤ c w₁ := hc0 w₁ (by rw [hE_eq]; simp)
      have hc2_nn : 0 ≤ c w₂ := hc0 w₂ (by rw [hE_eq]; simp)
      -- Neither `c w₁ = 0` nor `c w₂ = 0`, else `u` lies on a boundary edge of `P` (contradicting `frontier = ext`)!
      have hc1_pos : 0 < c w₁ := by
        refine lt_of_le_of_ne hc1_nn (fun h0 => ?_)
        have hu_fr : u ∈ frontier (convexHull ℝ (Y : Set Plane)) := by
          have hfr_eq := frontier_eq_extremePts_of_plateau hn hplat hh hY
          -- Direct: `det2 (w₂ - v₀) (u - v₀) = 0`, while `P.support_nonneg i2` gives `≥ 0` on `conv Y`!
          have hu_int : u ∈ interior (convexHull ℝ (Y : Set Plane)) := by
            by_contra hnf
            exact hu_notE (by rw [← hfr_eq]; exact Finset.mem_filter.2 ⟨huY,
              not_not.1 ((mem_interior_convexHull_iff_not_mem_frontier huY).not.1 hnf)⟩)
          -- Wait: if `c w₁ = 0`, `u` lies on segment `[v₀, w₂]` which is on a supporting edge of `P`!
          have hdet0 : det2 (v₀ - w₂) (u - w₂) = 0 := by
            have hsub : u - w₂ = (c w₂ - 1) • b := by
              have : u - w₂ = (u - v₀) - b := by dsimp [b]; abel
              rw [this, hdiff, ← h0, zero_smul, zero_add]; module
            rw [hsub, show v₀ - w₂ = -b by dsimp [b]; abel]
            simp [det2]; ring
          -- Check `P.support_nonneg i2`: `cyclicNext i2 = i0`, so `0 ≤ det2 (v₀ - w₂) (x - w₂)` for all `x ∈ conv E = conv Y`!
          have hnext2 : cyclicNext (by omega : 0 < m) i2 = i0 := by
            apply Fin.ext; simp [cyclicNext, i2, i0, hm3_eq]
          obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 isOpen_interior u hu_int
          set n2 : Plane := !₂[-(v₀ - w₂) 1, (v₀ - w₂) 0]
          have hn2_norm : ‖n2‖ = D := by
            have hsq : ‖n2‖ ^ 2 = ‖v₀ - w₂‖ ^ 2 := by rw [norm_sq_plane, norm_sq_plane]; simp [n2]; ring
            have hnd : ‖v₀ - w₂‖ = D := by rw [← dist_eq_norm, hd02]
            nlinarith only [hsq, hnd, norm_nonneg n2, hD_gt1]
          set z_out : Plane := u - (r / (2 * D)) • n2
          have hz_in : z_out ∈ convexHull ℝ ((extremePts Y : Finset Plane) : Set Plane) := by
            rw [← convexHull_extremePts Y]
            refine interior_subset (hr_sub ?_)
            rw [Metric.mem_ball, dist_eq_norm,
              show z_out - u = -(r / (2 * D)) • n2 by dsimp [z_out]; rw [sub_sub_cancel_left, neg_smul],
              norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hr_pos (by linarith)), hn2_norm]
            have : r / (2 * D) * D = r / 2 := by field_simp [show D ≠ 0 by linarith]
            linarith
          have hsup := P.support_nonneg i2 z_out hz_in
          rw [hnext2] at hsup
          have hdet_neg : det2 (v₀ - w₂) (z_out - w₂) = -(r / (2 * D)) * D ^ 2 := by
            have h1 : z_out - w₂ = (u - w₂) - (r / (2 * D)) • n2 := by dsimp [z_out]; abel
            rw [h1]
            have hlin : det2 (v₀ - w₂) ((u - w₂) - (r / (2 * D)) • n2) =
                det2 (v₀ - w₂) (u - w₂) - (r / (2 * D)) * det2 (v₀ - w₂) n2 := by
              simp [det2]; ring
            rw [hlin, hdet0, zero_sub]
            have hd2 : det2 (v₀ - w₂) n2 = D ^ 2 := by
              have hnd : ‖v₀ - w₂‖ ^ 2 = D ^ 2 := by rw [← dist_eq_norm, hd02]
              rw [norm_sq_plane] at hnd
              simp only [det2, n2, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
            rw [hd2]; ring
          rw [hdet_neg] at hsup
          have : 0 < (r / (2 * D)) * D ^ 2 := by positivity
          linarith
        exact hu_notE (by rw [← frontier_eq_extremePts_of_plateau hn hplat hh hY]; exact Finset.mem_filter.2 ⟨huY, hu_fr⟩)
      have hc2_pos : 0 < c w₂ := by
        refine lt_of_le_of_ne hc2_nn (fun h0 => ?_)
        have hu_int : u ∈ interior (convexHull ℝ (Y : Set Plane)) := by
          by_contra hnf
          exact hu_notE (by
            rw [← frontier_eq_extremePts_of_plateau hn hplat hh hY]
            exact Finset.mem_filter.2 ⟨huY, not_not.1 ((mem_interior_convexHull_iff_not_mem_frontier huY).not.1 hnf)⟩)
        have hdet0 : det2 (w₁ - v₀) (u - v₀) = 0 := by
          rw [hdiff, ← h0, zero_smul, add_zero]
          simp [det2, a]; ring
        have hnext0 : cyclicNext (by omega : 0 < m) i0 = i1 := by
          apply Fin.ext; simp [cyclicNext, i0, i1, hm3_eq]
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 isOpen_interior u hu_int
        set n0 : Plane := !₂[-(w₁ - v₀) 1, (w₁ - v₀) 0]
        have hn0_norm : ‖n0‖ = D := by
          have hsq : ‖n0‖ ^ 2 = ‖w₁ - v₀‖ ^ 2 := by rw [norm_sq_plane, norm_sq_plane]; simp [n0]; ring
          have hnd : ‖w₁ - v₀‖ = D := by rw [← dist_eq_norm, dist_comm, hd01]
          nlinarith only [hsq, hnd, norm_nonneg n0, hD_gt1]
        set z_out : Plane := u - (r / (2 * D)) • n0
        have hz_in : z_out ∈ convexHull ℝ ((extremePts Y : Finset Plane) : Set Plane) := by
          rw [← convexHull_extremePts Y]
          refine interior_subset (hr_sub ?_)
          rw [Metric.mem_ball, dist_eq_norm,
            show z_out - u = -(r / (2 * D)) • n0 by dsimp [z_out]; rw [sub_sub_cancel_left, neg_smul],
            norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hr_pos (by linarith)), hn0_norm]
          have : r / (2 * D) * D = r / 2 := by field_simp [show D ≠ 0 by linarith]
          linarith
        have hsup := P.support_nonneg i0 z_out hz_in
        rw [hnext0] at hsup
        have hdet_neg : det2 (w₁ - v₀) (z_out - v₀) = -(r / (2 * D)) * D ^ 2 := by
          have h1 : z_out - v₀ = (u - v₀) - (r / (2 * D)) • n0 := by dsimp [z_out]; abel
          rw [h1]
          have hlin : det2 (w₁ - v₀) ((u - v₀) - (r / (2 * D)) • n0) =
              det2 (w₁ - v₀) (u - v₀) - (r / (2 * D)) * det2 (w₁ - v₀) n0 := by
            simp [det2]; ring
          rw [hlin, hdet0, zero_sub]
          have hd2 : det2 (w₁ - v₀) n0 = D ^ 2 := by
            have hnd : ‖w₁ - v₀‖ ^ 2 = D ^ 2 := by rw [← dist_eq_norm, dist_comm, hd01]
            rw [norm_sq_plane] at hnd
            simp only [det2, n0, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
          rw [hd2]; ring
        rw [hdet_neg] at hsup
        have : 0 < (r / (2 * D)) * D ^ 2 := by positivity
        linarith
      exact ⟨c w₁, c w₂, hc1_pos, hc2_pos, hdiff⟩
    -- Pick two distinct unit neighbors `u₁, u₂` of `v₀` (since `u_deg(v₀) ≥ 2`): our `c = 1/2` identity gives `dist u₁ u₂ < 1`!
    have h2u : 1 < (unitNeighbors Y v₀).card := by have := hu_ge2 v₀ (P.v_mem i0); omega
    obtain ⟨u₁, hu₁, u₂, hu₂, hne12⟩ := Finset.one_lt_card.1 h2u
    obtain ⟨α₁, β₁, hα₁, hβ₁, heq₁⟩ := hu_strict_cone u₁ hu₁
    obtain ⟨α₂, β₂, hα₂, hβ₂, heq₂⟩ := hu_strict_cone u₂ hu₂
    set x₁ := α₁ * D; set y₁ := β₁ * D; set x₂ := α₂ * D; set y₂ := β₂ * D
    have hx₁ : 0 < x₁ := mul_pos hα₁ (by linarith)
    have hy₁ : 0 < y₁ := mul_pos hβ₁ (by linarith)
    have hx₂ : 0 < x₂ := mul_pos hα₂ (by linarith)
    have hy₂ : 0 < y₂ := mul_pos hβ₂ (by linarith)
    have h1_u1 : ‖u₁ - v₀‖ = 1 := by rw [← dist_eq_norm, dist_comm, (mem_unitNeighbors.1 hu₁).2.2]
    have h1_u2 : ‖u₂ - v₀‖ = 1 := by rw [← dist_eq_norm, dist_comm, (mem_unitNeighbors.1 hu₂).2.2]
    have hnorm1 : x₁ ^ 2 + y₁ ^ 2 + x₁ * y₁ = 1 := by
      have h1 : ‖u₁ - v₀‖ ^ 2 = 1 := by rw [h1_u1, one_pow]
      rw [heq₁, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hα₁, abs_of_pos hβ₁, ha_norm, hb_norm, real_inner_smul_left,
        real_inner_smul_right, hab_inner] at h1
      dsimp only [x₁, y₁]; nlinarith only [h1]
    have hnorm2 : x₂ ^ 2 + y₂ ^ 2 + x₂ * y₂ = 1 := by
      have h2 : ‖u₂ - v₀‖ ^ 2 = 1 := by rw [h1_u2, one_pow]
      rw [heq₂, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hα₂, abs_of_pos hβ₂, ha_norm, hb_norm, real_inner_smul_left,
        real_inner_smul_right, hab_inner] at h2
      dsimp only [x₂, y₂]; nlinarith only [h2]
    have hdot : inner ℝ (u₁ - v₀) (u₂ - v₀) = x₁ * x₂ + y₁ * y₂ + (1 / 2 : ℝ) * (x₁ * y₂ + y₁ * x₂) := by
      rw [heq₁, heq₂, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm a b,
        ha_norm, hb_norm, hab_inner]
      dsimp only [x₁, y₁, x₂, y₂]; ring
    have hid : (x₁ * x₂ + y₁ * y₂ + (1 / 2 : ℝ) * (x₁ * y₂ + y₁ * x₂)) ^ 2 -
        (1 / 4 : ℝ) * (x₁ ^ 2 + y₁ ^ 2 + x₁ * y₁) * (x₂ ^ 2 + y₂ ^ 2 + x₂ * y₂) =
        (3 / 4 : ℝ) * ((x₁ * x₂ + y₁ * y₂) ^ 2 +
          (x₁ * x₂ + y₁ * y₂) * (x₁ * y₂ + y₁ * x₂) + x₁ * y₁ * x₂ * y₂) := by ring
    have hrhs_pos : 0 < (3 / 4 : ℝ) * ((x₁ * x₂ + y₁ * y₂) ^ 2 +
        (x₁ * x₂ + y₁ * y₂) * (x₁ * y₂ + y₁ * x₂) + x₁ * y₁ * x₂ * y₂) := by positivity
    have hdot_pos : 0 < inner ℝ (u₁ - v₀) (u₂ - v₀) := by rw [hdot]; positivity
    have hdot_gt : (1 / 2 : ℝ) < inner ℝ (u₁ - v₀) (u₂ - v₀) := by
      rw [hnorm1, hnorm2] at hid
      nlinarith only [hid, hrhs_pos, hdot, hdot_pos]
    have hdist_lt1 : dist u₁ u₂ ^ 2 < 1 := by
      have : u₁ - u₂ = (u₁ - v₀) - (u₂ - v₀) := by abel
      rw [dist_eq_norm, this, norm_sub_sq_real, h1_u1, h1_u2]; linarith
    have hsep1 : 1 ≤ dist u₁ u₂ := (isSeparated'_one_iff_dist (Y : Set Plane)).1 hY.1.2
      (mem_unitNeighbors.1 hu₁).1 (mem_unitNeighbors.1 hu₂).1 hne12
    nlinarith only [hdist_lt1, hsep1]
  -- Step 3: Now `m ≥ 5` (`s ≥ 2`), so for every `v ∈ extremePts Y`, `w₁ w₂` is NOT diametral (`dist w₁ w₂ < D`),
  -- eliminating `u_deg(v) = 2` via `mem_cone_of_no_escape_two_cables` + `norm_sub_lt_one_of_mem_narrow_cone`!
  refine ⟨hm_ge5, fun v hv => ?_⟩
  have hge2 := hu_ge2 v hv
  have hle3 := hu_le3 v hv
  by_contra hne3
  have hu2 : (unitNeighbors Y v).card = 2 := by omega
  obtain ⟨u₁, u₂, hu12_ne, hu_eq⟩ := Finset.card_eq_two.1 hu2
  have hu₁_mem : u₁ ∈ unitNeighbors Y v := by rw [hu_eq]; simp
  have hu₂_mem : u₂ ∈ unitNeighbors Y v := by rw [hu_eq]; simp
  obtain ⟨hu₁Y, hu₁v, hdu₁⟩ := mem_unitNeighbors.1 hu₁_mem
  obtain ⟨hu₂Y, hu₂v, hdu₂⟩ := mem_unitNeighbors.1 hu₂_mem
  obtain ⟨i, rfl⟩ := P.v_surj v hv
  let j₁ : Fin m := ⟨(i.1 + s) % m, Nat.mod_lt _ (by omega)⟩
  let j₂ : Fin m := ⟨(i.1 + s + 1) % m, Nat.mod_lt _ (by omega)⟩
  set w₁ := P.v j₁; set w₂ := P.v j₂
  have hw₁_mem : w₁ ∈ diamPartners Y (P.v i) := by rw [hstar i]; simp [w₁, j₁]
  have hw₂_mem : w₂ ∈ diamPartners Y (P.v i) := by rw [hstar i]; simp [w₂, j₂]
  have hw₁_dist : dist (P.v i) w₁ = D := (mem_diamPartners.1 hw₁_mem).2.2
  have hw₂_dist : dist (P.v i) w₂ = D := (mem_diamPartners.1 hw₂_mem).2.2
  -- Show `dist w₁ w₂ < D` (since `s ≥ 2`, `j₂` is NOT among the two partners `j₁ + s, j₁ + s + 1` of `j₁`!).
  have hw12_lt : dist w₁ w₂ < D := by
    refine lt_of_le_of_ne (Metric.dist_le_diam_of_mem Y.finite_toSet.isBounded
      (extremePts_subset Y (P.v_mem j₁)) (extremePts_subset Y (P.v_mem j₂))) ?_
    intro hdeq
    have hj12 : j₁ ≠ j₂ := by
      intro h; have hval : (i.1 + s) % m = (i.1 + s + 1) % m := congrArg Fin.val h
      have h1 : ((i.1 + s) % m + 1) % m = (i.1 + s + 1) % m := by rw [Nat.mod_add_mod]
      rw [hval] at h1
      have hlt := Nat.mod_lt (i.1 + s + 1) (by omega : 0 < m)
      by_cases hl : (i.1 + s + 1) % m + 1 < m
      · rw [Nat.mod_eq_of_lt hl] at h1; omega
      · rw [show (i.1 + s + 1) % m + 1 = m by omega, Nat.mod_self] at h1; omega
    have hmem : w₂ ∈ diamPartners Y w₁ :=
      mem_diamPartners.2 ⟨extremePts_subset Y (P.v_mem j₂), fun h => hj12 (P.v_inj h).symm, hdeq⟩
    rw [hstar j₁] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    have hs2 : 2 ≤ s := by omega
    rcases hmem with h1 | h2
    · have hv1 := congrArg Fin.val (P.v_inj h1)
      dsimp only [j₁, j₂] at hv1
      rw [Nat.mod_add_mod] at hv1
      -- Use clean `Nat.ModEq`: `i + s + 1 ≡ i + s + s (mod m)` -> `1 ≡ s (mod m)`!
      have hmeq : (i.1 + s + 1) ≡ (i.1 + s + s) [MOD m] := hv1
      have h1s : 1 ≡ s [MOD m] := Nat.ModEq.add_left_cancel' (i.1 + s) hmeq
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : s < m)] at h1s
      omega
    · have hv2 := congrArg Fin.val (P.v_inj h2)
      dsimp only [j₁, j₂] at hv2
      rw [show (i.1 + s) % m + s + 1 = ((i.1 + s) % m + (s + 1)) by ring, Nat.mod_add_mod] at hv2
      have hmeq : (i.1 + s + 1) ≡ (i.1 + s + (s + 1)) [MOD m] := hv2
      have h1s : 1 ≡ s + 1 [MOD m] := Nat.ModEq.add_left_cancel' (i.1 + s) hmeq
      rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : s + 1 < m)] at h1s
      omega
  -- Check `det2 (w₁ - P.v i) (w₂ - P.v i) > 0` (via `Eleven.cyclicPoly_det_triple_pos`!).
  have hdet_pos : 0 < det2 (w₁ - P.v i) (w₂ - P.v i) := by
    have hdet := cyclicPoly_det_triple_pos P i (a := s) (b := s + 1) (by omega) (by omega) (by omega)
    have hj2_eq : (⟨(i.1 + (s + 1)) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j₂ :=
      Fin.ext (by dsimp only [j₂]; rw [add_assoc])
    rwa [hj2_eq] at hdet
  -- Deleting `u₁` leaves `P.v i` with single unit neighbor `{u₂}` and both cables `{w₁, w₂}`,
  -- forcing `u₂ - P.v i ∈ cone(w₁ - P.v i, w₂ - P.v i)`; symmetrically `u₁ - P.v i ∈ cone(...)`!
  have hmem_cone : ∀ u u' : Plane, ({u, u'} : Finset Plane) = unitNeighbors Y (P.v i) → u ≠ u' →
      ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ u' - P.v i = α • (w₁ - P.v i) + β • (w₂ - P.v i) := by
    intro u u' hpair hne
    have hu_in : u ∈ unitNeighbors Y (P.v i) := by rw [← hpair]; simp
    obtain ⟨huY, huv, hdu⟩ := mem_unitNeighbors.1 hu_in
    obtain ⟨hXu, hdiam_eq⟩ := isMinimiser_erase_of_plateau hplat hY huY
    apply mem_cone_of_no_escape_two_cables hdet_pos
    intro w hw hnx hwa hwb
    have htop := h_eq_top_of_strut_cable_cone_escape (by omega) hXu
      (Finset.mem_erase.2 ⟨huv.symm, extremePts_subset Y (P.v_mem i)⟩) hw
      (fun q hq => by
        obtain ⟨hqXu, hqv, hdq⟩ := mem_unitNeighbors.1 hq
        have hqU : q ∈ unitNeighbors Y (P.v i) :=
          mem_unitNeighbors.2 ⟨Finset.mem_of_mem_erase hqXu, hqv, hdq⟩
        rw [← hpair] at hqU
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqU
        have hqu : q ≠ u := Finset.ne_of_mem_erase hqXu
        have hqeq : q = u' := hqU.resolve_left hqu
        subst hqeq
        have : P.v i - q = -(q - P.v i) := by abel
        rwa [this])
      (fun q hq => by
        obtain ⟨hqXu, hqv, hdq⟩ := mem_diamPartners.1 hq
        rw [hdiam_eq] at hdq
        have hqC : q ∈ diamPartners Y (P.v i) :=
          mem_diamPartners.2 ⟨Finset.mem_of_mem_erase hqXu, hqv, hdq⟩
        rw [hstar i] at hqC
        simp only [Finset.mem_insert, Finset.mem_singleton] at hqC
        rcases hqC with rfl | rfl
        · exact hwa
        · exact hwb)
    exact absurd htop (ne_of_lt hh)
  obtain ⟨α₂, β₂, hα₂, hβ₂, heq₂⟩ := hmem_cone u₁ u₂ hu_eq.symm hu12_ne
  obtain ⟨α₁, β₁, hα₁, hβ₁, heq₁⟩ := hmem_cone u₂ u₁ (by rw [Finset.pair_comm]; exact hu_eq.symm) hu12_ne.symm
  have hlt1 : ‖(u₁ - P.v i) - (u₂ - P.v i)‖ < 1 :=
    norm_sub_lt_one_of_mem_narrow_cone (D := D) (by linarith)
      (by rw [← dist_eq_norm, dist_comm, hw₁_dist])
      (by rw [← dist_eq_norm, dist_comm, hw₂_dist])
      (by rw [show (w₁ - P.v i) - (w₂ - P.v i) = w₁ - w₂ by abel, ← dist_eq_norm]; exact hw12_lt)
      (by rw [← dist_eq_norm, dist_comm, hdu₁])
      (by rw [← dist_eq_norm, dist_comm, hdu₂])
      hα₁ hβ₁ hα₂ hβ₂ heq₁ heq₂
  have hsep1 : 1 ≤ dist u₁ u₂ := (isSeparated'_one_iff_dist (Y : Set Plane)).1 hY.1.2 hu₁Y hu₂Y hu12_ne
  rw [show (u₁ - P.v i) - (u₂ - P.v i) = u₁ - u₂ by abel, ← dist_eq_norm] at hlt1
  linarith

/-- Pure-algebraic wedge-angle lower bound: if a vertex `v` of a convex polygon has `3` unit-separated
unit neighbors inside the wedge `0 ≤ det2 e_next (u - v)` and `0 ≤ det2 (u - v) (-e_prev)` (where
`e_prev, e_next` are unit consecutive edge vectors with `0 < det2 e_prev e_next`), then the exterior
turn angle satisfies `1 / 2 ≤ inner ℝ e_prev e_next` (i.e. turn angle `≤ 60°`, internal angle `≥ 120°`). -/
private lemma half_le_inner_edge_of_three_unitNeighbors {v : Plane} {e_prev e_next : Plane}
    (hp : ‖e_prev‖ = 1) (hn : ‖e_next‖ = 1) (hdet : 0 < det2 e_prev e_next)
    {U : Finset Plane} (hUcard : 3 ≤ U.card)
    (hU_unit : ∀ u ∈ U, ‖u - v‖ = 1)
    (hU_sep : (U : Set Plane).Pairwise (fun x y => (1 : ℝ) ≤ dist x y))
    (hU_w1 : ∀ u ∈ U, 0 ≤ det2 e_next (u - v))
    (hU_w2 : ∀ u ∈ U, 0 ≤ det2 (u - v) (-e_prev)) :
    (1 / 2 : ℝ) ≤ inner ℝ e_prev e_next := by
  by_contra hlt
  push Not at hlt
  -- The inward angle bisector `b := e_next + (-e_prev)` splits the internal wedge into TWO sub-wedges,
  -- each of opening angle `< 60°` because `‖b‖ = √(2 - 2 ⟪e_prev, e_next⟫) > 1` so `⟪e_next, b̂⟫ = ‖b‖ / 2 > 1 / 2`!
  set a := e_next
  set c := -e_prev
  have ha_norm : ‖a‖ = 1 := hn
  have hc_norm : ‖c‖ = 1 := by simp [c, hp]
  have hac_det : 0 < det2 a c := by
    dsimp [a, c, det2] at hdet ⊢; linarith
  have hac_in : inner ℝ a c = -inner ℝ e_prev e_next := by
    dsimp [a, c]; rw [inner_neg_right, real_inner_comm]
  set b_raw : Plane := a + c
  have hb_raw_sq : ‖b_raw‖ ^ 2 = 2 - 2 * inner ℝ e_prev e_next := by
    dsimp [b_raw]; rw [norm_add_sq_real, ha_norm, hc_norm, hac_in]; ring
  have hb_raw_gt1 : 1 < ‖b_raw‖ := by
    have : 1 < ‖b_raw‖ ^ 2 := by linarith
    nlinarith only [this, norm_nonneg b_raw]
  set b : Plane := ‖b_raw‖⁻¹ • b_raw
  have hb_norm : ‖b‖ = 1 := by
    dsimp [b]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith)),
      inv_mul_cancel₀ (by linarith)]
  have hab_lt1 : ‖a - b‖ < 1 := by
    have hin : inner ℝ a b = ‖b_raw‖ / 2 := by
      dsimp only [b]
      rw [real_inner_smul_right]
      have hnum : inner ℝ a b_raw = ‖b_raw‖ ^ 2 / 2 := by
        dsimp only [b_raw]
        rw [inner_add_right, real_inner_self_eq_norm_sq, ha_norm, hac_in]
        dsimp only [b_raw] at hb_raw_sq; linarith
      rw [hnum]; field_simp [show ‖b_raw‖ ≠ 0 by linarith]
    have hsq : ‖a - b‖ ^ 2 < 1 := by rw [norm_sub_sq_real, ha_norm, hb_norm, hin]; linarith
    nlinarith only [hsq, norm_nonneg (a - b)]
  have hbc_lt1 : ‖b - c‖ < 1 := by
    have hin : inner ℝ b c = ‖b_raw‖ / 2 := by
      dsimp only [b]
      rw [real_inner_smul_left]
      have hnum : inner ℝ b_raw c = ‖b_raw‖ ^ 2 / 2 := by
        dsimp only [b_raw]
        rw [inner_add_left, real_inner_self_eq_norm_sq, hc_norm, hac_in]
        dsimp only [b_raw] at hb_raw_sq; linarith
      rw [hnum]; field_simp [show ‖b_raw‖ ≠ 0 by linarith]
    have hsq : ‖b - c‖ ^ 2 < 1 := by rw [norm_sub_sq_real, hb_norm, hc_norm, hin]; linarith
    nlinarith only [hsq, norm_nonneg (b - c)]
  -- Partition `U` into `U₁ := {u ∈ U | det2 b (u - v) ≤ 0}` (cone `(a, b)`) and `U₂ := {u ∈ U | 0 < det2 b (u - v)}` (cone `(b, c)`).
  set U₁ : Finset Plane := U.filter (fun u => det2 b (u - v) ≤ 0)
  set U₂ : Finset Plane := U.filter (fun u => 0 < det2 b (u - v))
  have hsum : U₁.card + U₂.card = U.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.2 fun _ _ h1 h2 => by linarith)]
    congr 1; ext u; simp only [Finset.mem_union, Finset.mem_filter]; constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h; rcases le_or_gt (det2 b (u - v)) 0 with hle | hgt
      · exact Or.inl ⟨h, hle⟩
      · exact Or.inr ⟨h, hgt⟩
  have hdet_ab : 0 < det2 a b := by
    dsimp [b, b_raw, det2]
    have : a 0 * (‖b_raw‖⁻¹ * (a 1 + c 1)) - a 1 * (‖b_raw‖⁻¹ * (a 0 + c 0)) =
        ‖b_raw‖⁻¹ * det2 a c := by simp [det2]; ring
    rw [this]; exact mul_pos (inv_pos.2 (by linarith)) hac_det
  have hdet_bc : 0 < det2 b c := by
    dsimp [b, b_raw, det2]
    have : ‖b_raw‖⁻¹ * (a 0 + c 0) * c 1 - ‖b_raw‖⁻¹ * (a 1 + c 1) * c 0 =
        ‖b_raw‖⁻¹ * det2 a c := by simp [det2]; ring
    rw [this]; exact mul_pos (inv_pos.2 (by linarith)) hac_det
  -- By pigeonhole, either `2 ≤ U₁.card` or `2 ≤ U₂.card`; either gives two points in a `< 60°` cone!
  rcases (by omega : 2 ≤ U₁.card ∨ 2 ≤ U₂.card) with h1 | h2
  · obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < U₁.card)
    have hcone : ∀ u ∈ U₁, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ u - v = α • a + β • b := by
      intro u hu
      rcases Finset.mem_filter.1 hu with ⟨huU, hdb⟩
      set α := det2 (u - v) b / det2 a b
      set β := det2 a (u - v) / det2 a b
      refine ⟨α, β, div_nonneg (by dsimp [det2] at hdb ⊢; linarith) hdet_ab.le,
        div_nonneg (hU_w1 u huU) hdet_ab.le, plane_cramer (ne_of_gt hdet_ab)⟩
    obtain ⟨α₁, β₁, hα₁, hβ₁, heq₁⟩ := hcone u₁ hu₁
    obtain ⟨α₂, β₂, hα₂, hβ₂, heq₂⟩ := hcone u₂ hu₂
    have hlt1 := norm_sub_lt_one_of_mem_narrow_cone zero_lt_one ha_norm hb_norm hab_lt1
      (hU_unit u₁ (Finset.mem_filter.1 hu₁).1) (hU_unit u₂ (Finset.mem_filter.1 hu₂).1)
      hα₁ hβ₁ hα₂ hβ₂ heq₁ heq₂
    have hsep1 := hU_sep (Finset.mem_filter.1 hu₁).1 (Finset.mem_filter.1 hu₂).1 hne
    rw [show (u₁ - v) - (u₂ - v) = u₁ - u₂ by abel, ← dist_eq_norm] at hlt1
    linarith
  · obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < U₂.card)
    have hcone : ∀ u ∈ U₂, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ u - v = α • b + β • c := by
      intro u hu
      rcases Finset.mem_filter.1 hu with ⟨huU, hdb⟩
      set α := det2 (u - v) c / det2 b c
      set β := det2 b (u - v) / det2 b c
      refine ⟨α, β, div_nonneg (hU_w2 u huU) hdet_bc.le, div_nonneg hdb.le hdet_bc.le,
        plane_cramer (ne_of_gt hdet_bc)⟩
    obtain ⟨α₁, β₁, hα₁, hβ₁, heq₁⟩ := hcone u₁ hu₁
    obtain ⟨α₂, β₂, hα₂, hβ₂, heq₂⟩ := hcone u₂ hu₂
    have hlt1 := norm_sub_lt_one_of_mem_narrow_cone zero_lt_one hb_norm hc_norm hbc_lt1
      (hU_unit u₁ (Finset.mem_filter.1 hu₁).1) (hU_unit u₂ (Finset.mem_filter.1 hu₂).1)
      hα₁ hβ₁ hα₂ hβ₂ heq₁ heq₂
    have hsep1 := hU_sep (Finset.mem_filter.1 hu₁).1 (Finset.mem_filter.1 hu₂).1 hne
    rw [show (u₁ - v) - (u₂ - v) = u₁ - u₂ by abel, ← dist_eq_norm] at hlt1
    linarith

/-- **Plateau Claim (c), Part 2 (`7 ≤ |extremePts Y|`, `∀ n ≥ 4`):**
Eliminates `m = 5` via the 5-vertex turning-angle sum (`∑ θ_i ≤ 5 * (π / 3) < 2π`), leaving
only odd `m ≥ 7`. -/
theorem seven_le_card_extremePts_of_plateau {n : ℕ} (hn : 4 ≤ n)
    (hplat : minDiam n = minDiam (n + 1)) (hh : h n < ⊤)
    {Y : Finset Plane} (hY : IsMinimiser (n + 1) Y) :
    7 ≤ (extremePts Y).card := by
  obtain ⟨hm_ge5, hu3⟩ := unitNeighbor_card_eq_three_of_plateau_extreme hn hplat hh hY
  obtain ⟨hodd, _⟩ := diamPartner_card_eq_two_and_odd_of_plateau hn hplat hh hY
  by_contra hlt7
  have hm5 : (extremePts Y).card = 5 := by
    rcases hodd with ⟨k, hk⟩; omega
  obtain ⟨P⟩ := exists_cyclicPoly (by omega : 3 ≤ 5) hm5
    (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
  -- Unit edge vectors `e i` along `P.v (next i) - P.v i` for `i : Fin 5`.
  let nxt : Fin 5 → Fin 5 := cyclicNext (by omega : 0 < 5)
  have hlen_pos : ∀ i : Fin 5, 0 < dist (P.v i) (P.v (nxt i)) := fun i => by
    apply dist_pos.2; intro heq
    have h1 := congrArg Fin.val (P.v_inj heq)
    fin_cases i <;> simp [nxt, cyclicNext] at h1
  let e : Fin 5 → Plane := fun i =>
    (dist (P.v i) (P.v (nxt i)))⁻¹ • (P.v (nxt i) - P.v i)
  have he_norm : ∀ i : Fin 5, ‖e i‖ = 1 := fun i => by
    dsimp only [e]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hlen_pos i)),
      ← dist_eq_norm, dist_comm (P.v (nxt i)) (P.v i), inv_mul_cancel₀ (hlen_pos i).ne']
  have hdet_pos : ∀ i : Fin 5, 0 < det2 (e i) (e (nxt i)) := fun i => by
    have hd := P.det_edge_pos i
    have hmul : det2 (e i) (e (nxt i)) =
        (dist (P.v i) (P.v (nxt i)))⁻¹ * (dist (P.v (nxt i)) (P.v (nxt (nxt i))))⁻¹ *
        det2 (P.v (nxt i) - P.v i) (P.v (nxt (nxt i)) - P.v (nxt i)) := by
      dsimp only [e, det2, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hmul]
    exact mul_pos (mul_pos (inv_pos.2 (hlen_pos i)) (inv_pos.2 (hlen_pos (nxt i)))) hd
  have hinner_ge : ∀ i : Fin 5, (1 / 2 : ℝ) ≤ inner ℝ (e i) (e (nxt i)) := fun i => by
    apply half_le_inner_edge_of_three_unitNeighbors (he_norm i) (he_norm (nxt i)) (hdet_pos i)
      (U := unitNeighbors Y (P.v (nxt i)))
      (by rw [hu3 (P.v (nxt i)) (P.v_mem (nxt i))])
      (fun u hu => by rw [← dist_eq_norm, dist_comm, (mem_unitNeighbors.1 hu).2.2])
      ((isSeparated'_one_iff_dist (Y : Set Plane)).1 hY.1.2 |>.mono fun x hx => (mem_unitNeighbors.1 hx).1)
    · intro u hu
      have hu_hull : u ∈ convexHull ℝ ((extremePts Y : Finset Plane) : Set Plane) := by
        rw [← convexHull_extremePts Y]; exact subset_convexHull ℝ _ (mem_unitNeighbors.1 hu).1
      have hsup := P.support_nonneg (nxt i) u hu_hull
      have hmul : det2 (e (nxt i)) (u - P.v (nxt i)) =
          (dist (P.v (nxt i)) (P.v (nxt (nxt i))))⁻¹ *
          det2 (P.v (nxt (nxt i)) - P.v (nxt i)) (u - P.v (nxt i)) := by
        dsimp only [e, det2, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hmul]; exact mul_nonneg (inv_nonneg.2 (hlen_pos (nxt i)).le) hsup
    · intro u hu
      have hu_hull : u ∈ convexHull ℝ ((extremePts Y : Finset Plane) : Set Plane) := by
        rw [← convexHull_extremePts Y]; exact subset_convexHull ℝ _ (mem_unitNeighbors.1 hu).1
      have hsup := P.support_nonneg i u hu_hull
      have hshift : det2 (P.v (nxt i) - P.v i) (u - P.v i) =
          det2 (P.v (nxt i) - P.v i) (u - P.v (nxt i)) := by
        simp [det2]; ring
      rw [hshift] at hsup
      have hmul : det2 (u - P.v (nxt i)) (-e i) =
          (dist (P.v i) (P.v (nxt i)))⁻¹ * det2 (P.v (nxt i) - P.v i) (u - P.v (nxt i)) := by
        dsimp only [e, det2, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hmul]; exact mul_nonneg (inv_nonneg.2 (hlen_pos i).le) hsup
  -- For each `i : Fin 5`, let `θ i := Real.arccos (inner ℝ (e i) (e (nxt i))) ∈ (0, π / 3]`.
  let θ : Fin 5 → ℝ := fun i => Real.arccos (inner ℝ (e i) (e (nxt i)))
  have hθ_pos : ∀ i : Fin 5, 0 < θ i := fun i => by
    have hlt1 : inner ℝ (e i) (e (nxt i)) < 1 := by
      have hsq : inner ℝ (e i) (e (nxt i)) ^ 2 + det2 (e i) (e (nxt i)) ^ 2 = 1 := by
        have h1 : ‖e i‖ ^ 2 = 1 := by rw [he_norm i, one_pow]
        have h2 : ‖e (nxt i)‖ ^ 2 = 1 := by rw [he_norm (nxt i), one_pow]
        rw [norm_sq_plane] at h1 h2
        rw [inner_plane_eq]; simp only [det2]
        nlinarith only [h1, h2]
      have hdpos := hdet_pos i
      nlinarith only [hsq, hdpos]
    dsimp only [θ]
    rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos (by linarith [hinner_ge i]) hlt1 le_rfl
  have hθ_le : ∀ i : Fin 5, θ i ≤ Real.pi / 3 := fun i => by
    dsimp only [θ]
    rw [← Real.arccos_cos (by positivity : (0 : ℝ) ≤ Real.pi / 3) (by linarith [Real.pi_pos]),
      Real.cos_pi_div_three]
    exact Real.arccos_le_arccos (hinner_ge i)
  have hrot_step : ∀ i : Fin 5, rot2 (θ i) (e i) = e (nxt i) := fun i => by
    have hcos : Real.cos (θ i) = inner ℝ (e i) (e (nxt i)) :=
      Real.cos_arccos (by linarith [hinner_ge i]) (by
        have hcs := real_inner_le_norm (e i) (e (nxt i)); rw [he_norm, he_norm] at hcs; linarith)
    have hsin : Real.sin (θ i) = det2 (e i) (e (nxt i)) := by
      have hsq : Real.sin (θ i) ^ 2 = det2 (e i) (e (nxt i)) ^ 2 := by
        have h1 := Real.sin_sq_add_cos_sq (θ i)
        have h2 : inner ℝ (e i) (e (nxt i)) ^ 2 + det2 (e i) (e (nxt i)) ^ 2 = 1 := by
          have hn1 : ‖e i‖ ^ 2 = 1 := by rw [he_norm i, one_pow]
          have hn2 : ‖e (nxt i)‖ ^ 2 = 1 := by rw [he_norm (nxt i), one_pow]
          rw [norm_sq_plane] at hn1 hn2; rw [inner_plane_eq]; simp only [det2]
          nlinarith only [hn1, hn2]
        rw [hcos] at h1; linarith
      have hsin_nn : 0 ≤ Real.sin (θ i) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _)
      have hd_pos := hdet_pos i
      nlinarith only [hsq, hsin_nn, hd_pos]
    have hn1 : e i 0 ^ 2 + e i 1 ^ 2 = 1 := by
      have h1 : ‖e i‖ ^ 2 = 1 := by rw [he_norm i, one_pow]
      rwa [norm_sq_plane] at h1
    ext k; fin_cases k
    · change (rot2 (θ i) (e i)) 0 = (e (nxt i)) 0
      simp only [rot2, Matrix.cons_val_zero, hcos, hsin, inner_plane_eq, det2]
      linear_combination (e (nxt i) 0) * hn1
    · change (rot2 (θ i) (e i)) 1 = (e (nxt i)) 1
      simp only [rot2, Matrix.cons_val_one, Matrix.cons_val_zero, hcos, hsin, inner_plane_eq, det2]
      linear_combination (e (nxt i) 1) * hn1
  -- Composing the 5 rotations returns `e 0` to `e 0`, so `rot2 (∑ θ) (e 0) = e 0`!
  set Θ : ℝ := θ 0 + θ 1 + θ 2 + θ 3 + θ 4
  have hrot_full : rot2 Θ (e 0) = e 0 := by
    have h01 : rot2 (θ 0) (e 0) = e 1 := hrot_step 0
    have h12 : rot2 (θ 1) (e 1) = e 2 := hrot_step 1
    have h23 : rot2 (θ 2) (e 2) = e 3 := hrot_step 2
    have h34 : rot2 (θ 3) (e 3) = e 4 := hrot_step 3
    have h40 : rot2 (θ 4) (e 4) = e 0 := hrot_step 4
    have hrew : Θ = θ 4 + (θ 3 + (θ 2 + (θ 1 + θ 0))) := by dsimp [Θ]; ring
    rw [hrew, rot2_add, rot2_add, rot2_add, rot2_add, h01, h12, h23, h34, h40]
  -- Hence `cos Θ = 1`, contradicting `0 < Θ ≤ 5 * π / 3 < 2 * π`!
  have hcos_one : Real.cos Θ = 1 := by
    have hdot := congrArg (fun z : Plane => inner ℝ (e 0) z) hrot_full
    rw [real_inner_self_eq_norm_sq, he_norm 0, one_pow] at hdot
    have h1 : inner ℝ (e 0) (rot2 Θ (e 0)) = Real.cos Θ * (e 0 0 ^ 2 + e 0 1 ^ 2) := by
      rw [inner_plane_eq]; simp only [rot2, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hn0 : e 0 0 ^ 2 + e 0 1 ^ 2 = 1 := by
      have : ‖e 0‖ ^ 2 = 1 := by rw [he_norm 0, one_pow]
      rwa [norm_sq_plane] at this
    rw [h1, hn0, mul_one] at hdot
    exact hdot
  have hΘ_pos : 0 < Θ := by
    dsimp [Θ]; linarith [hθ_pos 0, hθ_pos 1, hθ_pos 2, hθ_pos 3, hθ_pos 4]
  have hΘ_lt : Θ < 2 * Real.pi := by
    have hpi := Real.pi_pos
    dsimp [Θ]; linarith [hθ_le 0, hθ_le 1, hθ_le 2, hθ_le 3, hθ_le 4]
  rcases le_or_gt Θ Real.pi with hle | hgt
  · have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hle hΘ_pos
    rw [Real.cos_zero] at hlt; linarith
  · have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith : 2 * Real.pi - Θ ≤ Real.pi)
      (by linarith : 0 < 2 * Real.pi - Θ)
    rw [Real.cos_zero, Real.cos_two_pi_sub] at hlt; linarith

/-! ### 4. Interior Nonemptiness, Robust Positive Span, `5 ≤ u_deg(I) ≤ 6`, & Odd Degree-5 Parity (`(d)`) -/

/-- Handshake lemma on the unit-distance graph of `Y`: `∑_{p ∈ Y} u_deg(p)` is always even. -/
private lemma even_sum_unitNeighbor_card (Y : Finset Plane) :
    Even (∑ p ∈ Y, (unitNeighbors Y p).card) := by
  classical
  set E : Finset (Sym2 Plane) :=
    ((Y ×ˢ Y).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 = 1)).image (fun e => s(e.1, e.2))
  -- Count ordered unit pairs `(p, q)`: equals `∑ p ∈ Y, (unitNeighbors Y p).card` AND `2 * E.card`!
  set Ord : Finset (Plane × Plane) := (Y ×ˢ Y).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 = 1)
  have hsum_eq : ∑ p ∈ Y, (unitNeighbors Y p).card = Ord.card := by
    have h1 : ∑ p ∈ Y, (unitNeighbors Y p).card =
        ∑ p ∈ Y, ((unitNeighbors Y p).image (fun q => (p, q))).card :=
      Finset.sum_congr rfl fun p _ =>
        (Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)).symm
    rw [h1, ← Finset.card_biUnion]
    · congr 1; ext ⟨p, q⟩
      simp only [Ord, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
        mem_unitNeighbors]
      constructor
      · rintro ⟨a, ha, b, ⟨hb, hba, hd⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨ha, hb⟩, hba.symm, hd⟩
      · rintro ⟨⟨hp, hq⟩, hpq, hd⟩
        exact ⟨p, hp, q, ⟨hq, hpq.symm, hd⟩, rfl⟩
    · intro p₁ _ p₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.1 he1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.1 he2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  -- Fiber over `s(p, q)` has size exactly `2` for every `e ∈ E`!
  have hfib2 : Ord.card = 2 * E.card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun e : Plane × Plane => s(e.1, e.2))
      (t := E) (fun e he => Finset.mem_image_of_mem _ he)]
    have hcard_fib : ∀ e ∈ E, (Ord.filter (fun x => s(x.1, x.2) = e)).card = 2 := by
      intro e he
      rcases Finset.mem_image.1 he with ⟨⟨a, b⟩, hab, rfl⟩
      rcases Finset.mem_filter.1 hab with ⟨hprod, hne, hd⟩
      rcases Finset.mem_product.1 hprod with ⟨ha, hb⟩
      have hba : (b, a) ∈ Ord :=
        Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hb, ha⟩, hne.symm, by rwa [dist_comm]⟩
      have hfilt : Ord.filter (fun x => s(x.1, x.2) = s(a, b)) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff, Prod.mk.injEq]
        constructor
        · rintro ⟨_, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨hab, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨hba, Or.inr ⟨rfl, rfl⟩⟩
      rw [hfilt, Finset.card_pair]
      intro h; exact hne (Prod.mk.inj h).1
    rw [Finset.sum_congr rfl hcard_fib, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum_eq, hfib2]
  exact ⟨E.card, by ring⟩

/-- **Plateau Claim (d), Part 1 (`I ≠ ∅`, `∀ n ≥ 4`):**
Every plateau `(n + 1)`-minimiser with `h n < ⊤` has at least one strictly interior point. -/
theorem interior_nonempty_of_plateau {n : ℕ} (hn : 4 ≤ n)
    (hplat : minDiam n = minDiam (n + 1)) (hh : h n < ⊤)
    {Y : Finset Plane} (hY : IsMinimiser (n + 1) Y) :
    (Y \ extremePts Y).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
  have hY_eq : Y = extremePts Y := Finset.Subset.antisymm hemp (extremePts_subset Y)
  have hev := even_sum_unitNeighbor_card Y
  obtain ⟨_, hu3⟩ := unitNeighbor_card_eq_three_of_plateau_extreme hn hplat hh hY
  obtain ⟨hodd, _⟩ := diamPartner_card_eq_two_and_odd_of_plateau hn hplat hh hY
  have hsum : ∑ p ∈ Y, (unitNeighbors Y p).card = 3 * (extremePts Y).card := by
    calc ∑ p ∈ Y, (unitNeighbors Y p).card
        = ∑ _ ∈ Y, 3 := Finset.sum_congr rfl fun p hp => hu3 p (hY_eq ▸ hp)
      _ = 3 * Y.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ = 3 * (extremePts Y).card := congrArg (3 * ·) (congrArg Finset.card hY_eq)
  rw [hsum] at hev
  rcases hodd with ⟨k, hk⟩
  rcases hev with ⟨t, ht⟩
  omega

/-- **Plateau Claim (d), Part 2 — Robust Interior Positive Span (`∀ n ≥ 4`):**
Every interior point `z ∈ Y \ extremePts Y` remains strictly inside `interior (convexHull ℝ (Y.erase q))`
after deleting ANY `q ∈ Y \ {z}`, and its remaining unit neighbors strictly positively span `ℝ²`
(no closed half-plane escape in any direction `w ≠ 0`). -/
theorem robust_positive_span_of_plateau_interior {n : ℕ} (hn : 4 ≤ n)
    (hplat : minDiam n = minDiam (n + 1)) (hh : h n < ⊤)
    {Y : Finset Plane} (hY : IsMinimiser (n + 1) Y)
    {z : Plane} (hz : z ∈ Y \ extremePts Y) {q : Plane} (hqY : q ∈ Y) (hqz : q ≠ z) :
    z ∈ interior (convexHull ℝ ((Y.erase q : Finset Plane) : Set Plane)) ∧
      ∀ w : Plane, w ≠ 0 → ∃ u ∈ (unitNeighbors Y z).erase q, inner ℝ (z - u) w < 0 := by
  have hzY : z ∈ Y := (Finset.mem_sdiff.1 hz).1
  have hz_notE : z ∉ extremePts Y := (Finset.mem_sdiff.1 hz).2
  obtain ⟨hXq, hdiam_eq⟩ := isMinimiser_erase_of_plateau hplat hY hqY
  have hzXq : z ∈ Y.erase q := Finset.mem_erase.2 ⟨hqz.symm, hzY⟩
  have hz_int_Xq : z ∈ interior (convexHull ℝ ((Y.erase q : Finset Plane) : Set Plane)) := by
    by_contra hnot
    have hz_fr : z ∈ frontier (convexHull ℝ ((Y.erase q : Finset Plane) : Set Plane)) :=
      not_not.1 ((mem_interior_convexHull_iff_not_mem_frontier hzXq).not.1 hnot)
    have hncol := not_collinear_of_isMinimiser hn hXq
    obtain ⟨p, hpXq, hdp⟩ := exists_diam_partner_of_frontier (by omega) hh hXq hncol hzXq hz_fr
    rw [hdiam_eq] at hdp
    exact hz_notE (mem_extremePts_of_diamPartner_nonempty hzY (Finset.mem_of_mem_erase hpXq) hdp)
  refine ⟨hz_int_Xq, fun w hw => ?_⟩
  obtain ⟨u, huXq, hlt⟩ := no_closed_halfplane_escape_of_interior (by omega) hh hXq hzXq hz_int_Xq w hw
  obtain ⟨hu_er, huz, hdu⟩ := mem_unitNeighbors.1 huXq
  exact ⟨u, Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hu_er,
    mem_unitNeighbors.2 ⟨Finset.mem_of_mem_erase hu_er, huz, hdu⟩⟩, hlt⟩

/-- **Plateau Claim (d), Part 3 (`5 ≤ u_deg(z) ≤ 6` for every interior `z`, `∀ n ≥ 4`):**
Pure half-plane pigeonhole proof (zero trigonometry, zero cyclic sorting) from robust positive span. -/
theorem five_le_unitNeighbor_card_of_plateau_interior {n : ℕ} (hn : 4 ≤ n)
    (hplat : minDiam n = minDiam (n + 1)) (hh : h n < ⊤)
    {Y : Finset Plane} (hY : IsMinimiser (n + 1) Y)
    {z : Plane} (hz : z ∈ Y \ extremePts Y) :
    5 ≤ (unitNeighbors Y z).card ∧ (unitNeighbors Y z).card ≤ 6 := by
  refine ⟨?_, unitNeighbor_card_le_six hY.1.2⟩
  by_contra hlt5
  have hle4 : (unitNeighbors Y z).card ≤ 4 := by omega
  have hzY : z ∈ Y := (Finset.mem_sdiff.1 hz).1
  have hz_notE : z ∉ extremePts Y := (Finset.mem_sdiff.1 hz).2
  -- First pick any `q₀ ∈ Y \ {z}` to ensure `unitNeighbors Y z` is nonempty (`card ≥ 3`).
  have hU_ne : (unitNeighbors Y z).Nonempty := by
    have hne : (Y.erase z).Nonempty := Finset.card_pos.1 (by rw [Finset.card_erase_of_mem hzY, hY.1.1]; omega)
    obtain ⟨q₀, hq₀⟩ := hne
    obtain ⟨_, hspan⟩ := robust_positive_span_of_plateau_interior hn hplat hh hY hz
      (Finset.mem_of_mem_erase hq₀) (Finset.ne_of_mem_erase hq₀)
    obtain ⟨u, hu, _⟩ := hspan !₂[1, 0] (by intro h; have := congrArg (fun v : Plane => v 0) h; simp at this)
    exact ⟨u, Finset.mem_of_mem_erase hu⟩
  obtain ⟨u₀, hu₀⟩ := hU_ne
  set R : Finset Plane := (unitNeighbors Y z).erase u₀
  have hR_le3 : R.card ≤ 3 := by rw [Finset.card_erase_of_mem hu₀]; omega
  set w₀ : Plane := !₂[-(u₀ - z) 1, (u₀ - z) 0]
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    have hnorm : ‖w₀‖ = 1 := by
      have hsq : ‖w₀‖ ^ 2 = ‖u₀ - z‖ ^ 2 := by rw [norm_sq_plane, norm_sq_plane]; simp [w₀]; ring
      have h1 : ‖u₀ - z‖ = 1 := by rw [← dist_eq_norm, dist_comm, (mem_unitNeighbors.1 hu₀).2.2]
      nlinarith only [hsq, h1, norm_nonneg w₀]
    rw [h0, norm_zero] at hnorm; linarith
  have hw₀_u0 : inner ℝ (z - u₀) w₀ = 0 := by
    rw [show z - u₀ = -(u₀ - z) by abel, inner_neg_left, inner_plane_eq]; simp [w₀]; ring
  set Rneg : Finset Plane := R.filter (fun u => inner ℝ (z - u) w₀ < 0)
  set Rpos : Finset Plane := R.filter (fun u => 0 < inner ℝ (z - u) w₀)
  have hdisj : Disjoint Rneg Rpos := Finset.disjoint_filter.2 fun _ _ h1 h2 => by linarith
  have hsum_le : Rneg.card + Rpos.card ≤ 3 := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ R) (Finset.filter_subset _ R))).trans hR_le3
  -- At least one of `Rneg` or `Rpos` has cardinality `≤ 1`!
  have hkill_dir : ∀ w : Plane, w ≠ 0 → inner ℝ (z - u₀) w = 0 →
      (R.filter (fun u => inner ℝ (z - u) w < 0)).card ≤ 1 → False := by
    intro w hw hwu0 hle1
    set Bad : Finset Plane := R.filter (fun u => inner ℝ (z - u) w < 0)
    have hex_q : ∃ q ∈ Y, q ≠ z ∧ ∀ u ∈ Bad, u = q := by
      by_cases hneB : Bad.Nonempty
      · obtain ⟨q, hqB⟩ := hneB
        have hqU : q ∈ unitNeighbors Y z := Finset.mem_of_mem_erase (Finset.mem_filter.1 hqB).1
        obtain ⟨hqY, hqz, _⟩ := mem_unitNeighbors.1 hqU
        refine ⟨q, hqY, hqz, fun u huB => ?_⟩
        by_contra huq
        have h2 : 2 ≤ ({q, u} : Finset Plane).card := by rw [Finset.card_pair (Ne.symm huq)]
        have hsub : ({q, u} : Finset Plane) ⊆ Bad := fun x hx => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have := (Finset.card_le_card hsub).trans hle1
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hneB
        obtain ⟨hu₀Y, hu₀z, _⟩ := mem_unitNeighbors.1 hu₀
        exact ⟨u₀, hu₀Y, hu₀z, fun u huB => by simp [hneB] at huB⟩
    obtain ⟨q, hqY, hqz, hkillB⟩ := hex_q
    obtain ⟨_, hspan⟩ := robust_positive_span_of_plateau_interior hn hplat hh hY hz hqY hqz
    obtain ⟨u, hu_er, hlt⟩ := hspan w hw
    have huq : u ≠ q := Finset.ne_of_mem_erase hu_er
    have huU : u ∈ unitNeighbors Y z := Finset.mem_of_mem_erase hu_er
    by_cases hu_u0 : u = u₀
    · rw [hu_u0, hwu0] at hlt; linarith
    · have huB : u ∈ Bad := Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hu_u0, huU⟩, hlt⟩
      exact huq (hkillB u huB)
  rcases (by omega : Rneg.card ≤ 1 ∨ Rpos.card ≤ 1) with hneg1 | hpos1
  · exact hkill_dir w₀ hw₀_ne hw₀_u0 hneg1
  · refine hkill_dir (-w₀) (neg_ne_zero.2 hw₀_ne) (by rw [inner_neg_right, hw₀_u0, neg_zero]) ?_
    have heq : R.filter (fun u => inner ℝ (z - u) (-w₀) < 0) = Rpos := by
      ext u; simp only [Rpos, Finset.mem_filter, inner_neg_right, neg_lt_zero]
    rw [heq]; exact hpos1

/-- **Plateau Claim (d), Part 4 — Odd Number of Degree-5 Interior Vertices (`∀ n ≥ 4`):**
The number of interior points of `Y` having unit-distance degree `5` is **odd** (hence `≥ 1`). -/
theorem odd_card_deg_five_interior_of_plateau {n : ℕ} (hn : 4 ≤ n)
    (hplat : minDiam n = minDiam (n + 1)) (hh : h n < ⊤)
    {Y : Finset Plane} (hY : IsMinimiser (n + 1) Y) :
    Odd ((Y \ extremePts Y).filter (fun z => (unitNeighbors Y z).card = 5)).card := by
  classical
  set E := extremePts Y
  set I := Y \ E
  set I₅ := I.filter (fun z => (unitNeighbors Y z).card = 5)
  set I₆ := I.filter (fun z => (unitNeighbors Y z).card = 6)
  obtain ⟨_, hu3⟩ := unitNeighbor_card_eq_three_of_plateau_extreme hn hplat hh hY
  obtain ⟨hoddE, _⟩ := diamPartner_card_eq_two_and_odd_of_plateau hn hplat hh hY
  have hev := even_sum_unitNeighbor_card Y
  have hY_split : Y = E ∪ I := (Finset.union_sdiff_of_subset (extremePts_subset Y)).symm
  have hEI_disj : Disjoint E I := Finset.disjoint_sdiff
  have hI_split : I = I₅ ∪ I₆ := by
    ext z; simp only [I₅, I₆, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hz
      obtain ⟨h5, h6⟩ := five_le_unitNeighbor_card_of_plateau_interior hn hplat hh hY hz
      rcases (by omega : (unitNeighbors Y z).card = 5 ∨ (unitNeighbors Y z).card = 6) with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
  have h56_disj : Disjoint I₅ I₆ := Finset.disjoint_filter.2 fun _ _ h5 h6 => by omega
  have hsum_eq : ∑ p ∈ Y, (unitNeighbors Y p).card = 3 * E.card + 5 * I₅.card + 6 * I₆.card := by
    have hsplit1 : ∑ p ∈ Y, (unitNeighbors Y p).card =
        (∑ p ∈ E, (unitNeighbors Y p).card) + ∑ p ∈ I, (unitNeighbors Y p).card := by
      rw [← Finset.sum_union hEI_disj, ← hY_split]
    have hsplit2 : ∑ p ∈ I, (unitNeighbors Y p).card =
        (∑ p ∈ I₅, (unitNeighbors Y p).card) + ∑ p ∈ I₆, (unitNeighbors Y p).card := by
      rw [← Finset.sum_union h56_disj, ← hI_split]
    have hE : ∑ p ∈ E, (unitNeighbors Y p).card = 3 * E.card := by
      rw [Finset.sum_congr rfl fun p hp => hu3 p hp, Finset.sum_const, smul_eq_mul, mul_comm]
    have h5 : ∑ p ∈ I₅, (unitNeighbors Y p).card = 5 * I₅.card := by
      rw [Finset.sum_congr rfl fun p hp => (Finset.mem_filter.1 hp).2,
        Finset.sum_const, smul_eq_mul, mul_comm]
    have h6 : ∑ p ∈ I₆, (unitNeighbors Y p).card = 6 * I₆.card := by
      rw [Finset.sum_congr rfl fun p hp => (Finset.mem_filter.1 hp).2,
        Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  rw [hsum_eq] at hev
  rcases hoddE with ⟨k, hk⟩
  change E.card = 2 * k + 1 at hk
  rcases hev with ⟨t, ht⟩
  refine ⟨(I₅.card - 1) / 2, ?_⟩
  omega

/-! ### 5. No `m`-Fold Rotational Symmetry (`not_rotational_sym_of_plateau`) -/

/-- Iterate of `rotAroundEquiv c θ` rotates by `k * θ`. -/
private lemma rot_orbit_mem {Y : Finset Plane} {c : Plane} {m : ℕ}
    (hsym : HasRotationalSym Y c m) {p : Plane} (hp : p ∈ Y) :
    ∀ k : ℕ, c + rot2 ((k : ℝ) * (2 * Real.pi / (m : ℝ))) (p - c) ∈ Y := by
  intro k
  induction k with
  | zero => simp [rot2_zero, hp]
  | succ k ih =>
    have hnext := hsym _ ih
    have hrew : ((k + 1 : ℕ) : ℝ) * (2 * Real.pi / (m : ℝ)) =
        2 * Real.pi / (m : ℝ) + (k : ℝ) * (2 * Real.pi / (m : ℝ)) := by push_cast; ring
    rw [hrew, rot2_add]
    simpa only [add_sub_cancel_left] using hnext

/-- Chord length between a point `z` and its rotation by `θ` around `c` is `2 * dist z c * |sin (θ/2)|`. -/
private lemma dist_self_rot2 (c z : Plane) (θ : ℝ) :
    dist z (c + rot2 θ (z - c)) = 2 * dist z c * |Real.sin (θ / 2)| := by
  have hsq : dist z (c + rot2 θ (z - c)) ^ 2 = (2 * dist z c * |Real.sin (θ / 2)|) ^ 2 := by
    have hsub : z - (c + rot2 θ (z - c)) = (z - c) - rot2 θ (z - c) := by abel
    rw [dist_eq_norm, dist_eq_norm, hsub, norm_sub_sq_real, rot2_norm]
    have hdot : inner ℝ (z - c) (rot2 θ (z - c)) = Real.cos θ * ‖z - c‖ ^ 2 := by
      rw [inner_plane_eq, norm_sq_plane]
      simp only [rot2, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [hdot, mul_pow, mul_pow, sq_abs]
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at this
      linarith
    rw [hcos]; ring
  have hrhs_nn : 0 ≤ 2 * dist z c * |Real.sin (θ / 2)| := by positivity
  nlinarith only [hsq, dist_nonneg (x := z) (y := c + rot2 θ (z - c)), hrhs_nn]

/-- **No `m`-Fold Rotational Symmetry on a Plateau (`∀ n ≥ 4`):**
No plateau `(n + 1)`-minimiser `Y` with `h n < ⊤` can be invariant under rotation by `2π / m`
(`m = (extremePts Y).card`) around ANY center `c : Plane`. -/
theorem not_rotational_sym_of_plateau {n : ℕ} (hn : 4 ≤ n)
    (hplat : minDiam n = minDiam (n + 1)) (hh : h n < ⊤)
    {Y : Finset Plane} (hY : IsMinimiser (n + 1) Y) (c : Plane) :
    ¬ HasRotationalSym Y c (extremePts Y).card := by
  classical
  intro hsym
  set m := (extremePts Y).card
  have hm7 : 7 ≤ m := seven_le_card_extremePts_of_plateau hn hplat hh hY
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  set θ : ℝ := 2 * Real.pi / (m : ℝ)
  have hθ_pos : 0 < θ := div_pos (by linarith [Real.pi_pos]) hm_pos
  -- Step 1: Every `p ≠ c` has an orbit of size `m` under `k ↦ c + rot2 (k * θ) (p - c)` (`k : Fin m`).
  have horbit_inj : ∀ p : Plane, p ≠ c →
      Function.Injective (fun k : Fin m => c + rot2 ((k.1 : ℝ) * θ) (p - c)) := by
    intro p hpc
    have hstep : ∀ a b : Fin m, a.1 < b.1 →
        c + rot2 ((a.1 : ℝ) * θ) (p - c) = c + rot2 ((b.1 : ℝ) * θ) (p - c) → False := by
      intro a b hlt heq
      have hdiff_eq : c + rot2 (((b.1 - a.1 : ℕ) : ℝ) * θ) (p - c) = p := by
        have h1 : rot2 ((a.1 : ℝ) * θ) (p - c) = rot2 ((b.1 : ℝ) * θ) (p - c) := by
          have := congrArg (fun z : Plane => z - c) heq
          simpa only [add_sub_cancel_left] using this
        have h2 := congrArg (rot2 (-((a.1 : ℝ) * θ))) h1
        rw [← rot2_add, neg_add_cancel, rot2_zero, ← rot2_add] at h2
        have hangle : -((a.1 : ℝ) * θ) + (b.1 : ℝ) * θ = ((b.1 - a.1 : ℕ) : ℝ) * θ := by
          rw [Nat.cast_sub hlt.le]; ring
        rw [hangle] at h2
        rw [← h2]; abel
      have hd0 : dist p (c + rot2 (((b.1 - a.1 : ℕ) : ℝ) * θ) (p - c)) = 0 := by
        rw [hdiff_eq, dist_self]
      rw [dist_self_rot2] at hd0
      have hdp : 0 < dist p c := dist_pos.2 hpc
      have hsin_pos : 0 < Real.sin (((b.1 - a.1 : ℕ) : ℝ) * θ / 2) := by
        apply Real.sin_pos_of_pos_of_lt_pi
        · have : (0 : ℝ) < ((b.1 - a.1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < b.1 - a.1)
          positivity
        · have hltm : ((b.1 - a.1 : ℕ) : ℝ) < (m : ℝ) := by
            have := b.2; exact_mod_cast (by omega : b.1 - a.1 < m)
          dsimp only [θ]
          have hrew : ((b.1 - a.1 : ℕ) : ℝ) * (2 * Real.pi / (m : ℝ)) / 2 =
              (((b.1 - a.1 : ℕ) : ℝ) / (m : ℝ)) * Real.pi := by ring
          rw [hrew]
          have hdiv : ((b.1 - a.1 : ℕ) : ℝ) / (m : ℝ) < 1 := (div_lt_one hm_pos).2 hltm
          nlinarith only [hdiv, Real.pi_pos]
      rw [abs_of_pos hsin_pos] at hd0
      nlinarith only [hd0, hdp, hsin_pos]
    intro k₁ k₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact hstep k₁ k₂ hlt heq
    · exact hstep k₂ k₁ hlt heq.symm
  -- Step 2: `c ∉ Y` (otherwise any unit neighbor of `c` has `m ≥ 7` distinct rotated copies in `unitNeighbors Y c`,
  -- contradicting `unitNeighbor_card_le_six`!).
  have hc_notY : c ∉ Y := by
    intro hcY
    -- Since `c ∈ Y`, `c` has at least one unit neighbor `q` (via `3` if extreme, `≥ 5` if interior!).
    have hu_ne : (unitNeighbors Y c).Nonempty := by
      by_cases hcE : c ∈ extremePts Y
      · obtain ⟨_, hu3⟩ := unitNeighbor_card_eq_three_of_plateau_extreme hn hplat hh hY
        exact Finset.card_pos.1 (by rw [hu3 c hcE]; omega)
      · have hcI : c ∈ Y \ extremePts Y := Finset.mem_sdiff.2 ⟨hcY, hcE⟩
        obtain ⟨h5, _⟩ := five_le_unitNeighbor_card_of_plateau_interior hn hplat hh hY hcI
        exact Finset.card_pos.1 (by omega)
    obtain ⟨q, hqU⟩ := hu_ne
    obtain ⟨hqY, hqc, hdq⟩ := mem_unitNeighbors.1 hqU
    have himg_sub : (Finset.univ.image (fun k : Fin m => c + rot2 ((k.1 : ℝ) * θ) (q - c))) ⊆
        unitNeighbors Y c := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨k, _, rfl⟩
      refine mem_unitNeighbors.2 ⟨rot_orbit_mem hsym hqY k.1, ?_, ?_⟩
      · intro h; have hd : dist c (c + rot2 ((k.1 : ℝ) * θ) (q - c)) = 1 := by
          rw [dist_comm, dist_eq_norm, add_sub_cancel_left, rot2_norm, ← dist_eq_norm, dist_comm, hdq]
        rw [h, dist_self] at hd; linarith
      · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, rot2_norm, ← dist_eq_norm, dist_comm, hdq]
    have hcard_ge : m ≤ (unitNeighbors Y c).card := by
      have h1 := Finset.card_le_card himg_sub
      rw [Finset.card_image_of_injective _ (horbit_inj q hqc), Finset.card_fin] at h1
      exact h1
    have hle6 := unitNeighbor_card_le_six hY.1.2 (z := c)
    omega
  -- Step 3: `extremePts Y` is a single `rot`-orbit of constant radius `R_E`.
  have hrot_Y : (rotAroundEquiv c θ) '' (Y : Set Plane) = (Y : Set Plane) := by
    have hsub : (Y.image (rotAroundEquiv c θ)) ⊆ Y := by
      intro x hx; rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩; exact hsym p hp
    have hcard : (Y.image (rotAroundEquiv c θ)).card = Y.card :=
      Finset.card_image_of_injective _ (rotAroundEquiv c θ).injective
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    simpa only [Finset.coe_image] using congrArg (fun S : Finset Plane => (S : Set Plane)) heq
  have hrot_E : ∀ v ∈ extremePts Y, c + rot2 θ (v - c) ∈ extremePts Y := by
    intro v hv
    have hvY : v ∈ Y := extremePts_subset Y hv
    refine Finset.mem_filter.2 ⟨hsym v hvY, fun hmem => (Finset.mem_filter.1 hv).2 ?_⟩
    -- Apply inverse isometry `(rotAroundEquiv c θ).symm` to `convexHull ℝ (Y.erase (R v))`!
    let R := rotAroundEquiv c θ
    have hR_img : R.symm '' ((Y.erase (R v) : Finset Plane) : Set Plane) ⊆ ((Y.erase v : Finset Plane) : Set Plane) := by
      intro x hx
      rcases hx with ⟨y, hy, rfl⟩
      rcases Finset.mem_erase.1 hy with ⟨hyRv, hyY⟩
      have hsym_mem : R.symm y ∈ (Y : Set Plane) := by
        have hy_img : y ∈ R '' (Y : Set Plane) := by rw [hrot_Y]; exact hyY
        rcases hy_img with ⟨p, hp, rfl⟩
        simpa using hp
      refine Finset.mem_erase.2 ⟨fun h => hyRv (by rw [← h, R.apply_symm_apply]), hsym_mem⟩
    let L : Plane →ₗ[ℝ] Plane :=
      { toFun := rot2 (-θ)
        map_add' := fun x y => by ext k; fin_cases k <;> simp [rot2] <;> ring
        map_smul' := fun r x => by ext k; fin_cases k <;> simp [rot2] <;> ring }
    let f : Plane →ᵃ[ℝ] Plane :=
      { toFun := fun x => c + rot2 (-θ) (x - c)
        linear := L
        map_vadd' := fun p v => by
          ext k; fin_cases k <;> simp [L, rot2, vadd_eq_add] <;> ring }
    have hf : (f : Plane → Plane) = R.symm := rfl
    have hv_in : v ∈ f '' convexHull ℝ ((Y.erase (R v) : Finset Plane) : Set Plane) :=
      ⟨R v, hmem, by rw [hf]; exact R.symm_apply_apply v⟩
    rw [f.image_convexHull, hf] at hv_in
    exact convexHull_mono hR_img hv_in
  have hE_ne : (extremePts Y).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨e₀, he₀E⟩ := hE_ne
  have he₀c : e₀ ≠ c := fun h => hc_notY (h ▸ extremePts_subset Y he₀E)
  have hE_single_orbit : extremePts Y =
      Finset.univ.image (fun k : Fin m => c + rot2 ((k.1 : ℝ) * θ) (e₀ - c)) := by
    have hsub : Finset.univ.image (fun k : Fin m => c + rot2 ((k.1 : ℝ) * θ) (e₀ - c)) ⊆ extremePts Y := by
      intro x hx; rcases Finset.mem_image.1 hx with ⟨k, _, rfl⟩
      exact rot_orbit_mem hrot_E he₀E k.1
    have hcard : (Finset.univ.image (fun k : Fin m => c + rot2 ((k.1 : ℝ) * θ) (e₀ - c))).card = m := by
      rw [Finset.card_image_of_injective _ (horbit_inj e₀ he₀c), Finset.card_fin]
    exact (Finset.eq_of_subset_of_card_le hsub hcard.ge).symm
  set R_E : ℝ := dist e₀ c
  have hE_rad : ∀ v ∈ extremePts Y, dist v c = R_E := by
    intro v hv
    rw [hE_single_orbit] at hv
    rcases Finset.mem_image.1 hv with ⟨k, _, rfl⟩
    rw [dist_eq_norm, add_sub_cancel_left, rot2_norm, ← dist_eq_norm]
  -- Step 4: Let `z ∈ Y` minimize `dist z c`; prove `z ∈ Y \ extremePts Y` (strictly interior)!
  have hY_ne : Y.Nonempty := Finset.card_pos.1 (by rw [hY.1.1]; omega)
  obtain ⟨z, hzY, hz_min⟩ := Finset.exists_min_image Y (fun x => dist x c) hY_ne
  set r₀ : ℝ := dist z c
  have hr₀_pos : 0 < r₀ := dist_pos.2 (fun h => hc_notY (h ▸ hzY))
  have hz_notE : z ∉ extremePts Y := by
    obtain ⟨w, hwI⟩ := interior_nonempty_of_plateau hn hplat hh hY
    have hwY : w ∈ Y := (Finset.mem_sdiff.1 hwI).1
    have hw_notE : w ∉ extremePts Y := (Finset.mem_sdiff.1 hwI).2
    have hw_notfr : w ∉ frontier (convexHull ℝ (Y : Set Plane)) := by
      intro hfr
      exact hw_notE (by rw [← frontier_eq_extremePts_of_plateau hn hplat hh hY]; exact Finset.mem_filter.2 ⟨hwY, hfr⟩)
    have hw_int : w ∈ interior (convexHull ℝ (Y : Set Plane)) :=
      (mem_interior_convexHull_iff_not_mem_frontier hwY).2 hw_notfr
    -- `conv Y = conv (extremePts Y) ⊆ closedBall c R_E`, so `w ∈ interior (closedBall c R_E) ⊆ ball c R_E`!
    have hball_sub : convexHull ℝ (Y : Set Plane) ⊆ Metric.closedBall c R_E := by
      rw [convexHull_extremePts Y]
      exact convexHull_min (fun x hx => by rw [Metric.mem_closedBall, hE_rad x hx]) (convex_closedBall c R_E)
    have hw_lt : dist w c < R_E := by
      obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.1 isOpen_interior w hw_int
      by_cases hwc : w = c
      · rw [hwc, dist_self]; exact dist_pos.2 he₀c
      · have hdw : 0 < dist w c := dist_pos.2 hwc
        set u_out : Plane := w + (ε / (2 * dist w c)) • (w - c)
        have hu_mem : u_out ∈ Metric.closedBall c R_E := hball_sub (interior_subset (hε_sub (by
          rw [Metric.mem_ball, dist_eq_norm, show u_out - w = (ε / (2 * dist w c)) • (w - c) by dsimp [u_out]; abel,
            norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hε_pos (by positivity)), ← dist_eq_norm]
          have : ε / (2 * dist w c) * dist w c = ε / 2 := by
            field_simp [ne_of_gt hdw]
          linarith)))
        have hu_dist : dist u_out c = dist w c + ε / 2 := by
          rw [dist_eq_norm, show u_out - c = (1 + ε / (2 * dist w c)) • (w - c) by
              dsimp [u_out]; rw [add_smul, one_smul]; abel,
            norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm]
          field_simp [ne_of_gt hdw]
        have hle := Metric.mem_closedBall.1 hu_mem
        linarith
    intro hzE
    have h1 := hz_min w hwY
    dsimp only [r₀] at h1
    rw [hE_rad z hzE] at h1
    linarith
  have hzI : z ∈ Y \ extremePts Y := Finset.mem_sdiff.2 ⟨hzY, hz_notE⟩
  -- Step 5: Lower bound `r₀ ≥ 1 / (2 * sin(π / m))`, hence every unit neighbor `q` of `z`
  -- satisfies `⟪q - z, e_out⟫ ≥ -sin(π / m)` (`|arg| ≤ π / 2 + π / m`), contradicting `u_deg(z) ≥ 5`!
  have hr₀_lb : 1 ≤ 2 * r₀ * Real.sin (Real.pi / (m : ℝ)) := by
    have hz_rot_mem : c + rot2 θ (z - c) ∈ Y := hsym z hzY
    have hz_ne_rot : z ≠ c + rot2 θ (z - c) := by
      intro h
      have h01 := horbit_inj z (fun hzc => hc_notY (hzc ▸ hzY))
        (a₁ := ⟨0, by omega⟩) (a₂ := ⟨1, by omega⟩)
        (by dsimp only; rw [Nat.cast_zero, zero_mul, rot2_zero, Nat.cast_one, one_mul, add_sub_cancel]; exact h)
      have := congrArg Fin.val h01; simp at this
    have h1 := (isSeparated'_one_iff_dist (Y : Set Plane)).1 hY.1.2 hzY hz_rot_mem hz_ne_rot
    dsimp only at h1
    rw [dist_self_rot2] at h1
    have hhalf : θ / 2 = Real.pi / (m : ℝ) := by dsimp [θ]; ring
    rw [hhalf] at h1
    have hsin_pos : 0 < Real.sin (Real.pi / (m : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hm_pos)
        (by rw [div_lt_iff₀ hm_pos]; nlinarith only [Real.pi_pos, show (7 : ℝ) ≤ (m : ℝ) by exact_mod_cast hm7])
    rwa [abs_of_pos hsin_pos] at h1
  -- Outward unit vector `e_out := r₀⁻¹ • (z - c)` and `e_perp := !₂[-e_out 1, e_out 0]`.
  set e_out : Plane := r₀⁻¹ • (z - c)
  set e_perp : Plane := !₂[-e_out 1, e_out 0]
  have he_out_norm : ‖e_out‖ = 1 := by
    dsimp [e_out]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr₀_pos),
      ← dist_eq_norm, inv_mul_cancel₀ hr₀_pos.ne']
  have he_out_sq : e_out 0 ^ 2 + e_out 1 ^ 2 = 1 := by
    have : ‖e_out‖ ^ 2 = 1 := by rw [he_out_norm, one_pow]
    rwa [norm_sq_plane] at this
  have hcos_lb : ∀ q ∈ unitNeighbors Y z, -Real.sin (Real.pi / (m : ℝ)) ≤ inner ℝ (q - z) e_out := by
    intro q hq
    obtain ⟨hqY, _, hdq⟩ := mem_unitNeighbors.1 hq
    have hge_r : r₀ ^ 2 ≤ dist q c ^ 2 := by
      have := hz_min q hqY; nlinarith only [this, hr₀_pos]
    have hexp : dist q c ^ 2 = 1 + r₀ ^ 2 + 2 * inner ℝ (q - z) (z - c) := by
      have hsub : q - c = (q - z) + (z - c) := by abel
      rw [dist_eq_norm, hsub, norm_add_sq_real, ← dist_eq_norm, ← dist_eq_norm, dist_comm q z, hdq]
      dsimp only [r₀]; ring
    have hinner_ge : -(1 : ℝ) / (2 * r₀) ≤ inner ℝ (q - z) e_out := by
      dsimp [e_out]; rw [real_inner_smul_right]
      have h1 : -(1 : ℝ) / 2 ≤ inner ℝ (q - z) (z - c) := by linarith
      have h2 : -(1 : ℝ) / (2 * r₀) = r₀⁻¹ * (-(1 : ℝ) / 2) := by field_simp [hr₀_pos.ne']
      rw [h2]; exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hr₀_pos.le)
    have hsin_ge : 1 / (2 * r₀) ≤ Real.sin (Real.pi / (m : ℝ)) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hneg : -(1 : ℝ) / (2 * r₀) = -(1 / (2 * r₀)) := neg_div _ _
    linarith
  -- Define polar angle `φ q ∈ [-π, π]` relative to `(e_out, e_perp)` via `Complex.arg`.
  let zC : Plane → ℂ := fun q => ⟨inner ℝ (q - z) e_out, inner ℝ (q - z) e_perp⟩
  let φ : Plane → ℝ := fun q => Complex.arg (zC q)
  have hzC_norm : ∀ q ∈ unitNeighbors Y z, ‖zC q‖ = 1 := fun q hq => by
    have hq1 : ‖q - z‖ ^ 2 = 1 := by rw [← dist_eq_norm, dist_comm, (mem_unitNeighbors.1 hq).2.2, one_pow]
    have hpyth : (zC q).re ^ 2 + (zC q).im ^ 2 = 1 := by
      dsimp only [zC]
      have : inner ℝ (q - z) e_out ^ 2 + inner ℝ (q - z) e_perp ^ 2 =
          (e_out 0 ^ 2 + e_out 1 ^ 2) * ((q - z) 0 ^ 2 + (q - z) 1 ^ 2) := by
        rw [inner_plane_eq, inner_plane_eq]; simp [e_perp]; ring
      rw [this, he_out_sq, one_mul, ← norm_sq_plane, hq1]
    have hnsq : ‖zC q‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; linarith
    nlinarith only [hnsq, norm_nonneg (zC q)]
  have hcos_φ : ∀ q ∈ unitNeighbors Y z, Real.cos (φ q) = inner ℝ (q - z) e_out := fun q hq => by
    have := Complex.cos_arg (x := zC q) (by intro h0; have := hzC_norm q hq; rw [h0, norm_zero] at this; linarith)
    rw [hzC_norm q hq, div_one] at this; exact this
  have hsin_φ : ∀ q ∈ unitNeighbors Y z, Real.sin (φ q) = inner ℝ (q - z) e_perp := fun q hq => by
    have := Complex.sin_arg (x := zC q)
    rw [hzC_norm q hq, div_one] at this; exact this
  -- Every `q ∈ unitNeighbors Y z` satisfies `|φ q| ≤ π / 2 + π / m`!
  have hφ_bound : ∀ q ∈ unitNeighbors Y z, |φ q| ≤ Real.pi / 2 + Real.pi / (m : ℝ) := by
    intro q hq
    have hcos_ge : Real.cos (Real.pi / 2 + Real.pi / (m : ℝ)) ≤ Real.cos (φ q) := by
      rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub,
        hcos_φ q hq]
      exact hcos_lb q hq
    have hcos_abs : Real.cos |φ q| = Real.cos (φ q) := Real.cos_abs (φ q)
    have hle_pi : |φ q| ≤ Real.pi := Complex.abs_arg_le_pi (zC q)
    have hbound_nn : 0 ≤ Real.pi / 2 + Real.pi / (m : ℝ) :=
      add_nonneg (by linarith [Real.pi_pos]) (div_nonneg Real.pi_pos.le hm_pos.le)
    by_contra hgt; push Not at hgt
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi hbound_nn hle_pi hgt
    rw [hcos_abs] at hlt; linarith
  -- Any two distinct `q₁, q₂ ∈ unitNeighbors Y z` satisfy `π / 3 ≤ |φ q₁ - φ q₂|`!
  have hφ_sep : ∀ q₁ ∈ unitNeighbors Y z, ∀ q₂ ∈ unitNeighbors Y z, q₁ ≠ q₂ →
      Real.pi / 3 ≤ |φ q₁ - φ q₂| := by
    intro q₁ hq₁ q₂ hq₂ hne
    have hsep1 : 1 ≤ dist q₁ q₂ := (isSeparated'_one_iff_dist (Y : Set Plane)).1 hY.1.2
      (mem_unitNeighbors.1 hq₁).1 (mem_unitNeighbors.1 hq₂).1 hne
    have hdot_le : inner ℝ (q₁ - z) (q₂ - z) ≤ 1 / 2 := by
      have h1 : 1 ≤ ‖(q₁ - z) - (q₂ - z)‖ ^ 2 := by
        rw [show (q₁ - z) - (q₂ - z) = q₁ - q₂ by abel, ← dist_eq_norm]; nlinarith only [hsep1]
      rw [norm_sub_sq_real, ← dist_eq_norm, ← dist_eq_norm, dist_comm q₁ z, dist_comm q₂ z,
        (mem_unitNeighbors.1 hq₁).2.2, (mem_unitNeighbors.1 hq₂).2.2] at h1
      linarith
    have hcos_diff : Real.cos (φ q₁ - φ q₂) ≤ 1 / 2 := by
      rw [Real.cos_sub, hcos_φ q₁ hq₁, hcos_φ q₂ hq₂, hsin_φ q₁ hq₁, hsin_φ q₂ hq₂]
      have heq : inner ℝ (q₁ - z) e_out * inner ℝ (q₂ - z) e_out +
          inner ℝ (q₁ - z) e_perp * inner ℝ (q₂ - z) e_perp = inner ℝ (q₁ - z) (q₂ - z) := by
        have h : inner ℝ (q₁ - z) e_out * inner ℝ (q₂ - z) e_out +
            inner ℝ (q₁ - z) e_perp * inner ℝ (q₂ - z) e_perp =
            (e_out 0 ^ 2 + e_out 1 ^ 2) * inner ℝ (q₁ - z) (q₂ - z) := by
          rw [inner_plane_eq, inner_plane_eq, inner_plane_eq, inner_plane_eq, inner_plane_eq]
          simp [e_perp]; ring
        rw [h, he_out_sq, one_mul]
      rwa [heq]
    by_contra hlt; push Not at hlt
    have hlt_cos := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hlt
    rw [Real.cos_abs, Real.cos_pi_div_three] at hlt_cos
    linarith
  -- Place `≥ 5` unit neighbors into 4 half-open sub-intervals of `[-(π/2 + π/m), π/2 + π/m]`:
  -- Wait: since `m ≥ 7`, `π + 2π/m < 4π/3`, so 4 buckets of width `< π/3` cover the ENTIRE interval!
  -- By pigeonhole (`5` points in `4` buckets), two distinct neighbors fall in the SAME bucket (`|Δφ| < π/3`)!
  set B : ℝ := Real.pi / 2 + Real.pi / (m : ℝ)
  have hB_lt : 2 * B < 4 * (Real.pi / 3) := by
    have h7 : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm7
    have hdiv : Real.pi / (m : ℝ) ≤ Real.pi / 7 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h7
    dsimp only [B]; linarith [Real.pi_pos]
  set w_step : ℝ := B / 2
  have hw_lt : w_step < Real.pi / 3 := by dsimp [w_step]; linarith
  let bkt : Plane → Fin 4 := fun q =>
    if φ q < -w_step then 0
    else if φ q < 0 then 1
    else if φ q < w_step then 2
    else 3
  have hinj_bkt : Set.InjOn bkt ((unitNeighbors Y z : Finset Plane) : Set Plane) := by
    intro q₁ hq₁ q₂ hq₂ hbeq
    by_contra hne
    have hsep := hφ_sep q₁ hq₁ q₂ hq₂ hne
    have hb₁ := abs_le.1 (hφ_bound q₁ hq₁)
    have hb₂ := abs_le.1 (hφ_bound q₂ hq₂)
    have h2w : 2 * w_step = B := by dsimp [w_step]; ring
    by_cases h1a : φ q₁ < -w_step
    · have hb1 : bkt q₁ = 0 := by simp only [bkt, h1a, ↓reduceIte]
      rw [hb1] at hbeq
      have h2a : φ q₂ < -w_step := by
        by_contra hn2; simp only [bkt, hn2, ↓reduceIte] at hbeq
        split_ifs at hbeq <;> simp at hbeq
      have habs : |φ q₁ - φ q₂| < w_step := abs_lt.2 ⟨by linarith, by linarith⟩
      linarith
    · by_cases h1b : φ q₁ < 0
      · have hb1 : bkt q₁ = 1 := by simp only [bkt, h1a, h1b, ↓reduceIte]
        rw [hb1] at hbeq
        have h2a : ¬ (φ q₂ < -w_step) := by intro h; simp only [bkt, h, ↓reduceIte] at hbeq; simp at hbeq
        have h2b : φ q₂ < 0 := by
          by_contra hn2; simp only [bkt, h2a, hn2, ↓reduceIte] at hbeq
          split_ifs at hbeq <;> simp at hbeq
        push Not at h1a h2a
        have habs : |φ q₁ - φ q₂| < w_step := abs_lt.2 ⟨by linarith, by linarith⟩
        linarith
      · by_cases h1c : φ q₁ < w_step
        · have hb1 : bkt q₁ = 2 := by simp only [bkt, h1a, h1b, h1c, ↓reduceIte]
          rw [hb1] at hbeq
          have h2a : ¬ (φ q₂ < -w_step) := by intro h; simp only [bkt, h, ↓reduceIte] at hbeq; simp at hbeq
          have h2b : ¬ (φ q₂ < 0) := by intro h; simp only [bkt, h2a, h, ↓reduceIte] at hbeq; simp at hbeq
          have h2c : φ q₂ < w_step := by
            by_contra hn2; simp only [bkt, h2a, h2b, hn2, ↓reduceIte] at hbeq; simp at hbeq
          push Not at h1b h2b
          have habs : |φ q₁ - φ q₂| < w_step := abs_lt.2 ⟨by linarith, by linarith⟩
          linarith
        · have hb1 : bkt q₁ = 3 := by simp only [bkt, h1a, h1b, h1c, ↓reduceIte]
          rw [hb1] at hbeq
          have h2a : ¬ (φ q₂ < -w_step) := by intro h; simp only [bkt, h, ↓reduceIte] at hbeq; simp at hbeq
          have h2b : ¬ (φ q₂ < 0) := by intro h; simp only [bkt, h2a, h, ↓reduceIte] at hbeq; simp at hbeq
          have h2c : ¬ (φ q₂ < w_step) := by intro h; simp only [bkt, h2a, h2b, h, ↓reduceIte] at hbeq; simp at hbeq
          push Not at h1c h2c
          have habs : |φ q₁ - φ q₂| ≤ w_step := abs_le.2 ⟨by linarith, by linarith⟩
          linarith
  have hle4 : (unitNeighbors Y z).card ≤ 4 := by
    have := Finset.card_le_card_of_injOn bkt (fun _ _ => Finset.mem_univ _) hinj_bkt
    simpa using this
  have hge5 := (five_le_unitNeighbor_card_of_plateau_interior hn hplat hh hY hzI).1
  omega

/-! ### 6. Combined Plateau + Pinned-Interior Maxwell Corollary (P1 + P5) -/

/-- **Combined Plateau Deletion-Maxwell Bound (`∀ n ≥ 4`):**
On a diameter plateau `minDiam n = minDiam (n + 1)` with `h n < ⊤`, after deleting ANY point `y ∈ Y`
of an `(n + 1)`-minimiser `Y`, every nonempty remaining interior subset `S ⊆ (Y \ extremePts Y).erase y`
is incident to at least `2 * S.card + 1` unordered unit struts in `Y.erase y`. -/
theorem pinned_interior_maxwell_erase_of_plateau {n : ℕ} (hn : 4 ≤ n)
    (hplat : minDiam n = minDiam (n + 1)) (hh : h n < ⊤)
    {Y : Finset Plane} (hY : IsMinimiser (n + 1) Y) {y : Plane} (hyY : y ∈ Y)
    {S : Finset Plane} (hSne : S.Nonempty) (hS : S ⊆ (Y \ extremePts Y).erase y) :
    2 * S.card + 1 ≤ (incidentUnitEdges (Y.erase y) S).card := by
  have hXy := (isMinimiser_erase_of_plateau hplat hY hyY).1
  refine pinned_interior_maxwell_bound hn hh hXy hSne ?_
  intro z hzS
  have hz_er := hS hzS
  have hzy : z ≠ y := Finset.ne_of_mem_erase hz_er
  have hzI : z ∈ Y \ extremePts Y := Finset.mem_of_mem_erase hz_er
  have hzXy : z ∈ Y.erase y := Finset.mem_erase.2 ⟨hzy, (Finset.mem_sdiff.1 hzI).1⟩
  have hz_int := (robust_positive_span_of_plateau_interior hn hplat hh hY hzI hyY hzy.symm).1
  have hz_notE : z ∉ extremePts (Y.erase y) := fun hE =>
    (mem_frontier_of_mem_extremePts_finset hE).2 hz_int
  exact Finset.mem_sdiff.2 ⟨hzXy, hz_notE⟩

end Erdos103
