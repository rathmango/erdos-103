module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Release
public import Erdos103.SmallN
public import Erdos103.BezdekFodor8
public import Erdos103.UnifiedCaging
public import Erdos103.Eleven
public import Erdos103.PlateauCollapse
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Sharp Zero-Trigonometry Elimination of Finite-Multiplicity Diameter Plateaus (`∀ n ≥ 3`)

Self-contained `sorry`-free, **100% trigonometry-free** formalization proving (to our knowledge new):

- **`h_eq_top_of_minDiam_eq_succ` (`∀ n ≥ 3`):**
  $$\mathrm{minDiam}\; n = \mathrm{minDiam}\; (n + 1) \implies \mathrm{Erdos103.h}\; n = \top.$$
- **`minDiam_lt_succ_of_h_lt_top` (`∀ n ≥ 3`):**
  $$\mathrm{Erdos103.h}\; n < \top \implies \mathrm{minDiam}\; n < \mathrm{minDiam}\; (n + 1).$$

This result is **sharp at `n = 2`**, where `minDiam 2 = minDiam 3 = 1` and `Erdos103.h 2 = 1`
(`plateau_sharp_at_two`), and it rules out every plateau `(n + 1)`-minimiser with `h n < ⊤`
(hence the Cycle 14 `PlateauCollapse` constraint system is never realised by a minimiser,
symmetric or asymmetric).

## Proof Architecture (Zero Trigonometry, Zero Topology, Pure Polynomial Algebra)

At `n = 3`, `minDiam 3 = 1 < √2 = minDiam 4` (`SmallN.lean`) immediately rules out a plateau.
For `n ≥ 4`, suppose `minDiam n = minDiam (n + 1)` and `h n < ⊤`, and let `Y` be an
`(n + 1)`-minimiser (`exists_isMinimiser (n + 1)`) with `CyclicPoly (extremePts Y) m`
(`m = 2s + 1 ≥ 7` by `PlateauCollapse.lean`, `D = Metric.diam Y ≥ √2`):

1. **Lemma L1 (`middle_unitNeighbor_in_cable_cone_of_plateau`):**
   Using the strict `det2` total order on the `< π` hull wedge (via the Plücker `ring` identity)
   and zero-`ε` orthogonal escape vectors `w₀` on `Y.erase u₁` and `Y.erase u₃`, the middle unit
   neighbor `u₂` of every extreme vertex `P.v i` lies inside the closed cable cone
   `0 ≤ det2 (w₁ - P.v i) (u₂ - P.v i) ∧ 0 ≤ det2 (u₂ - P.v i) (w₂ - P.v i)`.
2. **Lemma L2 (`hull_edge_dist_eq_one_of_plateau`):**
   Every consecutive hull edge has exact length `dist (P.v i) (P.v (nxt i)) = 1`.
   If `L > 1`, working in the frame-free orthonormal basis `(e, perp2 e)` along `P.v (nxt i) - P.v i`:
   `u₁` has `0 < s₁ < 1/2`, `c₁ > √3/2`, forcing `L > √3`, strict barycentric interiority
   `u₁ ∈ Y \ extremePts Y`, and a pure-polynomial half-plane obstruction (`w = -s₁ e - c₁ e^⊥`)
   contradicting `robust_positive_span_of_plateau_interior`.
3. **Lemma L3 & L4 (`not_plateau_of_h_lt_top`):**
   With all hull edges of length `1`, the opposite star vertices `A, B, C` have exact rational
   coordinates in `D` and `h = det2 e (B - P.v i)` (`h² = D² - 1/4`). Every pair of consecutive
   middle unit neighbors `z i, z (nxt i)` satisfies
   `dist (z i) (z (nxt i)) ^ 2 < (1 - 1 / D) ^ 2 + 81 / (49 * D ^ 4) < 1` for all `D ≥ √2`,
   forcing `z (nxt i) = z i` around the `m`-cycle, hence `extremePts Y ⊆ unitNeighbors Y (z 0)`,
   contradicting `7 ≤ m ≤ 6` (`unitNeighbor_card_le_six`).
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

open Erdos103.BezdekFodor8 Erdos103.Eleven

/-! ### 0. Frame-Free Orthonormal Coordinates & Plücker Wedge Order -/

/-- 90° counterclockwise rotation in `Plane`. -/
private def perp2 (v : Plane) : Plane := !₂[-v 1, v 0]

/-- 90° clockwise rotation in `Plane`. -/
private def cw2 (v : Plane) : Plane := !₂[v 1, -v 0]

private lemma inner_cw2 (z d : Plane) : inner ℝ z (cw2 d) = det2 z d := by
  rw [inner_plane_eq]; simp [cw2, det2]; ring

private lemma inner_perp2 (z d : Plane) : inner ℝ z (perp2 d) = det2 d z := by
  rw [inner_plane_eq]; simp [perp2, det2]; ring

private lemma norm_sq_eq_one_coords {e : Plane} (he : ‖e‖ = 1) :
    e 0 ^ 2 + e 1 ^ 2 = 1 := by
  have h1 : ‖e‖ ^ 2 = 1 := by rw [he, one_pow]
  rwa [norm_sq_plane] at h1

private lemma inner_plane_frame {e : Plane} (he : ‖e‖ = 1) (u v : Plane) :
    inner ℝ u v = inner ℝ u e * inner ℝ v e + det2 e u * det2 e v := by
  have h1 := norm_sq_eq_one_coords he
  rw [inner_plane_eq, inner_plane_eq, inner_plane_eq]
  dsimp only [det2]
  linear_combination -(u 0 * v 0 + u 1 * v 1) * h1

private lemma det2_plane_frame {e : Plane} (he : ‖e‖ = 1) (u v : Plane) :
    det2 u v = inner ℝ u e * det2 e v - det2 e u * inner ℝ v e := by
  have h1 := norm_sq_eq_one_coords he
  rw [inner_plane_eq, inner_plane_eq]
  dsimp only [det2]
  linear_combination -(u 0 * v 1 - u 1 * v 0) * h1

private lemma norm_sq_plane_frame {e : Plane} (he : ‖e‖ = 1) (u : Plane) :
    ‖u‖ ^ 2 = inner ℝ u e ^ 2 + det2 e u ^ 2 := by
  have h := inner_plane_frame he u u
  rw [real_inner_self_eq_norm_sq] at h
  linarith

private lemma plane_decomp_frame {e : Plane} (he : ‖e‖ = 1) (u : Plane) :
    u = inner ℝ u e • e + det2 e u • perp2 e := by
  have h1 := norm_sq_eq_one_coords he
  ext k; fin_cases k
  · change u 0 = inner ℝ u e * e 0 + det2 e u * (-e 1)
    rw [inner_plane_eq]; dsimp only [det2]
    linear_combination -u 0 * h1
  · change u 1 = inner ℝ u e * e 1 + det2 e u * e 0
    rw [inner_plane_eq]; dsimp only [det2]
    linear_combination -u 1 * h1

private lemma plucker_det2 (e a b c : Plane) :
    det2 e b * det2 a c = det2 e c * det2 a b + det2 e a * det2 b c := by
  dsimp only [det2]; ring

/-- On a strict `< π` wedge `W = {z | 0 ≤ det2 e₀ z ∧ 0 ≤ det2 z e₁}` (`0 < det2 e₀ e₁`),
any two distinct unit vectors have `det2 a b ≠ 0`. -/
private lemma det2_ne_zero_of_unit_wedge {e₀ e₁ a b : Plane}
    (hW : 0 < det2 e₀ e₁)
    (ha_u : ‖a‖ = 1) (hb_u : ‖b‖ = 1) (hab : a ≠ b)
    (ha0 : 0 ≤ det2 e₀ a) (ha1 : 0 ≤ det2 a e₁)
    (hb0 : 0 ≤ det2 e₀ b) (hb1 : 0 ≤ det2 b e₁) :
    det2 a b ≠ 0 := by
  intro h0
  have ha_sq : a 0 ^ 2 + a 1 ^ 2 = 1 := norm_sq_eq_one_coords ha_u
  have hb_sq : b 0 ^ 2 + b 1 ^ 2 = 1 := norm_sq_eq_one_coords hb_u
  have hdot_sq : (a 0 * b 0 + a 1 * b 1) ^ 2 = 1 := by
    have hdet0 : a 0 * b 1 - a 1 * b 0 = 0 := h0
    nlinarith only [ha_sq, hb_sq, hdet0]
  have hdot : a 0 * b 0 + a 1 * b 1 = 1 ∨ a 0 * b 0 + a 1 * b 1 = -1 :=
    sq_eq_one_iff.1 hdot_sq
  rcases hdot with hpos | hneg
  · apply hab
    have hsub : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = 0 := by nlinarith only [ha_sq, hb_sq, hpos]
    ext k; fin_cases k
    · change a 0 = b 0; nlinarith only [hsub]
    · change a 1 = b 1; nlinarith only [hsub]
  · have hadd : (a 0 + b 0) ^ 2 + (a 1 + b 1) ^ 2 = 0 := by nlinarith only [ha_sq, hb_sq, hneg]
    have hba : b = -a := by
      ext k; fin_cases k
      · change b 0 = -a 0; nlinarith only [hadd]
      · change b 1 = -a 1; nlinarith only [hadd]
    have h0_eq : det2 e₀ a = 0 := by
      have : det2 e₀ b = -det2 e₀ a := by rw [hba]; simp [det2]; ring
      linarith
    have h1_eq : det2 a e₁ = 0 := by
      have : det2 b e₁ = -det2 a e₁ := by rw [hba]; simp [det2]; ring
      linarith
    have hc0 : det2 e₀ e₁ * a 0 = det2 a e₁ * e₀ 0 + det2 e₀ a * e₁ 0 := by dsimp [det2]; ring
    have hc1 : det2 e₀ e₁ * a 1 = det2 a e₁ * e₀ 1 + det2 e₀ a * e₁ 1 := by dsimp [det2]; ring
    rw [h0_eq, h1_eq] at hc0 hc1
    have ha0_eq : a 0 = 0 := by nlinarith only [hc0, hW]
    have ha1_eq : a 1 = 0 := by nlinarith only [hc1, hW]
    nlinarith only [ha_sq, ha0_eq, ha1_eq]

/-- Transitivity of `0 < det2 · ·` on ALL nonzero vectors of the closed `< π` wedge `W`
(including boundary rays `e₀` and `e₁`). -/
private lemma det2_trans_wedge {e₀ e₁ a b c : Plane}
    (hW : 0 < det2 e₀ e₁)
    (hb_ne : b ≠ 0)
    (ha0 : 0 ≤ det2 e₀ a) (ha1 : 0 ≤ det2 a e₁)
    (hb0 : 0 ≤ det2 e₀ b) (hb1 : 0 ≤ det2 b e₁)
    (hc0 : 0 ≤ det2 e₀ c) (hc1 : 0 ≤ det2 c e₁)
    (hab : 0 < det2 a b) (hbc : 0 < det2 b c) :
    0 < det2 a c := by
  by_cases hbe0 : 0 < det2 e₀ b
  · have hpl := plucker_det2 e₀ a b c
    have hnn1 : 0 ≤ det2 e₀ c * det2 a b := mul_nonneg hc0 hab.le
    have hnn2 : 0 ≤ det2 e₀ a * det2 b c := mul_nonneg ha0 hbc.le
    have hpos_rhs : 0 < det2 e₀ c * det2 a b + det2 e₀ a * det2 b c := by
      by_contra hle; push Not at hle
      have hc0_eq : det2 e₀ c = 0 := by
        have h1 : det2 e₀ c * det2 a b = 0 := by linarith
        exact (mul_eq_zero.1 h1).resolve_right hab.ne'
      -- `det2 e₀ c = 0` and `0 ≤ det2 c e₁` means `c` is a nonneg multiple of `e₀`, so `det2 b c ≤ 0`!
      have hpl_bc : det2 e₀ e₁ * det2 b c = det2 e₀ b * det2 e₁ c - det2 e₀ c * det2 e₁ b := by
        dsimp [det2]; ring
      rw [hc0_eq, zero_mul, sub_zero] at hpl_bc
      have he1c : det2 e₁ c = -det2 c e₁ := by dsimp [det2]; ring
      rw [he1c] at hpl_bc
      have hle0 : det2 e₀ e₁ * det2 b c ≤ 0 := by
        rw [hpl_bc]; nlinarith only [hc1, hbe0]
      nlinarith only [hW, hbc, hle0]
    nlinarith only [hpl, hbe0, hpos_rhs]
  · -- `det2 e₀ b = 0`, so `det2 b e₁ > 0` (since `b ≠ 0`)!
    have hbe0_eq : det2 e₀ b = 0 := by linarith
    have hbe1 : 0 < det2 b e₁ := by
      refine lt_of_le_of_ne hb1 (fun heq => hb_ne ?_)
      have hc0_id : det2 e₀ e₁ * b 0 = det2 b e₁ * e₀ 0 + det2 e₀ b * e₁ 0 := by dsimp [det2]; ring
      have hc1_id : det2 e₀ e₁ * b 1 = det2 b e₁ * e₀ 1 + det2 e₀ b * e₁ 1 := by dsimp [det2]; ring
      rw [hbe0_eq, ← heq] at hc0_id hc1_id
      ext k; fin_cases k
      · change b 0 = 0; nlinarith only [hc0_id, hW]
      · change b 1 = 0; nlinarith only [hc1_id, hW]
    have hpl : det2 b e₁ * det2 a c = det2 a e₁ * det2 b c + det2 c e₁ * det2 a b := by
      dsimp [det2]; ring
    have hpos_rhs : 0 < det2 a e₁ * det2 b c + det2 c e₁ * det2 a b := by
      by_contra hle; push Not at hle
      have hnn1 : 0 ≤ det2 a e₁ * det2 b c := mul_nonneg ha1 hbc.le
      have hnn2 : 0 ≤ det2 c e₁ * det2 a b := mul_nonneg hc1 hab.le
      have ha1_eq : det2 a e₁ = 0 := by
        have h1 : det2 a e₁ * det2 b c = 0 := by linarith
        exact (mul_eq_zero.1 h1).resolve_right hbc.ne'
      have hpl_ab : det2 e₀ e₁ * det2 a b = det2 e₀ a * det2 e₁ b - det2 e₀ b * det2 e₁ a := by
        dsimp [det2]; ring
      rw [hbe0_eq, zero_mul, sub_zero] at hpl_ab
      have hbe1' : det2 e₁ b = -det2 b e₁ := by dsimp [det2]; ring
      rw [hbe1'] at hpl_ab
      have hle0 : det2 e₀ e₁ * det2 a b ≤ 0 := by
        rw [hpl_ab]; nlinarith only [ha0, hbe1]
      nlinarith only [hW, hab, hle0]
    nlinarith only [hpl, hbe1, hpos_rhs]

/-- Sort any 3-element unit-neighbor finset inside a `< π` wedge into strict `det2` order. -/
private lemma exists_ordered_triple_of_wedge {e₀ e₁ v : Plane} {U : Finset Plane}
    (hW : 0 < det2 e₀ e₁) (hcard : U.card = 3)
    (hunit : ∀ u ∈ U, ‖u - v‖ = 1)
    (hw0 : ∀ u ∈ U, 0 ≤ det2 e₀ (u - v))
    (hw1 : ∀ u ∈ U, 0 ≤ det2 (u - v) e₁) :
    ∃ u₁ u₂ u₃ : Plane,
      U = {u₁, u₂, u₃} ∧ u₁ ≠ u₂ ∧ u₂ ≠ u₃ ∧ u₁ ≠ u₃ ∧
      0 < det2 (u₁ - v) (u₂ - v) ∧ 0 < det2 (u₂ - v) (u₃ - v) ∧ 0 < det2 (u₁ - v) (u₃ - v) := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 hcard
  have haU : a ∈ ({a, b, c} : Finset Plane) := by simp
  have hbU : b ∈ ({a, b, c} : Finset Plane) := by simp
  have hcU : c ∈ ({a, b, c} : Finset Plane) := by simp
  have hcmp : ∀ x ∈ ({a, b, c} : Finset Plane), ∀ y ∈ ({a, b, c} : Finset Plane), x ≠ y →
      0 < det2 (x - v) (y - v) ∨ 0 < det2 (y - v) (x - v) := fun x hx y hy hxy => by
    have hne : det2 (x - v) (y - v) ≠ 0 :=
      det2_ne_zero_of_unit_wedge hW (hunit x hx) (hunit y hy) (fun h => hxy (sub_left_inj.1 h))
        (hw0 x hx) (hw1 x hx) (hw0 y hy) (hw1 y hy)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · right; have : det2 (y - v) (x - v) = -det2 (x - v) (y - v) := by dsimp [det2]; ring
      linarith
    · exact Or.inl hgt
  have htr : ∀ x ∈ ({a, b, c} : Finset Plane), ∀ y ∈ ({a, b, c} : Finset Plane),
      ∀ z ∈ ({a, b, c} : Finset Plane),
      0 < det2 (x - v) (y - v) → 0 < det2 (y - v) (z - v) → 0 < det2 (x - v) (z - v) :=
    fun x hx y hy z hz h1 h2 =>
      det2_trans_wedge hW (fun h0 => by have := hunit y hy; rw [h0, norm_zero] at this; linarith)
        (hw0 x hx) (hw1 x hx) (hw0 y hy) (hw1 y hy) (hw0 z hz) (hw1 z hz) h1 h2
  have hfin_perm : ∀ x y z : Plane, ({a, b, c} : Finset Plane) = {x, y, z} →
      x ≠ y → y ≠ z → x ≠ z →
      0 < det2 (x - v) (y - v) → 0 < det2 (y - v) (z - v) →
      ∃ u₁ u₂ u₃ : Plane,
        ({a, b, c} : Finset Plane) = {u₁, u₂, u₃} ∧ u₁ ≠ u₂ ∧ u₂ ≠ u₃ ∧ u₁ ≠ u₃ ∧
        0 < det2 (u₁ - v) (u₂ - v) ∧ 0 < det2 (u₂ - v) (u₃ - v) ∧ 0 < det2 (u₁ - v) (u₃ - v) := by
    intro x y z hset hxy hyz hxz h1 h2
    have hx : x ∈ ({a, b, c} : Finset Plane) := by rw [hset]; simp
    have hy : y ∈ ({a, b, c} : Finset Plane) := by rw [hset]; simp
    have hz : z ∈ ({a, b, c} : Finset Plane) := by rw [hset]; simp
    exact ⟨x, y, z, hset, hxy, hyz, hxz, h1, h2, htr x hx y hy z hz h1 h2⟩
  rcases hcmp a haU b hbU hab with h_ab | h_ba
  · rcases hcmp b hbU c hcU hbc with h_bc | h_cb
    · exact hfin_perm a b c rfl hab hbc hac h_ab h_bc
    · rcases hcmp a haU c hcU hac with h_ac | h_ca
      · exact hfin_perm a c b (by ext x; simp; tauto) hac hbc.symm hab h_ac h_cb
      · exact hfin_perm c a b (by ext x; simp; tauto) hac.symm hab hbc.symm h_ca h_ab
  · rcases hcmp a haU c hcU hac with h_ac | h_ca
    · exact hfin_perm b a c (by ext x; simp; tauto) hab.symm hac hbc h_ba h_ac
    · rcases hcmp b hbU c hcU hbc with h_bc | h_cb
      · exact hfin_perm b c a (by ext x; simp; tauto) hbc hac.symm hab.symm h_bc h_ca
      · exact hfin_perm c b a (by ext x; simp; tauto) hbc.symm hab.symm hac.symm h_cb h_ba

/-! ### 1. Lemma L1 — Middle-Ray Cable-Cone Inclusion (Zero `ε`, Zero Trigonometry) -/

/-- Cyclic index shift `(i + k) mod m` on `Fin m`. -/
def cycAdd {m : ℕ} (hm0 : 0 < m) (i : Fin m) (k : ℕ) : Fin m :=
  ⟨(i.1 + k) % m, Nat.mod_lt _ hm0⟩

private lemma cycAdd_add {m : ℕ} (hm0 : 0 < m) (i : Fin m) (a b : ℕ) :
    cycAdd hm0 (cycAdd hm0 i a) b = cycAdd hm0 i (a + b) := by
  apply Fin.ext; simp [cycAdd, Nat.mod_add_mod, add_assoc]

private lemma cycAdd_one {m : ℕ} (hm0 : 0 < m) (i : Fin m) :
    cycAdd hm0 i 1 = cyclicNext hm0 i := rfl

private lemma support_prev_nonneg {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    (i : Fin m) {p : Plane} (hp : p ∈ convexHull ℝ (E : Set Plane)) :
    0 ≤ det2 (p - P.v i) (P.v (cycAdd (by have := P.hm; omega) i (m - 1)) - P.v i) := by
  have hm0 : 0 < m := by have := P.hm; omega
  set j := cycAdd hm0 i (m - 1)
  have hnxt : cyclicNext hm0 j = i := by
    apply Fin.ext; simp only [cyclicNext, j, cycAdd]
    rw [Nat.mod_add_mod, show i.1 + (m - 1) + 1 = i.1 + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  have hsup := P.support_nonneg j p hp
  rw [hnxt] at hsup
  have heq : det2 (P.v i - P.v j) (p - P.v j) = det2 (p - P.v i) (P.v j - P.v i) := by
    dsimp [det2]; ring
  linarith

/-- **Lemma L1 (Middle-Ray Cable-Cone Inclusion):**
On any plateau `(n + 1)`-minimiser (`n ≥ 4`, `h n < ⊤`), ordering the 3 unit neighbors
`u₁, u₂, u₃` of any extreme vertex `P.v i` inside the convex hull wedge forces the middle
neighbor `u₂` to lie inside the closed cone of `P.v i`'s two diametral partners `w₁, w₂`. -/
lemma middle_unitNeighbor_in_cable_cone_of_plateau {n m : ℕ} (hn : 4 ≤ n)
    (hplat : minDiam n = minDiam (n + 1)) (hh : h n < ⊤)
    {Y : Finset Plane} (hY : IsMinimiser (n + 1) Y)
    (P : CyclicPoly (extremePts Y) m) {s : ℕ} (hm_eq : m = 2 * s + 1)
    (hstar : ∀ i : Fin m, diamPartners Y (P.v i) =
      {P.v (cycAdd (by have := P.hm; omega) i s),
       P.v (cycAdd (by have := P.hm; omega) i (s + 1))})
    (i : Fin m) :
    let hm0 : 0 < m := by have := P.hm; omega
    let w₁ := P.v (cycAdd hm0 i s)
    let w₂ := P.v (cycAdd hm0 i (s + 1))
    ∃ u₁ u₂ u₃ : Plane,
      unitNeighbors Y (P.v i) = {u₁, u₂, u₃} ∧ u₁ ≠ u₂ ∧ u₂ ≠ u₃ ∧ u₁ ≠ u₃ ∧
      0 < det2 (u₁ - P.v i) (u₂ - P.v i) ∧ 0 < det2 (u₂ - P.v i) (u₃ - P.v i) ∧
      0 ≤ det2 (w₁ - P.v i) (u₂ - P.v i) ∧ 0 ≤ det2 (u₂ - P.v i) (w₂ - P.v i) := by
  have hm3 : 3 ≤ m := P.hm
  have hm0 : 0 < m := by omega
  have hm7 : 7 ≤ m := by
    have h7 := seven_le_card_extremePts_of_plateau hn hplat hh hY
    have hcard : (extremePts Y).card = m := by
      have himg : extremePts Y = Finset.univ.image P.v := by
        ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun hx => P.v_surj x hx, fun ⟨j, hj⟩ => hj ▸ P.v_mem j⟩
      rw [himg, Finset.card_image_of_injective _ P.v_inj, Finset.card_fin]
    omega
  set v := P.v i
  set w₁ := P.v (cycAdd hm0 i s)
  set w₂ := P.v (cycAdd hm0 i (s + 1))
  set e₀ := P.v (cycAdd hm0 i 1) - v
  set e₁ := P.v (cycAdd hm0 i (m - 1)) - v
  have hW : 0 < det2 e₀ e₁ :=
    cyclicPoly_det_triple_pos P i (a := 1) (b := m - 1) (by omega) (by omega) (by omega)
  have hW_mem : ∀ x ∈ Y, 0 ≤ det2 e₀ (x - v) ∧ 0 ≤ det2 (x - v) e₁ := fun x hx => by
    have hx_hull : x ∈ convexHull ℝ ((extremePts Y : Finset Plane) : Set Plane) := by
      rw [← convexHull_extremePts Y]; exact subset_convexHull ℝ _ hx
    exact ⟨P.support_nonneg i x hx_hull, support_prev_nonneg P i hx_hull⟩
  have hu3 : (unitNeighbors Y v).card = 3 :=
    (unitNeighbor_card_eq_three_of_plateau_extreme hn hplat hh hY).2 v (P.v_mem i)
  obtain ⟨u₁, u₂, u₃, hUeq, h12, h23, h13, hd12, hd23, _⟩ :=
    exists_ordered_triple_of_wedge (v := v) hW hu3
      (fun u hu => by rw [← dist_eq_norm, dist_comm, (mem_unitNeighbors.1 hu).2.2])
      (fun u hu => (hW_mem u (mem_unitNeighbors.1 hu).1).1)
      (fun u hu => (hW_mem u (mem_unitNeighbors.1 hu).1).2)
  have hw12 : 0 < det2 (w₁ - v) (w₂ - v) :=
    cyclicPoly_det_triple_pos P i (a := s) (b := s + 1) (by omega) (by omega) (by omega)
  have hw₁Y : w₁ ∈ Y := extremePts_subset Y (P.v_mem _)
  have hw₂Y : w₂ ∈ Y := extremePts_subset Y (P.v_mem _)
  have hu₁_mem : u₁ ∈ unitNeighbors Y v := by rw [hUeq]; simp
  have hu₂_mem : u₂ ∈ unitNeighbors Y v := by rw [hUeq]; simp
  have hu₃_mem : u₃ ∈ unitNeighbors Y v := by rw [hUeq]; simp
  have hd2_ne : u₂ - v ≠ 0 := sub_ne_zero.2 (mem_unitNeighbors.1 hu₂_mem).2.1
  have hw₁_ne : w₁ - v ≠ 0 := by
    intro h0; rw [h0] at hw12; simp [det2] at hw12
  have hw₂_ne : w₂ - v ≠ 0 := by
    intro h0; rw [h0] at hw12; simp [det2] at hw12
  -- First cone inequality: `0 ≤ det2 (u₂ - v) (w₂ - v)` (else delete `u₁` and escape along `cw2 (u₂ - v)`).
  have hcone2 : 0 ≤ det2 (u₂ - v) (w₂ - v) := by
    by_contra hlt; push Not at hlt
    have hgt : 0 < det2 (w₂ - v) (u₂ - v) := by
      have : det2 (w₂ - v) (u₂ - v) = -det2 (u₂ - v) (w₂ - v) := by dsimp [det2]; ring
      linarith
    have hgt1 : 0 < det2 (w₁ - v) (u₂ - v) :=
      det2_trans_wedge hW hw₂_ne (hW_mem w₁ hw₁Y).1 (hW_mem w₁ hw₁Y).2
        (hW_mem w₂ hw₂Y).1 (hW_mem w₂ hw₂Y).2
        (hW_mem u₂ (mem_unitNeighbors.1 hu₂_mem).1).1 (hW_mem u₂ (mem_unitNeighbors.1 hu₂_mem).1).2
        hw12 hgt
    obtain ⟨hu₁Y, hu₁v, _⟩ := mem_unitNeighbors.1 hu₁_mem
    obtain ⟨hXu₁, hdiam_eq⟩ := isMinimiser_erase_of_plateau hplat hY hu₁Y
    set w₀ : Plane := cw2 (u₂ - v)
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0; apply hd2_ne
      ext k; fin_cases k
      · have h := congrArg (fun z : Plane => z 1) h0; simp [w₀, cw2] at h ⊢; linarith
      · have h := congrArg (fun z : Plane => z 0) h0; simp [w₀, cw2] at h ⊢; linarith
    have htop := h_eq_top_of_strut_cable_cone_escape (by omega) hXu₁
      (Finset.mem_erase.2 ⟨hu₁v.symm, extremePts_subset Y (P.v_mem i)⟩) hw₀_ne
      (fun q hq => by
        obtain ⟨hqE, hqv, hdq⟩ := mem_unitNeighbors.1 hq
        have hqU : q ∈ unitNeighbors Y v :=
          mem_unitNeighbors.2 ⟨Finset.mem_of_mem_erase hqE, hqv, hdq⟩
        have hqu₁ : q ≠ u₁ := Finset.ne_of_mem_erase hqE
        rw [hUeq] at hqU; simp only [Finset.mem_insert, Finset.mem_singleton] at hqU
        have hsub : v - q = -(q - v) := by abel
        rw [hsub, inner_neg_left, inner_cw2]
        rcases hqU with hq1 | hq2 | hq3
        · exact (hqu₁ hq1).elim
        · rw [hq2]; dsimp [det2]; linarith
        · rw [hq3]; have : -det2 (u₃ - v) (u₂ - v) = det2 (u₂ - v) (u₃ - v) := by dsimp [det2]; ring
          linarith)
      (fun q hq => by
        obtain ⟨hqE, hqv, hdq⟩ := mem_diamPartners.1 hq
        rw [hdiam_eq] at hdq
        have hqC : q ∈ diamPartners Y v :=
          mem_diamPartners.2 ⟨Finset.mem_of_mem_erase hqE, hqv, hdq⟩
        rw [hstar i] at hqC; simp only [Finset.mem_insert, Finset.mem_singleton] at hqC
        rw [inner_cw2]
        rcases hqC with rfl | rfl
        · exact hgt1
        · exact hgt)
    exact absurd htop (ne_of_lt hh)
  -- Second cone inequality: `0 ≤ det2 (w₁ - v) (u₂ - v)` (else delete `u₃` and escape along `perp2 (u₂ - v)`).
  have hcone1 : 0 ≤ det2 (w₁ - v) (u₂ - v) := by
    by_contra hlt; push Not at hlt
    have hgt : 0 < det2 (u₂ - v) (w₁ - v) := by
      have : det2 (u₂ - v) (w₁ - v) = -det2 (w₁ - v) (u₂ - v) := by dsimp [det2]; ring
      linarith
    have hgt2 : 0 < det2 (u₂ - v) (w₂ - v) :=
      det2_trans_wedge hW hw₁_ne
        (hW_mem u₂ (mem_unitNeighbors.1 hu₂_mem).1).1 (hW_mem u₂ (mem_unitNeighbors.1 hu₂_mem).1).2
        (hW_mem w₁ hw₁Y).1 (hW_mem w₁ hw₁Y).2
        (hW_mem w₂ hw₂Y).1 (hW_mem w₂ hw₂Y).2
        hgt hw12
    obtain ⟨hu₃Y, hu₃v, _⟩ := mem_unitNeighbors.1 hu₃_mem
    obtain ⟨hXu₃, hdiam_eq⟩ := isMinimiser_erase_of_plateau hplat hY hu₃Y
    set w₀ : Plane := perp2 (u₂ - v)
    have hw₀_ne : w₀ ≠ 0 := by
      intro h0; apply hd2_ne
      ext k; fin_cases k
      · have h := congrArg (fun z : Plane => z 1) h0; simp [w₀, perp2] at h ⊢; linarith
      · have h := congrArg (fun z : Plane => z 0) h0; simp [w₀, perp2] at h ⊢; linarith
    have htop := h_eq_top_of_strut_cable_cone_escape (by omega) hXu₃
      (Finset.mem_erase.2 ⟨hu₃v.symm, extremePts_subset Y (P.v_mem i)⟩) hw₀_ne
      (fun q hq => by
        obtain ⟨hqE, hqv, hdq⟩ := mem_unitNeighbors.1 hq
        have hqU : q ∈ unitNeighbors Y v :=
          mem_unitNeighbors.2 ⟨Finset.mem_of_mem_erase hqE, hqv, hdq⟩
        have hqu₃ : q ≠ u₃ := Finset.ne_of_mem_erase hqE
        rw [hUeq] at hqU; simp only [Finset.mem_insert, Finset.mem_singleton] at hqU
        have hsub : v - q = -(q - v) := by abel
        rw [hsub, inner_neg_left, inner_perp2]
        rcases hqU with hq1 | hq2 | hq3
        · rw [hq1]; have : -det2 (u₂ - v) (u₁ - v) = det2 (u₁ - v) (u₂ - v) := by dsimp [det2]; ring
          linarith
        · rw [hq2]; dsimp [det2]; linarith
        · exact (hqu₃ hq3).elim)
      (fun q hq => by
        obtain ⟨hqE, hqv, hdq⟩ := mem_diamPartners.1 hq
        rw [hdiam_eq] at hdq
        have hqC : q ∈ diamPartners Y v :=
          mem_diamPartners.2 ⟨Finset.mem_of_mem_erase hqE, hqv, hdq⟩
        rw [hstar i] at hqC; simp only [Finset.mem_insert, Finset.mem_singleton] at hqC
        rw [inner_perp2]
        rcases hqC with rfl | rfl
        · exact hgt
        · exact hgt2)
    exact absurd htop (ne_of_lt hh)
  exact ⟨u₁, u₂, u₃, hUeq, h12, h23, h13, hd12, hd23, hcone1, hcone2⟩

/-! ### 2. Lemma L2 — Exact Unit Hull-Edge Reduction (Pure Polynomial Proof) -/

/-- Pure polynomial half-plane lemma for Step L2e (zero trigonometry):
if `(c₁, s₁)` and `(dx, dy)` are unit vectors with `0 < s₁ ≤ 1/2`, `0 < c₁`, `dy ≥ -s₁`,
and `c₁ dx + s₁ dy ≥ -1/2`, then `s₁ dx + c₁ dy ≥ 0`. -/
private lemma nonneg_skew_dot_of_narrow_strip {c₁ s₁ dx dy : ℝ}
    (hcs : c₁ ^ 2 + s₁ ^ 2 = 1) (hc₁ : 0 < c₁) (hs₁_pos : 0 < s₁) (hs₁_le : s₁ ≤ 1 / 2)
    (hd : dx ^ 2 + dy ^ 2 = 1) (hdy : -s₁ ≤ dy) (hsep : -(1 / 2 : ℝ) ≤ c₁ * dx + s₁ * dy) :
    0 ≤ s₁ * dx + c₁ * dy := by
  by_cases hdx : 0 ≤ dx
  · by_cases hdy0 : 0 ≤ dy
    · nlinarith only [hs₁_pos, hc₁, hdx, hdy0]
    · have hx_sq : c₁ ^ 2 ≤ dx ^ 2 := by nlinarith only [hcs, hd, hdy, hdy0]
      have hx_ge : c₁ ≤ dx := by nlinarith only [hx_sq, hc₁, hdx]
      nlinarith only [hs₁_pos, hc₁, hx_ge, hdy]
  · push Not at hdx
    by_cases hdy0 : dy ≤ 0
    · have hx_sq : c₁ ^ 2 ≤ dx ^ 2 := by nlinarith only [hcs, hd, hdy, hdy0]
      have hx_le : dx ≤ -c₁ := by nlinarith only [hx_sq, hc₁, hdx]
      have hc₁_sq : 3 / 4 ≤ c₁ ^ 2 := by nlinarith only [hcs, hs₁_pos, hs₁_le]
      nlinarith only [hc₁, hs₁_pos, hx_le, hdy0, hc₁_sq, hsep]
    · push Not at hdy0
      by_contra hlt; push Not at hlt
      have hsq : c₁ ^ 2 < dx ^ 2 := by
        have hlt' : c₁ * dy < s₁ * (-dx) := by linarith
        have hpos1 : 0 < c₁ * dy := mul_pos hc₁ hdy0
        have h1 : c₁ ^ 2 * dy ^ 2 < s₁ ^ 2 * dx ^ 2 := by nlinarith only [hlt', hpos1]
        nlinarith only [h1, hcs, hd]
      have hx_lt : dx < -c₁ := by nlinarith only [hsq, hc₁, hdx]
      have hdiff_ge : (1 / 2 : ℝ) ≤ c₁ ^ 2 - s₁ ^ 2 := by nlinarith only [hcs, hs₁_pos, hs₁_le]
      have hid : c₁ * (c₁ * dx + s₁ * dy) = (c₁ ^ 2 - s₁ ^ 2) * dx + s₁ * (s₁ * dx + c₁ * dy) := by ring
      have hbad : c₁ * (c₁ * dx + s₁ * dy) < -(1 / 2 : ℝ) * c₁ := by
        nlinarith only [hid, hdiff_ge, hx_lt, hc₁, hs₁_pos, hlt]
      nlinarith only [hbad, hsep, hc₁]

/-- **Lemma L2 (All Hull Edges Have Exact Unit Length):**
On a plateau `(n + 1)`-minimiser (`n ≥ 4`, `h n < ⊤`), every consecutive hull edge
`[P.v i, P.v (cyclicNext _ i)]` has length exactly `1`. -/
lemma hull_edge_dist_eq_one_of_plateau {n m : ℕ} (hn : 4 ≤ n)
    (hplat : minDiam n = minDiam (n + 1)) (hh : h n < ⊤)
    {Y : Finset Plane} (hY : IsMinimiser (n + 1) Y)
    (P : CyclicPoly (extremePts Y) m) {s : ℕ} (hm_eq : m = 2 * s + 1)
    (hstar : ∀ i : Fin m, diamPartners Y (P.v i) =
      {P.v (cycAdd (by have := P.hm; omega) i s),
       P.v (cycAdd (by have := P.hm; omega) i (s + 1))})
    (i : Fin m) :
    dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) = 1 := by
  have hm0 : 0 < m := by have := P.hm; omega
  set nxt := cyclicNext hm0
  set v₀ := P.v i
  set v₁ := P.v (nxt i)
  have hv₀Y : v₀ ∈ Y := extremePts_subset Y (P.v_mem i)
  have hv₁Y : v₁ ∈ Y := extremePts_subset Y (P.v_mem (nxt i))
  have hv01 : v₀ ≠ v₁ := fun h => by
    have hfin := congrArg Fin.val (P.v_inj h)
    dsimp only [nxt, cyclicNext] at hfin
    have := i.2; have := P.hm
    by_cases hlast : i.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hlast] at hfin; omega
    · rw [show i.1 + 1 = m by omega, Nat.mod_self] at hfin; omega
  set L : ℝ := dist v₀ v₁
  have hL_ge1 : 1 ≤ L := (isSeparated'_one_iff_dist (Y : Set Plane)).1 hY.1.2 hv₀Y hv₁Y hv01
  refine le_antisymm ?_ hL_ge1
  by_contra hL_gt1; push Not at hL_gt1
  have hL_pos : 0 < L := by linarith
  set D : ℝ := Metric.diam (Y : Set Plane)
  have hL_le_D : L ≤ D := Metric.dist_le_diam_of_mem Y.finite_toSet.isBounded hv₀Y hv₁Y
  -- Frame-free orthonormal basis `(e, perp2 e)` along `v₁ - v₀`.
  set e : Plane := L⁻¹ • (v₁ - v₀)
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hL_pos),
      ← dist_eq_norm, dist_comm, inv_mul_cancel₀ hL_pos.ne']
  have hv1_sub : v₁ - v₀ = L • e := by
    dsimp only [e]; rw [smul_smul, mul_inv_cancel₀ hL_pos.ne', one_smul]
  let x : Plane → ℝ := fun p => inner ℝ (p - v₀) e
  let y : Plane → ℝ := fun p => det2 e (p - v₀)
  have hy_nn_conv : ∀ p ∈ convexHull ℝ (Y : Set Plane), 0 ≤ y p := fun p hp => by
    rw [convexHull_extremePts Y] at hp
    have hsup := P.support_nonneg i p hp
    have hmul : y p = L⁻¹ * det2 (v₁ - v₀) (p - v₀) := by
      dsimp only [y, e, det2, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hmul]; exact mul_nonneg (inv_nonneg.2 hL_pos.le) hsup
  have hy_nn : ∀ p ∈ Y, 0 ≤ y p := fun p hp => hy_nn_conv p (subset_convexHull ℝ _ hp)
  -- Obtain ordered unit neighbors `u₁, u₂, u₃` of `v₀` with `u₂` in the cable cone `(w₁, w₂)`.
  obtain ⟨u₁, u₂, u₃, hUeq, h12, h23, h13, hd12, _, _, hcone2⟩ :=
    middle_unitNeighbor_in_cable_cone_of_plateau hn hplat hh hY P hm_eq hstar i
  set w₂ := P.v (cycAdd hm0 i (s + 1))
  have hu₁_mem : u₁ ∈ unitNeighbors Y v₀ := by rw [hUeq]; simp
  have hu₂_mem : u₂ ∈ unitNeighbors Y v₀ := by rw [hUeq]; simp
  obtain ⟨hu₁Y, hu₁v, hdu₁⟩ := mem_unitNeighbors.1 hu₁_mem
  obtain ⟨hu₂Y, hu₂v, hdu₂⟩ := mem_unitNeighbors.1 hu₂_mem
  -- Step L2a: strictly positive heights `0 < y u₁` and `0 < y u₂` (otherwise on open hull edge `[v₀, v₁]`).
  have hy_pos_of_unit : ∀ u ∈ unitNeighbors Y v₀, 0 < y u := by
    intro u hu
    obtain ⟨huY, huv, hdu⟩ := mem_unitNeighbors.1 hu
    refine lt_of_le_of_ne (hy_nn u huY) (fun hy0 => ?_)
    have hy_eq0 : y u = 0 := hy0.symm
    have hnsq : x u ^ 2 + y u ^ 2 = 1 := by
      have h1 : ‖u - v₀‖ ^ 2 = 1 := by rw [← dist_eq_norm, dist_comm, hdu, one_pow]
      rw [norm_sq_plane_frame he_norm] at h1; exact h1
    rw [hy_eq0] at hnsq
    have hx_pm : x u = 1 ∨ x u = -1 := sq_eq_one_iff.1 (by linarith)
    have hx_pos : x u = 1 := by
      rcases hx_pm with h1 | hm1
      · exact h1
      · -- `u - v₀ = -e` contradicts `support_prev_nonneg P i` (`0 ≤ det2 (-e) (v_{i-1} - v₀)`).
        have hu_eq : u - v₀ = (-1 : ℝ) • e := by
          have hd := plane_decomp_frame he_norm (u - v₀)
          change u - v₀ = x u • e + y u • perp2 e at hd
          rw [hm1, hy_eq0, zero_smul, add_zero] at hd; exact hd
        have hprev := support_prev_nonneg P i
          (show u ∈ convexHull ℝ ((extremePts Y : Finset Plane) : Set Plane) by
            rw [← convexHull_extremePts Y]; exact subset_convexHull ℝ _ huY)
        have hW : 0 < det2 (v₁ - v₀) (P.v (cycAdd hm0 i (m - 1)) - v₀) :=
          cyclicPoly_det_triple_pos P i (a := 1) (b := m - 1) (by omega) (by have := P.hm; omega) (by have := P.hm; omega)
        rw [hv1_sub] at hW
        have h1 : det2 (L • e) (P.v (cycAdd hm0 i (m - 1)) - v₀) =
            L * det2 e (P.v (cycAdd hm0 i (m - 1)) - v₀) := by dsimp [det2]; ring
        have h2 : det2 (u - v₀) (P.v (cycAdd hm0 i (m - 1)) - v₀) =
            -det2 e (P.v (cycAdd hm0 i (m - 1)) - v₀) := by rw [hu_eq]; dsimp [det2]; ring
        nlinarith only [hW, h1, h2, hprev, hL_pos]
    -- Now `u = (1 - 1/L) • v₀ + (1/L) • v₁ ∈ convexHull (Y.erase u) ∩ frontier (conv Y)`!
    have hu_seg : u = (1 - L⁻¹) • v₀ + L⁻¹ • v₁ := by
      have hd := plane_decomp_frame he_norm (u - v₀)
      change u - v₀ = x u • e + y u • perp2 e at hd
      rw [hx_pos, hy_eq0, one_smul, zero_smul, add_zero] at hd
      have h1 : u - v₀ = L⁻¹ • (v₁ - v₀) := hd
      have : u = v₀ + L⁻¹ • (v₁ - v₀) := eq_add_of_sub_eq' h1
      rw [this, sub_smul, one_smul, smul_sub]; module
    have huv₁ : u ≠ v₁ := fun h => by rw [h] at hdu; linarith
    have hu_notE : u ∉ extremePts Y := by
      intro hE
      have hmem : u ∈ convexHull ℝ ((Y.erase u : Finset Plane) : Set Plane) := by
        have hseg : u ∈ segment ℝ v₀ v₁ := ⟨1 - L⁻¹, L⁻¹, by
          have : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL_ge1; linarith,
          inv_nonneg.2 hL_pos.le, by ring, hu_seg.symm⟩
        rw [← convexHull_pair] at hseg
        refine convexHull_mono (fun z hz => ?_) hseg
        rcases hz with rfl | rfl
        · exact Finset.mem_erase.2 ⟨huv.symm, hv₀Y⟩
        · exact Finset.mem_erase.2 ⟨huv₁.symm, hv₁Y⟩
      exact (Finset.mem_filter.1 hE).2 hmem
    have hu_fr : u ∈ frontier (convexHull ℝ (Y : Set Plane)) := by
      by_contra hnotfr
      have hu_int := (mem_interior_convexHull_iff_not_mem_frontier huY).2 hnotfr
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.1 isOpen_interior u hu_int
      set z_out : Plane := u - (r / 2) • perp2 e
      have hperp_norm : ‖perp2 e‖ = 1 := by
        have hsq : ‖perp2 e‖ ^ 2 = 1 := by
          rw [norm_sq_plane]; simp [perp2]; exact by
            have := norm_sq_eq_one_coords he_norm; linarith
        nlinarith only [hsq, norm_nonneg (perp2 e)]
      have hz_in : z_out ∈ convexHull ℝ (Y : Set Plane) := interior_subset (hr_sub (by
        rw [Metric.mem_ball, dist_eq_norm,
          show z_out - u = -(r / 2) • perp2 e by dsimp [z_out]; rw [sub_sub_cancel_left, neg_smul],
          norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith), hperp_norm]; linarith))
      have hyn := hy_nn_conv z_out hz_in
      have hy_val : y z_out = -(r / 2) := by
        dsimp only [y, z_out]
        have h1 : u - (r / 2) • perp2 e - v₀ = (u - v₀) - (r / 2) • perp2 e := by abel
        rw [h1]
        have h2 : det2 e ((u - v₀) - (r / 2) • perp2 e) =
            det2 e (u - v₀) - (r / 2) * det2 e (perp2 e) := by dsimp [det2]; ring
        have h3 : det2 e (perp2 e) = 1 := by
          dsimp [det2, perp2]; have := norm_sq_eq_one_coords he_norm; linarith
        rw [h2, h3]; change y u - r / 2 * 1 = -(r / 2); rw [hy_eq0]; ring
      linarith
    have hfr_eq := frontier_eq_extremePts_of_plateau hn hplat hh hY
    have : u ∈ extremePts Y := by rw [← hfr_eq]; exact Finset.mem_filter.2 ⟨huY, hu_fr⟩
    exact hu_notE this
  set c₁ := x u₁; set s₁ := y u₁
  set c₂ := x u₂; set s₂ := y u₂
  have hs₁_pos : 0 < s₁ := hy_pos_of_unit u₁ hu₁_mem
  have hs₂_pos : 0 < s₂ := hy_pos_of_unit u₂ hu₂_mem
  have hcs₁ : c₁ ^ 2 + s₁ ^ 2 = 1 := by
    have h1 : ‖u₁ - v₀‖ ^ 2 = 1 := by rw [← dist_eq_norm, dist_comm, hdu₁, one_pow]
    rw [norm_sq_plane_frame he_norm] at h1; exact h1
  have hcs₂ : c₂ ^ 2 + s₂ ^ 2 = 1 := by
    have h1 : ‖u₂ - v₀‖ ^ 2 = 1 := by rw [← dist_eq_norm, dist_comm, hdu₂, one_pow]
    rw [norm_sq_plane_frame he_norm] at h1; exact h1
  -- Step L2b: `w₂ = P.v (i + s + 1)` is a diametral partner of BOTH `v₀` and `v₁`, so `x w₂ = L/2` and `c₂ > 0`.
  have hw₂_d0 : dist v₀ w₂ = D := by
    have hmem : w₂ ∈ diamPartners Y v₀ := by rw [hstar i]; simp [w₂]
    exact (mem_diamPartners.1 hmem).2.2
  have hw₂_d1 : dist v₁ w₂ = D := by
    have hmem : w₂ ∈ diamPartners Y v₁ := by
      rw [hstar (nxt i)]; simp only [Finset.mem_insert, Finset.mem_singleton]
      left; dsimp only [w₂, nxt]; congr 1
      rw [← cycAdd_one, cycAdd_add, add_comm 1 s]
    exact (mem_diamPartners.1 hmem).2.2
  have hxw₂ : x w₂ = L / 2 := by
    have h0 : x w₂ ^ 2 + y w₂ ^ 2 = D ^ 2 := by
      have h1 : ‖w₂ - v₀‖ ^ 2 = D ^ 2 := by rw [← dist_eq_norm, dist_comm, hw₂_d0]
      rw [norm_sq_plane_frame he_norm] at h1; exact h1
    have h1 : (x w₂ - L) ^ 2 + y w₂ ^ 2 = D ^ 2 := by
      have h2 : ‖w₂ - v₁‖ ^ 2 = D ^ 2 := by rw [← dist_eq_norm, dist_comm, hw₂_d1]
      rw [norm_sq_plane_frame he_norm] at h2
      have hx1 : inner ℝ (w₂ - v₁) e = x w₂ - L := by
        rw [show w₂ - v₁ = (w₂ - v₀) - (v₁ - v₀) by abel, inner_sub_left, hv1_sub,
          real_inner_smul_left, real_inner_self_eq_norm_sq, he_norm]; ring
      have hy1 : det2 e (w₂ - v₁) = y w₂ := by
        rw [show w₂ - v₁ = (w₂ - v₀) - (v₁ - v₀) by abel, hv1_sub]
        dsimp only [y, det2]; simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
      rw [hx1, hy1] at h2; exact h2
    nlinarith only [h0, h1, hL_pos]
  set h_w := y w₂
  have hh_w_sq : h_w ^ 2 = D ^ 2 - L ^ 2 / 4 := by
    have h0 : x w₂ ^ 2 + y w₂ ^ 2 = D ^ 2 := by
      have h1 : ‖w₂ - v₀‖ ^ 2 = D ^ 2 := by rw [← dist_eq_norm, dist_comm, hw₂_d0]
      rw [norm_sq_plane_frame he_norm] at h1; exact h1
    rw [hxw₂] at h0; dsimp only [h_w]; linarith
  have hh_w_ge : 3 / 4 * L ^ 2 ≤ h_w ^ 2 := by nlinarith only [hh_w_sq, hL_le_D, hL_pos]
  have hh_w_pos : 0 < h_w := by
    have hnn := hy_nn w₂ (extremePts_subset Y (P.v_mem _))
    nlinarith only [hh_w_ge, hL_pos, hnn]
  have hc₂_pos : 0 < c₂ := by
    have hdet_eq : det2 (u₂ - v₀) (w₂ - v₀) = c₂ * h_w - s₂ * (L / 2) := by
      rw [det2_plane_frame he_norm]; change c₂ * h_w - s₂ * x w₂ = _; rw [hxw₂]
    rw [hdet_eq] at hcone2
    nlinarith only [hcone2, hs₂_pos, hL_pos, hh_w_pos]
  -- Step L2c: Pure algebraic deduction of `0 < s₁ < 1/2` and `0 < c₁`, `3/4 < c₁ ^ 2`.
  set α := c₁ * c₂ + s₁ * s₂
  set β := c₁ * s₂ - s₁ * c₂
  have hβ_pos : 0 < β := by
    have : det2 (u₁ - v₀) (u₂ - v₀) = β := det2_plane_frame he_norm (u₁ - v₀) (u₂ - v₀)
    linarith
  have hα_le : α ≤ 1 / 2 := by
    have hsep : 1 ≤ dist u₁ u₂ := (isSeparated'_one_iff_dist (Y : Set Plane)).1 hY.1.2 hu₁Y hu₂Y h12
    have hsq : 1 ≤ ‖(u₁ - v₀) - (u₂ - v₀)‖ ^ 2 := by
      rw [show (u₁ - v₀) - (u₂ - v₀) = u₁ - u₂ by abel, ← dist_eq_norm]; nlinarith only [hsep]
    rw [norm_sub_sq_real, ← dist_eq_norm, ← dist_eq_norm, dist_comm u₁ v₀, dist_comm u₂ v₀,
      hdu₁, hdu₂, inner_plane_frame he_norm] at hsq
    change 1 ≤ 1 ^ 2 - 2 * α + 1 ^ 2 at hsq; linarith
  have hαβ : α ^ 2 + β ^ 2 = 1 := by dsimp [α, β]; nlinarith only [hcs₁, hcs₂]
  have hc₂_id : c₂ = α * c₁ - β * s₁ := by dsimp [α, β]; linear_combination -c₂ * hcs₁
  have hs₂_id : s₂ = α * s₁ + β * c₁ := by dsimp [α, β]; linear_combination -s₂ * hcs₁
  have hα_pos : 0 < α := by
    by_contra hle; push Not at hle
    have hc₁_neg : c₁ < 0 := by nlinarith only [hc₂_id, hc₂_pos, hβ_pos, hs₁_pos, hle]
    nlinarith only [hs₂_id, hs₂_pos, hle, hs₁_pos, hβ_pos, hc₁_neg]
  have hc₁_pos : 0 < c₁ := by nlinarith only [hc₂_id, hc₂_pos, hα_pos, hβ_pos, hs₁_pos]
  have hβ_sq : 3 / 4 ≤ β ^ 2 := by nlinarith only [hαβ, hα_pos, hα_le]
  have hs₁_lt : s₁ < 1 / 2 := by
    have h1 : β * s₁ < (1 / 2 : ℝ) * c₁ := by nlinarith only [hc₂_id, hc₂_pos, hα_le, hc₁_pos]
    have hpos_bs : 0 < β * s₁ := mul_pos hβ_pos hs₁_pos
    have h2 : β ^ 2 * s₁ ^ 2 < (1 / 4 : ℝ) * c₁ ^ 2 := by nlinarith only [h1, hpos_bs]
    nlinarith only [h2, hβ_sq, hcs₁, hs₁_pos]
  have hc₁_sq : 3 / 4 < c₁ ^ 2 := by nlinarith only [hcs₁, hs₁_pos, hs₁_lt]
  -- Step L2d: `L ≥ 2 c₁`, `L² > 3`, `h_w > 3/2`, and strict barycentric interiority `u₁ ∈ Y \ extremePts Y`.
  have hu₁_ne_v₁ : u₁ ≠ v₁ := fun h => by rw [h] at hdu₁; linarith
  have hL_ge_2c₁ : 2 * c₁ ≤ L := by
    have hsep : 1 ≤ dist u₁ v₁ := (isSeparated'_one_iff_dist (Y : Set Plane)).1 hY.1.2 hu₁Y hv₁Y hu₁_ne_v₁
    have hsq : 1 ≤ ‖(u₁ - v₀) - (v₁ - v₀)‖ ^ 2 := by
      rw [show (u₁ - v₀) - (v₁ - v₀) = u₁ - v₁ by abel, ← dist_eq_norm]; nlinarith only [hsep]
    rw [norm_sub_sq_real, ← dist_eq_norm, ← dist_eq_norm, dist_comm u₁ v₀, dist_comm v₁ v₀,
      hdu₁, hv1_sub, real_inner_smul_right] at hsq
    change 1 ≤ 1 ^ 2 - 2 * (L * c₁) + L ^ 2 at hsq
    nlinarith only [hsq, hL_pos]
  have hL_sq : 3 < L ^ 2 := by nlinarith only [hL_ge_2c₁, hc₁_sq, hc₁_pos, hL_pos]
  have hh_w_gt : 3 / 2 < h_w := by nlinarith only [hh_w_ge, hL_sq, hh_w_pos]
  have hu₁_ne_w₂ : u₁ ≠ w₂ := fun h => by rw [h, hw₂_d0] at hdu₁; linarith
  have hu₁_notE : u₁ ∉ extremePts Y := by
    intro hE
    set lw : ℝ := s₁ / h_w
    set l1 : ℝ := c₁ / L - s₁ / (2 * h_w)
    set l0 : ℝ := 1 - l1 - lw
    have hlw_pos : 0 < lw := div_pos hs₁_pos hh_w_pos
    have hlw_lt : lw < 1 / 3 := by
      dsimp only [lw]; rw [div_lt_iff₀ hh_w_pos]; linarith
    have hl1_pos : 0 < l1 := by
      dsimp only [l1]; rw [sub_pos, div_lt_div_iff₀ (by positivity) hL_pos]
      have hsq_lt : (s₁ * L) ^ 2 < (c₁ * (2 * h_w)) ^ 2 := by
        have hs1_sq : s₁ ^ 2 < 1 / 4 := by nlinarith only [hs₁_pos, hs₁_lt]
        have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
        have h1 : s₁ ^ 2 * L ^ 2 < (1 / 4 : ℝ) * L ^ 2 := by nlinarith only [hs1_sq, hL2_pos]
        have h4 : 3 * L ^ 2 ≤ 4 * h_w ^ 2 := by linarith
        have h2 : (9 / 4 : ℝ) * L ^ 2 < 4 * c₁ ^ 2 * h_w ^ 2 := by
          nlinarith only [hc₁_sq, h4, hL2_pos]
        nlinarith only [h1, h2, hL2_pos]
      have hpos1 : 0 < s₁ * L := mul_pos hs₁_pos hL_pos
      have hpos2 : 0 < c₁ * (2 * h_w) := by positivity
      nlinarith only [hsq_lt, hpos1, hpos2]
    have hl1_lt : l1 < 1 / 2 := by
      have h1 : c₁ / L ≤ 1 / 2 := by rw [div_le_iff₀ hL_pos]; linarith
      have h2 : 0 < s₁ / (2 * h_w) := by positivity
      dsimp only [l1]; linarith
    have hl0_pos : 0 < l0 := by dsimp only [l0]; linarith
    -- Check `l0 • v₀ + l1 • v₁ + lw • w₂ = u₁` via `plane_decomp_frame`!
    have hcomb : l0 • v₀ + l1 • v₁ + lw • w₂ = u₁ := by
      have hsub : (l0 • v₀ + l1 • v₁ + lw • w₂) - v₀ = l1 • (v₁ - v₀) + lw • (w₂ - v₀) := by
        have hsum1 : l0 + l1 + lw = 1 := by dsimp [l0]; ring
        have : (1 : ℝ) • v₀ = (l0 + l1 + lw) • v₀ := by rw [hsum1]
        calc l0 • v₀ + l1 • v₁ + lw • w₂ - v₀
            = l0 • v₀ + l1 • v₁ + lw • w₂ - (l0 + l1 + lw) • v₀ := by rw [← this, one_smul]
          _ = l1 • (v₁ - v₀) + lw • (w₂ - v₀) := by module
      apply (sub_left_inj (a := v₀)).1
      rw [hsub, plane_decomp_frame he_norm (u₁ - v₀), plane_decomp_frame he_norm (w₂ - v₀), hv1_sub]
      change l1 • (L • e) + lw • (x w₂ • e + h_w • perp2 e) = c₁ • e + s₁ • perp2 e
      rw [hxw₂, smul_add]
      have h1 : l1 • (L • e) = (l1 * L) • e := smul_smul l1 L e
      have h2 : lw • ((L / 2) • e) = (lw * (L / 2)) • e := smul_smul lw (L / 2) e
      have h3 : lw • (h_w • perp2 e) = (lw * h_w) • perp2 e := smul_smul lw h_w (perp2 e)
      rw [h1, h2, h3, ← add_assoc, ← add_smul]
      congr 1
      · congr 1; dsimp only [l1, lw]; field_simp [hL_pos.ne', hh_w_pos.ne']; ring
      · congr 1; dsimp only [lw]; field_simp [hh_w_pos.ne']
    -- Thus `u₁ ∈ convexHull ℝ (Y.erase u₁)`, contradicting `u₁ ∈ extremePts Y`!
    have hmem_er : u₁ ∈ convexHull ℝ ((Y.erase u₁ : Finset Plane) : Set Plane) := by
      rw [mem_convexHull_finset_iff]
      let f : Plane → ℝ := fun q =>
        (if q = v₀ then l0 else 0) + (if q = v₁ then l1 else 0) + (if q = w₂ then lw else 0)
      have hv0w2 : v₀ ≠ w₂ := fun h => by rw [h, dist_self] at hw₂_d0; linarith
      have hv1w2 : v₁ ≠ w₂ := fun h => by rw [h, dist_self] at hw₂_d1; linarith
      have hv₀_er : v₀ ∈ Y.erase u₁ := Finset.mem_erase.2 ⟨hu₁v.symm, hv₀Y⟩
      have hv₁_er : v₁ ∈ Y.erase u₁ := Finset.mem_erase.2 ⟨hu₁_ne_v₁.symm, hv₁Y⟩
      have hw₂_er : w₂ ∈ Y.erase u₁ := Finset.mem_erase.2 ⟨hu₁_ne_w₂.symm, extremePts_subset Y (P.v_mem _)⟩
      refine ⟨f, fun q _ => by dsimp [f]; split_ifs <;> linarith, ?_, ?_⟩
      · dsimp only [f]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', hv₀_er, hv₁_er, hw₂_er, ↓reduceIte]
        dsimp only [l0]; ring
      · dsimp only [f]
        simp only [add_smul, ite_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq',
          hv₀_er, hv₁_er, hw₂_er, ↓reduceIte]
        exact hcomb
    exact (Finset.mem_filter.1 hE).2 hmem_er
  -- Step L2e: Contradict `robust_positive_span_of_plateau_interior` at `z = u₁, q = v₀`!
  have hu₁I : u₁ ∈ Y \ extremePts Y := Finset.mem_sdiff.2 ⟨hu₁Y, hu₁_notE⟩
  obtain ⟨_, hspan⟩ := robust_positive_span_of_plateau_interior hn hplat hh hY hu₁I hv₀Y hu₁v.symm
  have hee : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he_norm]; norm_num
  have horth_e : inner ℝ (perp2 e) e = 0 := by rw [inner_plane_eq]; simp [perp2]; ring
  set w_esc : Plane := (-s₁) • e + (-c₁) • perp2 e
  have hw_esc_ne : w_esc ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : Plane => inner ℝ z e) h0
    rw [inner_zero_left] at h1
    dsimp only [w_esc] at h1
    rw [inner_add_left, real_inner_smul_left, hee, real_inner_smul_left, horth_e] at h1
    linarith
  obtain ⟨p, hp_er, hlt⟩ := hspan w_esc hw_esc_ne
  have hpv₀ : p ≠ v₀ := Finset.ne_of_mem_erase hp_er
  have hpU : p ∈ unitNeighbors Y u₁ := Finset.mem_of_mem_erase hp_er
  obtain ⟨hpY, _, hdp⟩ := mem_unitNeighbors.1 hpU
  set dx := inner ℝ (p - u₁) e
  set dy := det2 e (p - u₁)
  have hd_sq : dx ^ 2 + dy ^ 2 = 1 := by
    have h1 : ‖p - u₁‖ ^ 2 = 1 := by rw [← dist_eq_norm, dist_comm, hdp, one_pow]
    rw [norm_sq_plane_frame he_norm] at h1; exact h1
  have hdy : -s₁ ≤ dy := by
    have hpy := hy_nn p hpY
    have hsub : dy = y p - s₁ := by
      dsimp only [dy, y, s₁]; rw [show p - u₁ = (p - v₀) - (u₁ - v₀) by abel]; dsimp [det2]; ring
    linarith
  have hsep_p : -(1 / 2 : ℝ) ≤ c₁ * dx + s₁ * dy := by
    have hsep1 : 1 ≤ dist p v₀ := (isSeparated'_one_iff_dist (Y : Set Plane)).1 hY.1.2 hpY hv₀Y hpv₀
    have hsq : 1 ≤ ‖(p - u₁) + (u₁ - v₀)‖ ^ 2 := by
      rw [show (p - u₁) + (u₁ - v₀) = p - v₀ by abel, ← dist_eq_norm]; nlinarith only [hsep1]
    rw [norm_add_sq_real, ← dist_eq_norm, ← dist_eq_norm, dist_comm p u₁, dist_comm u₁ v₀,
      hdp, hdu₁, inner_plane_frame he_norm] at hsq
    change 1 ≤ 1 ^ 2 + 2 * (dx * c₁ + dy * s₁) + 1 ^ 2 at hsq; linarith
  have hge0 : 0 ≤ s₁ * dx + c₁ * dy :=
    nonneg_skew_dot_of_narrow_strip hcs₁ hc₁_pos hs₁_pos hs₁_lt.le hd_sq hdy hsep_p
  have hdot_eq : inner ℝ (u₁ - p) w_esc = s₁ * dx + c₁ * dy := by
    rw [show u₁ - p = -(p - u₁) by abel, inner_neg_left, inner_plane_frame he_norm]
    have hwe : inner ℝ w_esc e = -s₁ := by
      dsimp only [w_esc]
      rw [inner_add_left, real_inner_smul_left, hee, real_inner_smul_left, horth_e]; ring
    have hwp : det2 e w_esc = -c₁ := by
      dsimp only [w_esc]
      have h1 : det2 e ((-s₁) • e + (-c₁) • perp2 e) =
          (-s₁) * det2 e e + (-c₁) * det2 e (perp2 e) := by dsimp [det2]; ring
      have h2 : det2 e (perp2 e) = 1 := by
        dsimp [det2, perp2]; have := norm_sq_eq_one_coords he_norm; linarith
      rw [h1, h2]; dsimp [det2]; ring
    rw [hwe, hwp]; change -(dx * -s₁ + dy * -c₁) = _; ring
  linarith

/-! ### 3. Lemmas L3 & L4 — Zero-Trig Star Coordinates, Collar Contraction, & Kissing Contradiction -/

/-- Algebraic core of Lemma L4: any two unit vectors `u₀ = (x₀, y₀)` in `cone(A, B)` and
`u₁ = (x₁, y₁)` in `cone(B', C')` with `D² ≥ 2` and separation from opposite endpoints satisfy
`(1 + x₁ - x₀)² + (y₁ - y₀)² < 1`. -/
private lemma collar_dist_sq_lt_one {D h x₀ y₀ x₁ y₁ : ℝ}
    (hD2 : 2 ≤ D ^ 2) (hD_pos : 0 < D) (hh_pos : 0 < h) (hh_sq : h ^ 2 = D ^ 2 - 1 / 4)
    (hu₀ : x₀ ^ 2 + y₀ ^ 2 = 1) (hu₁ : x₁ ^ 2 + y₁ ^ 2 = 1)
    (hy₀_pos : 0 < y₀) (hy₁_pos : 0 < y₁)
    (hx₀_le_half : x₀ ≤ 1 / 2) (hx₁_ge_mhalf : -(1 / 2 : ℝ) ≤ x₁)
    (hB₀ : 0 ≤ h * x₀ - (1 / 2 : ℝ) * y₀)
    (hA₀ : 0 ≤ (3 / 2 - 1 / (2 * D ^ 2)) * y₀ - (h * (D ^ 2 - 1) / D ^ 2) * x₀)
    (hB₁ : 0 ≤ -(1 / 2 : ℝ) * y₁ - h * x₁)
    (hC₁ : 0 ≤ x₁ * (h * (D ^ 2 - 1) / D ^ 2) - y₁ * (-(3 / 2 - 1 / (2 * D ^ 2)))) :
    (1 + x₁ - x₀) ^ 2 + (y₁ - y₀) ^ 2 < 1 := by
  have hAx_pos : 0 < 3 / 2 - 1 / (2 * D ^ 2) := by
    have : 1 / (2 * D ^ 2) ≤ 1 / 4 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hAy_pos : 0 < h * (D ^ 2 - 1) / D ^ 2 := div_pos (mul_pos hh_pos (by linarith)) (by positivity)
  have hA_norm : (3 / 2 - 1 / (2 * D ^ 2)) ^ 2 + (h * (D ^ 2 - 1) / D ^ 2) ^ 2 = D ^ 2 := by
    have hD_ne : D ≠ 0 := hD_pos.ne'
    field_simp [hD_ne]
    linear_combination 4 * (D ^ 2 - 1) ^ 2 * hh_sq
  -- Bounds on `(x₀, y₀)`: `1/(2D) ≤ x₀ < 3/(2D)`, `y₀ > 3/4`, `0 ≤ 1 - y₀ < 9/(7 D²)`.
  have hx₀_nn : 0 ≤ x₀ := by nlinarith only [hB₀, hy₀_pos, hh_pos]
  have hx₀_lb : 1 / (2 * D) ≤ x₀ := by
    have h1 : 1 ≤ 4 * D ^ 2 * x₀ ^ 2 := by nlinarith only [hB₀, hh_sq, hu₀, hy₀_pos]
    have hnn : 0 ≤ 2 * D * x₀ := by positivity
    have h2 : 1 ≤ 2 * D * x₀ := by nlinarith only [h1, hnn]
    rw [div_le_iff₀ (by positivity)]; linarith
  have hx₀_ub : x₀ < 3 / (2 * D) := by
    have hnn1 : 0 ≤ (h * (D ^ 2 - 1) / D ^ 2) * x₀ := mul_nonneg hAy_pos.le hx₀_nn
    have hnn2 : 0 ≤ (3 / 2 - 1 / (2 * D ^ 2)) * y₀ := mul_nonneg hAx_pos.le hy₀_pos.le
    have h1 : (h * (D ^ 2 - 1) / D ^ 2) ^ 2 * x₀ ^ 2 ≤ (3 / 2 - 1 / (2 * D ^ 2)) ^ 2 * y₀ ^ 2 := by
      nlinarith only [hA₀, hnn1, hnn2]
    have h2 : D ^ 2 * x₀ ^ 2 ≤ (3 / 2 - 1 / (2 * D ^ 2)) ^ 2 := by
      nlinarith only [h1, hA_norm, hu₀]
    have h3 : D * x₀ ≤ 3 / 2 - 1 / (2 * D ^ 2) := by
      have hnn3 : 0 ≤ D * x₀ := mul_nonneg hD_pos.le hx₀_nn
      nlinarith only [h2, hnn3, hAx_pos]
    have h4 : 0 < 1 / (2 * D ^ 2) := by positivity
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hy₀_gt : 3 / 4 < y₀ := by
    have h1 : 3 / 4 ≤ y₀ ^ 2 := by nlinarith only [hu₀, hx₀_nn, hx₀_le_half]
    nlinarith only [h1, hy₀_pos]
  have h1y₀_nn : 0 ≤ 1 - y₀ := by nlinarith only [hu₀, hy₀_pos]
  have h1y₀_lt : 1 - y₀ < 9 / (7 * D ^ 2) := by
    have h1 : (1 - y₀) * (1 + y₀) = x₀ ^ 2 := by nlinarith only [hu₀]
    have hx_sq : x₀ ^ 2 < 9 / (4 * D ^ 2) := by
      have hsq : x₀ ^ 2 < (3 / (2 * D)) ^ 2 := by nlinarith only [hx₀_nn, hx₀_ub]
      have heq : (3 / (2 * D)) ^ 2 = 9 / (4 * D ^ 2) := by ring
      linarith
    have hprod : (1 - y₀) * (7 / 4) < 9 / (4 * D ^ 2) := by nlinarith only [h1, hy₀_gt, h1y₀_nn, hx_sq]
    linarith [show (1 - y₀) * (7 / 4) < 9 / (7 * D ^ 2) * (7 / 4) by
      have : 9 / (7 * D ^ 2) * (7 / 4) = 9 / (4 * D ^ 2) := by field_simp [hD_pos.ne']
      linarith]
  -- Mirror bounds on `(x₁, y₁)`: `-3/(2D) < x₁ ≤ -1/(2D)`, `y₁ > 3/4`, `0 ≤ 1 - y₁ < 9/(7 D²)`.
  have hx₁_np : x₁ ≤ 0 := by nlinarith only [hB₁, hy₁_pos, hh_pos]
  have hx₁_ub : x₁ ≤ -(1 / (2 * D)) := by
    have h1 : 1 ≤ 4 * D ^ 2 * x₁ ^ 2 := by nlinarith only [hB₁, hh_sq, hu₁, hy₁_pos]
    have hnn : 0 ≤ 2 * D * (-x₁) := by nlinarith only [hD_pos, hx₁_np]
    have h2 : 1 ≤ 2 * D * (-x₁) := by nlinarith only [h1, hnn]
    have h3 : 1 / (2 * D) ≤ -x₁ := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have hx₁_lb : -(3 / (2 * D)) < x₁ := by
    have hC₁' : (h * (D ^ 2 - 1) / D ^ 2) * (-x₁) ≤ (3 / 2 - 1 / (2 * D ^ 2)) * y₁ := by linarith
    have hnn1 : 0 ≤ (h * (D ^ 2 - 1) / D ^ 2) * (-x₁) := by nlinarith only [hAy_pos, hx₁_np]
    have hnn2 : 0 ≤ (3 / 2 - 1 / (2 * D ^ 2)) * y₁ := mul_nonneg hAx_pos.le hy₁_pos.le
    have h1 : (h * (D ^ 2 - 1) / D ^ 2) ^ 2 * (-x₁) ^ 2 ≤ (3 / 2 - 1 / (2 * D ^ 2)) ^ 2 * y₁ ^ 2 := by
      nlinarith only [hC₁', hnn1, hnn2]
    have h2 : D ^ 2 * (-x₁) ^ 2 ≤ (3 / 2 - 1 / (2 * D ^ 2)) ^ 2 := by
      nlinarith only [h1, hA_norm, hu₁]
    have h3 : D * (-x₁) ≤ 3 / 2 - 1 / (2 * D ^ 2) := by
      have hnn3 : 0 ≤ D * (-x₁) := by nlinarith only [hD_pos, hx₁_np]
      nlinarith only [h2, hnn3, hAx_pos]
    have h4 : 0 < 1 / (2 * D ^ 2) := by positivity
    have h5 : -x₁ < 3 / (2 * D) := by rw [lt_div_iff₀ (by positivity)]; linarith
    linarith
  have hy₁_gt : 3 / 4 < y₁ := by
    have h1 : 3 / 4 ≤ y₁ ^ 2 := by nlinarith only [hu₁, hx₁_np, hx₁_ge_mhalf]
    nlinarith only [h1, hy₁_pos]
  have h1y₁_nn : 0 ≤ 1 - y₁ := by nlinarith only [hu₁, hy₁_pos]
  have h1y₁_lt : 1 - y₁ < 9 / (7 * D ^ 2) := by
    have h1 : (1 - y₁) * (1 + y₁) = (-x₁) ^ 2 := by nlinarith only [hu₁]
    have hx_sq : (-x₁) ^ 2 < 9 / (4 * D ^ 2) := by
      have hsq : (-x₁) ^ 2 < (3 / (2 * D)) ^ 2 := by nlinarith only [hx₁_np, hx₁_lb]
      have heq : (3 / (2 * D)) ^ 2 = 9 / (4 * D ^ 2) := by ring
      linarith
    have hprod : (1 - y₁) * (7 / 4) < 9 / (4 * D ^ 2) := by nlinarith only [h1, hy₁_gt, h1y₁_nn, hx_sq]
    linarith [show (1 - y₁) * (7 / 4) < 9 / (7 * D ^ 2) * (7 / 4) by
      have : 9 / (7 * D ^ 2) * (7 / 4) = 9 / (4 * D ^ 2) := by field_simp [hD_pos.ne']
      linarith]
  -- Combine `dx ∈ [0, 1 - 1/D]` and `|dy| < 9 / (7 D²)`!
  have hdx_nn : 0 ≤ 1 + x₁ - x₀ := by linarith
  have hdx_le : 1 + x₁ - x₀ ≤ 1 - 1 / D := by
    have : 1 / (2 * D) + 1 / (2 * D) = 1 / D := by field_simp [hD_pos.ne']; ring
    linarith
  have hdx_sq : (1 + x₁ - x₀) ^ 2 ≤ (1 - 1 / D) ^ 2 := by nlinarith only [hdx_nn, hdx_le]
  have hdy_sq : (y₁ - y₀) ^ 2 < (9 / (7 * D ^ 2)) ^ 2 := by
    have h1 : -(9 / (7 * D ^ 2)) < y₁ - y₀ := by linarith
    have h2 : y₁ - y₀ < 9 / (7 * D ^ 2) := by linarith
    nlinarith only [h1, h2]
  have hD_gt : (7 / 5 : ℝ) < D := by nlinarith only [hD2, hD_pos]
  have hpoly : (1 - 1 / D) ^ 2 + (9 / (7 * D ^ 2)) ^ 2 < 1 := by
    have hnum : 81 < 49 * D ^ 2 * (2 * D - 1) := by nlinarith only [hD2, hD_gt]
    have hden : (0 : ℝ) < 49 * D ^ 4 := by positivity
    have hid : 1 - ((1 - 1 / D) ^ 2 + (9 / (7 * D ^ 2)) ^ 2) =
        (49 * D ^ 2 * (2 * D - 1) - 81) / (49 * D ^ 4) := by field_simp [hD_pos.ne']; ring
    have hpos : 0 < (49 * D ^ 2 * (2 * D - 1) - 81) / (49 * D ^ 4) := div_pos (by linarith) hden
    linarith
  linarith

/-- Core contradiction for `n ≥ 4`: no `(n + 1)`-minimiser can exist on a diameter plateau
`minDiam n = minDiam (n + 1)` when `Erdos103.h n < ⊤`. -/
theorem not_plateau_of_h_lt_top {n : ℕ} (hn : 4 ≤ n)
    (hplat : minDiam n = minDiam (n + 1)) (hh : Erdos103.h n < ⊤) : False := by
  classical
  obtain ⟨Y, hY⟩ := exists_isMinimiser (n + 1)
  set m := (extremePts Y).card
  have hm7 : 7 ≤ m := seven_le_card_extremePts_of_plateau hn hplat hh hY
  have hm3 : 3 ≤ m := by omega
  have hm0 : 0 < m := by omega
  obtain ⟨P⟩ := exists_cyclicPoly hm3 rfl (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
  obtain ⟨s, hm_eq, hstar0⟩ := cyclicPoly_diam_star_cycle_of_plateau hn hplat hh hY P
  have hstar : ∀ i : Fin m, diamPartners Y (P.v i) =
      {P.v (cycAdd hm0 i s), P.v (cycAdd hm0 i (s + 1))} := fun i => by
    have h := hstar0 i
    have h1 : (⟨(i.1 + s + 1) % m, Nat.mod_lt _ hm0⟩ : Fin m) = cycAdd hm0 i (s + 1) :=
      Fin.ext (by dsimp [cycAdd]; rw [add_assoc])
    rwa [h1] at h
  set D : ℝ := Metric.diam (Y : Set Plane)
  have hD2 : 2 ≤ D ^ 2 := by
    have hge : minDiam 4 ≤ minDiam n := minDiam_mono hn
    have h4 : minDiam 4 = Real.sqrt 2 := minDiam_four
    have hDeq : D = minDiam n := by dsimp [D]; rw [hY.diam_eq, ← hplat]
    have hge_sq : Real.sqrt 2 ≤ D := by linarith
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith only [hge_sq, h2, Real.sqrt_nonneg 2]
  have hD_pos : 0 < D := by
    have hnn : 0 ≤ D := Metric.diam_nonneg
    nlinarith only [hD2, hnn]
  -- By Lemma L2, EVERY consecutive hull edge has length `1`!
  have hedge1 : ∀ i : Fin m, dist (P.v i) (P.v (cyclicNext hm0 i)) = 1 :=
    fun i => hull_edge_dist_eq_one_of_plateau hn hplat hh hY P hm_eq hstar i
  -- By Lemma L1, pick a middle unit neighbor `z i ∈ unitNeighbors Y (P.v i)` in the cable cone at every `i`.
  have hex_z : ∀ i : Fin m, ∃ q ∈ unitNeighbors Y (P.v i),
      0 ≤ det2 (P.v (cycAdd hm0 i s) - P.v i) (q - P.v i) ∧
      0 ≤ det2 (q - P.v i) (P.v (cycAdd hm0 i (s + 1)) - P.v i) := by
    intro i
    obtain ⟨_, u₂, _, hUeq, _, _, _, _, _, hc1, hc2⟩ :=
      middle_unitNeighbor_in_cable_cone_of_plateau hn hplat hh hY P hm_eq hstar i
    exact ⟨u₂, by rw [hUeq]; simp, hc1, hc2⟩
  choose z hz_mem hz_c1 hz_c2 using hex_z
  -- Lemmas L3 & L4: for every `i : Fin m`, `z (cyclicNext hm0 i) = z i`!
  have hz_step : ∀ i : Fin m, z (cyclicNext hm0 i) = z i := by
    intro i
    set nxt := cyclicNext hm0
    set v₀ := P.v i
    set v₁ := P.v (nxt i)
    set e : Plane := v₁ - v₀
    have he_norm : ‖e‖ = 1 := by
      dsimp only [e]; rw [← dist_eq_norm, dist_comm, hedge1 i]
    let x : Plane → ℝ := fun p => inner ℝ (p - v₀) e
    let y : Plane → ℝ := fun p => det2 e (p - v₀)
    have hy_nn : ∀ p ∈ Y, 0 ≤ y p := fun p hp => by
      have hp_hull : p ∈ convexHull ℝ ((extremePts Y : Finset Plane) : Set Plane) := by
        rw [← convexHull_extremePts Y]; exact subset_convexHull ℝ _ hp
      exact P.support_nonneg i p hp_hull
    -- Opposite star vertices `A, B, C`.
    set iA := cycAdd hm0 i s
    set iB := cycAdd hm0 i (s + 1)
    set iC := cycAdd hm0 i (s + 2)
    set A := P.v iA; set B := P.v iB; set C := P.v iC
    have hAB_nxt : nxt iA = iB := by
      dsimp only [nxt, iA, iB]; rw [← cycAdd_one, cycAdd_add]
    have hBC_nxt : nxt iB = iC := by
      dsimp only [nxt, iB, iC]; rw [← cycAdd_one, cycAdd_add]
    have hAB_dist : dist A B = 1 := by dsimp only [A, B]; rw [← hAB_nxt]; exact hedge1 iA
    have hBC_dist : dist B C = 1 := by dsimp only [B, C]; rw [← hBC_nxt]; exact hedge1 iB
    have hB_d0 : dist v₀ B = D := (mem_diamPartners.1 (by rw [hstar i]; simp [B, iB])).2.2
    have hA_d0 : dist v₀ A = D := (mem_diamPartners.1 (by rw [hstar i]; simp [A, iA])).2.2
    have hniB : cycAdd hm0 (nxt i) s = iB := by
      dsimp only [nxt, iB]; rw [← cycAdd_one, cycAdd_add, add_comm 1 s]
    have hniC : cycAdd hm0 (nxt i) (s + 1) = iC := by
      dsimp only [nxt, iC]; rw [← cycAdd_one, cycAdd_add, show 1 + (s + 1) = s + 2 by omega]
    have hB_d1 : dist v₁ B = D := (mem_diamPartners.1 (by rw [hstar (nxt i), hniB]; simp [B])).2.2
    have hC_d1 : dist v₁ C = D := (mem_diamPartners.1 (by rw [hstar (nxt i), hniC]; simp [C])).2.2
    -- Coordinates of `B = (1/2, h)` (`h = y B > 0`, `h² = D² - 1/4`).
    have hxB : x B = 1 / 2 := by
      have h0 : x B ^ 2 + y B ^ 2 = D ^ 2 := by
        have := norm_sq_plane_frame he_norm (B - v₀)
        rw [← dist_eq_norm, dist_comm, hB_d0] at this; exact this.symm
      have h1 : (x B - 1) ^ 2 + y B ^ 2 = D ^ 2 := by
        have h2 := norm_sq_plane_frame he_norm (B - v₁)
        rw [← dist_eq_norm, dist_comm, hB_d1] at h2
        have hx1 : inner ℝ (B - v₁) e = x B - 1 := by
          rw [show B - v₁ = (B - v₀) - e by dsimp [e]; abel, inner_sub_left,
            real_inner_self_eq_norm_sq, he_norm]; ring
        have hy1 : det2 e (B - v₁) = y B := by
          rw [show B - v₁ = (B - v₀) - e by dsimp [e]; abel]; dsimp [y, det2]; ring
        rw [hx1, hy1] at h2; exact h2.symm
      linarith
    set h := y B
    have hh_sq : h ^ 2 = D ^ 2 - 1 / 4 := by
      have h0 : x B ^ 2 + y B ^ 2 = D ^ 2 := by
        have := norm_sq_plane_frame he_norm (B - v₀)
        rw [← dist_eq_norm, dist_comm, hB_d0] at this; exact this.symm
      rw [hxB] at h0; dsimp only [h]; linarith
    have hh_pos : 0 < h := by
      have hnn := hy_nn B (extremePts_subset Y (P.v_mem iB))
      nlinarith only [hh_sq, hD2, hnn]
    -- Exact coordinates of `A = (3/2 - 1/(2D²), h(D² - 1)/D²)`.
    have hAB_det_pos : 0 < det2 (A - v₀) (B - v₀) :=
      cyclicPoly_det_triple_pos P i (a := s) (b := s + 1) (by omega) (by omega) (by omega)
    have hA_sq : x A ^ 2 + y A ^ 2 = D ^ 2 := by
      have := norm_sq_plane_frame he_norm (A - v₀)
      rw [← dist_eq_norm, dist_comm, hA_d0] at this; exact this.symm
    have hAB_dot : (1 / 2 : ℝ) * x A + h * y A = D ^ 2 - 1 / 2 := by
      have h1 : (x A - x B) ^ 2 + (y A - y B) ^ 2 = 1 := by
        have h2 := norm_sq_plane_frame he_norm (A - B)
        rw [← dist_eq_norm, hAB_dist, one_pow] at h2
        have hx1 : inner ℝ (A - B) e = x A - x B := by
          rw [show A - B = (A - v₀) - (B - v₀) by abel, inner_sub_left]
        have hy1 : det2 e (A - B) = y A - y B := by
          rw [show A - B = (A - v₀) - (B - v₀) by abel]; dsimp [y, det2]; ring
        rw [hx1, hy1] at h2; exact h2.symm
      rw [hxB] at h1; dsimp only [h] at *
      nlinarith only [h1, hA_sq, hh_sq]
    have hAB_det : h * x A - (1 / 2 : ℝ) * y A = h := by
      have hdet_eq : det2 (A - v₀) (B - v₀) = h * x A - (1 / 2 : ℝ) * y A := by
        rw [det2_plane_frame he_norm]; change x A * h - y A * x B = _; rw [hxB]; ring
      have hsq : (h * x A - (1 / 2 : ℝ) * y A) ^ 2 = h ^ 2 := by
        have hid : ((1 / 2 : ℝ) * x A + h * y A) ^ 2 + (h * x A - (1 / 2 : ℝ) * y A) ^ 2 =
            ((1 / 2 : ℝ) ^ 2 + h ^ 2) * (x A ^ 2 + y A ^ 2) := by ring
        nlinarith only [hid, hAB_dot, hh_sq, hA_sq]
      nlinarith only [hsq, hdet_eq, hAB_det_pos, hh_pos]
    have hxA : x A = 3 / 2 - 1 / (2 * D ^ 2) := by
      have h1 : D ^ 2 * x A = 3 / 2 * D ^ 2 - 1 / 2 := by
        linear_combination (1 / 2) * hAB_dot + h * hAB_det - x A * hh_sq + hh_sq
      field_simp [hD_pos.ne']; linarith
    have hyA : y A = h * (D ^ 2 - 1) / D ^ 2 := by
      have h1 : D ^ 2 * y A = h * (D ^ 2 - 1) := by
        linear_combination h * hAB_dot - (1 / 2) * hAB_det - y A * hh_sq
      field_simp [hD_pos.ne']; linarith
    -- Mirror coordinates of `C - v₁ = (-(3/2 - 1/(2D²)), h(D² - 1)/D²)`.
    have hBC_det_pos : 0 < det2 (B - v₁) (C - v₁) := by
      have h := cyclicPoly_det_triple_pos P (nxt i) (a := s) (b := s + 1) (by omega) (by omega) (by omega)
      have h1 : (⟨((nxt i).1 + s) % m, Nat.mod_lt _ hm0⟩ : Fin m) = iB := hniB
      have h2 : (⟨((nxt i).1 + (s + 1)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = iC := hniC
      rwa [h1, h2] at h
    set xc := inner ℝ (C - v₁) e
    set yc := det2 e (C - v₁)
    have hC_sq : xc ^ 2 + yc ^ 2 = D ^ 2 := by
      have := norm_sq_plane_frame he_norm (C - v₁)
      rw [← dist_eq_norm, dist_comm, hC_d1] at this; exact this.symm
    have hxb1 : inner ℝ (B - v₁) e = -(1 / 2 : ℝ) := by
      rw [show B - v₁ = (B - v₀) - e by dsimp [e]; abel, inner_sub_left,
        real_inner_self_eq_norm_sq, he_norm]; change x B - 1 ^ 2 = _; rw [hxB]; ring
    have hyb1 : det2 e (B - v₁) = h := by
      rw [show B - v₁ = (B - v₀) - e by dsimp [e]; abel]; dsimp [h, y, det2]; ring
    have hBC_dot : -(1 / 2 : ℝ) * xc + h * yc = D ^ 2 - 1 / 2 := by
      have h1 : (xc - (-(1 / 2 : ℝ))) ^ 2 + (yc - h) ^ 2 = 1 := by
        have h2 := norm_sq_plane_frame he_norm (C - B)
        rw [← dist_eq_norm, dist_comm, hBC_dist, one_pow] at h2
        have hx1 : inner ℝ (C - B) e = xc - (-(1 / 2 : ℝ)) := by
          rw [show C - B = (C - v₁) - (B - v₁) by abel, inner_sub_left, hxb1]
        have hy1 : det2 e (C - B) = yc - h := by
          rw [show C - B = (C - v₁) - (B - v₁) by abel]; dsimp [yc]; rw [← hyb1]; dsimp [det2]; ring
        rw [hx1, hy1] at h2; exact h2.symm
      nlinarith only [h1, hC_sq, hh_sq]
    have hBC_det : -(1 / 2 : ℝ) * yc - h * xc = h := by
      have hdet_eq : det2 (B - v₁) (C - v₁) = -(1 / 2 : ℝ) * yc - h * xc := by
        rw [det2_plane_frame he_norm, hxb1, hyb1]
      have hsq : (-(1 / 2 : ℝ) * yc - h * xc) ^ 2 = h ^ 2 := by
        have hid : (-(1 / 2 : ℝ) * xc + h * yc) ^ 2 + (-(1 / 2 : ℝ) * yc - h * xc) ^ 2 =
            ((1 / 2 : ℝ) ^ 2 + h ^ 2) * (xc ^ 2 + yc ^ 2) := by ring
        nlinarith only [hid, hBC_dot, hh_sq, hC_sq]
      nlinarith only [hsq, hdet_eq, hBC_det_pos, hh_pos]
    have hxc : xc = -(3 / 2 - 1 / (2 * D ^ 2)) := by
      have h1 : D ^ 2 * xc = -(3 / 2 * D ^ 2 - 1 / 2) := by
        linear_combination -(1 / 2) * hBC_dot - h * hBC_det - xc * hh_sq - hh_sq
      field_simp [hD_pos.ne']; linarith
    have hyc : yc = h * (D ^ 2 - 1) / D ^ 2 := by
      have h1 : D ^ 2 * yc = h * (D ^ 2 - 1) := by
        linear_combination h * hBC_dot - (1 / 2) * hBC_det - yc * hh_sq
      field_simp [hD_pos.ne']; linarith
    -- Coordinates of `u₀ = z i - v₀` and `u₁ = z (nxt i) - v₁`.
    set x₀ := inner ℝ (z i - v₀) e
    set y₀ := det2 e (z i - v₀)
    set x₁ := inner ℝ (z (nxt i) - v₁) e
    set y₁ := det2 e (z (nxt i) - v₁)
    have hu₀_sq : x₀ ^ 2 + y₀ ^ 2 = 1 := by
      have := norm_sq_plane_frame he_norm (z i - v₀)
      rw [← dist_eq_norm, dist_comm, (mem_unitNeighbors.1 (hz_mem i)).2.2, one_pow] at this
      exact this.symm
    have hu₁_sq : x₁ ^ 2 + y₁ ^ 2 = 1 := by
      have := norm_sq_plane_frame he_norm (z (nxt i) - v₁)
      rw [← dist_eq_norm, dist_comm, (mem_unitNeighbors.1 (hz_mem (nxt i))).2.2, one_pow] at this
      exact this.symm
    -- Cone inequalities in coordinates!
    have hB₀ : 0 ≤ h * x₀ - (1 / 2 : ℝ) * y₀ := by
      have h1 := hz_c2 i
      rw [det2_plane_frame he_norm] at h1
      change 0 ≤ x₀ * h - y₀ * x B at h1; rw [hxB] at h1; linarith
    have hA₀ : 0 ≤ (3 / 2 - 1 / (2 * D ^ 2)) * y₀ - (h * (D ^ 2 - 1) / D ^ 2) * x₀ := by
      have h1 := hz_c1 i
      rw [det2_plane_frame he_norm] at h1
      change 0 ≤ x A * y₀ - y A * x₀ at h1; rw [hxA, hyA] at h1; linarith
    have hB₁ : 0 ≤ -(1 / 2 : ℝ) * y₁ - h * x₁ := by
      have h1 := hz_c1 (nxt i)
      rw [hniB, det2_plane_frame he_norm, hxb1, hyb1] at h1
      change 0 ≤ -(1 / 2 : ℝ) * y₁ - h * x₁ at h1; exact h1
    have hC₁ : 0 ≤ x₁ * (h * (D ^ 2 - 1) / D ^ 2) - y₁ * (-(3 / 2 - 1 / (2 * D ^ 2))) := by
      have h1 := hz_c2 (nxt i)
      rw [hniC, det2_plane_frame he_norm] at h1
      change 0 ≤ x₁ * yc - y₁ * xc at h1; rw [hxc, hyc] at h1; exact h1
    -- Strict positivity `0 < y₀` and `0 < y₁` (since `y₀ ≥ 0`, `y₁ ≥ 0` and cone excludes `(±1, 0)`!).
    have hy₀_pos : 0 < y₀ := by
      have hnn := hy_nn (z i) (mem_unitNeighbors.1 (hz_mem i)).1
      refine lt_of_le_of_ne hnn (fun h0 => ?_)
      have hy0 : y₀ = 0 := h0.symm
      rw [hy0] at hB₀ hA₀ hu₀_sq
      have hAy_pos : 0 < h * (D ^ 2 - 1) / D ^ 2 := div_pos (mul_pos hh_pos (by linarith)) (by positivity)
      have hx_ge : 0 ≤ x₀ := by nlinarith only [hB₀, hh_pos]
      have hx_le : x₀ ≤ 0 := by nlinarith only [hA₀, hAy_pos]
      nlinarith only [hx_ge, hx_le, hu₀_sq]
    have hy₁_pos : 0 < y₁ := by
      have hnn : 0 ≤ y₁ := by
        have hy_z := hy_nn (z (nxt i)) (mem_unitNeighbors.1 (hz_mem (nxt i))).1
        have heq : y₁ = y (z (nxt i)) := by
          dsimp only [y₁, y]; rw [show z (nxt i) - v₁ = (z (nxt i) - v₀) - e by dsimp [e]; abel]
          dsimp [det2]; ring
        linarith
      refine lt_of_le_of_ne hnn (fun h0 => ?_)
      have hy0 : y₁ = 0 := h0.symm
      rw [hy0] at hB₁ hC₁ hu₁_sq
      have hAy_pos : 0 < h * (D ^ 2 - 1) / D ^ 2 := div_pos (mul_pos hh_pos (by linarith)) (by positivity)
      have hx_le : x₁ ≤ 0 := by nlinarith only [hB₁, hh_pos]
      have hx_ge : 0 ≤ x₁ := by nlinarith only [hC₁, hAy_pos]
      nlinarith only [hx_ge, hx_le, hu₁_sq]
    -- Separation `z i ≠ v₁` (`x₀ ≤ 1/2`) and `z (nxt i) ≠ v₀` (`-1/2 ≤ x₁`).
    have hx₀_le_half : x₀ ≤ 1 / 2 := by
      have hne : z i ≠ v₁ := fun h => by
        have : y₀ = 0 := by dsimp [y₀]; rw [h]; dsimp [e, det2]; ring
        linarith
      have hsep : 1 ≤ dist (z i) v₁ :=
        (isSeparated'_one_iff_dist (Y : Set Plane)).1 hY.1.2
          (mem_unitNeighbors.1 (hz_mem i)).1 (extremePts_subset Y (P.v_mem (nxt i))) hne
      have hsq : 1 ≤ (x₀ - 1) ^ 2 + y₀ ^ 2 := by
        have h2 := norm_sq_plane_frame he_norm (z i - v₁)
        rw [← dist_eq_norm] at h2
        have hx1 : inner ℝ (z i - v₁) e = x₀ - 1 := by
          rw [show z i - v₁ = (z i - v₀) - e by dsimp [e]; abel, inner_sub_left,
            real_inner_self_eq_norm_sq, he_norm]; ring
        have hy1 : det2 e (z i - v₁) = y₀ := by
          rw [show z i - v₁ = (z i - v₀) - e by dsimp [e]; abel]; dsimp [y₀, det2]; ring
        rw [hx1, hy1] at h2; nlinarith only [hsep, h2]
      linarith
    have hx₁_ge_mhalf : -(1 / 2 : ℝ) ≤ x₁ := by
      have hne : z (nxt i) ≠ v₀ := fun h => by
        have : y₁ = 0 := by
          dsimp [y₁]; rw [h, show v₀ - v₁ = -e by dsimp [e]; abel]; dsimp [det2]; ring
        linarith
      have hsep : 1 ≤ dist (z (nxt i)) v₀ :=
        (isSeparated'_one_iff_dist (Y : Set Plane)).1 hY.1.2
          (mem_unitNeighbors.1 (hz_mem (nxt i))).1 (extremePts_subset Y (P.v_mem i)) hne
      have hsq : 1 ≤ (x₁ + 1) ^ 2 + y₁ ^ 2 := by
        have h2 := norm_sq_plane_frame he_norm (z (nxt i) - v₀)
        rw [← dist_eq_norm] at h2
        have hx1 : inner ℝ (z (nxt i) - v₀) e = x₁ + 1 := by
          rw [show z (nxt i) - v₀ = (z (nxt i) - v₁) + e by dsimp [e]; abel, inner_add_left,
            real_inner_self_eq_norm_sq, he_norm]; ring
        have hy1 : det2 e (z (nxt i) - v₀) = y₁ := by
          rw [show z (nxt i) - v₀ = (z (nxt i) - v₁) + e by dsimp [e]; abel]; dsimp [y₁, det2]; ring
        rw [hx1, hy1] at h2; nlinarith only [hsep, h2]
      linarith
    -- Invoke `collar_dist_sq_lt_one` and conclude `z (nxt i) = z i` by `IsSeparated' 1 Y`!
    have hlt1 : (1 + x₁ - x₀) ^ 2 + (y₁ - y₀) ^ 2 < 1 :=
      collar_dist_sq_lt_one hD2 hD_pos hh_pos hh_sq hu₀_sq hu₁_sq hy₀_pos hy₁_pos
        hx₀_le_half hx₁_ge_mhalf hB₀ hA₀ hB₁ hC₁
    have hdist_sq : dist (z (nxt i)) (z i) ^ 2 = (1 + x₁ - x₀) ^ 2 + (y₁ - y₀) ^ 2 := by
      rw [dist_eq_norm, norm_sq_plane_frame he_norm]
      have hx_diff : inner ℝ (z (nxt i) - z i) e = 1 + x₁ - x₀ := by
        rw [show z (nxt i) - z i = e + (z (nxt i) - v₁) - (z i - v₀) by dsimp [e]; abel,
          inner_sub_left, inner_add_left, real_inner_self_eq_norm_sq, he_norm]; ring
      have hy_diff : det2 e (z (nxt i) - z i) = y₁ - y₀ := by
        rw [show z (nxt i) - z i = e + (z (nxt i) - v₁) - (z i - v₀) by dsimp [e]; abel]
        dsimp [y₁, y₀, det2]; ring
      rw [hx_diff, hy_diff]
    by_contra hne
    have hsep : 1 ≤ dist (z (nxt i)) (z i) :=
      (isSeparated'_one_iff_dist (Y : Set Plane)).1 hY.1.2
        (mem_unitNeighbors.1 (hz_mem (nxt i))).1 (mem_unitNeighbors.1 (hz_mem i)).1 hne
    nlinarith only [hsep, hdist_sq, hlt1]
  -- Chain `z i = z 0` around `Fin m`, placing ALL `m ≥ 7` extreme points in `unitNeighbors Y (z 0)`!
  set z₀ := z ⟨0, hm0⟩
  have hz_all : ∀ k : ℕ, (hk : k < m) → z ⟨k, hk⟩ = z₀ := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hk' : k < m := by omega
      have hnxt : cyclicNext hm0 ⟨k, hk'⟩ = ⟨k + 1, hk⟩ :=
        Fin.ext (by simp [cyclicNext, Nat.mod_eq_of_lt hk])
      have hstep := hz_step ⟨k, hk'⟩
      rw [hnxt] at hstep
      exact hstep.trans (ih hk')
  have hE_sub : extremePts Y ⊆ unitNeighbors Y z₀ := by
    intro v hv
    obtain ⟨i, rfl⟩ := P.v_surj v hv
    have hzi : z i = z₀ := hz_all i.1 i.2
    obtain ⟨_, hne, hd⟩ := mem_unitNeighbors.1 (hz_mem i)
    rw [hzi] at hne hd
    exact mem_unitNeighbors.2 ⟨extremePts_subset Y (P.v_mem i), hne.symm, by rwa [dist_comm]⟩
  have hle6 : m ≤ 6 :=
    (Finset.card_le_card hE_sub).trans (unitNeighbor_card_le_six hY.1.2)
  omega

/-! ### 4. Top-Level Sharp Unconditional Plateau Elimination Theorems (`∀ n ≥ 3`) -/

/-- **Sharp Plateau Multiplicity Theorem (`∀ n ≥ 3`):**
For every `n ≥ 3`, if `minDiam n = minDiam (n + 1)` (a diameter plateau), then `Erdos103.h n = ⊤`.
This bound is **sharp at `n = 2`**, where `minDiam 2 = minDiam 3 = 1` and `Erdos103.h 2 = 1`. -/
theorem h_eq_top_of_minDiam_eq_succ {n : ℕ} (hn : 3 ≤ n)
    (hplat : minDiam n = minDiam (n + 1)) : Erdos103.h n = ⊤ := by
  rcases eq_or_lt_of_le hn with rfl | hgt3
  · exfalso
    rw [minDiam_three, minDiam_four] at hplat
    have hsq : (1 : ℝ) ^ 2 = Real.sqrt 2 ^ 2 := by rw [hplat]
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  · by_contra hne
    exact not_plateau_of_h_lt_top (by omega) hplat (lt_top_iff_ne_top.2 hne)

/-- **Strict Monotonicity Under Finite Multiplicity (`∀ n ≥ 3`):**
For every `n ≥ 3`, if `Erdos103.h n < ⊤`, then `minDiam n < minDiam (n + 1)`.
Sharp at `n = 2` (`minDiam 2 = minDiam 3 = 1`, `Erdos103.h 2 = 1`). -/
theorem minDiam_lt_succ_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
    (hh : Erdos103.h n < ⊤) : minDiam n < minDiam (n + 1) := by
  refine lt_of_le_of_ne (minDiam_mono (Nat.le_succ n)) fun hplat => ?_
  exact absurd (h_eq_top_of_minDiam_eq_succ hn hplat) (ne_of_lt hh)

/-- **Sharpness at `n = 2`:** `minDiam 2 = minDiam 3` while `Erdos103.h 2 = 1 < ⊤`,
showing the `3 ≤ n` hypothesis in `h_eq_top_of_minDiam_eq_succ` and `minDiam_lt_succ_of_h_lt_top`
cannot be lowered to `2 ≤ n`. -/
theorem plateau_sharp_at_two : minDiam 2 = minDiam 3 ∧ Erdos103.h 2 = 1 :=
  ⟨by rw [minDiam_two, minDiam_three], h_two⟩

end Erdos103
