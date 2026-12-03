module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.BezdekFodor8
public import Erdos103.UnifiedCaging
public import Erdos103.UnitGraphConnectivityAndRotation
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Cut-Vertices, Unit Bridges, Cross-Diametral Torques, & Degree-1 Leaves (`CutVerticesAndBridges`)

This module (Cycle 23 Track 1A) is strictly `sorry`-free (zero edits to any frozen module,
zero `native_decide`) and resolves the exact diametral-cable torque obstructions governing
unit-distance cut-vertices, unit bridges, and degree-1 unit leaves under `h n < ⊤`:

1. **Cut-Vertex Cayley Release & Opposite-Torque Double-Cable Theorem (`∀ n : ℕ`):**
   - `crossDiamEdges`: unordered diametral cables with one endpoint in `S` and one in `R`.
   - `h_eq_top_of_unitCut_without_pos_diamTorque`: contrapositive Cayley rotation release
     (no `h n < ⊤` hypothesis; illustrating applicability to the Bezdek–Fodor (1999) `n = 8`
     configuration of a regular heptagon plus inward pendant point at distance `1`).
   - `exists_opposite_diamTorques_of_unitCut_of_h_lt_top`: every unit cut-vertex `c` splitting
     `A \ {c} = S ⊔ R` in an `n`-minimiser with `h n < ⊤` must be braced by cross diametral
     cables exerting strictly opposite `det2` torques around `c`, hence `2 ≤ |crossDiamEdges A S R|`.
   - `nonempty_inter_extremePts_of_unitCut_of_h_lt_top`: zero interior peninsulas under `h n < ⊤`.
2. **Unit-Bridge Exterior-Ray & Hinge-Endpoint Obstructions:**
   - `ray_torque_obstruction_of_unitBridge_of_h_lt_top`: weak torque/collinear-cable obstruction
     around every ray point `c = c₂ + lam • (c₂ - c₁)` (`0 ≤ lam`, `0 < lam ∨ 2 ≤ A₂.card`).
   - `exists_opposite_diamTorques_of_unitBridge_of_h_lt_top`: strict opposite `det2` torques around
     bridge endpoint `c₂ ∈ A` whenever `2 ≤ A₂.card`.
   - `two_le_cross_diamEdges_of_unitBridge_of_h_lt_top`: universal `2 ≤ |crossDiamEdges A A₁ A₂|`
     across every unit bridge for all `3 ≤ n` and `h n < ⊤`.
3. **Degree-1 Unit Leaf Corollary (`∀ n ≥ 3`, `h n < ⊤`):**
   - `two_le_diamPartners_opposite_sides_of_degOne_of_h_lt_top`: any degree-1 unit leaf `p`
     (with unique unit neighbor `q`) lies in `extremePts A` and carries at least `2` diametral
     partners strictly on opposite sides of the bridge ray `p - q`.
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

open BezdekFodor8

/-! ### 0. Definitions & Planar Torque Helpers -/

/-- Unordered diametral cables of `A` having one endpoint in `S` and one endpoint in `R`. -/
noncomputable def crossDiamEdges (A S R : Finset Plane) : Finset (Sym2 Plane) :=
  (((S ×ˢ R).filter (fun e => e.1 ∈ A ∧ e.2 ∈ A ∧ e.1 ≠ e.2 ∧
    dist e.1 e.2 = Metric.diam (A : Set Plane)))).image (fun e => s(e.1, e.2))

private lemma mem_crossDiamEdges_of_mem {A S R : Finset Plane} {p q : Plane}
    (hpS : p ∈ S) (hqR : q ∈ R) (hpA : p ∈ A) (hqA : q ∈ A) (hne : p ≠ q)
    (hd : dist p q = Metric.diam (A : Set Plane)) :
    s(p, q) ∈ crossDiamEdges A S R := by
  refine Finset.mem_image.2 ⟨(p, q), ?_, rfl⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hpS, hqR⟩, hpA, hqA, hne, hd⟩

private lemma crossDiamEdges_comm (A S R : Finset Plane) :
    crossDiamEdges A R S = crossDiamEdges A S R := by
  ext e
  simp only [crossDiamEdges, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨q, p, ⟨⟨hqR, hpS⟩, hqA, hpA, hqp, hd⟩, rfl⟩
    refine ⟨p, q, ⟨⟨hpS, hqR⟩, hpA, hqA, hqp.symm, by rwa [dist_comm]⟩, Sym2.eq_swap⟩
  · rintro ⟨p, q, ⟨⟨hpS, hqR⟩, hpA, hqA, hpq, hd⟩, rfl⟩
    refine ⟨q, p, ⟨⟨hqR, hpS⟩, hqA, hpA, hpq.symm, by rwa [dist_comm]⟩, Sym2.eq_swap⟩

private lemma det2_anticomm_cb (u v : Plane) : det2 u v = -det2 v u := by
  simp only [det2]; ring

private lemma det2_zero_left_cb (v : Plane) : det2 0 v = 0 := by
  simp only [det2, PiLp.zero_apply]; ring

private lemma inner_plane_cb (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_plane_cb (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  have h := real_inner_self_eq_norm_sq u
  rw [inner_plane_cb] at h
  linarith

/-- If `c, p, q ∈ A` with `p ≠ c`, `q ≠ c`, `dist p q = diam A`, and `det2 (q - c) (p - c) = 0`,
then `p - c` and `q - c` must point in strictly opposite directions: `⟪p - c, q - c⟫ < 0`. -/
private lemma inner_lt_zero_of_det2_eq_zero_of_dist_eq_diam {A : Finset Plane} {c p q : Plane}
    (hcA : c ∈ A) (hpA : p ∈ A) (hqA : q ∈ A) (hpc : p ≠ c) (hqc : q ≠ c)
    (hd : dist p q = Metric.diam (A : Set Plane))
    (hdet : det2 (q - c) (p - c) = 0) :
    inner ℝ (p - c) (q - c) < 0 := by
  set D : ℝ := Metric.diam (A : Set Plane)
  set u : Plane := p - c
  set w : Plane := q - c
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 (sub_ne_zero.2 hpc)
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 (sub_ne_zero.2 hqc)
  have hu_le : ‖u‖ ≤ D := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hpA hcA
  have hw_le : ‖w‖ ≤ D := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hqA hcA
  have hsub : u - w = p - q := by dsimp only [u, w]; abel
  have huw_norm : ‖u - w‖ = D := by rw [hsub, ← dist_eq_norm, hd]
  have hnorm_sub_sq : D ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u w + ‖w‖ ^ 2 := by
    have h := norm_sub_sq_real u w
    rw [huw_norm] at h
    linarith
  have hdet_uw : det2 u w = 0 := by rw [det2_anticomm_cb, hdet, neg_zero]
  have hpyth := BezdekFodor8.inner_sq_add_det2_sq u w
  rw [hdet_uw] at hpyth
  by_contra hnot
  push Not at hnot
  have hprod_nn : 0 ≤ ‖u‖ * ‖w‖ := by positivity
  have hprod : inner ℝ u w = ‖u‖ * ‖w‖ := by
    nlinarith only [hpyth, hnot, hprod_nn]
  nlinarith only [hnorm_sub_sq, hprod, hu_pos, hw_pos, hu_le, hw_le]

private lemma two_le_card_crossDiamEdges_of_opposite_torques {A S R : Finset Plane} {c : Plane}
    (hdisj : Disjoint S R) (hSA : S ⊆ A) (hRA : R ⊆ A)
    {p₁ q₁ p₂ q₂ : Plane}
    (hp₁ : p₁ ∈ S) (hq₁ : q₁ ∈ R) (hd₁ : dist p₁ q₁ = Metric.diam (A : Set Plane))
    (hpos : 0 < det2 (q₁ - c) (p₁ - c))
    (hp₂ : p₂ ∈ S) (hq₂ : q₂ ∈ R) (hd₂ : dist p₂ q₂ = Metric.diam (A : Set Plane))
    (hneg : det2 (q₂ - c) (p₂ - c) < 0) :
    2 ≤ (crossDiamEdges A S R).card := by
  have hne₁ : p₁ ≠ q₁ := fun h => Finset.disjoint_left.1 hdisj hp₁ (h ▸ hq₁)
  have hne₂ : p₂ ≠ q₂ := fun h => Finset.disjoint_left.1 hdisj hp₂ (h ▸ hq₂)
  have he₁ : s(p₁, q₁) ∈ crossDiamEdges A S R :=
    mem_crossDiamEdges_of_mem hp₁ hq₁ (hSA hp₁) (hRA hq₁) hne₁ hd₁
  have he₂ : s(p₂, q₂) ∈ crossDiamEdges A S R :=
    mem_crossDiamEdges_of_mem hp₂ hq₂ (hSA hp₂) (hRA hq₂) hne₂ hd₂
  have hne_e : s(p₁, q₁) ≠ s(p₂, q₂) := by
    intro heq
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · linarith
    · exact Finset.disjoint_left.1 hdisj hp₁ hq₂
  have hsub : ({s(p₁, q₁), s(p₂, q₂)} : Finset (Sym2 Plane)) ⊆ crossDiamEdges A S R := by
    intro e he
    rcases Finset.mem_insert.1 he with rfl | he'
    · exact he₁
    · rcases Finset.mem_singleton.1 he' with rfl; exact he₂
  have hcard2 : ({s(p₁, q₁), s(p₂, q₂)} : Finset (Sym2 Plane)).card = 2 :=
    Finset.card_pair hne_e
  calc 2 = ({s(p₁, q₁), s(p₂, q₂)} : Finset (Sym2 Plane)).card := hcard2.symm
    _ ≤ (crossDiamEdges A S R).card := Finset.card_le_card hsub

/-! ### 1. Cut-Vertex Cayley Release & Opposite-Torque Double-Cable Theorems -/

/-- **Contrapositive Cut-Vertex Cayley Release (`∀ n : ℕ`, zero `h n < ⊤` hypothesis):**
If `c ∈ A` separates `A \ {c} = S ⊔ R` with no cross unit struts and no cross diametral cable
exerting strictly positive `det2 (q - c) (p - c)` torque around `c`, then rotating `S` around `c`
via `cayleyRot` releases `h n = ⊤`. -/
theorem h_eq_top_of_unitCut_without_pos_diamTorque {n : ℕ} {A S : Finset Plane} {c : Plane}
    (hA : IsMinimiser n A) (hcA : c ∈ A) (hS_sub : S ⊆ A.erase c)
    (hS_ne : S.Nonempty) (hR_ne : ((A.erase c) \ S).Nonempty)
    (hno_strut : ∀ p ∈ S, ∀ q ∈ (A.erase c) \ S, dist p q ≠ 1)
    (hno_pos_torque : ∀ p ∈ S, ∀ q ∈ (A.erase c) \ S,
      dist p q = Metric.diam (A : Set Plane) → BezdekFodor8.det2 (q - c) (p - c) ≤ 0) :
    h n = ⊤ := by
  have hSA : S ⊆ A := hS_sub.trans (Finset.erase_subset c A)
  have hp₀_ex : ∃ p₀ ∈ S, p₀ ≠ c := by
    obtain ⟨p₀, hp₀S⟩ := hS_ne
    exact ⟨p₀, hp₀S, (Finset.mem_erase.1 (hS_sub hp₀S)).1⟩
  have hq₀_ex : ∃ q₀ ∈ A, q₀ ∉ S ∧ q₀ ≠ c := by
    obtain ⟨q₀, hq₀R⟩ := hR_ne
    rcases Finset.mem_sdiff.1 hq₀R with ⟨hq₀e, hq₀S⟩
    rcases Finset.mem_erase.1 hq₀e with ⟨hq₀c, hq₀A⟩
    exact ⟨q₀, hq₀A, hq₀S, hq₀c⟩
  refine h_eq_top_of_cayley_rotation_release hA hSA c hp₀_ex hq₀_ex ?_ ?_
  · intro p hpS q hqA hqS hd1
    by_cases hqc : q = c
    · subst hqc
      right
      simp [det2_zero_left_cb]
    · have hqR : q ∈ (A.erase c) \ S :=
        Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hqc, hqA⟩, hqS⟩
      exact False.elim (hno_strut p hpS q hqR hd1)
  · intro p hpS q hqA hqS hdD
    by_cases hqc : q = c
    · subst hqc
      right
      simp [det2_zero_left_cb]
    · have hqR : q ∈ (A.erase c) \ S :=
        Finset.mem_sdiff.2 ⟨Finset.mem_erase.2 ⟨hqc, hqA⟩, hqS⟩
      have hle : det2 (q - c) (p - c) ≤ 0 := hno_pos_torque p hpS q hqR hdD
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl hlt
      · right
        refine ⟨heq, le_of_lt ?_⟩
        have hpc : p ≠ c := (Finset.mem_erase.1 (hS_sub hpS)).1
        exact inner_lt_zero_of_det2_eq_zero_of_dist_eq_diam hcA (hSA hpS) hqA hpc hqc hdD heq

/-- **Cut-Vertex Opposite-Torque & Double-Cable Theorem (`∀ n : ℕ`, `h n < ⊤`):**
Every unit cut-vertex `c ∈ A` separating `A \ {c} = S ⊔ R` in an `n`-minimiser with `h n < ⊤`
must carry cross diametral cables of both strict torque signs around `c`, and hence at least
`2` distinct unordered cross diametral cables. -/
theorem exists_opposite_diamTorques_of_unitCut_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A S : Finset Plane} {c : Plane}
    (hA : IsMinimiser n A) (hcA : c ∈ A) (hS_sub : S ⊆ A.erase c)
    (hS_ne : S.Nonempty) (hR_ne : ((A.erase c) \ S).Nonempty)
    (hno_strut : ∀ p ∈ S, ∀ q ∈ (A.erase c) \ S, dist p q ≠ 1) :
    (∃ p₁ ∈ S, ∃ q₁ ∈ (A.erase c) \ S,
      dist p₁ q₁ = Metric.diam (A : Set Plane) ∧ 0 < BezdekFodor8.det2 (q₁ - c) (p₁ - c)) ∧
    (∃ p₂ ∈ S, ∃ q₂ ∈ (A.erase c) \ S,
      dist p₂ q₂ = Metric.diam (A : Set Plane) ∧ BezdekFodor8.det2 (q₂ - c) (p₂ - c) < 0) ∧
    2 ≤ (crossDiamEdges A S ((A.erase c) \ S)).card := by
  set R : Finset Plane := (A.erase c) \ S
  have hpos : ∃ p₁ ∈ S, ∃ q₁ ∈ R,
      dist p₁ q₁ = Metric.diam (A : Set Plane) ∧ 0 < det2 (q₁ - c) (p₁ - c) := by
    by_contra hnone
    push Not at hnone
    exact hh.ne (h_eq_top_of_unitCut_without_pos_diamTorque hA hcA hS_sub hS_ne hR_ne hno_strut hnone)
  have hR_sub : R ⊆ A.erase c := Finset.sdiff_subset
  have hR_comp : (A.erase c) \ R = S := by
    dsimp only [R]
    exact Finset.sdiff_sdiff_eq_self hS_sub
  have hneg : ∃ p₂ ∈ S, ∃ q₂ ∈ R,
      dist p₂ q₂ = Metric.diam (A : Set Plane) ∧ det2 (q₂ - c) (p₂ - c) < 0 := by
    have hno_strut' : ∀ q ∈ R, ∀ p ∈ (A.erase c) \ R, dist q p ≠ 1 := by
      intro q hqR p hpS'
      rw [hR_comp] at hpS'
      rw [dist_comm]
      exact hno_strut p hpS' q hqR
    have hpos' : ∃ q₂ ∈ R, ∃ p₂ ∈ (A.erase c) \ R,
        dist q₂ p₂ = Metric.diam (A : Set Plane) ∧ 0 < det2 (p₂ - c) (q₂ - c) := by
      by_contra hnone
      push Not at hnone
      exact hh.ne (h_eq_top_of_unitCut_without_pos_diamTorque hA hcA hR_sub hR_ne
        (by rwa [hR_comp]) hno_strut' hnone)
    rcases hpos' with ⟨q₂, hq₂R, p₂, hp₂S', hd₂, hdet₂⟩
    rw [hR_comp] at hp₂S'
    refine ⟨p₂, hp₂S', q₂, hq₂R, by rwa [dist_comm], ?_⟩
    rw [det2_anticomm_cb]
    linarith
  rcases hpos with ⟨p₁, hp₁, q₁, hq₁, hd₁, hdet₁⟩
  rcases hneg with ⟨p₂, hp₂, q₂, hq₂, hd₂, hdet₂⟩
  refine ⟨⟨p₁, hp₁, q₁, hq₁, hd₁, hdet₁⟩, ⟨p₂, hp₂, q₂, hq₂, hd₂, hdet₂⟩, ?_⟩
  have hdisj : Disjoint S R := by
    rw [Finset.disjoint_left]
    intro x hxS hxR
    exact (Finset.mem_sdiff.1 hxR).2 hxS
  have hSA : S ⊆ A := hS_sub.trans (Finset.erase_subset c A)
  have hRA : R ⊆ A := hR_sub.trans (Finset.erase_subset c A)
  exact two_le_card_crossDiamEdges_of_opposite_torques hdisj hSA hRA
    hp₁ hq₁ hd₁ hdet₁ hp₂ hq₂ hd₂ hdet₂

/-- **Zero-Interior-Peninsula Corollary (`∀ n : ℕ`, `h n < ⊤`):**
Every separated unit-cut component `S` of `A \ {c}` contains an extreme point of `A`. -/
theorem nonempty_inter_extremePts_of_unitCut_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A S : Finset Plane} {c : Plane}
    (hA : IsMinimiser n A) (hcA : c ∈ A) (hS_sub : S ⊆ A.erase c)
    (hS_ne : S.Nonempty) (hR_ne : ((A.erase c) \ S).Nonempty)
    (hno_strut : ∀ p ∈ S, ∀ q ∈ (A.erase c) \ S, dist p q ≠ 1) :
    (S ∩ BezdekFodor8.extremePts A).Nonempty := by
  have hcut := exists_opposite_diamTorques_of_unitCut_of_h_lt_top hh hA hcA hS_sub hS_ne hR_ne hno_strut
  rcases hcut.1 with ⟨p₁, hp₁S, q₁, hq₁R, hd₁, _⟩
  have hSA : S ⊆ A := hS_sub.trans (Finset.erase_subset c A)
  have hq₁A : q₁ ∈ A := (Finset.erase_subset c A) (Finset.mem_sdiff.1 hq₁R).1
  have hp₁ext : p₁ ∈ extremePts A :=
    mem_extremePts_of_diamPartner_nonempty (hSA hp₁S) hq₁A hd₁
  exact ⟨p₁, Finset.mem_inter.2 ⟨hp₁S, hp₁ext⟩⟩

/-! ### 2. Unit-Bridge Exterior-Ray & Hinge-Endpoint Torque Obstructions -/

/-- **Weak Exterior-Ray Torque Obstruction Across a Unit Bridge (`0 < lam ∨ 2 ≤ A₂.card`):**
Given a partition `A = A₁ ⊔ A₂` joined by a unique unit bridge `{c₁, c₂}` (`c₁ ∈ A₁`, `c₂ ∈ A₂`),
rotating `A₁` or `A₂` around any exterior ray point `c = c₂ + lam • (c₂ - c₁)` (`lam ≥ 0`)
preserves/lengthens the bridge strut at second order; under `h n < ⊤`, both rotation senses
must be blocked by a cross diametral cable (either strict torque or codirectional collinearity). -/
theorem ray_torque_obstruction_of_unitBridge_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A A₁ A₂ : Finset Plane} {c₁ c₂ : Plane} {lam : ℝ}
    (hA : IsMinimiser n A) (hpart : A₁ ∪ A₂ = A) (hdisj : Disjoint A₁ A₂)
    (hc₁ : c₁ ∈ A₁) (hc₂ : c₂ ∈ A₂) (hbridge_d : dist c₁ c₂ = 1)
    (hbridge_uniq : ∀ p ∈ A₁, ∀ q ∈ A₂, dist p q = 1 → p = c₁ ∧ q = c₂)
    (hlam_nn : 0 ≤ lam) (hnondeg : 0 < lam ∨ 2 ≤ A₂.card) :
    let c := c₂ + lam • (c₂ - c₁)
    (∃ p₁ ∈ A₁, ∃ q₁ ∈ A₂, dist p₁ q₁ = Metric.diam (A : Set Plane) ∧
      (0 < BezdekFodor8.det2 (q₁ - c) (p₁ - c) ∨
        (BezdekFodor8.det2 (q₁ - c) (p₁ - c) = 0 ∧ 0 < inner ℝ (p₁ - c) (q₁ - c)))) ∧
    (∃ p₂ ∈ A₁, ∃ q₂ ∈ A₂, dist p₂ q₂ = Metric.diam (A : Set Plane) ∧
      (BezdekFodor8.det2 (q₂ - c) (p₂ - c) < 0 ∨
        (BezdekFodor8.det2 (q₂ - c) (p₂ - c) = 0 ∧ 0 < inner ℝ (p₂ - c) (q₂ - c)))) := by
  intro c
  have hA₁_sub : A₁ ⊆ A := by rw [← hpart]; exact Finset.subset_union_left
  have hA₂_sub : A₂ ⊆ A := by rw [← hpart]; exact Finset.subset_union_right
  have hu_norm : ‖c₂ - c₁‖ = 1 := by rw [← dist_eq_norm, dist_comm, hbridge_d]
  have hc₁_sub : c₁ - c = (-(1 + lam)) • (c₂ - c₁) := by
    dsimp only [c]
    module
  have hc₂_sub : c₂ - c = (-lam) • (c₂ - c₁) := by
    dsimp only [c]
    module
  have hc₁_ne : c₁ ≠ c := by
    intro heq
    have h0 : ‖c₁ - c‖ = 0 := by rw [heq, sub_self, norm_zero]
    rw [hc₁_sub, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, abs_neg,
      abs_of_nonneg (by linarith)] at h0
    linarith
  have hq₀_ex₂ : ∃ q₀ ∈ A₂, q₀ ≠ c := by
    rcases hnondeg with hlam_pos | hA₂_two
    · refine ⟨c₂, hc₂, ?_⟩
      intro heq
      have h0 : ‖c₂ - c‖ = 0 := by rw [heq, sub_self, norm_zero]
      rw [hc₂_sub, norm_smul, Real.norm_eq_abs, hu_norm, mul_one, abs_neg,
        abs_of_nonneg hlam_nn] at h0
      linarith
    · have hpos : 0 < (A₂.erase c).card := by
        have h := Finset.pred_card_le_card_erase (s := A₂) (a := c)
        omega
      obtain ⟨q₀, hq₀⟩ := Finset.card_pos.1 hpos
      exact ⟨q₀, (Finset.mem_erase.1 hq₀).2, (Finset.mem_erase.1 hq₀).1⟩
  have hbridge_det : det2 (c₂ - c) (c₁ - c) = 0 := by
    rw [hc₁_sub, hc₂_sub]
    simp only [det2, PiLp.smul_apply, smul_eq_mul]
    ring
  have hbridge_inner : 0 ≤ inner ℝ (c₁ - c) (c₂ - c) := by
    rw [hc₁_sub, hc₂_sub, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hu_norm]
    nlinarith only [hlam_nn]
  have hmem_A₂ : ∀ q ∈ A, q ∉ A₁ → q ∈ A₂ := by
    intro q hqA hq₁
    rw [← hpart] at hqA
    exact (Finset.mem_union.1 hqA).resolve_left hq₁
  have hmem_A₁ : ∀ p ∈ A, p ∉ A₂ → p ∈ A₁ := by
    intro p hpA hp₂
    rw [← hpart] at hpA
    exact (Finset.mem_union.1 hpA).resolve_right hp₂
  constructor
  · -- First conjunct: rotate `S = A₁` around `c`
    by_contra hnone
    push Not at hnone
    have hq₀A : ∃ q₀ ∈ A, q₀ ∉ A₁ ∧ q₀ ≠ c := by
      obtain ⟨q₀, hq₀₂, hq₀c⟩ := hq₀_ex₂
      exact ⟨q₀, hA₂_sub hq₀₂, Finset.disjoint_right.1 hdisj hq₀₂, hq₀c⟩
    have hrel := h_eq_top_of_cayley_rotation_release hA hA₁_sub c ⟨c₁, hc₁, hc₁_ne⟩ hq₀A
      (fun p hp q hqA hq₁ hd1 => by
        have hq₂ := hmem_A₂ q hqA hq₁
        rcases hbridge_uniq p hp q hq₂ hd1 with ⟨rfl, rfl⟩
        exact Or.inr ⟨hbridge_det, hbridge_inner⟩)
      (fun p hp q hqA hq₁ hdD => by
        have hq₂ := hmem_A₂ q hqA hq₁
        rcases hnone p hp q hq₂ hdD with ⟨hle, hzero⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, hzero heq⟩)
    exact hh.ne hrel
  · -- Second conjunct: rotate `S = A₂` around `c`
    by_contra hnone
    push Not at hnone
    have hq₀A : ∃ q₀ ∈ A, q₀ ∉ A₂ ∧ q₀ ≠ c :=
      ⟨c₁, hA₁_sub hc₁, Finset.disjoint_left.1 hdisj hc₁, hc₁_ne⟩
    have hrel := h_eq_top_of_cayley_rotation_release hA hA₂_sub c hq₀_ex₂ hq₀A
      (fun q hq p hpA hp₂ hd1 => by
        have hp₁ := hmem_A₁ p hpA hp₂
        rcases hbridge_uniq p hp₁ q hq (by rwa [dist_comm]) with ⟨rfl, rfl⟩
        right
        refine ⟨?_, ?_⟩
        · rw [det2_anticomm_cb, hbridge_det, neg_zero]
        · rw [real_inner_comm]; exact hbridge_inner)
      (fun q hq p hpA hp₂ hdD => by
        have hp₁ := hmem_A₁ p hpA hp₂
        rcases hnone p hp₁ q hq (by rwa [dist_comm]) with ⟨hge, hzero⟩
        have hle' : det2 (p - c) (q - c) ≤ 0 := by rw [det2_anticomm_cb]; linarith
        rcases lt_or_eq_of_le hle' with hlt | heq
        · exact Or.inl hlt
        · right
          have heq' : det2 (q - c) (p - c) = 0 := by rw [det2_anticomm_cb] at heq; linarith
          refine ⟨heq, ?_⟩
          rw [real_inner_comm]
          exact hzero heq')
    exact hh.ne hrel

/-- **Strict Bridge-Endpoint Opposite-Torque Theorem (`2 ≤ A₂.card`, `h n < ⊤`):**
At bridge endpoint `c₂ ∈ A` (`lam = 0`), codirectional collinear cables cannot attain `diam A`,
so both cross-cable torque signs around `c₂` must be strictly nonzero. -/
theorem exists_opposite_diamTorques_of_unitBridge_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A A₁ A₂ : Finset Plane} {c₁ c₂ : Plane}
    (hA : IsMinimiser n A) (hpart : A₁ ∪ A₂ = A) (hdisj : Disjoint A₁ A₂)
    (hc₁ : c₁ ∈ A₁) (hc₂ : c₂ ∈ A₂) (hA₂_two : 2 ≤ A₂.card) (hbridge_d : dist c₁ c₂ = 1)
    (hbridge_uniq : ∀ p ∈ A₁, ∀ q ∈ A₂, dist p q = 1 → p = c₁ ∧ q = c₂) :
    (∃ p₁ ∈ A₁, ∃ q₁ ∈ A₂,
      dist p₁ q₁ = Metric.diam (A : Set Plane) ∧ 0 < BezdekFodor8.det2 (q₁ - c₂) (p₁ - c₂)) ∧
    (∃ p₂ ∈ A₁, ∃ q₂ ∈ A₂,
      dist p₂ q₂ = Metric.diam (A : Set Plane) ∧ BezdekFodor8.det2 (q₂ - c₂) (p₂ - c₂) < 0) := by
  have hA₁_sub : A₁ ⊆ A := by rw [← hpart]; exact Finset.subset_union_left
  have hA₂_sub : A₂ ⊆ A := by rw [← hpart]; exact Finset.subset_union_right
  have hc₂A : c₂ ∈ A := hA₂_sub hc₂
  have hray := ray_torque_obstruction_of_unitBridge_of_h_lt_top hh hA hpart hdisj
    hc₁ hc₂ hbridge_d hbridge_uniq (lam := 0) le_rfl (Or.inr hA₂_two)
  simp only [zero_smul, add_zero] at hray
  have no_collinear_pos : ∀ p ∈ A₁, ∀ q ∈ A₂, dist p q = Metric.diam (A : Set Plane) →
      det2 (q - c₂) (p - c₂) = 0 → ¬ (0 < inner ℝ (p - c₂) (q - c₂)) := by
    intro p hp q hq hd hdet hpos
    have hpc : p ≠ c₂ := fun h => Finset.disjoint_left.1 hdisj hp (h ▸ hc₂)
    have hqc : q ≠ c₂ := by
      intro heq
      subst heq
      simp only [sub_self, inner_zero_right, lt_self_iff_false] at hpos
    have hneg := inner_lt_zero_of_det2_eq_zero_of_dist_eq_diam hc₂A (hA₁_sub hp) (hA₂_sub hq)
      hpc hqc hd hdet
    linarith
  constructor
  · rcases hray.1 with ⟨p₁, hp₁, q₁, hq₁, hd₁, hpos | ⟨hdet, hinn⟩⟩
    · exact ⟨p₁, hp₁, q₁, hq₁, hd₁, hpos⟩
    · exact False.elim (no_collinear_pos p₁ hp₁ q₁ hq₁ hd₁ hdet hinn)
  · rcases hray.2 with ⟨p₂, hp₂, q₂, hq₂, hd₂, hneg | ⟨hdet, hinn⟩⟩
    · exact ⟨p₂, hp₂, q₂, hq₂, hd₂, hneg⟩
    · exact False.elim (no_collinear_pos p₂ hp₂ q₂ hq₂ hd₂ hdet hinn)

/-- **Universal Unit-Bridge Double-Cable Theorem (`∀ n ≥ 3`, `h n < ⊤`):**
Every unit bridge separating `A = A₁ ⊔ A₂` in an `n`-minimiser (`3 ≤ n`, `h n < ⊤`) is braced
by at least `2` distinct cross diametral cables. -/
theorem two_le_cross_diamEdges_of_unitBridge_of_h_lt_top {n : ℕ} (hn : 3 ≤ n) (hh : h n < ⊤)
    {A A₁ A₂ : Finset Plane} {c₁ c₂ : Plane}
    (hA : IsMinimiser n A) (hpart : A₁ ∪ A₂ = A) (hdisj : Disjoint A₁ A₂)
    (hc₁ : c₁ ∈ A₁) (hc₂ : c₂ ∈ A₂) (hbridge_d : dist c₁ c₂ = 1)
    (hbridge_uniq : ∀ p ∈ A₁, ∀ q ∈ A₂, dist p q = 1 → p = c₁ ∧ q = c₂) :
    2 ≤ (crossDiamEdges A A₁ A₂).card := by
  have hA₁_sub : A₁ ⊆ A := by rw [← hpart]; exact Finset.subset_union_left
  have hA₂_sub : A₂ ⊆ A := by rw [← hpart]; exact Finset.subset_union_right
  have hsum : A₁.card + A₂.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hpart, hA.1.1]
  by_cases hA₂_two : 2 ≤ A₂.card
  · rcases exists_opposite_diamTorques_of_unitBridge_of_h_lt_top hh hA hpart hdisj
      hc₁ hc₂ hA₂_two hbridge_d hbridge_uniq with
      ⟨⟨p₁, hp₁, q₁, hq₁, hd₁, hpos⟩, ⟨p₂, hp₂, q₂, hq₂, hd₂, hneg⟩⟩
    exact two_le_card_crossDiamEdges_of_opposite_torques hdisj hA₁_sub hA₂_sub
      hp₁ hq₁ hd₁ hpos hp₂ hq₂ hd₂ hneg
  · have hA₁_two : 2 ≤ A₁.card := by omega
    have hpart' : A₂ ∪ A₁ = A := by rw [Finset.union_comm, hpart]
    have hdisj' : Disjoint A₂ A₁ := hdisj.symm
    have huniq' : ∀ q ∈ A₂, ∀ p ∈ A₁, dist q p = 1 → q = c₂ ∧ p = c₁ := by
      intro q hq p hp hd
      rcases hbridge_uniq p hp q hq (by rwa [dist_comm]) with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
    rcases exists_opposite_diamTorques_of_unitBridge_of_h_lt_top hh hA hpart' hdisj'
      hc₂ hc₁ hA₁_two (by rwa [dist_comm]) huniq' with
      ⟨⟨q₁, hq₁, p₁, hp₁, hd₁, hpos⟩, ⟨q₂, hq₂, p₂, hp₂, hd₂, hneg⟩⟩
    rw [← crossDiamEdges_comm A A₁ A₂]
    exact two_le_card_crossDiamEdges_of_opposite_torques hdisj' hA₂_sub hA₁_sub
      hq₁ hp₁ hd₁ hpos hq₂ hp₂ hd₂ hneg

/-! ### 3. Degree-1 Unit Leaf Opposite-Side Diametral Partners Corollary -/

/-- **Degree-1 Unit Leaf Opposite-Side Diametral Partners Corollary (`∀ n ≥ 3`, `h n < ⊤`):**
If a vertex `p ∈ A` of an `n`-minimiser (`3 ≤ n`, `h n < ⊤`) has exact unit-distance degree `1`
with unique unit neighbor `q`, then `p ∈ extremePts A`, `p` carries at least `2` diametral
partners, and two partners lie strictly on opposite sides of the bridge vector `p - q`. -/
theorem two_le_diamPartners_opposite_sides_of_degOne_of_h_lt_top {n : ℕ}
    (hn : 3 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p q : Plane} (hpA : p ∈ A) (hdeg1 : unitNeighbors A p = {q}) :
    p ∈ BezdekFodor8.extremePts A ∧
    (∃ r₁ ∈ diamPartners A p, ∃ r₂ ∈ diamPartners A p,
      BezdekFodor8.det2 (r₂ - q) (p - q) < 0 ∧ 0 < BezdekFodor8.det2 (r₁ - q) (p - q)) ∧
    2 ≤ (diamPartners A p).card := by
  have hq_mem_un : q ∈ unitNeighbors A p := by rw [hdeg1]; exact Finset.mem_singleton_self q
  rcases mem_unitNeighbors.1 hq_mem_un with ⟨hqA, hqp, hpq_d⟩
  set A₁ : Finset Plane := {p}
  set A₂ : Finset Plane := A.erase p
  have hpart : A₁ ∪ A₂ = A := by
    dsimp only [A₁, A₂]
    rw [Finset.singleton_union, Finset.insert_erase hpA]
  have hdisj : Disjoint A₁ A₂ := by
    dsimp only [A₁, A₂]
    rw [Finset.disjoint_singleton_left]
    exact Finset.notMem_erase p A
  have hp₁ : p ∈ A₁ := Finset.mem_singleton_self p
  have hq₂ : q ∈ A₂ := Finset.mem_erase.2 ⟨hqp, hqA⟩
  have hA₂_two : 2 ≤ A₂.card := by
    dsimp only [A₂]
    rw [Finset.card_erase_of_mem hpA, hA.1.1]
    omega
  have huniq : ∀ x ∈ A₁, ∀ y ∈ A₂, dist x y = 1 → x = p ∧ y = q := by
    intro x hx y hy hd
    rw [Finset.mem_singleton.1 hx] at hd ⊢
    rcases Finset.mem_erase.1 hy with ⟨hyp, hyA⟩
    have hy_un : y ∈ unitNeighbors A p := mem_unitNeighbors.2 ⟨hyA, hyp, hd⟩
    rw [hdeg1] at hy_un
    exact ⟨rfl, Finset.mem_singleton.1 hy_un⟩
  rcases exists_opposite_diamTorques_of_unitBridge_of_h_lt_top hh hA hpart hdisj
    hp₁ hq₂ hA₂_two hpq_d huniq with
    ⟨⟨x₁, hx₁, r₁, hr₁, hd₁, hpos⟩, ⟨x₂, hx₂, r₂, hr₂, hd₂, hneg⟩⟩
  rw [Finset.mem_singleton.1 hx₁] at hd₁ hpos
  rw [Finset.mem_singleton.1 hx₂] at hd₂ hneg
  rcases Finset.mem_erase.1 hr₁ with ⟨hr₁p, hr₁A⟩
  rcases Finset.mem_erase.1 hr₂ with ⟨hr₂p, hr₂A⟩
  have hr₁_dp : r₁ ∈ diamPartners A p := mem_diamPartners.2 ⟨hr₁A, hr₁p, hd₁⟩
  have hr₂_dp : r₂ ∈ diamPartners A p := mem_diamPartners.2 ⟨hr₂A, hr₂p, hd₂⟩
  have hp_ext : p ∈ extremePts A :=
    mem_extremePts_of_diamPartner_nonempty hpA hr₁A hd₁
  have hr_ne : r₁ ≠ r₂ := by
    intro heq
    subst heq
    linarith
  have hcard2 : 2 ≤ (diamPartners A p).card := by
    have hsub : ({r₁, r₂} : Finset Plane) ⊆ diamPartners A p := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · exact hr₁_dp
      · rcases Finset.mem_singleton.1 hx' with rfl; exact hr₂_dp
    calc 2 = ({r₁, r₂} : Finset Plane).card := (Finset.card_pair hr_ne).symm
      _ ≤ (diamPartners A p).card := Finset.card_le_card hsub
  exact ⟨hp_ext, ⟨r₁, hr₁_dp, r₂, hr₂_dp, hneg, hpos⟩, hcard2⟩

end Erdos103
