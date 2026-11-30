module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Release
public import Erdos103.Caging
public import Erdos103.SmallN
public import Erdos103.BezdekFodor8
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Unified Strut+Cable Cone Caging, Quadratic-Arc Active-Degree `≥ 3`, and Frontier Extremality

Self-contained `sorry`-free formalization strengthening `Release.lean` and `Caging.lean` to
**every** vertex (frontier and interior alike) of an `n`-point diameter minimiser:

1. `diamPartners A p`: the finite set of diametral partners `{q ∈ A | q ≠ p ∧ dist p q = diam A}`.
2. `h_eq_top_of_strut_cable_cone_escape` (`∀ n ≥ 2`): if ANY vertex `p ∈ A` of an `n`-minimiser
   admits a nonzero direction `w : Plane` with `0 ≤ ⟪p - q, w⟫` for every unit neighbor
   `q ∈ unitNeighbors A p` and `0 < ⟪q - p, w⟫` for every diametral partner `q ∈ diamPartners A p`,
   then `Erdos103.h n = ⊤` (unifying both frontier release and interior caging).
3. `h_eq_top_of_quadratic_arc_escape` (`∀ n ≥ 4`): pure-polynomial quadratic-arc perturbation
   `p(t) = p + t • u_⊥ - ((D + 1) / (4 D²)) t² • (p - q_c)` releasing a collinear `(1 strut + 1 cable)`
   vertex using the strict curvature gap `1 > 1 / D` (`D ≥ √2 > 1`).
4. `three_le_active_deg_of_h_lt_top` & `h_eq_top_of_active_deg_le_two` (`∀ n ≥ 4`):
   whenever `Erdos103.h n < ⊤`, EVERY vertex `p ∈ A` (frontier OR interior!) of every `n`-minimiser
   satisfies `3 ≤ (unitNeighbors A p).card + (diamPartners A p).card`, whence
   `3 * n ≤ ∑ p ∈ A, ((unitNeighbors A p).card + (diamPartners A p).card)`.
5. `frontier_eq_extremePts_of_h_lt_top` (`∀ n ≥ 4`): whenever `h n < ⊤`, every boundary point of
   `A` on `frontier (convexHull ℝ A)` is an extreme point (`A ∩ frontier (conv A) = extremePts A`),
   so `A` partitions cleanly into extreme points `E` and strictly interior points `I`.
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

/-! ### 1. Diametral Partners & Quartic Strict-Monotonicity Helper -/

/-- The finite set of diametral partners of `p` in `A`. -/
noncomputable def diamPartners (A : Finset Plane) (p : Plane) : Finset Plane := by
  classical
  exact A.filter (fun q => q ≠ p ∧ dist p q = Metric.diam (A : Set Plane))

lemma mem_diamPartners {A : Finset Plane} {p q : Plane} :
    q ∈ diamPartners A p ↔ q ∈ A ∧ q ≠ p ∧ dist p q = Metric.diam (A : Set Plane) := by
  classical
  simp [diamPartners]

/-- Any degree-4 polynomial `f(t) = c₀ + c₁ t + c₂ t² + c₄ t⁴` with `c₄ > 0` is injective on
`(0, δ')` for some `0 < δ' ≤ δ`. -/
private lemma exists_injOn_quartic {c₀ c₁ c₂ c₄ δ : ℝ} (hc₄ : 0 < c₄) (hδ : 0 < δ) :
    ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧
      Set.InjOn (fun t : ℝ => c₀ + c₁ * t + c₂ * t ^ 2 + c₄ * t ^ 4) (Set.Ioo 0 δ') := by
  let f : ℝ → ℝ := fun t => c₀ + c₁ * t + c₂ * t ^ 2 + c₄ * t ^ 4
  have hdiff : ∀ t₁ t₂ : ℝ, f t₂ - f t₁ =
      (t₂ - t₁) * (c₁ + c₂ * (t₁ + t₂) + c₄ * (t₁ + t₂) * (t₁ ^ 2 + t₂ ^ 2)) := by
    intro t₁ t₂; dsimp [f]; ring
  rcases lt_trichotomy c₁ 0 with hc1_neg | hc1_zero | hc1_pos
  · -- `c₁ < 0`: pick `δ'` small enough so `|c₂| * (2 δ') + c₄ * (4 δ'^3) < -c₁`.
    set M : ℝ := |c₂| + c₄ + 1
    have hM_pos : 0 < M := by positivity
    set δ' : ℝ := min (min δ 1) ((-c₁) / (8 * M))
    have hδ'_pos : 0 < δ' := lt_min (lt_min hδ zero_lt_one) (div_pos (by linarith) (by positivity))
    have hδ'_le : δ' ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ'_le1 : δ' ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ'_bound : 8 * M * δ' ≤ -c₁ := by
      have h1 : δ' ≤ (-c₁) / (8 * M) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * M)).1 h1
      linarith
    refine ⟨δ', hδ'_pos, hδ'_le, ?_⟩
    intro t₁ ht₁ t₂ ht₂ hfeq
    by_contra hne
    have hlt_or : t₁ < t₂ ∨ t₂ < t₁ := lt_or_gt_of_ne hne
    have hstrict : ∀ a b : ℝ, 0 < a → a < b → b < δ' → f b < f a := by
      intro a b ha hab hb
      have hsum : a + b < 2 * δ' := by linarith
      have hab_pos : 0 < a + b := by linarith
      have hsq : a ^ 2 + b ^ 2 < 2 * δ' ^ 2 := by nlinarith only [ha, hab, hb]
      have hcube : (a + b) * (a ^ 2 + b ^ 2) < 4 * δ' ^ 3 := by nlinarith only [hsum, hab_pos, hsq, hδ'_pos]
      have hδ3 : δ' ^ 3 ≤ δ' := by
        have hδ2 : δ' ^ 2 ≤ 1 := by nlinarith only [hδ'_pos, hδ'_le1]
        nlinarith only [hδ2, hδ'_pos]
      have hc2_ub : c₂ * (a + b) ≤ |c₂| * (2 * δ') := by
        have := le_abs_self c₂
        nlinarith only [this, hsum, hab_pos, abs_nonneg c₂]
      have hinner : c₁ + c₂ * (a + b) + c₄ * (a + b) * (a ^ 2 + b ^ 2) < 0 := by
        have hM_def : |c₂| + c₄ + 1 = M := rfl
        have h1 : c₄ * (a + b) * (a ^ 2 + b ^ 2) < 4 * c₄ * δ' := by
          have : c₄ * (a + b) * (a ^ 2 + b ^ 2) = c₄ * ((a + b) * (a ^ 2 + b ^ 2)) := by ring
          rw [this]; nlinarith only [hc₄, hcube, hδ3]
        nlinarith only [hc2_ub, h1, hδ'_bound, hM_def, hδ'_pos, abs_nonneg c₂, hc₄]
      have hd := hdiff a b
      nlinarith only [hd, hinner, hab]
    rcases hlt_or with h | h
    · linarith [hstrict t₁ t₂ ht₁.1 h ht₂.2]
    · linarith [hstrict t₂ t₁ ht₂.1 h ht₁.2]
  · -- `c₁ = 0`: split on sign of `c₂`.
    rcases lt_or_ge c₂ 0 with hc2_neg | hc2_nn
    · -- `c₂ < 0`: pick `δ'` small so `2 c₄ δ'^2 < -c₂`, making `f` strictly decreasing on `(0, δ')`.
      set δ' : ℝ := min δ (Real.sqrt ((-c₂) / (4 * c₄)))
      have hrad_pos : 0 < (-c₂) / (4 * c₄) := div_pos (by linarith) (by positivity)
      have hδ'_pos : 0 < δ' := lt_min hδ (Real.sqrt_pos.2 hrad_pos)
      have hδ'_le : δ' ≤ δ := min_le_left _ _
      have hδ'_sq : 4 * c₄ * δ' ^ 2 ≤ -c₂ := by
        have h1 : δ' ≤ Real.sqrt ((-c₂) / (4 * c₄)) := min_le_right _ _
        have h2 : δ' ^ 2 ≤ (-c₂) / (4 * c₄) := by
          have hs := Real.sq_sqrt hrad_pos.le
          nlinarith only [h1, hδ'_pos, hs, Real.sqrt_nonneg ((-c₂) / (4 * c₄))]
        have h3 := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * c₄)).1 h2
        linarith
      refine ⟨δ', hδ'_pos, hδ'_le, ?_⟩
      intro t₁ ht₁ t₂ ht₂ hfeq
      by_contra hne
      have hstrict : ∀ a b : ℝ, 0 < a → a < b → b < δ' → f b < f a := by
        intro a b ha hab hb
        have hsq : a ^ 2 + b ^ 2 < 2 * δ' ^ 2 := by nlinarith only [ha, hab, hb]
        have hfac : c₂ + c₄ * (a ^ 2 + b ^ 2) < 0 := by nlinarith only [hsq, hδ'_sq, hc₄, hδ'_pos]
        have hd := hdiff a b
        rw [hc1_zero, zero_add] at hd
        have hd' : f b - f a = (b - a) * (a + b) * (c₂ + c₄ * (a ^ 2 + b ^ 2)) := by
          linarith only [hd, show (b - a) * (c₂ * (a + b) + c₄ * (a + b) * (a ^ 2 + b ^ 2)) =
            (b - a) * (a + b) * (c₂ + c₄ * (a ^ 2 + b ^ 2)) by ring]
        have hpos_ab : 0 < (b - a) * (a + b) := by nlinarith only [ha, hab]
        nlinarith only [hd', hfac, hpos_ab]
      rcases lt_or_gt_of_ne hne with h | h
      · linarith [hstrict t₁ t₂ ht₁.1 h ht₂.2]
      · linarith [hstrict t₂ t₁ ht₂.1 h ht₁.2]
    · -- `c₁ = 0` and `c₂ ≥ 0`: strictly increasing on all of `(0, δ)`!
      refine ⟨δ, hδ, le_rfl, ?_⟩
      intro t₁ ht₁ t₂ ht₂ hfeq
      by_contra hne
      have hstrict : ∀ a b : ℝ, 0 < a → a < b → f a < f b := by
        intro a b ha hab
        have hsq : 0 < a ^ 2 + b ^ 2 := by nlinarith only [ha, hab]
        have hfac : 0 < c₂ + c₄ * (a ^ 2 + b ^ 2) := by nlinarith only [hc2_nn, hc₄, hsq]
        have hd := hdiff a b
        rw [hc1_zero, zero_add] at hd
        have hd' : f b - f a = (b - a) * (a + b) * (c₂ + c₄ * (a ^ 2 + b ^ 2)) := by
          linarith only [hd, show (b - a) * (c₂ * (a + b) + c₄ * (a + b) * (a ^ 2 + b ^ 2)) =
            (b - a) * (a + b) * (c₂ + c₄ * (a ^ 2 + b ^ 2)) by ring]
        have hpos_ab : 0 < (b - a) * (a + b) := by nlinarith only [ha, hab]
        nlinarith only [hd', hfac, hpos_ab]
      rcases lt_or_gt_of_ne hne with h | h
      · linarith [hstrict t₁ t₂ ht₁.1 h]
      · linarith [hstrict t₂ t₁ ht₂.1 h]
  · -- `c₁ > 0`: symmetric to `c₁ < 0`, strictly increasing on `(0, δ')`.
    set M : ℝ := |c₂| + c₄ + 1
    have hM_pos : 0 < M := by positivity
    set δ' : ℝ := min (min δ 1) (c₁ / (8 * M))
    have hδ'_pos : 0 < δ' := lt_min (lt_min hδ zero_lt_one) (div_pos hc1_pos (by positivity))
    have hδ'_le : δ' ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ'_le1 : δ' ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ'_bound : 8 * M * δ' ≤ c₁ := by
      have h1 : δ' ≤ c₁ / (8 * M) := min_le_right _ _
      have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * M)).1 h1
      linarith
    refine ⟨δ', hδ'_pos, hδ'_le, ?_⟩
    intro t₁ ht₁ t₂ ht₂ hfeq
    by_contra hne
    have hstrict : ∀ a b : ℝ, 0 < a → a < b → b < δ' → f a < f b := by
      intro a b ha hab hb
      have hsum : a + b < 2 * δ' := by linarith
      have hab_pos : 0 < a + b := by linarith
      have hsq : a ^ 2 + b ^ 2 < 2 * δ' ^ 2 := by nlinarith only [ha, hab, hb]
      have hcube : (a + b) * (a ^ 2 + b ^ 2) < 4 * δ' ^ 3 := by nlinarith only [hsum, hab_pos, hsq, hδ'_pos]
      have hδ3 : δ' ^ 3 ≤ δ' := by
        have hδ2 : δ' ^ 2 ≤ 1 := by nlinarith only [hδ'_pos, hδ'_le1]
        nlinarith only [hδ2, hδ'_pos]
      have hc2_lb : -(|c₂| * (2 * δ')) ≤ c₂ * (a + b) := by
        have := neg_abs_le c₂
        nlinarith only [this, hsum, hab_pos, abs_nonneg c₂]
      have hinner : 0 < c₁ + c₂ * (a + b) + c₄ * (a + b) * (a ^ 2 + b ^ 2) := by
        have hM_def : |c₂| + c₄ + 1 = M := rfl
        have hpos4 : 0 < c₄ * (a + b) * (a ^ 2 + b ^ 2) := by
          have h1 : 0 < a ^ 2 + b ^ 2 := by nlinarith only [ha, hab]
          have h2 : 0 < (a + b) * (a ^ 2 + b ^ 2) := mul_pos hab_pos h1
          have h3 : c₄ * (a + b) * (a ^ 2 + b ^ 2) = c₄ * ((a + b) * (a ^ 2 + b ^ 2)) := by ring
          rw [h3]; exact mul_pos hc₄ h2
        nlinarith only [hc2_lb, hpos4, hδ'_bound, hM_def, hδ'_pos, abs_nonneg c₂, hc₄]
      have hd := hdiff a b
      nlinarith only [hd, hinner, hab]
    rcases lt_or_gt_of_ne hne with h | h
    · linarith [hstrict t₁ t₂ ht₁.1 h ht₂.2]
    · linarith [hstrict t₂ t₁ ht₂.1 h ht₁.2]

/-! ### 2. Unified Strut+Cable Linear Cone-Escape Theorem (`∀ n ≥ 2`) -/

/-- **Master Unified Strut+Cable Cone-Escape Theorem (`∀ n ≥ 2`):**
If ANY vertex `p ∈ A` (frontier or interior) of an `n`-point diameter minimiser admits a nonzero
direction `w` satisfying `0 ≤ ⟪p - q, w⟫` for every unit neighbor `q ∈ unitNeighbors A p` and
`0 < ⟪q - p, w⟫` for every diametral partner `q ∈ diamPartners A p`, then sliding `p` along `w`
produces a continuum of pairwise incongruent `n`-minimisers, forcing `Erdos103.h n = ⊤`. -/
theorem h_eq_top_of_strut_cable_cone_escape {n : ℕ} (hn : 2 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hpA : p ∈ A)
    {w : Plane} (hw : w ≠ 0)
    (hstrut : ∀ q ∈ unitNeighbors A p, 0 ≤ inner ℝ (p - q) w)
    (hcable : ∀ q ∈ diamPartners A p, 0 < inner ℝ (q - p) w) :
    h n = ⊤ := by
  classical
  set S : Finset Plane := A.erase p
  set D : ℝ := Metric.diam (A : Set Plane)
  have hsepA := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
  set u : Plane := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hw_pos), inv_mul_cancel₀ hw_pos.ne']
  have hstrut_u : ∀ q ∈ unitNeighbors A p, 0 ≤ inner ℝ (p - q) u := fun q hq => by
    dsimp [u]; rw [real_inner_smul_right]; exact mul_nonneg (inv_nonneg.2 hw_pos.le) (hstrut q hq)
  have hcable_u : ∀ q ∈ diamPartners A p, 0 < inner ℝ (q - p) u := fun q hq => by
    dsimp [u]; rw [real_inner_smul_right]; exact mul_pos (inv_pos.2 hw_pos) (hcable q hq)
  have hS_card : S.card = n - 1 := by
    rw [Finset.card_erase_of_mem hpA, hA.1.1]
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
    have : 0 < S.card := by omega
    exact_mod_cast this
  -- Uniform positive radius `δ` maintaining separation `≥ 1` and diameter `≤ D` for all `q ∈ S`.
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧
      (∀ q ∈ S, q ∉ unitNeighbors A p → δ < dist p q - 1) ∧
      (∀ q ∈ S, q ∉ diamPartners A p → δ < D - dist p q) ∧
      (∀ q ∈ diamPartners A p, δ < 2 * inner ℝ (q - p) u) := by
    set S_nonu : Finset Plane := S.filter (· ∉ unitNeighbors A p)
    set S_nonc : Finset Plane := S.filter (· ∉ diamPartners A p)
    set δ₁ : ℝ := if h : S_nonu.Nonempty then (S_nonu.image (fun q => (dist p q - 1) / 2)).min' (h.image _) else 1
    set δ₂ : ℝ := if h : S_nonc.Nonempty then (S_nonc.image (fun q => (D - dist p q) / 2)).min' (h.image _) else 1
    set δ₃ : ℝ := if h : (diamPartners A p).Nonempty then
      ((diamPartners A p).image (fun q => inner ℝ (q - p) u)).min' (h.image _) else 1
    have hδ₁_pos : 0 < δ₁ := by
      dsimp [δ₁]; split_ifs with h
      · rw [Finset.lt_min'_iff]; intro y hy
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
        have hqS := (Finset.mem_filter.1 hq).1
        have hqnu := (Finset.mem_filter.1 hq).2
        have hqA := Finset.mem_of_mem_erase hqS
        have hqp : q ≠ p := (Finset.mem_erase.1 hqS).1
        have hge : 1 ≤ dist p q := hsepA hpA hqA hqp.symm
        have hne : dist p q ≠ 1 := fun heq => hqnu (mem_unitNeighbors.2 ⟨hqA, hqp, heq⟩)
        linarith [lt_of_le_of_ne hge hne.symm]
      · exact zero_lt_one
    have hδ₂_pos : 0 < δ₂ := by
      dsimp [δ₂]; split_ifs with h
      · rw [Finset.lt_min'_iff]; intro y hy
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
        have hqS := (Finset.mem_filter.1 hq).1
        have hqnc := (Finset.mem_filter.1 hq).2
        have hqA := Finset.mem_of_mem_erase hqS
        have hqp : q ≠ p := (Finset.mem_erase.1 hqS).1
        have hle : dist p q ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hpA hqA
        have hne : dist p q ≠ D := fun heq => hqnc (mem_diamPartners.2 ⟨hqA, hqp, heq⟩)
        linarith [lt_of_le_of_ne hle hne]
      · exact zero_lt_one
    have hδ₃_pos : 0 < δ₃ := by
      dsimp [δ₃]; split_ifs with h
      · rw [Finset.lt_min'_iff]; intro y hy
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
        exact hcable_u q hq
      · exact zero_lt_one
    refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁_pos hδ₂_pos) hδ₃_pos, ?_, ?_, ?_⟩
    · intro q hqS hqnu
      have hqmem : q ∈ S_nonu := Finset.mem_filter.2 ⟨hqS, hqnu⟩
      have hne : S_nonu.Nonempty := ⟨q, hqmem⟩
      have hle : δ₁ ≤ (dist p q - 1) / 2 := by
        dsimp [δ₁]; simp only [hne, ↓reduceDIte]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hqmem)
      have hpos : 0 < dist p q - 1 := by linarith [hδ₁_pos, hle]
      exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
    · intro q hqS hqnc
      have hqmem : q ∈ S_nonc := Finset.mem_filter.2 ⟨hqS, hqnc⟩
      have hne : S_nonc.Nonempty := ⟨q, hqmem⟩
      have hle : δ₂ ≤ (D - dist p q) / 2 := by
        dsimp [δ₂]; simp only [hne, ↓reduceDIte]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hqmem)
      have hpos : 0 < D - dist p q := by linarith [hδ₂_pos, hle]
      exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
    · intro q hqc
      have hne : (diamPartners A p).Nonempty := ⟨q, hqc⟩
      have hle : δ₃ ≤ inner ℝ (q - p) u := by
        dsimp [δ₃]; simp only [hne, ↓reduceDIte]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hqc)
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith [hcable_u q hqc, hle])
  obtain ⟨δ, hδ_pos, hδ_u, hδ_c, hδ_cab⟩ := hex_δ
  let pt : ℝ → Plane := fun t => p + t • u
  let F : ℝ → Finset Plane := fun t => insert (pt t) S
  have hdist_ge1 : ∀ t ∈ Set.Ioo 0 δ, ∀ q ∈ S, 1 ≤ dist (pt t) q := by
    intro t ht q hqS
    by_cases hqu : q ∈ unitNeighbors A p
    · have hd1 : dist p q = 1 := (mem_unitNeighbors.1 hqu).2.2
      have hsq := dist_add_smul_sq p q u t
      rw [hd1, hu_norm, one_pow, mul_one] at hsq
      have hge1 : 1 ≤ dist (pt t) q ^ 2 := by
        have hdot := hstrut_u q hqu
        have hmul : 0 ≤ 2 * t * inner ℝ (p - q) u := mul_nonneg (by linarith [ht.1]) hdot
        nlinarith only [hsq, hmul, sq_nonneg t]
      nlinarith only [hge1, dist_nonneg (x := pt t) (y := q)]
    · have hlt := hδ_u q hqS hqu
      have htri : dist p q ≤ dist p (pt t) + dist (pt t) q := dist_triangle p (pt t) q
      have hmove : dist p (pt t) = t := by
        dsimp [pt]; rw [dist_eq_norm, show p - (p + t • u) = -(t • u) by abel,
          norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hu_norm, mul_one]
      linarith [ht.2]
  have hdist_leD : ∀ t ∈ Set.Ioo 0 δ, ∀ q ∈ S, dist (pt t) q ≤ D := by
    intro t ht q hqS
    by_cases hqc : q ∈ diamPartners A p
    · have hdD : dist p q = D := (mem_diamPartners.1 hqc).2.2
      have hsq := dist_add_smul_sq p q u t
      rw [hdD, hu_norm, one_pow, mul_one] at hsq
      have hdot_neg : inner ℝ (p - q) u = -inner ℝ (q - p) u := by
        rw [show p - q = -(q - p) by abel, inner_neg_left]
      have hlt2 : t < 2 * inner ℝ (q - p) u := lt_trans ht.2 (hδ_cab q hqc)
      have hle_sq : dist (pt t) q ^ 2 ≤ D ^ 2 := by
        rw [hdot_neg] at hsq
        nlinarith only [hsq, hlt2, ht.1]
      nlinarith only [hle_sq, dist_nonneg (x := pt t) (y := q), Metric.diam_nonneg (s := (A : Set Plane))]
    · have hlt := hδ_c q hqS hqc
      have htri : dist (pt t) q ≤ dist (pt t) p + dist p q := dist_triangle (pt t) p q
      have hmove : dist (pt t) p = t := by
        dsimp [pt]; rw [dist_eq_norm, add_sub_cancel_left,
          norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hu_norm, mul_one]
      linarith [ht.2]
  have hopt : ∀ t ∈ Set.Ioo 0 δ, IsMinimiser n (F t) := by
    intro t ht
    have hnotMem : pt t ∉ S := fun hmem => by
      have h1 := hdist_ge1 t ht (pt t) hmem
      rw [dist_self] at h1; linarith
    have hcard : (F t).card = n := by
      dsimp [F]; rw [Finset.card_insert_of_notMem hnotMem, hS_card]; omega
    have hsep : IsSeparated' 1 ((F t) : Set Plane) := by
      rw [isSeparated'_one_iff_dist]
      intro x hx y hy hxy
      simp only [F, Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
      · exact (hxy rfl).elim
      · exact hdist_ge1 t ht y hyS
      · rw [dist_comm]; exact hdist_ge1 t ht x hxS
      · exact hsepA (Finset.mem_of_mem_erase hxS) (Finset.mem_of_mem_erase hyS) hxy
    have hmem : F t ∈ separatedSets n := ⟨hcard, hsep⟩
    have hdiam_le : Metric.diam ((F t) : Set Plane) ≤ D := by
      refine Metric.diam_le_of_forall_dist_le Metric.diam_nonneg fun x hx y hy => ?_
      simp only [F, Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
      · rw [dist_self]; exact Metric.diam_nonneg
      · exact hdist_leD t ht y hyS
      · rw [dist_comm]; exact hdist_leD t ht x hxS
      · exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
          (Finset.mem_of_mem_erase hxS) (Finset.mem_of_mem_erase hyS)
    exact ⟨hmem, fun B hB => hdiam_le.trans (hA.2 hB)⟩
  -- Express `sqSum (F t)` as a strictly convex quadratic in `t` (`c₄ t⁴` with `c₂ > 0`).
  set c₀ : ℝ := sqSum S + 2 * ∑ q ∈ S, dist p q ^ 2
  set c₁ : ℝ := 4 * ∑ q ∈ S, inner ℝ (p - q) u
  set c₂ : ℝ := 2 * (S.card : ℝ)
  have hsq_eq : ∀ t ∈ Set.Ioo 0 δ, sqSum (F t) = c₀ + c₁ * t + c₂ * t ^ 2 := by
    intro t ht
    have hnotMem : pt t ∉ S := fun hmem => by
      have h1 := hdist_ge1 t ht (pt t) hmem; rw [dist_self] at h1; linarith
    dsimp [F]; rw [sqSum_insert hnotMem]
    have hsum : ∑ q ∈ S, dist (pt t) q ^ 2 =
        (∑ q ∈ S, dist p q ^ 2) + 2 * t * (∑ q ∈ S, inner ℝ (p - q) u) +
        (S.card : ℝ) * t ^ 2 := by
      have hterm : ∀ q ∈ S, dist (pt t) q ^ 2 =
          dist p q ^ 2 + 2 * t * inner ℝ (p - q) u + t ^ 2 := fun q _ => by
        have h := dist_add_smul_sq p q u t
        rw [hu_norm, one_pow, mul_one] at h; exact h
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]; dsimp [c₀, c₁, c₂]; ring
  -- `c₀ + c₁ t + c₂ t²` with `c₂ > 0` is strictly monotone on `(0, δ')` for `δ' = min δ ...`.
  have hex_inj : ∃ δ' : ℝ, 0 < δ' ∧ δ' ≤ δ ∧ Set.InjOn (fun t => sqSum (F t)) (Set.Ioo 0 δ') := by
    by_cases hneg : c₁ < 0
    · set δ' : ℝ := min δ ((-c₁) / (2 * c₂))
      have hδ'_pos : 0 < δ' := lt_min hδ_pos (div_pos (by linarith) (by positivity))
      have hδ'_le : δ' ≤ δ := min_le_left _ _
      have h2c2 : 2 * c₂ * δ' ≤ -c₁ := by
        have h1 : δ' ≤ (-c₁) / (2 * c₂) := min_le_right _ _
        have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * c₂)).1 h1
        linarith
      refine ⟨δ', hδ'_pos, hδ'_le, ?_⟩
      intro t₁ ht₁ t₂ ht₂ heq
      dsimp only at heq
      rw [hsq_eq t₁ ⟨ht₁.1, lt_of_lt_of_le ht₁.2 hδ'_le⟩,
          hsq_eq t₂ ⟨ht₂.1, lt_of_lt_of_le ht₂.2 hδ'_le⟩] at heq
      have hfac : (t₂ - t₁) * (c₁ + c₂ * (t₁ + t₂)) = 0 := by linarith
      have hneg_sum : c₁ + c₂ * (t₁ + t₂) < 0 := by
        have : t₁ + t₂ < 2 * δ' := by linarith [ht₁.2, ht₂.2]
        nlinarith only [this, h2c2, hS_pos]
      rcases mul_eq_zero.1 hfac with h0 | h0
      · linarith
      · linarith
    · push Not at hneg
      refine ⟨δ, hδ_pos, le_rfl, ?_⟩
      intro t₁ ht₁ t₂ ht₂ heq
      dsimp only at heq
      rw [hsq_eq t₁ ht₁, hsq_eq t₂ ht₂] at heq
      have hfac : (t₂ - t₁) * (c₁ + c₂ * (t₁ + t₂)) = 0 := by linarith
      have hpos_sum : 0 < c₁ + c₂ * (t₁ + t₂) := by
        have : 0 < t₁ + t₂ := by linarith [ht₁.1, ht₂.1]
        nlinarith only [hneg, this, hS_pos]
      rcases mul_eq_zero.1 hfac with h0 | h0
      · linarith
      · linarith
  obtain ⟨δ', hδ'_pos, hδ'_le, hinj⟩ := hex_inj
  exact h_eq_top_of_release hδ'_pos F (fun t ht => hopt t ⟨ht.1, lt_of_lt_of_le ht.2 hδ'_le⟩) hinj

/-- Contrapositive of `h_eq_top_of_strut_cable_cone_escape`: whenever `h n < ⊤` (`n ≥ 2`),
no vertex `p ∈ A` admits a strut+cable escape vector `w ≠ 0`. -/
theorem no_strut_cable_cone_escape {n : ℕ} (hn : 2 ≤ n) (hfin : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hpA : p ∈ A)
    {w : Plane} (hw : w ≠ 0) :
    (∃ q ∈ unitNeighbors A p, inner ℝ (p - q) w < 0) ∨
    (∃ q ∈ diamPartners A p, inner ℝ (q - p) w ≤ 0) := by
  by_contra hno
  push Not at hno
  exact (ne_of_lt hfin) (h_eq_top_of_strut_cable_cone_escape hn hA hpA hw hno.1 hno.2)

/-! ### 3. Pure-Polynomial Quadratic-Arc Escape & Active-Degree `≥ 3` (`∀ n ≥ 4`) -/

/-- **Pure-Polynomial Quadratic-Arc Escape Theorem (`∀ n ≥ 4`):**
When `p ∈ A` has at most one unit neighbor `q_s` and at most one diametral partner `q_c` with
`p - q_s = (1 / D) • (p - q_c)` (collinear worst case), the inward-curving quadratic arc
`p(t) = p + t • u_⊥ - ((D + 1) / (4 D²)) t² • (p - q_c)` exploits the strict curvature gap
`1 > 1 / D` (`D ≥ √2 > 1`) to release `p` while keeping all pairwise distances in `[1, D]` and
varying `sqSum` as a non-constant degree-4 polynomial, forcing `Erdos103.h n = ⊤`. -/
theorem h_eq_top_of_quadratic_arc_escape {n : ℕ} (hn : 4 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {p q_s q_c : Plane} (hpA : p ∈ A)
    (hqs : q_s ∈ unitNeighbors A p) (hqc : q_c ∈ diamPartners A p)
    (hu_sub : ∀ q ∈ unitNeighbors A p, q = q_s)
    (hc_sub : ∀ q ∈ diamPartners A p, q = q_c)
    (hcol : p - q_s = (1 / Metric.diam (A : Set Plane)) • (p - q_c)) :
    h n = ⊤ := by
  classical
  set S : Finset Plane := A.erase p
  set D : ℝ := Metric.diam (A : Set Plane)
  have hsepA := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
  have hD_ge_rt2 : Real.sqrt 2 ≤ D := by
    obtain ⟨B, hBA, hB4⟩ := Finset.exists_subset_card_eq (by rw [hA.1.1]; exact hn : 4 ≤ A.card)
    rw [← minDiam_four]
    exact (minDiam_le_of_mem ⟨hB4, hA.1.2.mono (Finset.coe_subset.2 hBA)⟩).trans
      (Metric.diam_mono (Finset.coe_subset.2 hBA) A.finite_toSet.isBounded)
  have hD_gt1 : 1 < D := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hrt2 : (1 : ℝ) < Real.sqrt 2 := by nlinarith only [h2, Real.sqrt_nonneg 2]
    linarith
  have hD_pos : 0 < D := by linarith
  have hpc_norm : ‖p - q_c‖ = D := by rw [← dist_eq_norm]; exact (mem_diamPartners.1 hqc).2.2
  have hps_norm : ‖p - q_s‖ = 1 := by rw [← dist_eq_norm]; exact (mem_unitNeighbors.1 hqs).2.2
  -- Pick unit vector `u` orthogonal to `p - q_c`.
  set e : Plane := (1 / D) • (p - q_c)
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hD_pos), hpc_norm]
    field_simp [hD_pos.ne']
  set u : Plane := !₂[-e 1, e 0]
  have hu_norm : ‖u‖ = 1 := by
    have hsq1 : e 0 ^ 2 + e 1 ^ 2 = 1 := by
      have h := BezdekFodor8.norm_sq_plane e; rw [he_norm, one_pow] at h; linarith
    have hsq2 : ‖u‖ ^ 2 = 1 := by
      rw [BezdekFodor8.norm_sq_plane]; simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq]; linarith
    nlinarith only [hsq2, norm_nonneg u]
  have hu_orth_e : inner ℝ e u = 0 := by
    rw [BezdekFodor8.inner_plane_eq]; simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hu_orth_pc : inner ℝ (p - q_c) u = 0 := by
    have h1 : p - q_c = D • e := by dsimp [e]; rw [smul_smul]; field_simp [hD_pos.ne']; simp
    rw [h1, real_inner_smul_left, hu_orth_e, mul_zero]
  have hu_orth_ps : inner ℝ (p - q_s) u = 0 := by
    rw [hcol, real_inner_smul_left, hu_orth_pc, mul_zero]
  -- Quadratic-arc parameter `α := (D + 1) / (4 D²)`.
  set α : ℝ := (D + 1) / (4 * D ^ 2)
  have hα_pos : 0 < α := by positivity
  let v : ℝ → Plane := fun t => t • u - (α * t ^ 2) • (p - q_c)
  let pt : ℝ → Plane := fun t => p + v t
  let F : ℝ → Finset Plane := fun t => insert (pt t) S
  have hv_norm_sq : ∀ t : ℝ, ‖v t‖ ^ 2 = t ^ 2 + α ^ 2 * D ^ 2 * t ^ 4 := by
    intro t
    dsimp [v]
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hu_norm, hpc_norm, inner_smul_left, inner_smul_right,
      real_inner_comm (p - q_c) u, hu_orth_pc]
    simp only [mul_zero, mul_one, mul_pow, sq_abs]
    ring
  have hv_norm_le : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖v t‖ ≤ (1 + α * D) * t := by
    intro t ht0 ht1
    have hsq := hv_norm_sq t
    have h1 : t ^ 2 + α ^ 2 * D ^ 2 * t ^ 4 ≤ ((1 + α * D) * t) ^ 2 := by
      have ht2 : t ^ 2 ≤ 1 := by nlinarith only [ht0, ht1]
      have ht4 : t ^ 4 ≤ t ^ 2 := by nlinarith only [ht2, sq_nonneg t]
      have hαD_nn : 0 ≤ α * D := by positivity
      nlinarith only [ht4, hαD_nn, sq_nonneg (α * D), sq_nonneg t]
    have hrhs_nn : 0 ≤ (1 + α * D) * t := by positivity
    nlinarith only [hsq, h1, norm_nonneg (v t), hrhs_nn]
  -- Exact cable & strut identities along `pt t`:
  have hcable_exact : ∀ t : ℝ, dist (pt t) q_c ^ 2 - D ^ 2 =
      -((D - 1) / 2) * t ^ 2 + α ^ 2 * D ^ 2 * t ^ 4 := by
    intro t
    have hsub : pt t - q_c = (p - q_c) + v t := by dsimp [pt]; abel
    rw [dist_eq_norm, hsub, norm_add_sq_real, hpc_norm, hv_norm_sq]
    have hdot : inner ℝ (p - q_c) (v t) = -(α * t ^ 2 * D ^ 2) := by
      dsimp [v]
      rw [inner_sub_right, inner_smul_right, inner_smul_right, hu_orth_pc,
        real_inner_self_eq_norm_sq, hpc_norm]
      ring
    rw [hdot]
    have h2αD2 : 2 * α * D ^ 2 = (D + 1) / 2 := by dsimp [α]; field_simp [hD_pos.ne']; ring
    linear_combination -t ^ 2 * h2αD2
  have hstrut_exact : ∀ t : ℝ, dist (pt t) q_s ^ 2 - 1 =
      ((D - 1) / (2 * D)) * t ^ 2 + α ^ 2 * D ^ 2 * t ^ 4 := by
    intro t
    have hsub : pt t - q_s = (p - q_s) + v t := by dsimp [pt]; abel
    rw [dist_eq_norm, hsub, norm_add_sq_real, hps_norm, hv_norm_sq]
    have hdot : inner ℝ (p - q_s) (v t) = -(α * D * t ^ 2) := by
      dsimp [v]
      rw [inner_sub_right, inner_smul_right, inner_smul_right, hu_orth_ps,
        hcol, real_inner_smul_left, real_inner_self_eq_norm_sq, hpc_norm]
      field_simp [hD_pos.ne']; ring
    rw [hdot]
    have h2αD : 2 * α * D = (D + 1) / (2 * D) := by dsimp [α]; field_simp [hD_pos.ne']; ring
    have h1 : 1 - (D + 1) / (2 * D) = (D - 1) / (2 * D) := by field_simp [hD_pos.ne']; ring
    linear_combination -t ^ 2 * h2αD + t ^ 2 * h1
  -- Pick `δ > 0` small enough for non-active pairs and for `α² D² t² ≤ (D - 1)/2`.
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      α ^ 2 * D ^ 2 * δ ^ 2 ≤ (D - 1) / 2 ∧
      (∀ q ∈ S, q ∉ unitNeighbors A p → (1 + α * D) * δ < dist p q - 1) ∧
      (∀ q ∈ S, q ∉ diamPartners A p → (1 + α * D) * δ < D - dist p q) := by
    set K : ℝ := 1 + α * D
    have hK_pos : 0 < K := by positivity
    set S_nonu : Finset Plane := S.filter (· ∉ unitNeighbors A p)
    set S_nonc : Finset Plane := S.filter (· ∉ diamPartners A p)
    set δ₁ : ℝ := if h : S_nonu.Nonempty then
      (S_nonu.image (fun q => (dist p q - 1) / (2 * K))).min' (h.image _) else 1
    set δ₂ : ℝ := if h : S_nonc.Nonempty then
      (S_nonc.image (fun q => (D - dist p q) / (2 * K))).min' (h.image _) else 1
    set δ₃ : ℝ := Real.sqrt ((D - 1) / (2 * α ^ 2 * D ^ 2))
    have hδ₁_pos : 0 < δ₁ := by
      dsimp [δ₁]; split_ifs with h
      · rw [Finset.lt_min'_iff]; intro y hy
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
        have hqS := (Finset.mem_filter.1 hq).1
        have hqnu := (Finset.mem_filter.1 hq).2
        have hqA := Finset.mem_of_mem_erase hqS
        have hqp : q ≠ p := (Finset.mem_erase.1 hqS).1
        have hge : 1 ≤ dist p q := hsepA hpA hqA hqp.symm
        have hne : dist p q ≠ 1 := fun heq => hqnu (mem_unitNeighbors.2 ⟨hqA, hqp, heq⟩)
        exact div_pos (sub_pos.2 (lt_of_le_of_ne hge hne.symm)) (by positivity)
      · exact zero_lt_one
    have hδ₂_pos : 0 < δ₂ := by
      dsimp [δ₂]; split_ifs with h
      · rw [Finset.lt_min'_iff]; intro y hy
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
        have hqS := (Finset.mem_filter.1 hq).1
        have hqnc := (Finset.mem_filter.1 hq).2
        have hqA := Finset.mem_of_mem_erase hqS
        have hqp : q ≠ p := (Finset.mem_erase.1 hqS).1
        have hle : dist p q ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hpA hqA
        have hne : dist p q ≠ D := fun heq => hqnc (mem_diamPartners.2 ⟨hqA, hqp, heq⟩)
        exact div_pos (sub_pos.2 (lt_of_le_of_ne hle hne)) (by positivity)
      · exact zero_lt_one
    have hrad_pos : 0 < (D - 1) / (2 * α ^ 2 * D ^ 2) := div_pos (by linarith) (by positivity)
    have hδ₃_pos : 0 < δ₃ := Real.sqrt_pos.2 hrad_pos
    set δ : ℝ := min (min (min δ₁ δ₂) δ₃) 1
    have hδ_pos : 0 < δ := lt_min (lt_min (lt_min hδ₁_pos hδ₂_pos) hδ₃_pos) zero_lt_one
    have hδ_le1 : δ ≤ 1 := min_le_right _ _
    have hδ_le3 : δ ≤ δ₃ := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_sq : α ^ 2 * D ^ 2 * δ ^ 2 ≤ (D - 1) / 2 := by
      have hsq3 : δ₃ ^ 2 = (D - 1) / (2 * α ^ 2 * D ^ 2) := Real.sq_sqrt hrad_pos.le
      have hle : δ ^ 2 ≤ δ₃ ^ 2 := by nlinarith only [hδ_pos, hδ_le3]
      have hmul : α ^ 2 * D ^ 2 * ((D - 1) / (2 * α ^ 2 * D ^ 2)) = (D - 1) / 2 := by
        field_simp [hα_pos.ne', hD_pos.ne']
      nlinarith only [hle, hsq3, hmul, show (0 : ℝ) < α ^ 2 * D ^ 2 by positivity]
    refine ⟨δ, hδ_pos, hδ_le1, hδ_sq, ?_, ?_⟩
    · intro q hqS hqnu
      have hqmem : q ∈ S_nonu := Finset.mem_filter.2 ⟨hqS, hqnu⟩
      have hne : S_nonu.Nonempty := ⟨q, hqmem⟩
      have hle : δ₁ ≤ (dist p q - 1) / (2 * K) := by
        dsimp [δ₁]; simp only [hne, ↓reduceDIte]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hqmem)
      have hδ_le1' : δ ≤ δ₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)
      have h1 : 2 * K * δ ≤ dist p q - 1 := by
        have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)).1 (hδ_le1'.trans hle)
        linarith
      nlinarith only [h1, hK_pos, hδ_pos]
    · intro q hqS hqnc
      have hqmem : q ∈ S_nonc := Finset.mem_filter.2 ⟨hqS, hqnc⟩
      have hne : S_nonc.Nonempty := ⟨q, hqmem⟩
      have hle : δ₂ ≤ (D - dist p q) / (2 * K) := by
        dsimp [δ₂]; simp only [hne, ↓reduceDIte]; exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hqmem)
      have hδ_le2' : δ ≤ δ₂ := ((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_right _ _)
      have h1 : 2 * K * δ ≤ D - dist p q := by
        have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)).1 (hδ_le2'.trans hle)
        linarith
      nlinarith only [h1, hK_pos, hδ_pos]
  obtain ⟨δ, hδ_pos, hδ_le1, hδ_sq, hδ_u, hδ_c⟩ := hex_δ
  have hdist_ge1 : ∀ t ∈ Set.Ioo 0 δ, ∀ q ∈ S, 1 ≤ dist (pt t) q := by
    intro t ht q hqS
    by_cases hqu : q ∈ unitNeighbors A p
    · rw [hu_sub q hqu]
      have hex := hstrut_exact t
      have hpos1 : 0 < (D - 1) / (2 * D) := div_pos (by linarith) (by positivity)
      have hge1 : 1 ≤ dist (pt t) q_s ^ 2 := by
        have h1 : 0 ≤ ((D - 1) / (2 * D)) * t ^ 2 := by positivity
        have h2 : 0 ≤ α ^ 2 * D ^ 2 * t ^ 4 := by positivity
        linarith only [hex, h1, h2]
      nlinarith only [hge1, dist_nonneg (x := pt t) (y := q_s)]
    · have hlt := hδ_u q hqS hqu
      have htri : dist p q ≤ dist p (pt t) + dist (pt t) q := dist_triangle p (pt t) q
      have hmove : dist p (pt t) = ‖v t‖ := by
        dsimp [pt]; rw [dist_eq_norm, show p - (p + v t) = -(v t) by abel, norm_neg]
      have hvn := hv_norm_le t ht.1 (le_trans ht.2.le hδ_le1)
      have hK_pos : 0 < 1 + α * D := by positivity
      nlinarith only [htri, hmove, hvn, hlt, ht.2, hK_pos]
  have hdist_leD : ∀ t ∈ Set.Ioo 0 δ, ∀ q ∈ S, dist (pt t) q ≤ D := by
    intro t ht q hqS
    by_cases hqc' : q ∈ diamPartners A p
    · rw [hc_sub q hqc']
      have hex := hcable_exact t
      have ht2 : t ^ 2 < δ ^ 2 := by nlinarith only [ht.1, ht.2]
      have hle_sq : dist (pt t) q_c ^ 2 ≤ D ^ 2 := by
        have h1 : α ^ 2 * D ^ 2 * t ^ 2 ≤ (D - 1) / 2 := by
          nlinarith only [ht2, hδ_sq, show (0 : ℝ) < α ^ 2 * D ^ 2 by positivity]
        have h2 : α ^ 2 * D ^ 2 * t ^ 4 ≤ ((D - 1) / 2) * t ^ 2 := by
          have : α ^ 2 * D ^ 2 * t ^ 4 = (α ^ 2 * D ^ 2 * t ^ 2) * t ^ 2 := by ring
          rw [this]; nlinarith only [h1, sq_nonneg t]
        linarith only [hex, h2]
      nlinarith only [hle_sq, dist_nonneg (x := pt t) (y := q_c), hD_pos]
    · have hlt := hδ_c q hqS hqc'
      have htri : dist (pt t) q ≤ dist (pt t) p + dist p q := dist_triangle (pt t) p q
      have hmove : dist (pt t) p = ‖v t‖ := by
        dsimp [pt]; rw [dist_eq_norm, add_sub_cancel_left]
      have hvn := hv_norm_le t ht.1 (le_trans ht.2.le hδ_le1)
      have hK_pos : 0 < 1 + α * D := by positivity
      nlinarith only [htri, hmove, hvn, hlt, ht.2, hK_pos]
  have hS_card : S.card = n - 1 := by rw [Finset.card_erase_of_mem hpA, hA.1.1]
  have hopt : ∀ t ∈ Set.Ioo 0 δ, IsMinimiser n (F t) := by
    intro t ht
    have hnotMem : pt t ∉ S := fun hmem => by
      have h1 := hdist_ge1 t ht (pt t) hmem; rw [dist_self] at h1; linarith
    have hcard : (F t).card = n := by
      dsimp [F]; rw [Finset.card_insert_of_notMem hnotMem, hS_card]; omega
    have hsep : IsSeparated' 1 ((F t) : Set Plane) := by
      rw [isSeparated'_one_iff_dist]
      intro x hx y hy hxy
      simp only [F, Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
      · exact (hxy rfl).elim
      · exact hdist_ge1 t ht y hyS
      · rw [dist_comm]; exact hdist_ge1 t ht x hxS
      · exact hsepA (Finset.mem_of_mem_erase hxS) (Finset.mem_of_mem_erase hyS) hxy
    have hdiam_le : Metric.diam ((F t) : Set Plane) ≤ D := by
      refine Metric.diam_le_of_forall_dist_le hD_pos.le fun x hx y hy => ?_
      simp only [F, Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hxS <;> rcases hy with rfl | hyS
      · rw [dist_self]; exact hD_pos.le
      · exact hdist_leD t ht y hyS
      · rw [dist_comm]; exact hdist_leD t ht x hxS
      · exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
          (Finset.mem_of_mem_erase hxS) (Finset.mem_of_mem_erase hyS)
    exact ⟨⟨hcard, hsep⟩, fun B hB => hdiam_le.trans (hA.2 hB)⟩
  -- `sqSum (F t)` is a degree-4 polynomial with strictly positive leading coefficient `2 (n - 1) α² D²`.
  set c₀ : ℝ := sqSum S + 2 * ∑ q ∈ S, dist p q ^ 2
  set c₁ : ℝ := 4 * ∑ q ∈ S, inner ℝ (p - q) u
  set c₂ : ℝ := 2 * (S.card : ℝ) - 4 * α * ∑ q ∈ S, inner ℝ (p - q) (p - q_c)
  set c₄ : ℝ := 2 * (S.card : ℝ) * α ^ 2 * D ^ 2
  have hc₄_pos : 0 < c₄ := by
    have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
      have : 0 < S.card := by omega
      exact_mod_cast this
    positivity
  have hsq_eq : ∀ t ∈ Set.Ioo 0 δ, sqSum (F t) = c₀ + c₁ * t + c₂ * t ^ 2 + c₄ * t ^ 4 := by
    intro t ht
    have hnotMem : pt t ∉ S := fun hmem => by
      have h1 := hdist_ge1 t ht (pt t) hmem; rw [dist_self] at h1; linarith
    dsimp [F]; rw [sqSum_insert hnotMem]
    have hterm : ∀ q ∈ S, dist (pt t) q ^ 2 =
        dist p q ^ 2 + 2 * t * inner ℝ (p - q) u +
        (1 - 2 * α * inner ℝ (p - q) (p - q_c)) * t ^ 2 + α ^ 2 * D ^ 2 * t ^ 4 := by
      intro q _
      have hsub : pt t - q = (p - q) + v t := by dsimp [pt]; abel
      rw [dist_eq_norm, dist_eq_norm, hsub, norm_add_sq_real, hv_norm_sq]
      have hdot : inner ℝ (p - q) (v t) =
          t * inner ℝ (p - q) u - α * t ^ 2 * inner ℝ (p - q) (p - q_c) := by
        dsimp [v]; rw [inner_sub_right, inner_smul_right, inner_smul_right]
      rw [hdot]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      Finset.sum_const, nsmul_eq_mul]
    dsimp [c₀, c₁, c₂, c₄]; ring
  obtain ⟨δ', hδ'_pos, hδ'_le, hinj_poly⟩ := exists_injOn_quartic (c₀ := c₀) (c₁ := c₁) (c₂ := c₂) hc₄_pos hδ_pos
  refine h_eq_top_of_release hδ'_pos F (fun t ht => hopt t ⟨ht.1, lt_of_lt_of_le ht.2 hδ'_le⟩) ?_
  intro t₁ ht₁ t₂ ht₂ heq
  dsimp only at heq
  rw [hsq_eq t₁ ⟨ht₁.1, lt_of_lt_of_le ht₁.2 hδ'_le⟩,
      hsq_eq t₂ ⟨ht₂.1, lt_of_lt_of_le ht₂.2 hδ'_le⟩] at heq
  exact hinj_poly ht₁ ht₂ heq

/-- **Universal Active-Degree `≥ 3` Theorem (`∀ n ≥ 4`):**
Whenever `Erdos103.h n < ⊤`, EVERY vertex `p ∈ A` (frontier AND interior!) of every `n`-point
diameter minimiser `A` has combined unit-strut + diametral-cable degree at least `3`:
`3 ≤ (unitNeighbors A p).card + (diamPartners A p).card`. -/
theorem three_le_active_deg_of_h_lt_top {n : ℕ} (hn : 4 ≤ n) (hfin : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hpA : p ∈ A) :
    3 ≤ (unitNeighbors A p).card + (diamPartners A p).card := by
  classical
  set U := unitNeighbors A p
  set C := diamPartners A p
  set D := Metric.diam (A : Set Plane)
  have hD_ge_rt2 : Real.sqrt 2 ≤ D := by
    obtain ⟨B, hBA, hB4⟩ := Finset.exists_subset_card_eq (by rw [hA.1.1]; exact hn : 4 ≤ A.card)
    rw [← minDiam_four]
    exact (minDiam_le_of_mem ⟨hB4, hA.1.2.mono (Finset.coe_subset.2 hBA)⟩).trans
      (Metric.diam_mono (Finset.coe_subset.2 hBA) A.finite_toSet.isBounded)
  have hD_gt1 : 1 < D := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hrt2 : (1 : ℝ) < Real.sqrt 2 := by nlinarith only [h2, Real.sqrt_nonneg 2]
    linarith
  have hD_pos : 0 < D := by linarith
  by_contra hlt
  have hle2 : U.card + C.card ≤ 2 := by omega
  -- Case split on `C.card ∈ {0, 1, 2}`.
  have hC_cases : C.card = 0 ∨ C.card = 1 ∨ C.card = 2 := by omega
  rcases hC_cases with hC0 | hC1 | hC2
  · -- `C.card = 0`: `U.card ≤ 2`, find closed half-plane escape for `U` (vacuously strict on `C = ∅`).
    have hC_empty : C = ∅ := Finset.card_eq_zero.1 hC0
    have hU_le2 : U.card ≤ 2 := by omega
    -- Reuse the exact closed-halfplane helper from `Caging` directly inline.
    have hex_w : ∃ w : Plane, w ≠ 0 ∧ ∀ q ∈ U, 0 ≤ inner ℝ (p - q) w := by
      have hU_cases : U.card = 0 ∨ U.card = 1 ∨ U.card = 2 := by omega
      rcases hU_cases with h0 | h1 | h2
      · refine ⟨!₂[1, 0], fun h => by have := congrArg (fun v : Plane => v 0) h; simp at this, ?_⟩
        rw [Finset.card_eq_zero.1 h0]; intro q hq; exact (Finset.notMem_empty q hq).elim
      · obtain ⟨q₁, hq1⟩ := Finset.card_eq_one.1 h1
        have hq1m : q₁ ∈ U := by rw [hq1]; simp
        have hne : p - q₁ ≠ 0 := by
          intro h0; have hd := (mem_unitNeighbors.1 hq1m).2.2
          rw [dist_eq_norm, h0, norm_zero] at hd; linarith
        refine ⟨p - q₁, hne, fun q hq => ?_⟩
        rw [hq1, Finset.mem_singleton] at hq; subst hq
        rw [real_inner_self_eq_norm_sq]; positivity
      · obtain ⟨q₁, q₂, hq12, hUeq⟩ := Finset.card_eq_two.1 h2
        set v₁ : Plane := p - q₁
        set v₂ : Plane := p - q₂
        have hv₁_n : ‖v₁‖ = 1 := by
          rw [← dist_eq_norm]; exact (mem_unitNeighbors.1 (show q₁ ∈ U by rw [hUeq]; simp)).2.2
        have hv₂_n : ‖v₂‖ = 1 := by
          rw [← dist_eq_norm]; exact (mem_unitNeighbors.1 (show q₂ ∈ U by rw [hUeq]; simp)).2.2
        by_cases hsum : v₁ + v₂ ≠ 0
        · refine ⟨v₁ + v₂, hsum, fun q hq => ?_⟩
          rw [hUeq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          have hcs : |inner ℝ v₁ v₂| ≤ 1 := by
            have := abs_real_inner_le_norm v₁ v₂; rwa [hv₁_n, hv₂_n, mul_one] at this
          have hlb : -1 ≤ inner ℝ v₁ v₂ := (abs_le.1 hcs).1
          rcases hq with rfl | rfl
          · change 0 ≤ inner ℝ v₁ (v₁ + v₂)
            rw [inner_add_right, real_inner_self_eq_norm_sq, hv₁_n]; linarith
          · change 0 ≤ inner ℝ v₂ (v₁ + v₂)
            rw [inner_add_right, real_inner_comm, real_inner_self_eq_norm_sq, hv₂_n]; linarith
        · push Not at hsum
          set w : Plane := !₂[-v₁ 1, v₁ 0]
          have hw_ne : w ≠ 0 := by
            intro h0
            have h1w : v₁ 0 = 0 := by have := congrArg (fun x : Plane => x 1) h0; simpa [w] using this
            have h2w : v₁ 1 = 0 := by have := congrArg (fun x : Plane => x 0) h0; simp [w] at this; linarith
            have hv0 : v₁ = 0 := BezdekFodor8.plane_ext h1w h2w
            rw [hv0, norm_zero] at hv₁_n; linarith
          have hdot1 : inner ℝ v₁ w = 0 := by
            rw [BezdekFodor8.inner_plane_eq]; simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
          have hv2_eq : v₂ = -v₁ := eq_neg_of_add_eq_zero_right hsum
          refine ⟨w, hw_ne, fun q hq => ?_⟩
          rw [hUeq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl
          · change 0 ≤ inner ℝ v₁ w; linarith
          · change 0 ≤ inner ℝ v₂ w; rw [hv2_eq, inner_neg_left, hdot1, neg_zero]
    obtain ⟨w, hw, hesc⟩ := hex_w
    have htop := h_eq_top_of_strut_cable_cone_escape (by omega) hA hpA hw hesc
      (fun q hq => by change q ∈ C at hq; rw [hC_empty] at hq; exact (Finset.notMem_empty q hq).elim)
    exact (ne_of_lt hfin) htop
  · -- `C.card = 1`: `U.card = 0` or `U.card = 1`.
    obtain ⟨q_c, hCeq⟩ := Finset.card_eq_one.1 hC1
    have hqc : q_c ∈ C := by rw [hCeq]; simp
    have hqp_norm : ‖q_c - p‖ = D := by
      rw [← dist_eq_norm, dist_comm]; exact (mem_diamPartners.1 hqc).2.2
    have hqp_ne : q_c - p ≠ 0 := fun h0 => by rw [h0, norm_zero] at hqp_norm; linarith
    have hU01 : U.card = 0 ∨ U.card = 1 := by omega
    rcases hU01 with hU0 | hU1
    · -- `U = ∅`, `C = {q_c}`: escape along `w = q_c - p`.
      have hU_empty : U = ∅ := Finset.card_eq_zero.1 hU0
      have htop := h_eq_top_of_strut_cable_cone_escape (by omega) hA hpA hqp_ne
        (fun q hq => by change q ∈ U at hq; rw [hU_empty] at hq; exact (Finset.notMem_empty q hq).elim)
        (fun q hq => by
          change q ∈ C at hq; rw [hCeq, Finset.mem_singleton] at hq; subst hq
          rw [real_inner_self_eq_norm_sq, hqp_norm]; positivity)
      exact (ne_of_lt hfin) htop
    · -- `U = {q_s}`, `C = {q_c}`: linear escape unless anti-parallel (`q_s` on `[p, q_c]`),
      -- in which case pure-polynomial quadratic-arc escape kills it!
      obtain ⟨q_s, hUeq⟩ := Finset.card_eq_one.1 hU1
      have hqs : q_s ∈ U := by rw [hUeq]; simp
      have hps_norm : ‖p - q_s‖ = 1 := by rw [← dist_eq_norm]; exact (mem_unitNeighbors.1 hqs).2.2
      set s : Plane := p - q_s
      set c : Plane := q_c - p
      have hsc_le : -D ≤ inner ℝ s c := by
        have hcs := abs_real_inner_le_norm s c
        rw [hps_norm, hqp_norm, one_mul] at hcs
        exact (abs_le.1 hcs).1
      by_cases hge0 : 0 ≤ inner ℝ s c
      · -- `c` already works as a linear cone-escape direction!
        have htop := h_eq_top_of_strut_cable_cone_escape (by omega) hA hpA hqp_ne
          (fun q hq => by change q ∈ U at hq; rw [hUeq, Finset.mem_singleton] at hq; subst hq; exact hge0)
          (fun q hq => by
            change q ∈ C at hq; rw [hCeq, Finset.mem_singleton] at hq; subst hq
            rw [real_inner_self_eq_norm_sq, hqp_norm]; positivity)
        exact (ne_of_lt hfin) htop
      · push Not at hge0
        by_cases hstrict : -D < inner ℝ s c
        · -- Project `c` orthogonal to `s`: `w := c - ⟪s, c⟫ • s` has `⟪s, w⟫ = 0` and `⟪c, w⟫ = D² - ⟪s, c⟫² > 0`.
          set w : Plane := c - (inner ℝ s c) • s
          have hsw : inner ℝ s w = 0 := by
            dsimp [w]; rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hps_norm]; ring
          have hcw : 0 < inner ℝ c w := by
            dsimp [w]
            rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hqp_norm, real_inner_comm s c]
            nlinarith only [hstrict, hge0, hD_pos]
          have hw_ne : w ≠ 0 := fun h0 => by rw [h0, inner_zero_right] at hcw; linarith
          have htop := h_eq_top_of_strut_cable_cone_escape (by omega) hA hpA hw_ne
            (fun q hq => by change q ∈ U at hq; rw [hUeq, Finset.mem_singleton] at hq; subst hq; change 0 ≤ inner ℝ s w; linarith)
            (fun q hq => by change q ∈ C at hq; rw [hCeq, Finset.mem_singleton] at hq; subst hq; exact hcw)
          exact (ne_of_lt hfin) htop
        · -- Equality `⟪s, c⟫ = -D`: exact collinearity `p - q_s = (1 / D) • (p - q_c)`!
          have heq_dot : inner ℝ s c = -D := le_antisymm (le_of_not_gt hstrict) hsc_le
          have hcol : p - q_s = (1 / D) • (p - q_c) := by
            have hnorm0 : ‖s + (1 / D) • c‖ ^ 2 = 0 := by
              rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hD_pos),
                hps_norm, hqp_norm, inner_smul_right, heq_dot]
              field_simp [hD_pos.ne']; ring
            have h0 : s + (1 / D) • c = 0 := norm_eq_zero.1 (by nlinarith only [hnorm0, norm_nonneg (s + (1 / D) • c)])
            have h1 : s = -((1 / D) • c) := eq_neg_of_add_eq_zero_left h0
            change s = (1 / D) • (p - q_c)
            rw [h1, ← smul_neg]; congr 1; dsimp [c]; abel
          have htop := h_eq_top_of_quadratic_arc_escape hn hA hpA hqs hqc
            (fun q hq => by change q ∈ U at hq; rw [hUeq, Finset.mem_singleton] at hq; exact hq)
            (fun q hq => by change q ∈ C at hq; rw [hCeq, Finset.mem_singleton] at hq; exact hq)
            hcol
          exact (ne_of_lt hfin) htop
  · -- `C.card = 2`, `U.card = 0`: inward bisector `w = (q₁ - p) + (q₂ - p)` has `⟪qᵢ - p, w⟫ ≥ (3/2) D² > 0`!
    have hU_empty : U = ∅ := Finset.card_eq_zero.1 (by omega)
    obtain ⟨q₁, q₂, hq12, hCeq⟩ := Finset.card_eq_two.1 hC2
    have hq1m : q₁ ∈ C := by rw [hCeq]; simp
    have hq2m : q₂ ∈ C := by rw [hCeq]; simp
    have hd1 : ‖q₁ - p‖ = D := by rw [← dist_eq_norm, dist_comm]; exact (mem_diamPartners.1 hq1m).2.2
    have hd2 : ‖q₂ - p‖ = D := by rw [← dist_eq_norm, dist_comm]; exact (mem_diamPartners.1 hq2m).2.2
    have hd12 : ‖(q₁ - p) - (q₂ - p)‖ ≤ D := by
      rw [show (q₁ - p) - (q₂ - p) = q₁ - q₂ by abel, ← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
        (mem_diamPartners.1 hq1m).1 (mem_diamPartners.1 hq2m).1
    have hdot_ge : D ^ 2 / 2 ≤ inner ℝ (q₁ - p) (q₂ - p) := by
      have hsq := norm_sub_sq_real (q₁ - p) (q₂ - p)
      rw [hd1, hd2] at hsq
      have hle : ‖(q₁ - p) - (q₂ - p)‖ ^ 2 ≤ D ^ 2 := by
        nlinarith only [hd12, norm_nonneg ((q₁ - p) - (q₂ - p)), hD_pos]
      linarith
    set w : Plane := (q₁ - p) + (q₂ - p)
    have h1w : 0 < inner ℝ (q₁ - p) w := by
      dsimp [w]; rw [inner_add_right, real_inner_self_eq_norm_sq, hd1]; nlinarith only [hdot_ge, hD_pos]
    have h2w : 0 < inner ℝ (q₂ - p) w := by
      dsimp [w]; rw [inner_add_right, real_inner_comm, real_inner_self_eq_norm_sq, hd2]
      nlinarith only [hdot_ge, hD_pos]
    have hw_ne : w ≠ 0 := fun h0 => by rw [h0, inner_zero_right] at h1w; linarith
    have htop := h_eq_top_of_strut_cable_cone_escape (by omega) hA hpA hw_ne
      (fun q hq => by change q ∈ U at hq; rw [hU_empty] at hq; exact (Finset.notMem_empty q hq).elim)
      (fun q hq => by
        change q ∈ C at hq; rw [hCeq] at hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact h1w
        · exact h2w)
    exact (ne_of_lt hfin) htop

/-- Contrapositive release criterion (`∀ n ≥ 4`): if ANY vertex `p ∈ A` (frontier or interior)
of an `n`-minimiser satisfies `unitNeighbors.card + diamPartners.card ≤ 2`, then `h n = ⊤`. -/
theorem h_eq_top_of_active_deg_le_two {n : ℕ} (hn : 4 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hpA : p ∈ A)
    (hdeg : (unitNeighbors A p).card + (diamPartners A p).card ≤ 2) :
    h n = ⊤ := by
  by_contra hne
  have hge3 := three_le_active_deg_of_h_lt_top hn (lt_top_iff_ne_top.2 hne) hA hpA
  omega

/-- Global active-degree sum bound (`∀ n ≥ 4`): whenever `h n < ⊤`,
`3 * n ≤ ∑ p ∈ A, ((unitNeighbors A p).card + (diamPartners A p).card)`. -/
theorem three_mul_card_le_sum_active_deg {n : ℕ} (hn : 4 ≤ n) (hfin : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    3 * n ≤ ∑ p ∈ A, ((unitNeighbors A p).card + (diamPartners A p).card) := by
  calc 3 * n = 3 * A.card := by rw [hA.1.1]
    _ = ∑ _p ∈ A, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ p ∈ A, ((unitNeighbors A p).card + (diamPartners A p).card) :=
        Finset.sum_le_sum fun p hp => three_le_active_deg_of_h_lt_top hn hfin hA hp

/-! ### 4. Frontier Extremality (`A ∩ frontier (conv A) = extremePts A` when `h n < ⊤`) -/

/-- Any point `p ∈ A` that possesses a diametral partner `q ∈ A` (`dist p q = diam A > 0`) must be
an extreme point of `conv A` (no strictly interior edge point can attain maximum distance to `q`). -/
theorem mem_extremePts_of_diamPartner_nonempty {A : Finset Plane} {p q : Plane}
    (hpA : p ∈ A) (hqA : q ∈ A) (hpq : dist p q = Metric.diam (A : Set Plane)) :
    p ∈ BezdekFodor8.extremePts A := by
  classical
  simp only [BezdekFodor8.extremePts, Finset.mem_filter]
  refine ⟨hpA, fun hmem => ?_⟩
  obtain ⟨lam, hlam0, hlam1, hlamp⟩ := BezdekFodor8.mem_convexHull_finset_iff.1 hmem
  set S : Finset Plane := A.erase p
  set D : ℝ := Metric.diam (A : Set Plane)
  -- Since `p ∉ S`, at least two distinct vertices `x₁ ≠ x₂ ∈ S` have strictly positive weights.
  have hex_two : ∃ x₁ ∈ S, ∃ x₂ ∈ S, x₁ ≠ x₂ ∧ 0 < lam x₁ ∧ 0 < lam x₂ := by
    have hex1 : ∃ x₁ ∈ S, 0 < lam x₁ := by
      by_contra hall; push Not at hall
      have h0 : ∑ x ∈ S, lam x = 0 := Finset.sum_eq_zero fun x hx => le_antisymm (hall x hx) (hlam0 x hx)
      linarith
    obtain ⟨x₁, hx1S, hx1l⟩ := hex1
    by_contra hall; push Not at hall
    have hother0 : ∀ x ∈ S, x ≠ x₁ → lam x = 0 := fun x hx hne =>
      le_antisymm (hall x₁ hx1S x hx hne.symm hx1l) (hlam0 x hx)
    have hlam_x1 : lam x₁ = 1 := by
      have h1 : ∑ x ∈ S, lam x = lam x₁ := by
        rw [Finset.sum_eq_single x₁ (fun x hx hne => hother0 x hx hne) (fun h => (h hx1S).elim)]
      linarith
    have hp_eq : p = x₁ := by
      rw [← hlamp, Finset.sum_eq_single x₁
        (fun x hx hne => by rw [hother0 x hx hne, zero_smul])
        (fun h => (h hx1S).elim), hlam_x1, one_smul]
    exact (Finset.mem_erase.1 hx1S).1 hp_eq.symm
  obtain ⟨x₁, hx1S, x₂, hx2S, hx12, hl1, hl2⟩ := hex_two
  -- Variance identity: `‖∑ lam x • (x - q)‖² = ∑ lam x ‖x - q‖² - (1/2) ∑∑ lam x lam y ‖x - y‖²`.
  have hshift : p - q = ∑ x ∈ S, lam x • (x - q) := by
    simp only [smul_sub, Finset.sum_sub_distrib, hlamp, ← Finset.sum_smul, hlam1, one_smul]
  have hvar : 2 * ‖p - q‖ ^ 2 + ∑ x ∈ S, ∑ y ∈ S, lam x * lam y * dist x y ^ 2 =
      2 * ∑ x ∈ S, lam x * dist x q ^ 2 := by
    have hpair : ∀ x y : Plane, dist x y ^ 2 = ‖x - q‖ ^ 2 + ‖y - q‖ ^ 2 - 2 * inner ℝ (x - q) (y - q) := by
      intro x y
      rw [dist_eq_norm, show x - y = (x - q) - (y - q) by abel, norm_sub_sq_real]; ring
    have h1 : ∑ x ∈ S, ∑ y ∈ S, lam x * lam y * dist x y ^ 2 =
        2 * (∑ x ∈ S, lam x * ‖x - q‖ ^ 2) - 2 * ‖∑ x ∈ S, lam x • (x - q)‖ ^ 2 := by
      have hterm : ∀ x ∈ S, ∀ y ∈ S, lam x * lam y * dist x y ^ 2 =
          lam x * lam y * ‖x - q‖ ^ 2 + lam x * lam y * ‖y - q‖ ^ 2 -
          2 * inner ℝ (lam x • (x - q)) (lam y • (y - q)) := fun x _ y _ => by
        rw [hpair x y, real_inner_smul_left, real_inner_smul_right]; ring
      have hrew : ∑ x ∈ S, ∑ y ∈ S, lam x * lam y * dist x y ^ 2 =
          (∑ x ∈ S, ∑ y ∈ S, lam x * lam y * ‖x - q‖ ^ 2) +
          (∑ x ∈ S, ∑ y ∈ S, lam x * lam y * ‖y - q‖ ^ 2) -
          2 * ∑ x ∈ S, ∑ y ∈ S, inner ℝ (lam x • (x - q)) (lam y • (y - q)) := by
        calc ∑ x ∈ S, ∑ y ∈ S, lam x * lam y * dist x y ^ 2
            = ∑ x ∈ S, ∑ y ∈ S, (lam x * lam y * ‖x - q‖ ^ 2 + lam x * lam y * ‖y - q‖ ^ 2 -
                2 * inner ℝ (lam x • (x - q)) (lam y • (y - q))) :=
              Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hterm x hx y hy
          _ = _ := by
              simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hA1 : ∑ x ∈ S, ∑ y ∈ S, lam x * lam y * ‖x - q‖ ^ 2 = ∑ x ∈ S, lam x * ‖x - q‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        have h : ∀ y ∈ S, lam x * lam y * ‖x - q‖ ^ 2 = lam y * (lam x * ‖x - q‖ ^ 2) := fun _ _ => by ring
        rw [Finset.sum_congr rfl h, ← Finset.sum_mul, hlam1, one_mul]
      have hA2 : ∑ x ∈ S, ∑ y ∈ S, lam x * lam y * ‖y - q‖ ^ 2 = ∑ y ∈ S, lam y * ‖y - q‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        have h : ∀ x ∈ S, lam x * lam y * ‖y - q‖ ^ 2 = lam x * (lam y * ‖y - q‖ ^ 2) := fun _ _ => by ring
        rw [Finset.sum_congr rfl h, ← Finset.sum_mul, hlam1, one_mul]
      have hA3 : ∑ x ∈ S, ∑ y ∈ S, inner ℝ (lam x • (x - q)) (lam y • (y - q)) =
          ‖∑ x ∈ S, lam x • (x - q)‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, sum_inner]
        refine Finset.sum_congr rfl fun x _ => (inner_sum _ _ _).symm
      rw [hrew, hA1, hA2, hA3]; ring
    rw [hshift, h1]
    have hdn : ∀ x ∈ S, lam x * dist x q ^ 2 = lam x * ‖x - q‖ ^ 2 := fun x _ => by rw [dist_eq_norm]
    rw [Finset.sum_congr rfl hdn]; ring
  have hsum_pos : 0 < ∑ x ∈ S, ∑ y ∈ S, lam x * lam y * dist x y ^ 2 := by
    have hnn : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ lam x * lam y * dist x y ^ 2 := fun x hx y hy =>
      mul_nonneg (mul_nonneg (hlam0 x hx) (hlam0 y hy)) (sq_nonneg _)
    have hterm_pos : 0 < lam x₁ * lam x₂ * dist x₁ x₂ ^ 2 := by
      have hd : 0 < dist x₁ x₂ := dist_pos.2 hx12
      positivity
    have hinner_le : lam x₁ * lam x₂ * dist x₁ x₂ ^ 2 ≤ ∑ y ∈ S, lam x₁ * lam y * dist x₁ y ^ 2 :=
      Finset.single_le_sum (fun y hy => hnn x₁ hx1S y hy) hx2S
    have houter_le : (∑ y ∈ S, lam x₁ * lam y * dist x₁ y ^ 2) ≤
        ∑ x ∈ S, ∑ y ∈ S, lam x * lam y * dist x y ^ 2 :=
      Finset.single_le_sum (fun x hx => Finset.sum_nonneg fun y hy => hnn x hx y hy) hx1S
    linarith
  have hrhs_le : ∑ x ∈ S, lam x * dist x q ^ 2 ≤ D ^ 2 := by
    calc ∑ x ∈ S, lam x * dist x q ^ 2
        ≤ ∑ x ∈ S, lam x * D ^ 2 := Finset.sum_le_sum fun x hx => by
          have hd := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (Finset.mem_of_mem_erase hx) hqA
          have hsq : dist x q ^ 2 ≤ D ^ 2 := by nlinarith only [hd, dist_nonneg (x := x) (y := q), Metric.diam_nonneg (s := (A : Set Plane))]
          exact mul_le_mul_of_nonneg_left hsq (hlam0 x hx)
      _ = (∑ x ∈ S, lam x) * D ^ 2 := by rw [← Finset.sum_mul]
      _ = D ^ 2 := by rw [hlam1, one_mul]
  have hpq_sq : ‖p - q‖ ^ 2 = D ^ 2 := by rw [← dist_eq_norm, hpq]
  linarith

/-- **Frontier Extremality Theorem (`∀ n ≥ 4`):**
Whenever `Erdos103.h n < ⊤`, every boundary point of an `n`-minimiser `A` on
`frontier (convexHull ℝ A)` is an extreme point of `conv A` (no collinear boundary points exist). -/
theorem frontier_eq_extremePts_of_h_lt_top {n : ℕ} (hn : 4 ≤ n) (hfin : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    A.filter (fun p => p ∈ frontier (convexHull ℝ (A : Set Plane))) =
      BezdekFodor8.extremePts A := by
  classical
  ext p
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hpA, hpfr⟩
    have hncol := not_collinear_of_isMinimiser hn hA
    obtain ⟨q, hqA, hpq⟩ := exists_diam_partner_of_frontier (by omega) hfin hA hncol hpA hpfr
    exact mem_extremePts_of_diamPartner_nonempty hpA hqA hpq
  · intro hpE
    have hpA : p ∈ A := BezdekFodor8.extremePts_subset A hpE
    refine ⟨hpA, ?_⟩
    -- Every extreme point of `A` lies on `frontier (convexHull ℝ A)`.
    by_contra hnotfr
    have hpint : p ∈ interior (convexHull ℝ (A : Set Plane)) :=
      (mem_interior_convexHull_iff_not_mem_frontier hpA).2 hnotfr
    -- Pick a tiny `r > 0` with `Metric.ball p r ⊆ convexHull ℝ A`; then `p` is the midpoint of
    -- two points in `convexHull ℝ A`, contradicting `p ∉ convexHull ℝ (A.erase p)`!
    -- Even simpler: if `p ∈ interior (conv A)`, then `p ∈ conv (A.erase p)` because `conv A`
    -- is `conv (extremePts A)` andWait: for any `p ∈ int(conv A)`, `p` cannot be an extreme point
    -- of `conv A`: choose `e ≠ 0` so `p ± e ∈ conv A`; express both as convex combinations of `A`,
    -- average them, and subtract off the `< 1` weight of `p`!
    obtain ⟨r, hr_pos, hr_sub0⟩ := Metric.isOpen_iff.1 isOpen_interior p hpint
    have hr_sub : Metric.ball p r ⊆ convexHull ℝ (A : Set Plane) := hr_sub0.trans interior_subset
    set e : Plane := !₂[r / 2, 0]
    have he_norm : ‖e‖ = r / 2 := by
      have hsq : ‖e‖ ^ 2 = (r / 2) ^ 2 := by
        rw [BezdekFodor8.norm_sq_plane]; simp [e]
      nlinarith only [hsq, norm_nonneg e, hr_pos]
    have hp_plus : p + e ∈ convexHull ℝ (A : Set Plane) := hr_sub (by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, he_norm]; linarith)
    have hp_minus : p - e ∈ convexHull ℝ (A : Set Plane) := hr_sub (by
      rw [Metric.mem_ball, dist_eq_norm, show p - e - p = -e by abel, norm_neg, he_norm]; linarith)
    obtain ⟨a, ha0, ha1, hap⟩ := BezdekFodor8.mem_convexHull_finset_iff.1 hp_plus
    obtain ⟨b, hb0, hb1, hbm⟩ := BezdekFodor8.mem_convexHull_finset_iff.1 hp_minus
    -- Note `a p < 1` because `a p = 1` would force `p + e = p`, contradicting `e ≠ 0`!
    have hap_lt1 : a p < 1 := by
      refine lt_of_le_of_ne ?_ ?_
      · calc a p ≤ ∑ x ∈ A, a x := Finset.single_le_sum (fun x hx => ha0 x hx) hpA
          _ = 1 := ha1
      · intro hap1
        have hzero : ∀ x ∈ A, x ≠ p → a x = 0 := fun x hx hne => by
          have hsum_er : ∑ y ∈ A.erase p, a y = 0 := by
            have := Finset.add_sum_erase A a hpA; linarith
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun y hy => ha0 y (Finset.mem_of_mem_erase hy))).1
            hsum_er x (Finset.mem_erase.2 ⟨hne, hx⟩)
        have hpeq : p + e = p := by
          rw [← hap, Finset.sum_eq_single p (fun x hx hne => by rw [hzero x hx hne, zero_smul])
            (fun h => (h hpA).elim), hap1, one_smul]
        have he0 : e = 0 := by have := sub_eq_zero.2 hpeq; simpa using this
        rw [he0, norm_zero] at he_norm; linarith
    have hbp_le1 : b p ≤ 1 := by
      calc b p ≤ ∑ x ∈ A, b x := Finset.single_le_sum (fun x hx => hb0 x hx) hpA
        _ = 1 := hb1
    set c : Plane → ℝ := fun x => (a x + b x) / 2
    have hc_lt1 : c p < 1 := by dsimp [c]; linarith
    have hdenom : 0 < 1 - c p := by linarith
    have hcp_sum : ∑ x ∈ A, c x • x = p := by
      have havg : (1 / 2 : ℝ) • (p + e) + (1 / 2 : ℝ) • (p - e) = p := by
        rw [smul_add, smul_sub]; module
      rw [← havg, ← hap, ← hbm, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp [c]; rw [smul_smul, smul_smul, ← add_smul]; congr 1; ring
    have hmem_erase : p ∈ convexHull ℝ ((A.erase p) : Set Plane) := by
      rw [BezdekFodor8.mem_convexHull_finset_iff]
      refine ⟨fun x => c x / (1 - c p), ?_, ?_, ?_⟩
      · intro x hx
        exact div_nonneg (by dsimp [c]; linarith [ha0 x (Finset.mem_of_mem_erase hx), hb0 x (Finset.mem_of_mem_erase hx)])
          hdenom.le
      · rw [← Finset.sum_div]
        have hcsum1 : ∑ x ∈ A, c x = 1 := by
          simp only [c, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, ha1, hb1]; ring
        have hsplit := Finset.add_sum_erase A c hpA
        rw [hcsum1] at hsplit
        have hnum : ∑ x ∈ A.erase p, c x = 1 - c p := by linarith
        rw [hnum, div_self hdenom.ne']
      · have hsplit := Finset.add_sum_erase A (fun x => c x • x) hpA
        rw [hcp_sum] at hsplit
        have hvec : ∑ x ∈ A.erase p, c x • x = (1 - c p) • p := by
          rw [sub_smul, one_smul]; exact eq_sub_of_add_eq' hsplit
        have hrew : ∑ x ∈ A.erase p, (c x / (1 - c p)) • x =
            (1 - c p)⁻¹ • ∑ x ∈ A.erase p, c x • x := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun x _ => by rw [smul_smul, div_eq_inv_mul]
        rw [hrew, hvec, smul_smul, inv_mul_cancel₀ hdenom.ne', one_smul]
    exact (Finset.mem_filter.1 hpE).2 hmem_erase

/-! ### 5. Universal Unit-Degree Bounds (`1 ≤ u_deg p` and `u_deg v ≤ 3` on `extremePts A`) -/

/-- **Universal Positive Unit-Degree Theorem (`∀ n ≥ 2`):**
Whenever `Erdos103.h n < ⊤`, every vertex `p ∈ A` of an `n`-minimiser `A` has at least one
unit-distance neighbor (`1 ≤ (unitNeighbors A p).card`). Indeed, if `unitNeighbors A p = ∅`,
all diametral partners of `p` lie within mutual distance `D` and hence have pairwise positive
inner products `≥ D² / 2` from `p`, so `w = ∑_{q ∈ diamPartners A p} (q - p)` strictly releases
`p` inward by `no_strut_cable_cone_escape`. -/
theorem one_le_unitNeighbor_card_of_h_lt_top {n : ℕ} (hn : 2 ≤ n) (hfin : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hpA : p ∈ A) :
    1 ≤ (unitNeighbors A p).card := by
  classical
  by_contra hlt
  have hU_empty : unitNeighbors A p = ∅ := Finset.card_eq_zero.1 (by omega)
  set C : Finset Plane := diamPartners A p
  by_cases hC : C = ∅
  · have htop : h n = ⊤ := h_eq_top_of_strut_cable_cone_escape hn hA hpA (w := !₂[1, 0])
      (fun h0 => by have := congrArg (fun z : Plane => z 0) h0; simp at this)
      (fun q hq => by rw [hU_empty] at hq; exact (Finset.notMem_empty q hq).elim)
      (fun q hq => by change q ∈ C at hq; rw [hC] at hq; exact (Finset.notMem_empty q hq).elim)
    exact hfin.ne htop
  · have hC_ne : C.Nonempty := Finset.nonempty_iff_ne_empty.2 hC
    set D : ℝ := Metric.diam (A : Set Plane)
    obtain ⟨q₀, hq₀C⟩ := hC_ne
    have hq₀_mem := Finset.mem_filter.1 hq₀C
    have hsepA := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
    have hD_ge1 : 1 ≤ D := by
      have h1 : 1 ≤ dist p q₀ := hsepA hpA hq₀_mem.1 hq₀_mem.2.1.symm
      rw [hq₀_mem.2.2] at h1; exact h1
    have hD_pos : 0 < D := by linarith
    set w : Plane := ∑ q ∈ C, (q - p)
    have hpair_pos : ∀ q₁ ∈ C, ∀ q₂ ∈ C, D ^ 2 / 2 ≤ inner ℝ (q₂ - p) (q₁ - p) := by
      intro q₁ hq₁ q₂ hq₂
      have hm₁ := Finset.mem_filter.1 hq₁
      have hm₂ := Finset.mem_filter.1 hq₂
      have hd₁ : ‖q₁ - p‖ = D := by rw [← dist_eq_norm, dist_comm]; exact hm₁.2.2
      have hd₂ : ‖q₂ - p‖ = D := by rw [← dist_eq_norm, dist_comm]; exact hm₂.2.2
      have hd₁₂ : ‖q₂ - q₁‖ ≤ D := by
        rw [← dist_eq_norm]
        exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hm₂.1 hm₁.1
      have hdiff : (q₂ - p) - (q₁ - p) = q₂ - q₁ := by abel
      have hexp : ‖q₂ - q₁‖ ^ 2 = ‖q₂ - p‖ ^ 2 - 2 * inner ℝ (q₂ - p) (q₁ - p) + ‖q₁ - p‖ ^ 2 := by
        rw [← hdiff, norm_sub_sq_real]
      have hsq12 : ‖q₂ - q₁‖ ^ 2 ≤ D ^ 2 := by nlinarith only [hd₁₂, norm_nonneg (q₂ - q₁), hD_pos]
      rw [hd₁, hd₂] at hexp
      linarith
    have hcable : ∀ q ∈ diamPartners A p, 0 < inner ℝ (q - p) w := by
      intro q hq
      change q ∈ C at hq
      rw [real_inner_comm]
      dsimp [w]
      rw [sum_inner]
      have hlb : (C.card : ℝ) * (D ^ 2 / 2) ≤ ∑ q₂ ∈ C, inner ℝ (q₂ - p) (q - p) := by
        calc (C.card : ℝ) * (D ^ 2 / 2) = ∑ _q₂ ∈ C, (D ^ 2 / 2) := by simp
          _ ≤ ∑ q₂ ∈ C, inner ℝ (q₂ - p) (q - p) := Finset.sum_le_sum fun q₂ hq₂ => hpair_pos q hq q₂ hq₂
      have hC_pos : (0 : ℝ) < (C.card : ℝ) := by
        exact_mod_cast Finset.card_pos.2 ⟨q₀, hq₀C⟩
      have hprod : 0 < (C.card : ℝ) * (D ^ 2 / 2) := by positivity
      linarith
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h := hcable q₀ hq₀C
      rw [hw0, inner_zero_right] at h
      linarith
    have htop : h n = ⊤ := h_eq_top_of_strut_cable_cone_escape hn hA hpA hw_ne
      (fun q hq => by rw [hU_empty] at hq; exact (Finset.notMem_empty q hq).elim)
      hcable
    exact hfin.ne htop

/-- **Extreme-Point Unit-Degree Upper Bound (`∀ v ∈ extremePts A, u_deg v ≤ 3`):**
For any unit-separated planar set `A` and any strictly extreme point `v ∈ extremePts A`,
`v` has at most `3` unit-distance neighbors in `A`. Proof: Hahn–Banach separates `v` strictly
from `conv (A.erase v)`, placing all unit vectors `q - v` (`q ∈ unitNeighbors A v`) inside an
open semicircle `{x > 0}` whose three half-open arcs `(-1, -1/2)`, `[-1/2, 1/2)`, `[1/2, 1)`
each have chord diameter `< 1` (zero trigonometry). -/
theorem unitNeighbor_card_le_three_of_extremePts {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {v : Plane}
    (hv : v ∈ BezdekFodor8.extremePts A) :
    (unitNeighbors A v).card ≤ 3 := by
  classical
  set U : Finset Plane := unitNeighbors A v
  by_cases hU : U = ∅
  · rw [hU, Finset.card_empty]; omega
  obtain ⟨q₀, hq₀U⟩ := Finset.nonempty_iff_ne_empty.2 hU
  have hv_mem := Finset.mem_filter.1 hv
  have hv_notmem : v ∉ convexHull ℝ ((A.erase v : Finset Plane) : Set Plane) := hv_mem.2
  have hcl : IsClosed (convexHull ℝ ((A.erase v : Finset Plane) : Set Plane)) :=
    ((A.erase v).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨f, c, hfv, hfS⟩ := geometric_hahn_banach_point_closed
    (convex_convexHull ℝ ((A.erase v : Finset Plane) : Set Plane)) hcl hv_notmem
  set ν : Plane := (InnerProductSpace.toDual ℝ Plane).symm f
  have hν_eq : ∀ z : Plane, inner ℝ ν z = f z := fun _ => InnerProductSpace.toDual_symm_apply
  have hν_pos : ∀ q ∈ U, 0 < inner ℝ ν (q - v) := by
    intro q hq
    have hq_mem := Finset.mem_filter.1 hq
    have hq_er : q ∈ A.erase v := Finset.mem_erase.2 ⟨hq_mem.2.1, hq_mem.1⟩
    have hq_hull : q ∈ convexHull ℝ ((A.erase v : Finset Plane) : Set Plane) :=
      subset_convexHull ℝ _ (Finset.mem_coe.2 hq_er)
    have hfq : c < f q := hfS q hq_hull
    rw [hν_eq, map_sub]
    linarith
  have hν_ne : ν ≠ 0 := by
    intro h0
    have h := hν_pos q₀ hq₀U
    rw [h0, inner_zero_left] at h
    linarith
  have hν_norm_pos : 0 < ‖ν‖ := norm_pos_iff.2 hν_ne
  set e₁ : Plane := ‖ν‖⁻¹ • ν
  set e₂ : Plane := !₂[-e₁ 1, e₁ 0]
  have he₁_sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by
    have h1 : ‖e₁‖ = 1 := by
      dsimp [e₁]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hν_norm_pos),
        inv_mul_cancel₀ hν_norm_pos.ne']
    have h2 := BezdekFodor8.norm_sq_plane e₁
    rw [h1, one_pow] at h2; linarith
  let x : Plane → ℝ := fun q => inner ℝ e₁ (q - v)
  let y : Plane → ℝ := fun q => inner ℝ e₂ (q - v)
  have hx_pos : ∀ q ∈ U, 0 < x q := fun q hq => by
    dsimp [x, e₁]; rw [real_inner_smul_left]
    exact mul_pos (inv_pos.2 hν_norm_pos) (hν_pos q hq)
  have hxy_unit : ∀ q ∈ U, x q ^ 2 + y q ^ 2 = 1 := fun q hq => by
    have hq_mem := Finset.mem_filter.1 hq
    have hnorm1 : ‖q - v‖ ^ 2 = 1 := by
      rw [← dist_eq_norm, dist_comm, hq_mem.2.2, one_pow]
    have hpyth : x q ^ 2 + y q ^ 2 = (e₁ 0 ^ 2 + e₁ 1 ^ 2) * ((q - v) 0 ^ 2 + (q - v) 1 ^ 2) := by
      dsimp [x, y]; rw [BezdekFodor8.inner_plane_eq, BezdekFodor8.inner_plane_eq]
      simp only [e₂, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [he₁_sq, one_mul, ← BezdekFodor8.norm_sq_plane, hnorm1] at hpyth
    exact hpyth
  have hxy_dist : ∀ q₁ ∈ U, ∀ q₂ ∈ U, q₁ ≠ q₂ →
      1 ≤ (x q₁ - x q₂) ^ 2 + (y q₁ - y q₂) ^ 2 := by
    intro q₁ hq₁ q₂ hq₂ hne
    have h1 : 1 ≤ dist q₁ q₂ := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep
      (Finset.mem_filter.1 hq₁).1 (Finset.mem_filter.1 hq₂).1 hne
    have hsq : 1 ≤ ‖q₁ - q₂‖ ^ 2 := by rw [← dist_eq_norm]; nlinarith only [h1]
    have hdiff_eq : (x q₁ - x q₂) ^ 2 + (y q₁ - y q₂) ^ 2 =
        (e₁ 0 ^ 2 + e₁ 1 ^ 2) * ((q₁ - q₂) 0 ^ 2 + (q₁ - q₂) 1 ^ 2) := by
      dsimp [x, y]; rw [BezdekFodor8.inner_plane_eq, BezdekFodor8.inner_plane_eq,
        BezdekFodor8.inner_plane_eq, BezdekFodor8.inner_plane_eq]
      simp only [e₂, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [he₁_sq, one_mul, ← BezdekFodor8.norm_sq_plane] at hdiff_eq
    linarith
  -- Map `U` injectively into `Fin 3` via the three half-open arcs `y < -1/2`, `-1/2 ≤ y < 1/2`, `1/2 ≤ y`.
  let bucket : Plane → Fin 3 := fun q =>
    if y q < -(1 / 2 : ℝ) then 0
    else if y q < (1 / 2 : ℝ) then 1
    else 2
  have hinj : Set.InjOn bucket (U : Set Plane) := by
    intro q₁ hq₁ q₂ hq₂ hbeq
    by_contra hne
    have hq₁U : q₁ ∈ U := hq₁
    have hq₂U : q₂ ∈ U := hq₂
    have hdist := hxy_dist q₁ hq₁U q₂ hq₂U hne
    have hx₁ := hx_pos q₁ hq₁U
    have hx₂ := hx_pos q₂ hq₂U
    have hu₁ := hxy_unit q₁ hq₁U
    have hu₂ := hxy_unit q₂ hq₂U
    have hy₁_gt : -1 < y q₁ := by nlinarith only [hx₁, hu₁]
    have hy₂_gt : -1 < y q₂ := by nlinarith only [hx₂, hu₂]
    have hy₁_lt : y q₁ < 1 := by nlinarith only [hx₁, hu₁]
    have hy₂_lt : y q₂ < 1 := by nlinarith only [hx₂, hu₂]
    by_cases h1a : y q₁ < -(1 / 2 : ℝ)
    · have hb1 : bucket q₁ = 0 := by simp only [bucket, h1a, ↓reduceIte]
      rw [hb1] at hbeq
      have h2a : y q₂ < -(1 / 2 : ℝ) := by
        by_contra hn2; simp only [bucket, hn2, ↓reduceIte] at hbeq
        split_ifs at hbeq <;> simp at hbeq
      have hxd : (x q₁ - x q₂) ^ 2 < 3 / 4 := by
        have hx1s : x q₁ ^ 2 < 3 / 4 := by nlinarith only [hu₁, h1a]
        have hx2s : x q₂ ^ 2 < 3 / 4 := by nlinarith only [hu₂, h2a]
        rcases le_total (x q₁) (x q₂) with hle | hle <;> nlinarith only [hx₁, hx₂, hx1s, hx2s, hle]
      have hyd : (y q₁ - y q₂) ^ 2 < 1 / 4 := by nlinarith only [h1a, h2a, hy₁_gt, hy₂_gt]
      linarith
    · by_cases h1b : y q₁ < (1 / 2 : ℝ)
      · have hb1 : bucket q₁ = 1 := by simp only [bucket, h1a, h1b, ↓reduceIte]
        rw [hb1] at hbeq
        have h2a : ¬ (y q₂ < -(1 / 2 : ℝ)) := by
          intro h; simp only [bucket, h, ↓reduceIte] at hbeq; simp at hbeq
        have h2b : y q₂ < (1 / 2 : ℝ) := by
          by_contra hn2; simp only [bucket, h2a, hn2, ↓reduceIte] at hbeq; simp at hbeq
        push Not at h1a h2a
        have hx12 : 3 / 4 ≤ x q₁ * x q₂ := by
          have hx1s : 3 / 4 ≤ x q₁ ^ 2 := by nlinarith only [hu₁, h1a, h1b]
          have hx2s : 3 / 4 ≤ x q₂ ^ 2 := by nlinarith only [hu₂, h2a, h2b]
          nlinarith only [hx₁, hx₂, hx1s, hx2s, sq_nonneg (x q₁ * x q₂ - 3 / 4)]
        have hy12 : -(1 / 4 : ℝ) < y q₁ * y q₂ := by nlinarith only [h1a, h2a, h1b, h2b]
        have hexp : (x q₁ - x q₂) ^ 2 + (y q₁ - y q₂) ^ 2 = 2 - 2 * (x q₁ * x q₂ + y q₁ * y q₂) := by
          nlinarith only [hu₁, hu₂]
        linarith
      · have hb1 : bucket q₁ = 2 := by simp only [bucket, h1a, h1b, ↓reduceIte]
        rw [hb1] at hbeq
        have h2a : ¬ (y q₂ < -(1 / 2 : ℝ)) := by
          intro h; simp only [bucket, h, ↓reduceIte] at hbeq; simp at hbeq
        have h2b : ¬ (y q₂ < (1 / 2 : ℝ)) := by
          intro h; simp only [bucket, h2a, h, ↓reduceIte] at hbeq; simp at hbeq
        push Not at h1b h2b
        have hxd : (x q₁ - x q₂) ^ 2 < 3 / 4 := by
          have hx1s : x q₁ ^ 2 ≤ 3 / 4 := by nlinarith only [hu₁, h1b]
          have hx2s : x q₂ ^ 2 ≤ 3 / 4 := by nlinarith only [hu₂, h2b]
          rcases le_total (x q₁) (x q₂) with hle | hle <;> nlinarith only [hx₁, hx₂, hx1s, hx2s, hle]
        have hyd : (y q₁ - y q₂) ^ 2 < 1 / 4 := by nlinarith only [h1b, h2b, hy₁_lt, hy₂_lt]
        linarith
  have hle := Finset.card_le_card_of_injOn bucket (fun _ _ => Finset.mem_univ _) hinj
  simpa using hle

end Erdos103
