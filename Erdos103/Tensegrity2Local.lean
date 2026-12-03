module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Release
public import Erdos103.SmallN
public import Erdos103.UnifiedCaging
public import Erdos103.Tensegrity2
import Mathlib.Tactic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology

/-!
# Erdős Problem 103 — Localized Second-Order Tensegrity, Single-Vertex Local Jamming, and Hierarchical Rattler Lifting (`Tensegrity2Local`)

Self-contained `sorry`-free formalization extending `Erdos103.Tensegrity2` and
`Erdos103.UnifiedCaging` with three structural results:

1. **Localized Second-Order Blocking-Stress Duality (`2A` & `2A-Supp`):**
   - `exists_localized_second_order_obstruction_of_h_lt_top`: Whenever `h n < ⊤` and `A` is an
     `n`-minimiser, any non-constant unilateral first-order flex `v` supported on a subset
     `S ⊆ A` admits a symmetric non-negative `S`-equilibrium self-stress `(s, c)` supported
     strictly on `v`-tight active edges incident to `S` (`p ∈ S ∨ q ∈ S`) with second-order
     blocking `∑ s ‖Δv‖² ≤ ∑ c ‖Δv‖²`, where either (i) `∑ c = 2` or (ii) `c ≡ 0`, `∑ s = 1`,
     and `v p = v q` on `supp(s)`.
   - `exists_supp_cable_blocking_stress_of_h_lt_top`: When `S = A.filter (fun p => v p ≠ 0)`
     is the exact support of `v`, a 3-line virial identity on `S` eliminates Case (ii)
     unconditionally, forcing `∑ c = 2` (so every non-constant unilateral flex supported on `S`
     must be blocked by a tight diametral cable incident to `supp(v)`).

2. **All-Vertex Unilateral Non-Escape & Strictly Positive Local Stress (`2B.1` & `2B.2`, `∀ n ≥ 3`):**
   *(Clean formal strengthening of `Erdos103.UnifiedCaging`; formalizes the Erdős #103
   cable-augmented analogue of local jamming — cf. Torquato–Stillinger 2001,
   Donev–Torquato–Stillinger–Connelly 2004, Connelly–Whiteley 1996.)*
   - `no_single_vertex_unilateral_escape_of_h_lt_top`: For every `n ≥ 3` with `h n < ⊤`, every
     `n`-minimiser `A`, and every vertex `p₀ ∈ A`, NO nonzero vector `v₀` satisfies
     `0 ≤ ⟪p₀ - q, v₀⟫` on all `q ∈ unitNeighbors A p₀` and `⟪p₀ - q, v₀⟫ ≤ 0` on all
     `q ∈ diamPartners A p₀` (weak inequalities everywhere; sharp at `n = 2`).
   - `exists_pos_local_stress_every_vertex_of_h_lt_top`: Consequently, by Stiemke's theorem
     (`0 ∈ interior (convexHull ℝ generators)`), every vertex `p₀ ∈ A` of every `n`-minimiser
     (`n ≥ 3, h n < ⊤`) has `(unitNeighbors A p₀).Nonempty` and admits STRICTLY POSITIVE local
     weights `s q > 0` (`q ∈ unitNeighbors A p₀`) and `c q > 0` (`q ∈ diamPartners A p₀`) in
     exact vector equilibrium `∑ s q • (p₀ - q) = ∑ c q • (p₀ - q)`.

3. **Hierarchical Sequential Rattler Lifting (`2C.1` & `2C.2`, arbitrary finite unit-separated `A`):**
   - `IsRattlerPeelingSequence`: Inductive multi-round (or single-vertex) strict unilateral
     rattler-peeling sequence building `A` from a core `S₁` (with each round `R` strictly
     escaping against `S_below ∪ R`, including same-round rattlers).
   - `lift_rattlers_quadratic_release` & `lift_rattlers_h_eq_top`: Hierarchically lifts any
     core quadratic-arc release `(v, a)` on `S₁` to all of `A` (with per-round scaling `M_r`
     and `a_lift = 0` on `A \ S₁`), so that for all `t ∈ (0, δ)`, `A.image (γ t)` is
     unit-separated with `diam ≤ diam A`; on minimisers this yields `h n = ⊤` (`lift_rattlers_h_eq_top`).
   - `lift_rattlers_strict_diam_decrease` & `not_isMinimiser_of_lift_rattlers_strict_diam_decrease`:
     Hierarchically lifts any core strict quadratic-arc diameter contraction on `S₁` (allowing
     zero-velocity / zero-acceleration rigid `S₁`-internal struts) to a genuine strictly smaller
     diameter unit-separated configuration of the same cardinality, proving `¬ IsMinimiser A.card A`.
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

/-! ### 1. Local Dot Product, Continuous Linear Functional Representation, and `S`-Dipoles -/

private noncomputable def dotConfigLocal {ι : Type*} [Fintype ι] (f g : ι → Plane) : ℝ :=
  ∑ i : ι, inner ℝ (f i) (g i)

private lemma exists_repr_prod_clm_local {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ((ι → Plane) × ℝ) →L[ℝ] ℝ) :
    ∃ (a : ι → Plane) (lam : ℝ),
      ∀ z : (ι → Plane) × ℝ, L z = dotConfigLocal z.1 a + lam * z.2 := by
  let e₀ : Plane := EuclideanSpace.single 0 1
  let e₁ : Plane := EuclideanSpace.single 1 1
  let basisVec : ι → Plane → (ι → Plane) := fun i u j => if j = i then u else 0
  let a : ι → Plane := fun i => !₂[L (basisVec i e₀, 0), L (basisVec i e₁, 0)]
  let lam : ℝ := L (0, 1)
  refine ⟨a, lam, fun z => ?_⟩
  have hz_split : z = (z.1, (0 : ℝ)) + ((0 : ι → Plane), z.2 • (1 : ℝ)) := by
    ext <;> simp
  have hf_decomp : (z.1, (0 : ℝ)) =
      ∑ i : ι, ((z.1 i 0) • (basisVec i e₀, (0 : ℝ)) + (z.1 i 1) • (basisVec i e₁, (0 : ℝ))) := by
    apply Prod.ext
    · ext i k
      simp only [Prod.fst_sum, Finset.sum_apply, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
        Pi.smul_apply, basisVec]
      rw [Finset.sum_eq_single i]
      · fin_cases k <;> simp [e₀, e₁]
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · simp [Prod.snd_sum]
  conv_lhs => rw [hz_split]
  rw [map_add, hf_decomp, map_sum]
  have h2 : L ((0 : ι → Plane), z.2 • (1 : ℝ)) = lam * z.2 := by
    have hsm : ((0 : ι → Plane), z.2 • (1 : ℝ)) = z.2 • ((0 : ι → Plane), (1 : ℝ)) := by
      ext <;> simp
    rw [hsm, map_smul, smul_eq_mul]; dsimp only [lam]; ring
  rw [h2]
  congr 1
  dsimp only [dotConfigLocal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_smul, map_smul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, smul_eq_mul]
  ring

private lemma exists_repr_plane_clm (L : Plane →L[ℝ] ℝ) :
    ∃ v : Plane, ∀ x : Plane, L x = inner ℝ x v := by
  let e₀ : Plane := EuclideanSpace.single 0 1
  let e₁ : Plane := EuclideanSpace.single 1 1
  let v : Plane := !₂[L e₀, L e₁]
  refine ⟨v, fun x => ?_⟩
  have hx : x = (x 0) • e₀ + (x 1) • e₁ := by
    ext k; fin_cases k <;> simp [e₀, e₁]
  conv_lhs => rw [hx]
  rw [map_add, map_smul, map_smul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, smul_eq_mul]
  ring

/-- Force dipole restricted to the active subset `S`: places `+(p - q)` at `p` (if `p ∈ S`)
and `+(q - p)` at `q` (if `q ∈ S`). -/
private noncomputable def dipoleOnS (S : Finset Plane) (p q : Plane) : S → Plane :=
  fun x => (if x.1 = p then p - q else 0) + (if x.1 = q then q - p else 0)

private lemma dotConfigLocal_dipoleOnS (S : Finset Plane) (p q : Plane) (aS : S → Plane) :
    dotConfigLocal (dipoleOnS S p q) aS =
      inner ℝ (p - q) ((if hp : p ∈ S then aS ⟨p, hp⟩ else 0) -
        (if hq : q ∈ S then aS ⟨q, hq⟩ else 0)) := by
  dsimp only [dotConfigLocal, dipoleOnS]
  simp_rw [inner_add_left]
  rw [Finset.sum_add_distrib]
  have h1 : ∑ x : S, inner ℝ (if x.1 = p then p - q else 0) (aS x) =
      inner ℝ (p - q) (if hp : p ∈ S then aS ⟨p, hp⟩ else 0) := by
    by_cases hp : p ∈ S
    · simp only [hp, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨p, hp⟩]
      · simp
      · intro x _ hx
        have hne : x.1 ≠ p := fun h => hx (Subtype.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hp, ↓reduceDIte, inner_zero_right]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : x.1 ≠ p := fun h => hp (h ▸ x.2)
      simp [hne]
  have h2 : ∑ x : S, inner ℝ (if x.1 = q then q - p else 0) (aS x) =
      inner ℝ (q - p) (if hq : q ∈ S then aS ⟨q, hq⟩ else 0) := by
    by_cases hq : q ∈ S
    · simp only [hq, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨q, hq⟩]
      · simp
      · intro x _ hx
        have hne : x.1 ≠ q := fun h => hx (Subtype.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hq, ↓reduceDIte, inner_zero_right]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hne : x.1 ≠ q := fun h => hq (h ▸ x.2)
      simp [hne]
  rw [h1, h2, inner_sub_right]
  have hneg : q - p = -(p - q) := by abel
  rw [hneg, inner_neg_left]
  ring

/-! ### 2. Localized Second-Order Blocking-Stress Duality (`2A` & `2A-Supp`) -/

/-- **Localized Second-Order Blocking-Stress Duality (`2A`):**
Whenever `h n < ⊤`, `A` is an `n`-minimiser, `S ⊆ A`, and `v : Plane → Plane` is a non-constant
unilateral first-order flex supported on `S` (`v p = 0` for `p ∈ A \ S`), there exists a
symmetric non-negative self-stress `(s, c)` supported strictly on `v`-tight active edges with
**at least one endpoint in `S`** (`p ∈ S ∨ q ∈ S`), satisfying exact vector equilibrium at
every `p ∈ S` and the second-order blocking inequality
`∑_{A×A} s p q * ‖v p - v q‖² ≤ ∑_{A×A} c p q * ‖v p - v q‖²`, such that either:
- (i) `∑_{A×A} c p q = 2`, or
- (ii) `c ≡ 0`, `∑_{A×A} s p q = 1`, and `v p = v q` on every edge with `s p q ≠ 0`. -/
theorem exists_localized_second_order_obstruction_of_h_lt_top {n : ℕ}
    (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    (S : Finset Plane) (hSA : S ⊆ A) (v : Plane → Plane)
    (hv_supp : ∀ p ∈ A, p ∉ S → v p = 0)
    (hv_nc : ∃ p ∈ A, ∃ q ∈ A, v p ≠ v q)
    (hv_strut : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 →
      (0 : ℝ) ≤ inner ℝ (p - q) (v p - v q))
    (hv_cable : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
      inner ℝ (p - q) (v p - v q) ≤ 0) :
    ∃ s c : Plane → Plane → ℝ,
      (∀ p q, 0 ≤ s p q) ∧ (∀ p q, 0 ≤ c p q) ∧
      (∀ p q, s p q = s q p) ∧ (∀ p q, c p q = c q p) ∧
      (∀ p q, s p q ≠ 0 → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ (p ∈ S ∨ q ∈ S) ∧
        dist p q = 1 ∧ inner ℝ (p - q) (v p - v q) = 0) ∧
      (∀ p q, c p q ≠ 0 → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ (p ∈ S ∨ q ∈ S) ∧
        dist p q = Metric.diam (A : Set Plane) ∧ inner ℝ (p - q) (v p - v q) = 0) ∧
      (∀ p ∈ S, ∑ q ∈ A, s p q • (p - q) = ∑ q ∈ A, c p q • (p - q)) ∧
      (∑ p ∈ A, ∑ q ∈ A, s p q * ‖v p - v q‖ ^ 2 ≤
        ∑ p ∈ A, ∑ q ∈ A, c p q * ‖v p - v q‖ ^ 2) ∧
      ((∑ p ∈ A, ∑ q ∈ A, c p q = 2) ∨
       ((∀ p q, c p q = 0) ∧ (∑ p ∈ A, ∑ q ∈ A, s p q = 1) ∧
         ∀ p q, s p q ≠ 0 → v p = v q)) := by
  classical
  set D : ℝ := Metric.diam (A : Set Plane)
  -- Restrict strictly to tight active edges incident to `S` (`p ∈ S ∨ q ∈ S`, avoiding `(0, 0)`).
  set S₁ : Finset (Plane × Plane) :=
    (A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ (e.1 ∈ S ∨ e.2 ∈ S) ∧ dist e.1 e.2 = 1 ∧
      inner ℝ (e.1 - e.2) (v e.1 - v e.2) = 0)
  set S_D : Finset (Plane × Plane) :=
    (A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ (e.1 ∈ S ∨ e.2 ∈ S) ∧ dist e.1 e.2 = D ∧
      inner ℝ (e.1 - e.2) (v e.1 - v e.2) = 0)
  -- Disjoint 3-way index `(S₁ ⊕ S_D) ⊕ Unit` keeps struts and cables separate even when `D = 1`.
  let gen : (S₁ ⊕ S_D) ⊕ Unit → (S → Plane) × ℝ := fun idx =>
    match idx with
    | Sum.inl (Sum.inl e) => (dipoleOnS S e.1.1 e.1.2, ‖v e.1.1 - v e.1.2‖ ^ 2)
    | Sum.inl (Sum.inr e) => (-dipoleOnS S e.1.1 e.1.2, -(‖v e.1.1 - v e.1.2‖ ^ 2))
    | Sum.inr () => ((0 : S → Plane), (1 : ℝ))
  set K : Set ((S → Plane) × ℝ) := convexHull ℝ (Set.range gen)
  have h0_mem : ((0 : S → Plane), (0 : ℝ)) ∈ K := by
    by_contra hnot
    have hfin : (Set.range gen).Finite := Set.finite_range gen
    have hclosed : IsClosed K := (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed
    obtain ⟨L, u, hL0, hLK⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed hnot
    rw [show ((0 : S → Plane), (0 : ℝ)) = (0 : (S → Plane) × ℝ) from rfl, map_zero] at hL0
    obtain ⟨aS, lam, hL_eq⟩ := exists_repr_prod_clm_local L
    have hlam_pos : 0 < lam := by
      have hmem : gen (Sum.inr ()) ∈ K :=
        subset_convexHull ℝ _ (Set.mem_range_self (f := gen) (Sum.inr ()))
      have hpos : 0 < L (gen (Sum.inr ())) := hL0.trans (hLK _ hmem)
      rw [hL_eq] at hpos
      dsimp only [gen, dotConfigLocal] at hpos
      simp only [Pi.zero_apply, inner_zero_left, Finset.sum_const_zero, zero_add, mul_one] at hpos
      exact hpos
    let a : Plane → Plane := fun p => if hp : p ∈ S then (1 / lam) • aS ⟨p, hp⟩ else 0
    have ha_sub_eq : ∀ p q : Plane,
        a p - a q = (1 / lam) •
          ((if hp : p ∈ S then aS ⟨p, hp⟩ else 0) - (if hq : q ∈ S then aS ⟨q, hq⟩ else 0)) := by
      intro p q
      dsimp only [a]
      by_cases hp : p ∈ S <;> by_cases hq : q ∈ S <;> simp [hp, hq, smul_sub]
    have htop : h n = ⊤ := by
      apply collective_quadratic_release_h_eq_top hA v a
      · obtain ⟨p, hp, q, hq, hne⟩ := hv_nc
        exact ⟨p, hp, q, hq, Or.inl hne⟩
      · intro p hp q hq hpq hd1
        have hge := hv_strut p hp q hq hpq hd1
        rcases lt_or_eq_of_le hge with hpos | hzero
        · exact Or.inl hpos
        · right
          refine ⟨hzero.symm, ?_⟩
          by_cases hinc : p ∈ S ∨ q ∈ S
          · left
            have he : (p, q) ∈ S₁ :=
              Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq, hinc, hd1, hzero.symm⟩
            let idx : (S₁ ⊕ S_D) ⊕ Unit := Sum.inl (Sum.inl ⟨(p, q), he⟩)
            have hmem : gen idx ∈ K :=
              subset_convexHull ℝ _ (Set.mem_range_self (f := gen) idx)
            have hpos : 0 < L (gen idx) := hL0.trans (hLK _ hmem)
            rw [hL_eq] at hpos
            dsimp only [gen, idx] at hpos
            rw [dotConfigLocal_dipoleOnS] at hpos
            rw [ha_sub_eq, real_inner_smul_right]
            have hmul : lam * (‖v p - v q‖ ^ 2 + (1 / lam) *
                inner ℝ (p - q) ((if hp' : p ∈ S then aS ⟨p, hp'⟩ else 0) -
                  (if hq' : q ∈ S then aS ⟨q, hq'⟩ else 0))) =
                inner ℝ (p - q) ((if hp' : p ∈ S then aS ⟨p, hp'⟩ else 0) -
                  (if hq' : q ∈ S then aS ⟨q, hq'⟩ else 0)) + lam * ‖v p - v q‖ ^ 2 := by
              field_simp [ne_of_gt hlam_pos]; ring
            nlinarith only [hpos, hlam_pos, hmul]
          · right
            push Not at hinc
            have hvp : v p = 0 := hv_supp p hp hinc.1
            have hvq : v q = 0 := hv_supp q hq hinc.2
            have hap : a p = 0 := by simp [a, hinc.1]
            have haq : a q = 0 := by simp [a, hinc.2]
            simp [hvp, hvq, hap, haq]
      · intro p hp q hq hpq hdD
        have hle := hv_cable p hp q hq hpq hdD
        rcases lt_or_eq_of_le hle with hneg | hzero
        · exact Or.inl hneg
        · by_cases hinc : p ∈ S ∨ q ∈ S
          · right; left
            refine ⟨hzero, ?_⟩
            have he : (p, q) ∈ S_D :=
              Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq, hinc, hdD, hzero⟩
            let idx : (S₁ ⊕ S_D) ⊕ Unit := Sum.inl (Sum.inr ⟨(p, q), he⟩)
            have hmem : gen idx ∈ K :=
              subset_convexHull ℝ _ (Set.mem_range_self (f := gen) idx)
            have hpos : 0 < L (gen idx) := hL0.trans (hLK _ hmem)
            rw [hL_eq] at hpos
            dsimp only [gen, idx] at hpos
            have hneg : dotConfigLocal (-dipoleOnS S p q) aS =
                -dotConfigLocal (dipoleOnS S p q) aS := by
              dsimp only [dotConfigLocal]; simp [inner_neg_left, Finset.sum_neg_distrib]
            rw [hneg, dotConfigLocal_dipoleOnS] at hpos
            rw [ha_sub_eq, real_inner_smul_right]
            have hmul : lam * (‖v p - v q‖ ^ 2 + (1 / lam) *
                inner ℝ (p - q) ((if hp' : p ∈ S then aS ⟨p, hp'⟩ else 0) -
                  (if hq' : q ∈ S then aS ⟨q, hq'⟩ else 0))) =
                inner ℝ (p - q) ((if hp' : p ∈ S then aS ⟨p, hp'⟩ else 0) -
                  (if hq' : q ∈ S then aS ⟨q, hq'⟩ else 0)) + lam * ‖v p - v q‖ ^ 2 := by
              field_simp [ne_of_gt hlam_pos]; ring
            nlinarith only [hpos, hlam_pos, hmul]
          · right; right
            push Not at hinc
            exact ⟨by rw [hv_supp p hp hinc.1, hv_supp q hq hinc.2],
              by simp [a, hinc.1, hinc.2]⟩
    exact (ne_of_lt hh) htop
  -- Unpack `(0, 0) ∈ convexHull ℝ (Set.range gen)`.
  dsimp only [K] at h0_mem
  rw [convexHull_range_eq_exists_affineCombination] at h0_mem
  obtain ⟨ι_fin, w, hw_nn, hw_sum, hcomb⟩ := h0_mem
  have hvec_zero : ∑ idx ∈ ι_fin, w idx • gen idx = ((0 : S → Plane), (0 : ℝ)) := by
    have hlin := Finset.affineCombination_eq_linear_combination ι_fin gen w hw_sum
    rwa [hlin] at hcomb
  let s₀ : Plane → Plane → ℝ := fun p q =>
    if he : (p, q) ∈ S₁ then
      if Sum.inl (Sum.inl ⟨(p, q), he⟩) ∈ ι_fin then w (Sum.inl (Sum.inl ⟨(p, q), he⟩)) else 0
    else 0
  let c₀ : Plane → Plane → ℝ := fun p q =>
    if he : (p, q) ∈ S_D then
      if Sum.inl (Sum.inr ⟨(p, q), he⟩) ∈ ι_fin then w (Sum.inl (Sum.inr ⟨(p, q), he⟩)) else 0
    else 0
  set r₀ : ℝ := if Sum.inr () ∈ ι_fin then w (Sum.inr ()) else 0
  have hr₀_nn : 0 ≤ r₀ := by
    dsimp only [r₀]; split_ifs with h
    · exact hw_nn _ h
    · exact le_rfl
  have hs₀_nn : ∀ p q, 0 ≤ s₀ p q := by
    intro p q; dsimp only [s₀]
    split_ifs with h1 h2
    · exact hw_nn _ h2
    · exact le_rfl
    · exact le_rfl
  have hc₀_nn : ∀ p q, 0 ≤ c₀ p q := by
    intro p q; dsimp only [c₀]
    split_ifs with h1 h2
    · exact hw_nn _ h2
    · exact le_rfl
    · exact le_rfl
  have hs₀_supp : ∀ p q, s₀ p q ≠ 0 →
      p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ (p ∈ S ∨ q ∈ S) ∧ dist p q = 1 ∧
        inner ℝ (p - q) (v p - v q) = 0 := by
    intro p q hne; dsimp only [s₀] at hne
    split_ifs at hne with h1 h2
    · rcases Finset.mem_filter.1 h1 with ⟨hmem, hpq, hinc, hd1, htight⟩
      rcases Finset.mem_product.1 hmem with ⟨hp, hq⟩
      exact ⟨hp, hq, hpq, hinc, hd1, htight⟩
    · exact absurd rfl hne
    · exact absurd rfl hne
  have hc₀_supp : ∀ p q, c₀ p q ≠ 0 →
      p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ (p ∈ S ∨ q ∈ S) ∧ dist p q = D ∧
        inner ℝ (p - q) (v p - v q) = 0 := by
    intro p q hne; dsimp only [c₀] at hne
    split_ifs at hne with h1 h2
    · rcases Finset.mem_filter.1 h1 with ⟨hmem, hpq, hinc, hdD, htight⟩
      rcases Finset.mem_product.1 hmem with ⟨hp, hq⟩
      exact ⟨hp, hq, hpq, hinc, hdD, htight⟩
    · exact absurd rfl hne
    · exact absurd rfl hne
  have hsum_split : (∑ p ∈ A, ∑ q ∈ A, s₀ p q) + (∑ p ∈ A, ∑ q ∈ A, c₀ p q) + r₀ = 1 := by
    have hS1_sum : ∑ p ∈ A, ∑ q ∈ A, s₀ p q =
        ∑ e : S₁, if Sum.inl (Sum.inl e) ∈ ι_fin then w (Sum.inl (Sum.inl e)) else 0 := by
      rw [← Finset.sum_product']
      rw [← Finset.sum_subset (show S₁ ⊆ A ×ˢ A from Finset.filter_subset _ (A ×ˢ A))]
      · rw [← Finset.sum_coe_sort S₁]
        refine Finset.sum_congr rfl fun e _ => by simp only [s₀, e.2, ↓reduceDIte]
      · intro e _ hnot; simp only [s₀, hnot, ↓reduceDIte]
    have hSD_sum : ∑ p ∈ A, ∑ q ∈ A, c₀ p q =
        ∑ e : S_D, if Sum.inl (Sum.inr e) ∈ ι_fin then w (Sum.inl (Sum.inr e)) else 0 := by
      rw [← Finset.sum_product']
      rw [← Finset.sum_subset (show S_D ⊆ A ×ˢ A from Finset.filter_subset _ (A ×ˢ A))]
      · rw [← Finset.sum_coe_sort S_D]
        refine Finset.sum_congr rfl fun e _ => by simp only [c₀, e.2, ↓reduceDIte]
      · intro e _ hnot; simp only [c₀, hnot, ↓reduceDIte]
    have hr_sum : r₀ = ∑ u : Unit, if Sum.inr u ∈ ι_fin then w (Sum.inr u) else 0 := by
      simp [r₀]
    rw [hS1_sum, hSD_sum, hr_sum]
    have h1 := Fintype.sum_sum_type
      (fun x : S₁ ⊕ S_D => if Sum.inl x ∈ ι_fin then w (Sum.inl x) else 0)
    have h2 := Fintype.sum_sum_type
      (fun x : (S₁ ⊕ S_D) ⊕ Unit => if x ∈ ι_fin then w x else 0)
    rw [← h1, ← h2, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun x : (S₁ ⊕ S_D) ⊕ Unit => x ∈ ι_fin) = ι_fin := by
      ext x; simp
    rw [hfilt, hw_sum]
  -- Symmetrize weights (`T3`).
  let s₁ : Plane → Plane → ℝ := fun p q => (s₀ p q + s₀ q p) / 2
  let c₁ : Plane → Plane → ℝ := fun p q => (c₀ p q + c₀ q p) / 2
  have hs₁_nn : ∀ p q, 0 ≤ s₁ p q := fun p q => by dsimp only [s₁]; linarith [hs₀_nn p q, hs₀_nn q p]
  have hc₁_nn : ∀ p q, 0 ≤ c₁ p q := fun p q => by dsimp only [c₁]; linarith [hc₀_nn p q, hc₀_nn q p]
  have hs₁_sym : ∀ p q, s₁ p q = s₁ q p := fun p q => by dsimp only [s₁]; ring
  have hc₁_sym : ∀ p q, c₁ p q = c₁ q p := fun p q => by dsimp only [c₁]; ring
  have hinner_sym : ∀ p q : Plane,
      inner ℝ (q - p) (v q - v p) = inner ℝ (p - q) (v p - v q) := by
    intro p q
    have h1 : q - p = -(p - q) := by abel
    have h2 : v q - v p = -(v p - v q) := by abel
    rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg]
  have hs₁_supp : ∀ p q, s₁ p q ≠ 0 →
      p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ (p ∈ S ∨ q ∈ S) ∧ dist p q = 1 ∧
        inner ℝ (p - q) (v p - v q) = 0 := by
    intro p q hne
    by_cases h1 : s₀ p q = 0
    · have h2 : s₀ q p ≠ 0 := fun h => hne (by dsimp only [s₁]; linarith)
      obtain ⟨hq, hp, hqp, hinc, hd, ht⟩ := hs₀_supp q p h2
      exact ⟨hp, hq, hqp.symm, hinc.symm, by rwa [dist_comm], by rwa [← hinner_sym]⟩
    · exact hs₀_supp p q h1
  have hc₁_supp : ∀ p q, c₁ p q ≠ 0 →
      p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ (p ∈ S ∨ q ∈ S) ∧ dist p q = D ∧
        inner ℝ (p - q) (v p - v q) = 0 := by
    intro p q hne
    by_cases h1 : c₀ p q = 0
    · have h2 : c₀ q p ≠ 0 := fun h => hne (by dsimp only [c₁]; linarith)
      obtain ⟨hq, hp, hqp, hinc, hd, ht⟩ := hc₀_supp q p h2
      exact ⟨hp, hq, hqp.symm, hinc.symm, by rwa [dist_comm], by rwa [← hinner_sym]⟩
    · exact hc₀_supp p q h1
  -- Extract `S`-equilibrium from the first coordinate of `hvec_zero`.
  have hvec_fst : ∑ idx ∈ ι_fin, w idx • (gen idx).1 = (0 : S → Plane) := by
    have h := congrArg Prod.fst hvec_zero
    simpa only [Prod.fst_sum, Prod.smul_fst] using h
  have hnode_eq₁ : ∀ p ∈ S, ∑ q ∈ A, s₁ p q • (p - q) = ∑ q ∈ A, c₁ p q • (p - q) := by
    intro p hpS
    have hpA : p ∈ A := hSA hpS
    have hx := congrFun hvec_fst ⟨p, hpS⟩
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at hx
    have htot : ∑ idx : (S₁ ⊕ S_D) ⊕ Unit,
        (if idx ∈ ι_fin then w idx else 0) • (gen idx).1 ⟨p, hpS⟩ = 0 := by
      calc ∑ idx : (S₁ ⊕ S_D) ⊕ Unit,
              (if idx ∈ ι_fin then w idx else 0) • (gen idx).1 ⟨p, hpS⟩
          = ∑ idx ∈ Finset.univ.filter (fun idx => idx ∈ ι_fin),
              w idx • (gen idx).1 ⟨p, hpS⟩ := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun idx _ => by split_ifs <;> simp
        _ = 0 := by
              have hfilt : Finset.univ.filter (fun idx : (S₁ ⊕ S_D) ⊕ Unit => idx ∈ ι_fin) = ι_fin := by
                ext z; simp
              rw [hfilt]; exact hx
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at htot
    have hU_zero : ∑ u : Unit,
        (if Sum.inr u ∈ ι_fin then w (Sum.inr u) else 0) • (gen (Sum.inr u)).1 ⟨p, hpS⟩ = 0 := by
      simp [gen]
    rw [hU_zero, add_zero] at htot
    have hS1_node : ∑ e : S₁,
        (if Sum.inl (Sum.inl e) ∈ ι_fin then w (Sum.inl (Sum.inl e)) else 0) •
          (gen (Sum.inl (Sum.inl e))).1 ⟨p, hpS⟩ = ∑ q ∈ A, (2 * s₁ p q) • (p - q) := by
      have hstep : ∑ e : S₁,
          (if Sum.inl (Sum.inl e) ∈ ι_fin then w (Sum.inl (Sum.inl e)) else 0) •
            dipoleOnS S e.1.1 e.1.2 ⟨p, hpS⟩ =
          ∑ e ∈ A ×ˢ A, s₀ e.1 e.2 • dipoleOnS S e.1 e.2 ⟨p, hpS⟩ := by
        rw [← Finset.sum_subset (show S₁ ⊆ A ×ˢ A from Finset.filter_subset _ (A ×ˢ A))]
        · rw [← Finset.sum_coe_sort S₁]
          refine Finset.sum_congr rfl fun e _ => by simp only [s₀, e.2, ↓reduceDIte]
        · intro e _ hnot; simp only [s₀, hnot, ↓reduceDIte, zero_smul]
      dsimp only [gen]
      rw [hstep, Finset.sum_product]
      simp_rw [dipoleOnS, smul_add, Finset.sum_add_distrib]
      have hA1 : ∑ a ∈ A, ∑ b ∈ A, s₀ a b • (if p = a then a - b else 0) =
          ∑ q ∈ A, s₀ p q • (p - q) := by
        rw [Finset.sum_eq_single p]
        · refine Finset.sum_congr rfl fun q _ => by simp
        · intro a _ hap
          refine Finset.sum_eq_zero fun b _ => by simp [Ne.symm hap]
        · intro h; exact absurd hpA h
      have hA2 : ∑ a ∈ A, ∑ b ∈ A, s₀ a b • (if p = b then b - a else 0) =
          ∑ q ∈ A, s₀ q p • (p - q) := by
        rw [Finset.sum_comm, Finset.sum_eq_single p]
        · refine Finset.sum_congr rfl fun q _ => by simp
        · intro b _ hbp
          refine Finset.sum_eq_zero fun a _ => by simp [Ne.symm hbp]
        · intro h; exact absurd hpA h
      rw [hA1, hA2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← add_smul]; congr 1; dsimp only [s₁]; ring
    have hSD_node : ∑ e : S_D,
        (if Sum.inl (Sum.inr e) ∈ ι_fin then w (Sum.inl (Sum.inr e)) else 0) •
          (gen (Sum.inl (Sum.inr e))).1 ⟨p, hpS⟩ = -(∑ q ∈ A, (2 * c₁ p q) • (p - q)) := by
      have hstep : ∑ e : S_D,
          (if Sum.inl (Sum.inr e) ∈ ι_fin then w (Sum.inl (Sum.inr e)) else 0) •
            (-dipoleOnS S e.1.1 e.1.2) ⟨p, hpS⟩ =
          -(∑ e ∈ A ×ˢ A, c₀ e.1 e.2 • dipoleOnS S e.1 e.2 ⟨p, hpS⟩) := by
        rw [← Finset.sum_neg_distrib]
        rw [← Finset.sum_subset (show S_D ⊆ A ×ˢ A from Finset.filter_subset _ (A ×ˢ A))]
        · rw [← Finset.sum_coe_sort S_D]
          refine Finset.sum_congr rfl fun e _ => by
            simp only [c₀, e.2, ↓reduceDIte, Pi.neg_apply, smul_neg]
        · intro e _ hnot; simp only [c₀, hnot, ↓reduceDIte, zero_smul, neg_zero]
      dsimp only [gen]
      rw [hstep]
      congr 1
      rw [Finset.sum_product]
      simp_rw [dipoleOnS, smul_add, Finset.sum_add_distrib]
      have hA1 : ∑ a ∈ A, ∑ b ∈ A, c₀ a b • (if p = a then a - b else 0) =
          ∑ q ∈ A, c₀ p q • (p - q) := by
        rw [Finset.sum_eq_single p]
        · refine Finset.sum_congr rfl fun q _ => by simp
        · intro a _ hap
          refine Finset.sum_eq_zero fun b _ => by simp [Ne.symm hap]
        · intro h; exact absurd hpA h
      have hA2 : ∑ a ∈ A, ∑ b ∈ A, c₀ a b • (if p = b then b - a else 0) =
          ∑ q ∈ A, c₀ q p • (p - q) := by
        rw [Finset.sum_comm, Finset.sum_eq_single p]
        · refine Finset.sum_congr rfl fun q _ => by simp
        · intro b _ hbp
          refine Finset.sum_eq_zero fun a _ => by simp [Ne.symm hbp]
        · intro h; exact absurd hpA h
      rw [hA1, hA2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← add_smul]; congr 1; dsimp only [c₁]; ring
    rw [hS1_node, hSD_node] at htot
    have h2eq : ∑ q ∈ A, (2 * s₁ p q) • (p - q) = ∑ q ∈ A, (2 * c₁ p q) • (p - q) :=
      eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])
    have hpull : ∀ f : Plane → Plane → ℝ,
        ∑ q ∈ A, (2 * f p q) • (p - q) = (2 : ℝ) • ∑ q ∈ A, f p q • (p - q) := by
      intro f; rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ => by rw [mul_smul]
    rw [hpull s₁, hpull c₁] at h2eq
    exact smul_right_injective Plane (by norm_num : (2 : ℝ) ≠ 0) h2eq
  -- Extract second-order blocking from the `ℝ` coordinate of `hvec_zero`.
  have hvec_snd : ∑ idx ∈ ι_fin, w idx * (gen idx).2 = 0 := by
    have h := congrArg Prod.snd hvec_zero
    simpa only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using h
  have hblock_raw :
      (∑ p ∈ A, ∑ q ∈ A, s₀ p q * ‖v p - v q‖ ^ 2) -
      (∑ p ∈ A, ∑ q ∈ A, c₀ p q * ‖v p - v q‖ ^ 2) + r₀ = 0 := by
    have htot : ∑ idx : (S₁ ⊕ S_D) ⊕ Unit,
        (if idx ∈ ι_fin then w idx else 0) * (gen idx).2 = 0 := by
      calc ∑ idx : (S₁ ⊕ S_D) ⊕ Unit,
              (if idx ∈ ι_fin then w idx else 0) * (gen idx).2
          = ∑ idx ∈ Finset.univ.filter (fun idx => idx ∈ ι_fin), w idx * (gen idx).2 := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun idx _ => by split_ifs <;> simp
        _ = 0 := by
              have hfilt : Finset.univ.filter (fun idx : (S₁ ⊕ S_D) ⊕ Unit => idx ∈ ι_fin) = ι_fin := by
                ext z; simp
              rw [hfilt]; exact hvec_snd
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at htot
    have hS1_v : ∑ e : S₁,
        (if Sum.inl (Sum.inl e) ∈ ι_fin then w (Sum.inl (Sum.inl e)) else 0) *
          (gen (Sum.inl (Sum.inl e))).2 =
        ∑ p ∈ A, ∑ q ∈ A, s₀ p q * ‖v p - v q‖ ^ 2 := by
      rw [← Finset.sum_product']
      rw [← Finset.sum_subset (show S₁ ⊆ A ×ˢ A from Finset.filter_subset _ (A ×ˢ A))]
      · rw [← Finset.sum_coe_sort S₁]
        refine Finset.sum_congr rfl fun e _ => by simp only [gen, s₀, e.2, ↓reduceDIte]
      · intro e _ hnot; simp only [s₀, hnot, ↓reduceDIte, zero_mul]
    have hSD_v : ∑ e : S_D,
        (if Sum.inl (Sum.inr e) ∈ ι_fin then w (Sum.inl (Sum.inr e)) else 0) *
          (gen (Sum.inl (Sum.inr e))).2 =
        -(∑ p ∈ A, ∑ q ∈ A, c₀ p q * ‖v p - v q‖ ^ 2) := by
      rw [← Finset.sum_product', ← Finset.sum_neg_distrib]
      rw [← Finset.sum_subset (show S_D ⊆ A ×ˢ A from Finset.filter_subset _ (A ×ˢ A))]
      · rw [← Finset.sum_coe_sort S_D]
        refine Finset.sum_congr rfl fun e _ => by
          simp only [gen, c₀, e.2, ↓reduceDIte, mul_neg]
      · intro e _ hnot; simp only [c₀, hnot, ↓reduceDIte, zero_mul, neg_zero]
    have hU_v : ∑ u : Unit,
        (if Sum.inr u ∈ ι_fin then w (Sum.inr u) else 0) * (gen (Sum.inr u)).2 = r₀ := by
      simp [gen, r₀]
    rw [hS1_v, hSD_v, hU_v] at htot
    linarith
  have hsym_quad : ∀ f : Plane → Plane → ℝ,
      ∑ p ∈ A, ∑ q ∈ A, ((f p q + f q p) / 2) * ‖v p - v q‖ ^ 2 =
        ∑ p ∈ A, ∑ q ∈ A, f p q * ‖v p - v q‖ ^ 2 := by
    intro f
    have hsplit : ∀ p q : Plane,
        ((f p q + f q p) / 2) * ‖v p - v q‖ ^ 2 =
          (f p q * ‖v p - v q‖ ^ 2) / 2 + (f q p * ‖v q - v p‖ ^ 2) / 2 := by
      intro p q; rw [norm_sub_rev (v q) (v p)]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hsw : ∑ p ∈ A, ∑ q ∈ A, (f q p * ‖v q - v p‖ ^ 2) / 2 =
        ∑ p ∈ A, ∑ q ∈ A, (f p q * ‖v p - v q‖ ^ 2) / 2 := by rw [Finset.sum_comm]
    rw [hsw, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  have hblock₁ :
      (∑ p ∈ A, ∑ q ∈ A, s₁ p q * ‖v p - v q‖ ^ 2) + r₀ =
        ∑ p ∈ A, ∑ q ∈ A, c₁ p q * ‖v p - v q‖ ^ 2 := by
    have hs := hsym_quad s₀
    have hc := hsym_quad c₀
    change ∑ p ∈ A, ∑ q ∈ A, s₁ p q * ‖v p - v q‖ ^ 2 = _ at hs
    change ∑ p ∈ A, ∑ q ∈ A, c₁ p q * ‖v p - v q‖ ^ 2 = _ at hc
    linarith
  have hsum_s₁ : ∑ p ∈ A, ∑ q ∈ A, s₁ p q = ∑ p ∈ A, ∑ q ∈ A, s₀ p q := by
    dsimp only [s₁]; simp_rw [add_div, Finset.sum_add_distrib]
    have hsw : ∑ p ∈ A, ∑ q ∈ A, s₀ q p / 2 = ∑ p ∈ A, ∑ q ∈ A, s₀ p q / 2 := by rw [Finset.sum_comm]
    rw [hsw, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  have hsum_c₁ : ∑ p ∈ A, ∑ q ∈ A, c₁ p q = ∑ p ∈ A, ∑ q ∈ A, c₀ p q := by
    dsimp only [c₁]; simp_rw [add_div, Finset.sum_add_distrib]
    have hsw : ∑ p ∈ A, ∑ q ∈ A, c₀ q p / 2 = ∑ p ∈ A, ∑ q ∈ A, c₀ p q / 2 := by rw [Finset.sum_comm]
    rw [hsw, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  set Ctot : ℝ := ∑ p ∈ A, ∑ q ∈ A, c₁ p q
  have hCtot_nn : 0 ≤ Ctot :=
    Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => hc₁_nn p q
  rcases lt_or_eq_of_le hCtot_nn with hCtot_pos | hCtot_zero
  · -- Case (i): `Ctot > 0` → normalize by `α = 2 / Ctot` to get `∑ c = 2`.
    set α : ℝ := 2 / Ctot
    have hα_pos : 0 < α := div_pos (by norm_num) hCtot_pos
    let s : Plane → Plane → ℝ := fun p q => α * s₁ p q
    let c : Plane → Plane → ℝ := fun p q => α * c₁ p q
    refine ⟨s, c,
      fun p q => mul_nonneg hα_pos.le (hs₁_nn p q),
      fun p q => mul_nonneg hα_pos.le (hc₁_nn p q),
      fun p q => by dsimp only [s]; rw [hs₁_sym],
      fun p q => by dsimp only [c]; rw [hc₁_sym],
      fun p q h => hs₁_supp p q (fun h0 => h (by simp [s, h0])),
      fun p q h => hc₁_supp p q (fun h0 => h (by simp [c, h0])),
      ?_, ?_, Or.inl ?_⟩
    · intro p hpS
      dsimp only [s, c]
      have hpull : ∀ f : Plane → Plane → ℝ,
          ∑ q ∈ A, (α * f p q) • (p - q) = α • ∑ q ∈ A, f p q • (p - q) := by
        intro f; rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ => by rw [mul_smul]
      rw [hpull s₁, hpull c₁, hnode_eq₁ p hpS]
    · dsimp only [s, c]
      have hL : ∑ p ∈ A, ∑ q ∈ A, α * s₁ p q * ‖v p - v q‖ ^ 2 =
          α * ∑ p ∈ A, ∑ q ∈ A, s₁ p q * ‖v p - v q‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      have hR : ∑ p ∈ A, ∑ q ∈ A, α * c₁ p q * ‖v p - v q‖ ^ 2 =
          α * ∑ p ∈ A, ∑ q ∈ A, c₁ p q * ‖v p - v q‖ ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      rw [hL, hR]
      exact mul_le_mul_of_nonneg_left (by linarith [hblock₁, hr₀_nn]) hα_pos.le
    · dsimp only [c]
      simp_rw [← Finset.mul_sum]
      change α * Ctot = 2
      dsimp only [α]
      field_simp [ne_of_gt hCtot_pos]
  · -- Case (ii): `Ctot = 0` → `c₁ ≡ 0`, `r₀ = 0`, `∑ s₁ = 1`, and `v p = v q` on `supp(s₁)`.
    have hC0 : ∑ p ∈ A, ∑ q ∈ A, c₁ p q = 0 := hCtot_zero.symm
    have hc1_eq0 : ∀ p q, c₁ p q = 0 := by
      intro p q
      by_contra hne
      obtain ⟨hp, hq, _⟩ := hc₁_supp p q hne
      have hp0 : ∑ q' ∈ A, c₁ p q' = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun p' _ =>
          Finset.sum_nonneg fun q' _ => hc₁_nn p' q').1 hC0 p hp
      have hq0 : c₁ p q = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun q' _ => hc₁_nn p q').1 hp0 q hq
      exact hne hq0
    have hcq0 : ∑ p ∈ A, ∑ q ∈ A, c₁ p q * ‖v p - v q‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
      rw [hc1_eq0 p q, zero_mul]
    have hsq_nn : 0 ≤ ∑ p ∈ A, ∑ q ∈ A, s₁ p q * ‖v p - v q‖ ^ 2 :=
      Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ =>
        mul_nonneg (hs₁_nn p q) (sq_nonneg _)
    have hr0_eq0 : r₀ = 0 := by linarith [hblock₁, hcq0, hsq_nn, hr₀_nn]
    have hsq0 : ∑ p ∈ A, ∑ q ∈ A, s₁ p q * ‖v p - v q‖ ^ 2 = 0 := by linarith [hblock₁, hcq0, hr0_eq0]
    have hs1_sum1 : ∑ p ∈ A, ∑ q ∈ A, s₁ p q = 1 := by
      linarith [hsum_split, hsum_s₁, hsum_c₁, hC0, hr0_eq0]
    have hv_eq_on_supp : ∀ p q, s₁ p q ≠ 0 → v p = v q := by
      intro p q hne
      obtain ⟨hp, hq, _⟩ := hs₁_supp p q hne
      have hp0 : ∑ q' ∈ A, s₁ p q' * ‖v p - v q'‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun p' _ =>
          Finset.sum_nonneg fun q' _ => mul_nonneg (hs₁_nn p' q') (sq_nonneg _)).1 hsq0 p hp
      have hterm0 : s₁ p q * ‖v p - v q‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun q' _ =>
          mul_nonneg (hs₁_nn p q') (sq_nonneg _)).1 hp0 q hq
      have hnorm0 : ‖v p - v q‖ = 0 := by
        have hsq' : ‖v p - v q‖ ^ 2 = 0 := (mul_eq_zero.1 hterm0).resolve_left hne
        exact sq_eq_zero_iff.1 hsq'
      exact sub_eq_zero.1 (norm_eq_zero.1 hnorm0)
    exact ⟨s₁, c₁, hs₁_nn, hc₁_nn, hs₁_sym, hc₁_sym, hs₁_supp, hc₁_supp,
      hnode_eq₁, by linarith [hblock₁, hr₀_nn],
      Or.inr ⟨hc1_eq0, hs1_sum1, hv_eq_on_supp⟩⟩

/-- **Support-Localized Unconditional Cable-Blocking Duality (`2A-Supp`):**
Whenever `h n < ⊤`, `A` is an `n`-minimiser, and `v : Plane → Plane` is any non-constant
unilateral first-order flex on `A`, setting `S := A.filter (fun p => v p ≠ 0)` eliminates the
pure-strut Case (ii) via a 3-line virial identity on `S`. Hence there ALWAYS exists a symmetric
non-negative `S`-equilibrium blocking self-stress `(s, c)` supported on `v`-tight active edges
incident to `S` with `∑_{A×A} c p q = 2` unconditionally. -/
theorem exists_supp_cable_blocking_stress_of_h_lt_top {n : ℕ}
    (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) (v : Plane → Plane)
    (hv_nc : ∃ p ∈ A, ∃ q ∈ A, v p ≠ v q)
    (hv_strut : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 →
      (0 : ℝ) ≤ inner ℝ (p - q) (v p - v q))
    (hv_cable : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
      inner ℝ (p - q) (v p - v q) ≤ 0) :
    let S : Finset Plane := A.filter (fun p => v p ≠ 0)
    ∃ s c : Plane → Plane → ℝ,
      (∀ p q, 0 ≤ s p q) ∧ (∀ p q, 0 ≤ c p q) ∧
      (∀ p q, s p q = s q p) ∧ (∀ p q, c p q = c q p) ∧
      (∀ p q, s p q ≠ 0 → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ (p ∈ S ∨ q ∈ S) ∧
        dist p q = 1 ∧ inner ℝ (p - q) (v p - v q) = 0) ∧
      (∀ p q, c p q ≠ 0 → p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ (p ∈ S ∨ q ∈ S) ∧
        dist p q = Metric.diam (A : Set Plane) ∧ inner ℝ (p - q) (v p - v q) = 0) ∧
      (∑ p ∈ A, ∑ q ∈ A, c p q = 2) ∧
      (∀ p ∈ S, ∑ q ∈ A, s p q • (p - q) = ∑ q ∈ A, c p q • (p - q)) ∧
      (∑ p ∈ A, ∑ q ∈ A, s p q * ‖v p - v q‖ ^ 2 ≤
        ∑ p ∈ A, ∑ q ∈ A, c p q * ‖v p - v q‖ ^ 2) := by
  classical
  set S : Finset Plane := A.filter (fun p => v p ≠ 0)
  have hSA : S ⊆ A := Finset.filter_subset _ A
  have hv_supp : ∀ p ∈ A, p ∉ S → v p = 0 := by
    intro p hp hpS
    by_contra hne
    exact hpS (Finset.mem_filter.2 ⟨hp, hne⟩)
  obtain ⟨s, c, hs_nn, hc_nn, hs_sym, hc_sym, hs_supp, hc_supp, heq, hblock, hcases⟩ :=
    exists_localized_second_order_obstruction_of_h_lt_top hh hA S hSA v hv_supp hv_nc hv_strut hv_cable
  rcases hcases with hC2 | ⟨hc0, hs1, hv_eq⟩
  · exact ⟨s, c, hs_nn, hc_nn, hs_sym, hc_sym, hs_supp, hc_supp, hC2, heq, hblock⟩
  · -- 3-line virial contradiction: on `S = supp(v)`, `v p = v q` forces `supp(s) ⊆ S × S`.
    exfalso
    have hs_in_S : ∀ p q, s p q ≠ 0 → p ∈ S ∧ q ∈ S := by
      intro p q hne
      obtain ⟨hpA, hqA, _, hinc, _, _⟩ := hs_supp p q hne
      have hveq := hv_eq p q hne
      rcases hinc with hpS | hqS
      · have hvp : v p ≠ 0 := (Finset.mem_filter.1 hpS).2
        exact ⟨hpS, Finset.mem_filter.2 ⟨hqA, hveq ▸ hvp⟩⟩
      · have hvq : v q ≠ 0 := (Finset.mem_filter.1 hqS).2
        exact ⟨Finset.mem_filter.2 ⟨hpA, hveq.symm ▸ hvq⟩, hqS⟩
    have hsum_S : ∑ p ∈ S, ∑ q ∈ S, s p q = 1 := by
      rw [← hs1]
      symm
      rw [← Finset.sum_subset hSA]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_subset hSA]
        intro q _ hqS
        by_contra hne
        exact hqS (hs_in_S p q hne).2
      · intro p _ hpS
        refine Finset.sum_eq_zero fun q _ => ?_
        by_contra hne
        exact hpS (hs_in_S p q hne).1
    have hvir_lhs : ∑ p ∈ S, ∑ q ∈ S, s p q * inner ℝ (p - q) p = 0 := by
      have hrow : ∀ p ∈ S, ∑ q ∈ S, s p q * inner ℝ (p - q) p = 0 := by
        intro p hpS
        have hsum0 : ∑ q ∈ S, s p q • (p - q) = 0 := by
          have h1 := heq p hpS
          have h2 : ∑ q ∈ A, c p q • (p - q) = 0 :=
            Finset.sum_eq_zero fun q _ => by rw [hc0 p q, zero_smul]
          rw [h2] at h1
          rw [← h1]
          symm
          rw [← Finset.sum_subset hSA]
          intro q _ hqS
          by_cases hne : s p q = 0
          · simp [hne]
          · exact absurd (hs_in_S p q hne).2 hqS
        have hdot : inner ℝ (∑ q ∈ S, s p q • (p - q)) p = 0 := by
          rw [hsum0, inner_zero_left]
        simpa only [sum_inner, real_inner_smul_left] using hdot
      exact Finset.sum_eq_zero hrow
    have hvir_rhs : ∑ p ∈ S, ∑ q ∈ S, s p q * inner ℝ (p - q) q = 0 := by
      have hswap : ∑ p ∈ S, ∑ q ∈ S, s p q * inner ℝ (p - q) q =
          -(∑ p ∈ S, ∑ q ∈ S, s p q * inner ℝ (p - q) p) := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [hs_sym q p, show q - p = -(p - q) by abel, inner_neg_left]
        ring
      rw [hswap, hvir_lhs, neg_zero]
    have hvir_norm : ∑ p ∈ S, ∑ q ∈ S, s p q * dist p q ^ 2 = 0 := by
      have hdiff : ∑ p ∈ S, ∑ q ∈ S, s p q * dist p q ^ 2 =
          (∑ p ∈ S, ∑ q ∈ S, s p q * inner ℝ (p - q) p) -
          (∑ p ∈ S, ∑ q ∈ S, s p q * inner ℝ (p - q) q) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_right]
        ring
      rw [hdiff, hvir_lhs, hvir_rhs, sub_self]
    have hvir_eq_sum : ∑ p ∈ S, ∑ q ∈ S, s p q * dist p q ^ 2 = ∑ p ∈ S, ∑ q ∈ S, s p q := by
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      by_cases hne : s p q = 0
      · simp [hne]
      · rw [(hs_supp p q hne).2.2.2.2.1]; ring
    linarith

/-! ### 3. All-Vertex Unilateral Non-Escape & Strictly Positive Local Stress (`2B.1` & `2B.2`, `∀ n ≥ 3`) -/

/-- Two vectors in `ℝ²` orthogonal to the same nonzero vector `v₀` with equal norm `D` are either
equal or opposite (`u₁ = u₂ ∨ u₁ = -u₂`). -/
private lemma eq_or_eq_neg_of_inner_zero_of_norm_eq {u₁ u₂ v₀ : Plane} {D : ℝ}
    (hv₀ : v₀ ≠ 0) (h1 : inner ℝ u₁ v₀ = 0) (h2 : inner ℝ u₂ v₀ = 0)
    (hn1 : ‖u₁‖ = D) (hn2 : ‖u₂‖ = D) : u₁ = u₂ ∨ u₁ = -u₂ := by
  have h1' : u₁ 0 * v₀ 0 + u₁ 1 * v₀ 1 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h1
    linarith [show v₀ 0 * u₁ 0 + v₀ 1 * u₁ 1 = 0 by simpa [star_trivial] using h1]
  have h2' : u₂ 0 * v₀ 0 + u₂ 1 * v₀ 1 = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two] at h2
    linarith [show v₀ 0 * u₂ 0 + v₀ 1 * u₂ 1 = 0 by simpa [star_trivial] using h2]
  have hv_coord : v₀ 0 ≠ 0 ∨ v₀ 1 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv₀
    ext k; fin_cases k <;> simp [hall.1, hall.2]
  have hdet : u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0 = 0 := by
    rcases hv_coord with h0 | h1v
    · have : (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * v₀ 0 = 0 := by
        linear_combination u₂ 1 * h1' - u₁ 1 * h2'
      exact (mul_eq_zero.1 this).resolve_right h0
    · have : (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) * v₀ 1 = 0 := by
        linear_combination -u₂ 0 * h1' + u₁ 0 * h2'
      exact (mul_eq_zero.1 this).resolve_right h1v
  have hsq1 : u₁ 0 ^ 2 + u₁ 1 ^ 2 = D ^ 2 := by
    have := congrArg (· ^ 2) hn1
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two] at this
    simpa [sq, star_trivial] using this
  have hsq2 : u₂ 0 ^ 2 + u₂ 1 ^ 2 = D ^ 2 := by
    have := congrArg (· ^ 2) hn2
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two] at this
    simpa [sq, star_trivial] using this
  have hdot_sq : (u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1) ^ 2 = D ^ 4 := by
    have hlag : (u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1) ^ 2 + (u₁ 0 * u₂ 1 - u₁ 1 * u₂ 0) ^ 2 =
        (u₁ 0 ^ 2 + u₁ 1 ^ 2) * (u₂ 0 ^ 2 + u₂ 1 ^ 2) := by ring
    rw [hdet, hsq1, hsq2] at hlag
    nlinarith only [hlag]
  have hcases : u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1 = D ^ 2 ∨ u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1 = -(D ^ 2) := by
    have hfac : (u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1 - D ^ 2) * (u₁ 0 * u₂ 0 + u₁ 1 * u₂ 1 + D ^ 2) = 0 := by
      nlinarith only [hdot_sq]
    rcases mul_eq_zero.1 hfac with h | h
    · left; linarith
    · right; linarith
  rcases hcases with hpos | hneg
  · left
    have hs : (u₁ 0 - u₂ 0) ^ 2 + (u₁ 1 - u₂ 1) ^ 2 = 0 := by nlinarith only [hsq1, hsq2, hpos]
    ext k; fin_cases k <;> simp <;>
      nlinarith only [hs, sq_nonneg (u₁ 0 - u₂ 0), sq_nonneg (u₁ 1 - u₂ 1)]
  · right
    have hs : (u₁ 0 + u₂ 0) ^ 2 + (u₁ 1 + u₂ 1) ^ 2 = 0 := by nlinarith only [hsq1, hsq2, hneg]
    ext k; fin_cases k <;> simp <;>
      nlinarith only [hs, sq_nonneg (u₁ 0 + u₂ 0), sq_nonneg (u₁ 1 + u₂ 1)]

/-- **All-Vertex Unilateral Non-Escape (`2B.1`, `∀ n ≥ 3`):**
Whenever `3 ≤ n` and `h n < ⊤`, NO vertex `p₀ ∈ A` of any `n`-minimiser `A` admits a nonzero
single-vertex unilateral first-order escape direction `v₀` (even with weak inequalities on BOTH
unit struts and diametral cables; sharp at `n = 2`).

*(Clean formal strengthening of `UnifiedCaging.h_eq_top_of_strut_cable_cone_escape` and
`UnifiedCaging.h_eq_top_of_quadratic_arc_escape` to arbitrary tight-strut + tight-cable configurations
via `exists_supp_cable_blocking_stress_of_h_lt_top`.)* -/
theorem no_single_vertex_unilateral_escape_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
    (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p₀ : Plane} (hp₀ : p₀ ∈ A) (v₀ : Plane)
    (hv_strut : ∀ q ∈ unitNeighbors A p₀, (0 : ℝ) ≤ inner ℝ (p₀ - q) v₀)
    (hv_cable : ∀ q ∈ diamPartners A p₀, inner ℝ (p₀ - q) v₀ ≤ 0) :
    v₀ = 0 := by
  classical
  by_contra hv₀
  set D : ℝ := Metric.diam (A : Set Plane)
  have hD_eq : D = minDiam n := hA.diam_eq
  have hAsep := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
  by_cases hn3 : n = 3
  · -- `n = 3`: `D = minDiam 3 = 1`, so `A` is a unit equilateral triangle; both neighbors are
    -- simultaneously struts and cables, forcing `v₀ ⊥ (p₀ - q₁)` and `v₀ ⊥ (p₀ - q₂)` at `60°`.
    have hD1 : D = 1 := by rw [hD_eq, hn3, minDiam_three]
    have hcard_erase : (A.erase p₀).card = 2 := by
      rw [Finset.card_erase_of_mem hp₀, hA.1.1, hn3]
    obtain ⟨q₁, hq₁e, q₂, hq₂e, hq12⟩ := Finset.one_lt_card.1 (by omega : 1 < (A.erase p₀).card)
    have hq₁A : q₁ ∈ A := Finset.mem_of_mem_erase hq₁e
    have hq₂A : q₂ ∈ A := Finset.mem_of_mem_erase hq₂e
    have hq₁p : q₁ ≠ p₀ := Finset.ne_of_mem_erase hq₁e
    have hq₂p : q₂ ≠ p₀ := Finset.ne_of_mem_erase hq₂e
    have hd1 : dist p₀ q₁ = 1 :=
      le_antisymm (hD1 ▸ Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp₀ hq₁A)
        (hAsep hp₀ hq₁A hq₁p.symm)
    have hd2 : dist p₀ q₂ = 1 :=
      le_antisymm (hD1 ▸ Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp₀ hq₂A)
        (hAsep hp₀ hq₂A hq₂p.symm)
    have hd12 : dist q₁ q₂ = 1 :=
      le_antisymm (hD1 ▸ Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hq₁A hq₂A)
        (hAsep hq₁A hq₂A hq12)
    have h1_zero : inner ℝ (p₀ - q₁) v₀ = 0 :=
      le_antisymm
        (hv_cable q₁ (mem_diamPartners.2 ⟨hq₁A, hq₁p, by change dist p₀ q₁ = D; rw [hd1, hD1]⟩))
        (hv_strut q₁ (mem_unitNeighbors.2 ⟨hq₁A, hq₁p, hd1⟩))
    have h2_zero : inner ℝ (p₀ - q₂) v₀ = 0 :=
      le_antisymm
        (hv_cable q₂ (mem_diamPartners.2 ⟨hq₂A, hq₂p, by change dist p₀ q₂ = D; rw [hd2, hD1]⟩))
        (hv_strut q₂ (mem_unitNeighbors.2 ⟨hq₂A, hq₂p, hd2⟩))
    have hu1_norm : ‖p₀ - q₁‖ = 1 := by rwa [← dist_eq_norm]
    have hu2_norm : ‖p₀ - q₂‖ = 1 := by rwa [← dist_eq_norm]
    rcases eq_or_eq_neg_of_inner_zero_of_norm_eq hv₀ h1_zero h2_zero hu1_norm hu2_norm with heq | hneg
    · have : q₁ = q₂ := by
        have hsub : q₂ - q₁ = (p₀ - q₁) - (p₀ - q₂) := by abel
        rw [heq, sub_self] at hsub
        exact (sub_eq_zero.1 hsub).symm
      exact hq12 this
    · have hdist2 : dist q₁ q₂ = 2 := by
        have hsub : q₁ - q₂ = (p₀ - q₂) - (p₀ - q₁) := by abel
        rw [dist_eq_norm, hsub, hneg, sub_neg_eq_add, ← two_smul ℝ (p₀ - q₂), norm_smul,
          Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), hu2_norm]
        ring
      linarith
  · -- `4 ≤ n`: `D ≥ minDiam 4 = √2 > 1`; apply `2A-Supp` to `v = v₀ · 1_{p₀}`.
    have hn4 : 4 ≤ n := by omega
    have hD_ge_sqrt2 : Real.sqrt 2 ≤ D := by
      rw [hD_eq, ← minDiam_four]
      exact minDiam_mono hn4
    have h1_lt_D : 1 < D := by
      have hsq : (1 : ℝ) < Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      linarith
    let v : Plane → Plane := fun p => if p = p₀ then v₀ else 0
    have hS_eq : A.filter (fun p => v p ≠ 0) = {p₀} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton, v]
      constructor
      · intro ⟨_, hne⟩
        by_contra hp
        simp [hp] at hne
      · rintro rfl
        exact ⟨hp₀, by simp [hv₀]⟩
    have hv_nc : ∃ p ∈ A, ∃ q ∈ A, v p ≠ v q := by
      have hcard_gt1 : 1 < A.card := by rw [hA.1.1]; omega
      obtain ⟨q, hqA, hqp⟩ := Finset.exists_mem_ne hcard_gt1 p₀
      refine ⟨p₀, hp₀, q, hqA, ?_⟩
      simp [v, hqp, hv₀]
    have hv_strut_all : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 →
        (0 : ℝ) ≤ inner ℝ (p - q) (v p - v q) := by
      intro p hp q hq hpq hd1
      by_cases hp0 : p = p₀
      · subst hp0
        have hqp : q ≠ p := hpq.symm
        simp only [v, ↓reduceIte, hqp, sub_zero]
        exact hv_strut q (mem_unitNeighbors.2 ⟨hq, hqp, hd1⟩)
      · by_cases hq0 : q = p₀
        · subst hq0
          simp only [v, hp0, ↓reduceIte, zero_sub, inner_neg_right]
          have hrev : p - q = -(q - p) := by abel
          rw [hrev, inner_neg_left, neg_neg]
          exact hv_strut p (mem_unitNeighbors.2 ⟨hp, hp0, by rwa [dist_comm]⟩)
        · simp [v, hp0, hq0]
    have hv_cable_all : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = D →
        inner ℝ (p - q) (v p - v q) ≤ 0 := by
      intro p hp q hq hpq hdD
      by_cases hp0 : p = p₀
      · subst hp0
        have hqp : q ≠ p := hpq.symm
        simp only [v, ↓reduceIte, hqp, sub_zero]
        exact hv_cable q (mem_diamPartners.2 ⟨hq, hqp, hdD⟩)
      · by_cases hq0 : q = p₀
        · subst hq0
          simp only [v, hp0, ↓reduceIte, zero_sub, inner_neg_right]
          have hrev : p - q = -(q - p) := by abel
          rw [hrev, inner_neg_left, neg_neg]
          exact hv_cable p (mem_diamPartners.2 ⟨hp, hp0, by rwa [dist_comm]⟩)
        · simp [v, hp0, hq0]
    obtain ⟨s, c, hs_nn, hc_nn, hs_sym, hc_sym, hs_supp, hc_supp, hC2, heq, hblock⟩ :=
      exists_supp_cable_blocking_stress_of_h_lt_top hh hA v hv_nc hv_strut_all hv_cable_all
    -- Simplify `S = {p₀}` everywhere.
    have hs_inc : ∀ p q, s p q ≠ 0 → (p = p₀ ∧ q ≠ p₀) ∨ (q = p₀ ∧ p ≠ p₀) := by
      intro p q hne
      obtain ⟨_, _, hpq, hinc, _, _⟩ := hs_supp p q hne
      rw [hS_eq] at hinc
      simp only [Finset.mem_singleton] at hinc
      rcases hinc with rfl | rfl
      · exact Or.inl ⟨rfl, hpq.symm⟩
      · exact Or.inr ⟨rfl, hpq⟩
    have hc_inc : ∀ p q, c p q ≠ 0 → (p = p₀ ∧ q ≠ p₀) ∨ (q = p₀ ∧ p ≠ p₀) := by
      intro p q hne
      obtain ⟨_, _, hpq, hinc, _, _⟩ := hc_supp p q hne
      rw [hS_eq] at hinc
      simp only [Finset.mem_singleton] at hinc
      rcases hinc with rfl | rfl
      · exact Or.inl ⟨rfl, hpq.symm⟩
      · exact Or.inr ⟨rfl, hpq⟩
    -- Any symmetric weight supported only on edges incident to `p₀` has double sum `= 2 * row sum`.
    have hdouble_row : ∀ f : Plane → Plane → ℝ,
        (∀ p q, f p q = f q p) →
        (∀ p q, f p q ≠ 0 → (p = p₀ ∧ q ≠ p₀) ∨ (q = p₀ ∧ p ≠ p₀)) →
        ∑ p ∈ A, ∑ q ∈ A, f p q = 2 * ∑ q ∈ A, f p₀ q := by
      intro f hfsym hfinc
      have hfp0 : f p₀ p₀ = 0 := by
        by_contra hne
        rcases hfinc p₀ p₀ hne with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h rfl
      have hsplit : ∑ p ∈ A, ∑ q ∈ A, f p q =
          (∑ q ∈ A, f p₀ q) + ∑ p ∈ A.erase p₀, ∑ q ∈ A, f p q := by
        rw [← Finset.add_sum_erase A (fun p => ∑ q ∈ A, f p q) hp₀]
      have hrest : ∑ p ∈ A.erase p₀, ∑ q ∈ A, f p q = ∑ p ∈ A.erase p₀, f p p₀ := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpne : p ≠ p₀ := Finset.ne_of_mem_erase hp
        rw [Finset.sum_eq_single p₀]
        · intro q _ hqne
          by_contra hne
          rcases hfinc p q hne with ⟨h1, _⟩ | ⟨h2, _⟩
          · exact hpne h1
          · exact hqne h2
        · intro h; exact absurd hp₀ h
      have hrest2 : ∑ p ∈ A.erase p₀, f p p₀ = ∑ q ∈ A, f p₀ q := by
        have h1 : ∑ p ∈ A.erase p₀, f p p₀ = ∑ p ∈ A.erase p₀, f p₀ p :=
          Finset.sum_congr rfl fun p _ => hfsym p p₀
        rw [h1, ← Finset.add_sum_erase A (fun q => f p₀ q) hp₀, hfp0, zero_add]
      linarith [hsplit, hrest, hrest2]
    have hC_row : ∑ q ∈ A, c p₀ q = 1 := by
      have h2 := hdouble_row c hc_sym hc_inc
      linarith
    -- On every edge in `supp(s)` or `supp(c)`, `‖v p - v q‖² = ‖v₀‖²`.
    have hquad_row : ∀ f : Plane → Plane → ℝ,
        (∀ p q, f p q = f q p) →
        (∀ p q, f p q ≠ 0 → (p = p₀ ∧ q ≠ p₀) ∨ (q = p₀ ∧ p ≠ p₀)) →
        ∑ p ∈ A, ∑ q ∈ A, f p q * ‖v p - v q‖ ^ 2 = (2 * ∑ q ∈ A, f p₀ q) * ‖v₀‖ ^ 2 := by
      intro f hfsym hfinc
      have heq' : ∑ p ∈ A, ∑ q ∈ A, f p q * ‖v p - v q‖ ^ 2 =
          (∑ p ∈ A, ∑ q ∈ A, f p q) * ‖v₀‖ ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hne : f p q = 0
        · simp [hne]
        · rcases hfinc p q hne with ⟨rfl, hqne⟩ | ⟨rfl, hpne⟩
          · simp [v, hqne]
          · simp [v, hpne, norm_neg]
      rw [heq', hdouble_row f hfsym hfinc]
    have hS_row_le1 : ∑ q ∈ A, s p₀ q ≤ 1 := by
      have hL := hquad_row s hs_sym hs_inc
      have hR := hquad_row c hc_sym hc_inc
      rw [hL, hR, hC_row] at hblock
      have hv0_pos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv₀)
      nlinarith only [hblock, hv0_pos]
    -- Uniqueness of the tight cable at `p₀`: any two tight cables have `p₀ - q₁ = ±(p₀ - q₂)`,
    -- and opposite gives `dist q₁ q₂ = 2 D > D`, contradiction!
    have hex_cable : ∃ q_c ∈ A, c p₀ q_c ≠ 0 := by
      by_contra hall
      push Not at hall
      have h0 : ∑ q ∈ A, c p₀ q = 0 := Finset.sum_eq_zero hall
      linarith
    obtain ⟨q_c, hqcA, hqc_ne⟩ := hex_cable
    have hqc_supp := hc_supp p₀ q_c hqc_ne
    have hqc_uniq : ∀ q ∈ A, c p₀ q ≠ 0 → q = q_c := by
      intro q hqA hq_ne
      have hq_supp := hc_supp p₀ q hq_ne
      have h1_zero : inner ℝ (p₀ - q) v₀ = 0 := by
        have ht := hq_supp.2.2.2.2.2
        have hqne : q ≠ p₀ := hq_supp.2.2.1.symm
        simpa [v, hqne] using ht
      have h2_zero : inner ℝ (p₀ - q_c) v₀ = 0 := by
        have ht := hqc_supp.2.2.2.2.2
        have hqcne : q_c ≠ p₀ := hqc_supp.2.2.1.symm
        simpa [v, hqcne] using ht
      have hn1 : ‖p₀ - q‖ = D := by rw [← dist_eq_norm]; exact hq_supp.2.2.2.2.1
      have hn2 : ‖p₀ - q_c‖ = D := by rw [← dist_eq_norm]; exact hqc_supp.2.2.2.2.1
      rcases eq_or_eq_neg_of_inner_zero_of_norm_eq hv₀ h1_zero h2_zero hn1 hn2 with heq' | hneg
      · have hsub : q_c - q = (p₀ - q) - (p₀ - q_c) := by abel
        rw [heq', sub_self] at hsub
        exact (sub_eq_zero.1 hsub).symm
      · exfalso
        have hdist_le : dist q q_c ≤ D :=
          Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hqA hqcA
        have hdist2 : dist q q_c = 2 * D := by
          have hsub : q - q_c = (p₀ - q_c) - (p₀ - q) := by abel
          rw [dist_eq_norm, hsub, hneg, sub_neg_eq_add, ← two_smul ℝ (p₀ - q_c), norm_smul,
            Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), hn2]
        linarith
    have hqc_val : c p₀ q_c = 1 := by
      rw [← hC_row]
      symm
      rw [Finset.sum_eq_single q_c]
      · intro q hqA hne
        by_contra hcne
        exact hne (hqc_uniq q hqA hcne)
      · intro h; exact absurd hqcA h
    have hc_sum_vec : ∑ q ∈ A, c p₀ q • (p₀ - q) = p₀ - q_c := by
      rw [Finset.sum_eq_single q_c]
      · rw [hqc_val, one_smul]
      · intro q hqA hne
        by_contra hsm
        have hcne : c p₀ q ≠ 0 := fun h => hsm (by simp [h])
        exact hne (hqc_uniq q hqA hcne)
      · intro h; exact absurd hqcA h
    have heq_p0 : ∑ q ∈ A, s p₀ q • (p₀ - q) = p₀ - q_c := by
      rw [← hc_sum_vec]
      exact heq p₀ (by rw [hS_eq]; exact Finset.mem_singleton_self p₀)
    have hnorm_le : D ≤ ∑ q ∈ A, s p₀ q := by
      calc D = dist p₀ q_c := hqc_supp.2.2.2.2.1.symm
        _ = ‖p₀ - q_c‖ := dist_eq_norm p₀ q_c
        _ = ‖∑ q ∈ A, s p₀ q • (p₀ - q)‖ := by rw [← heq_p0]
        _ ≤ ∑ q ∈ A, ‖s p₀ q • (p₀ - q)‖ := norm_sum_le A _
        _ = ∑ q ∈ A, s p₀ q := by
              refine Finset.sum_congr rfl fun q _ => ?_
              by_cases hne : s p₀ q = 0
              · simp [hne]
              · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hs_nn p₀ q), ← dist_eq_norm,
                  (hs_supp p₀ q hne).2.2.2.2.1, mul_one]
    linarith

/-- **Strictly Positive Local Equilibrium Stress at Every Vertex (`2B.2`, `∀ n ≥ 3`):**
Whenever `3 ≤ n` and `h n < ⊤`, EVERY vertex `p₀ ∈ A` of every `n`-minimiser `A` has at least one
unit neighbor (`(unitNeighbors A p₀).Nonempty`) and admits STRICTLY POSITIVE local weights
`s q > 0` (`q ∈ unitNeighbors A p₀`) and `c q > 0` (`q ∈ diamPartners A p₀`) in exact equilibrium
`∑_{q ∈ unitNeighbors A p₀} s q • (p₀ - q) = ∑_{q ∈ diamPartners A p₀} c q • (p₀ - q)`.

*(Erdős #103 cable-augmented analogue of local jamming, proved via Stiemke's theorem
`0 ∈ interior (convexHull ℝ generators)` from `no_single_vertex_unilateral_escape_of_h_lt_top`.)* -/
theorem exists_pos_local_stress_every_vertex_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
    (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p₀ : Plane} (hp₀ : p₀ ∈ A) :
    (unitNeighbors A p₀).Nonempty ∧
    ∃ (s c : Plane → ℝ),
      (∀ q ∈ unitNeighbors A p₀, 0 < s q) ∧
      (∀ q ∈ diamPartners A p₀, 0 < c q) ∧
      (∑ q ∈ unitNeighbors A p₀, s q • (p₀ - q) =
        ∑ q ∈ diamPartners A p₀, c q • (p₀ - q)) := by
  classical
  set U : Finset Plane := unitNeighbors A p₀
  set C : Finset Plane := diamPartners A p₀
  set D : ℝ := Metric.diam (A : Set Plane)
  -- First prove `U.Nonempty`: if `U = ∅`, either `C = ∅` (any `v₀ ≠ 0` escapes) or `q₀ ∈ C`
  -- gives `v₀ = q₀ - p₀ ≠ 0` shrinking EVERY cable in `C` (`2⟪q - p₀, q₀ - p₀⟫ ≥ D² > 0`).
  have hU_ne : U.Nonempty := by
    by_contra hU_emp
    rw [Finset.not_nonempty_iff_eq_empty] at hU_emp
    by_cases hC_ne : C.Nonempty
    · obtain ⟨q₀, hq₀⟩ := hC_ne
      obtain ⟨hq₀A, hq₀ne, hq₀D⟩ := mem_diamPartners.1 hq₀
      have hv₀_ne : q₀ - p₀ ≠ 0 := sub_ne_zero.2 hq₀ne
      have hv₀_zero : q₀ - p₀ = 0 := by
        apply no_single_vertex_unilateral_escape_of_h_lt_top hn hh hA hp₀ (q₀ - p₀)
        · intro q hq; rw [show unitNeighbors A p₀ = U from rfl, hU_emp] at hq; exact absurd hq (by simp)
        · intro q hq
          obtain ⟨hqA, _, hqD⟩ := mem_diamPartners.1 hq
          have hle : dist q q₀ ≤ D :=
            Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hqA hq₀A
          have hnn : 0 ≤ dist q q₀ := dist_nonneg
          have hsq : dist q q₀ ^ 2 ≤ D ^ 2 := by nlinarith only [hle, hnn, Metric.diam_nonneg (s := (A : Set Plane))]
          have hexp : dist q q₀ ^ 2 = dist q p₀ ^ 2 + dist q₀ p₀ ^ 2 -
              2 * inner ℝ (q - p₀) (q₀ - p₀) := by
            have hsub : q - q₀ = (q - p₀) - (q₀ - p₀) := by abel
            rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, hsub, norm_sub_sq_real]; ring
          rw [dist_comm q p₀, hqD, dist_comm q₀ p₀, hq₀D] at hexp
          have hpos : 0 ≤ inner ℝ (q - p₀) (q₀ - p₀) := by nlinarith only [hsq, hexp, sq_nonneg D]
          have hrev : p₀ - q = -(q - p₀) := by abel
          rw [hrev, inner_neg_left]
          linarith
      exact hv₀_ne hv₀_zero
    · rw [Finset.not_nonempty_iff_eq_empty] at hC_ne
      let v₀ : Plane := !₂[1, 0]
      have hv₀_ne : v₀ ≠ 0 := by
        intro h
        have := congrArg (fun f : Plane => f 0) h
        simp [v₀] at this
      have hv₀_zero : v₀ = 0 := by
        apply no_single_vertex_unilateral_escape_of_h_lt_top hn hh hA hp₀ v₀
        · intro q hq; rw [show unitNeighbors A p₀ = U from rfl, hU_emp] at hq; exact absurd hq (by simp)
        · intro q hq; rw [show diamPartners A p₀ = C from rfl, hC_ne] at hq; exact absurd hq (by simp)
      exact hv₀_ne hv₀_zero
  refine ⟨hU_ne, ?_⟩
  -- Apply 4-step Stiemke (`0 ∈ interior K`) on `I := U ⊕ C`.
  let gen : U ⊕ C → Plane := fun i =>
    match i with
    | Sum.inl q => p₀ - q.1
    | Sum.inr q => q.1 - p₀
  have hI_ne : Nonempty (U ⊕ C) := by
    obtain ⟨q₀, hq₀⟩ := hU_ne
    exact ⟨Sum.inl ⟨q₀, hq₀⟩⟩
  have hstrict_neg : ∀ v₀ : Plane, v₀ ≠ 0 → ∃ i : U ⊕ C, inner ℝ (gen i) v₀ < 0 := by
    intro v₀ hv₀
    by_contra hall
    push Not at hall
    have hv_zero : v₀ = 0 := by
      apply no_single_vertex_unilateral_escape_of_h_lt_top hn hh hA hp₀ v₀
      · intro q hq
        exact hall (Sum.inl ⟨q, hq⟩)
      · intro q hq
        have hge := hall (Sum.inr ⟨q, hq⟩)
        dsimp only [gen] at hge
        have hrev : p₀ - q = -(q - p₀) := by abel
        rw [hrev, inner_neg_left]
        linarith
    exact hv₀ hv_zero
  set K : Set Plane := convexHull ℝ (Set.range gen)
  -- Step 1: `0 ∈ K`.
  have h0_mem_K : (0 : Plane) ∈ K := by
    by_contra hnot
    have hclosed : IsClosed K := ((Set.finite_range gen).isCompact_convexHull (𝕜 := ℝ)).isClosed
    obtain ⟨L, u, hL0, hLK⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed hnot
    rw [map_zero] at hL0
    obtain ⟨v₀, hv₀_eq⟩ := exists_repr_plane_clm L
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      obtain ⟨i₀⟩ := hI_ne
      have hpos : 0 < L (gen i₀) :=
        hL0.trans (hLK _ (subset_convexHull ℝ _ ⟨i₀, rfl⟩))
      rw [hv₀_eq, h0, inner_zero_right] at hpos
      linarith
    obtain ⟨i, hi_neg⟩ := hstrict_neg v₀ hv₀_ne
    have hpos : 0 < L (gen i) := hL0.trans (hLK _ (subset_convexHull ℝ _ ⟨i, rfl⟩))
    rw [hv₀_eq] at hpos
    linarith
  -- Step 2: `interior K` is nonempty (`affineSpan ℝ (Set.range gen) = ⊤`).
  have haff_top : affineSpan ℝ (Set.range gen) = ⊤ := by
    by_contra hne
    have h0_aff : (0 : Plane) ∈ affineSpan ℝ (Set.range gen) :=
      convexHull_subset_affineSpan (Set.range gen) h0_mem_K
    have hdir_ne : (affineSpan ℝ (Set.range gen)).direction ≠ ⊤ := fun htop =>
      hne ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0, h0_aff⟩).1 htop)
    set W : Submodule ℝ Plane := (affineSpan ℝ (Set.range gen)).direction
    have hex_out : ∃ w₀ : Plane, w₀ ∉ W := by
      by_contra hall
      push Not at hall
      exact hdir_ne (Submodule.eq_top_iff'.2 hall)
    obtain ⟨w₀, hw₀⟩ := hex_out
    have hW_closed : IsClosed (W : Set Plane) := Submodule.isClosed_of_finiteDimensional W
    obtain ⟨L, u, hLw₀, hLW⟩ := geometric_hahn_banach_point_closed W.convex hW_closed hw₀
    have hL_zero_W : ∀ z ∈ W, L z = 0 := by
      intro z hz
      by_contra hnz
      have hval : u < L (((u - 1) / L z) • z) := hLW _ (W.smul_mem ((u - 1) / L z) hz)
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hnz] at hval
      linarith
    obtain ⟨v₀, hv₀_eq⟩ := exists_repr_plane_clm L
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      have hu_lt : u < 0 := by simpa only [map_zero] using hLW 0 W.zero_mem
      have hLw₀_zero : L w₀ = 0 := by rw [hv₀_eq, h0, inner_zero_right]
      linarith
    obtain ⟨i, hi_neg⟩ := hstrict_neg v₀ hv₀_ne
    have hmem_dir : gen i ∈ W := by
      have hsub := AffineSubspace.vsub_mem_direction
        (subset_affineSpan ℝ (Set.range gen) (Set.mem_range_self (f := gen) i)) h0_aff
      simpa only [vsub_eq_sub, sub_zero] using hsub
    have hzero_val : L (gen i) = 0 := hL_zero_W (gen i) hmem_dir
    rw [hv₀_eq] at hzero_val
    linarith
  have hint_ne : (interior K).Nonempty :=
    interior_convexHull_nonempty_iff_affineSpan_eq_top.2 haff_top
  -- Step 3: `0 ∈ interior K`.
  have h0_int : (0 : Plane) ∈ interior K := by
    by_contra hnot
    obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open (convex_convexHull ℝ _).interior
      isOpen_interior hnot
    rw [map_zero] at hL
    obtain ⟨v₀, hv₀_eq⟩ := exists_repr_plane_clm L
    have hv₀_ne : v₀ ≠ 0 := by
      intro h0
      obtain ⟨z, hz⟩ := hint_ne
      have hpos := hL z hz
      rw [hv₀_eq, h0, inner_zero_right] at hpos
      linarith
    have hK_nonneg : ∀ z ∈ K, 0 ≤ L z := by
      have hsub : K ⊆ closure (interior K) := by
        rw [(convex_convexHull ℝ _).closure_interior_eq_closure_of_nonempty_interior hint_ne]
        exact subset_closure
      intro z hz
      have hclosed_half : IsClosed {w : Plane | 0 ≤ L w} :=
        isClosed_le continuous_const L.continuous
      have hinc_half : interior K ⊆ {w : Plane | 0 ≤ L w} := fun w hw => (hL w hw).le
      exact (closure_minimal hinc_half hclosed_half) (hsub hz)
    obtain ⟨i, hi_neg⟩ := hstrict_neg v₀ hv₀_ne
    have hge := hK_nonneg (gen i) (subset_convexHull ℝ _ ⟨i, rfl⟩)
    rw [hv₀_eq] at hge
    linarith
  -- Step 4: Sum per-generator strictly positive witnesses from `Metric.ball 0 r ⊆ interior K`.
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.1 isOpen_interior 0 h0_int
  have hper_gen : ∀ i₀ : U ⊕ C, ∃ w : U ⊕ C → ℝ,
      (∀ i, 0 ≤ w i) ∧ 0 < w i₀ ∧ ∑ i : U ⊕ C, w i • gen i = 0 := by
    intro i₀
    set ε : ℝ := r / (2 * (‖gen i₀‖ + 1))
    have hε_pos : 0 < ε := div_pos hr_pos (by positivity)
    have hmem_ball : -(ε • gen i₀) ∈ Metric.ball (0 : Plane) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
      have hmul : ε * (‖gen i₀‖ + 1) = r / 2 := by
        dsimp only [ε]; field_simp [show (‖gen i₀‖ + 1) ≠ 0 by positivity]
      nlinarith only [hmul, hε_pos, hr_pos, norm_nonneg (gen i₀)]
    have hmem_K : -(ε • gen i₀) ∈ K := interior_subset (hr_ball hmem_ball)
    dsimp only [K] at hmem_K
    rw [convexHull_range_eq_exists_affineCombination] at hmem_K
    obtain ⟨ι_fin, w0, hw0_nn, hw0_sum, hcomb⟩ := hmem_K
    have hlin : ∑ i ∈ ι_fin, w0 i • gen i = -(ε • gen i₀) := by
      rwa [Finset.affineCombination_eq_linear_combination ι_fin gen w0 hw0_sum] at hcomb
    let w : U ⊕ C → ℝ := fun i => (if i ∈ ι_fin then w0 i else 0) + (if i = i₀ then ε else 0)
    refine ⟨w, ?_, ?_, ?_⟩
    · intro i; dsimp only [w]
      split_ifs with h1 h2 h3
      · linarith [hw0_nn i h1]
      · linarith [hw0_nn i h1]
      · linarith
      · norm_num
    · dsimp only [w]; simp only [↓reduceIte]
      split_ifs with h1
      · linarith [hw0_nn i₀ h1]
      · linarith
    · dsimp only [w]; simp_rw [add_smul]; rw [Finset.sum_add_distrib]
      have h1 : ∑ i : U ⊕ C, (if i ∈ ι_fin then w0 i else 0) • gen i = -(ε • gen i₀) := by
        calc ∑ i : U ⊕ C, (if i ∈ ι_fin then w0 i else 0) • gen i
            = ∑ i ∈ Finset.univ.filter (fun i : U ⊕ C => i ∈ ι_fin), w0 i • gen i := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
          _ = ∑ i ∈ ι_fin, w0 i • gen i := by congr 1; ext i; simp
          _ = -(ε • gen i₀) := hlin
      have h2 : ∑ i : U ⊕ C, (if i = i₀ then ε else 0) • gen i = ε • gen i₀ := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hi; simp [hi]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      rw [h1, h2, neg_add_cancel]
  choose wF hwF_nn hwF_pos hwF_zero using hper_gen
  let W : U ⊕ C → ℝ := fun i => ∑ i₀ : U ⊕ C, wF i₀ i
  have hW_pos : ∀ i : U ⊕ C, 0 < W i := fun i =>
    lt_of_lt_of_le (hwF_pos i) (Finset.single_le_sum (fun i₀ _ => hwF_nn i₀ i) (Finset.mem_univ i))
  have hW_zero : ∑ i : U ⊕ C, W i • gen i = 0 := by
    dsimp only [W]
    simp_rw [Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i₀ _ => hwF_zero i₀
  let s : Plane → ℝ := fun q => if hq : q ∈ U then W (Sum.inl ⟨q, hq⟩) else 0
  let c : Plane → ℝ := fun q => if hq : q ∈ C then W (Sum.inr ⟨q, hq⟩) else 0
  refine ⟨s, c, ?_, ?_, ?_⟩
  · intro q hq; simp only [s, hq, ↓reduceDIte]; exact hW_pos _
  · intro q hq; simp only [c, hq, ↓reduceDIte]; exact hW_pos _
  · rw [Fintype.sum_sum_type] at hW_zero
    have hL : ∑ q : U, W (Sum.inl q) • gen (Sum.inl q) = ∑ q ∈ U, s q • (p₀ - q) := by
      rw [← Finset.sum_coe_sort U]
      refine Finset.sum_congr rfl fun q _ => by simp only [s, gen, q.2, ↓reduceDIte]
    have hR : ∑ q : C, W (Sum.inr q) • gen (Sum.inr q) = -(∑ q ∈ C, c q • (p₀ - q)) := by
      rw [← Finset.sum_coe_sort C, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [c, gen, q.2, ↓reduceDIte]
      rw [show q.1 - p₀ = -(p₀ - q.1) by abel, smul_neg]
    rw [hL, hR] at hW_zero
    exact eq_of_sub_eq_zero (by rwa [sub_eq_add_neg])

/-! ### 4. Hierarchical Sequential Rattler Lifting (`2C.1` & `2C.2`, Arbitrary Unit-Separated `A`) -/

/-- A valid multi-round (or single-vertex) strict unilateral rattler-peeling sequence building `A`
from a core `S₁` in reverse peeling order (`rounds = []` gives `A = S₁`; `cons (R, w) rest` adds
a disjoint round `R` where every `p ∈ R` has a strict unilateral escape `w p` against ALL other
points in `S_below ∪ R`, including same-round rattlers). -/
inductive IsRattlerPeelingSequence (D : ℝ) (S₁ : Finset Plane) :
    List (Finset Plane × (Plane → Plane)) → Finset Plane → Prop where
  | nil : IsRattlerPeelingSequence D S₁ [] S₁
  | cons {R : Finset Plane} {w : Plane → Plane} {rest : List (Finset Plane × (Plane → Plane))}
      {S_below : Finset Plane}
      (hrest : IsRattlerPeelingSequence D S₁ rest S_below)
      (hdisj : Disjoint R S_below)
      (hstrut : ∀ p ∈ R, ∀ q ∈ S_below ∪ R, p ≠ q → dist p q = 1 →
        (0 : ℝ) < inner ℝ (p - q) (w p))
      (hcable : ∀ p ∈ R, ∀ q ∈ S_below ∪ R, p ≠ q → dist p q = D →
        inner ℝ (p - q) (w p) < 0) :
      IsRattlerPeelingSequence D S₁ ((R, w) :: rest) (S_below ∪ R)

lemma IsRattlerPeelingSequence.subset_core {D : ℝ} {S₁ : Finset Plane}
    {rounds : List (Finset Plane × (Plane → Plane))} {A : Finset Plane}
    (hseq : IsRattlerPeelingSequence D S₁ rounds A) : S₁ ⊆ A := by
  induction hseq with
  | nil => exact Finset.Subset.refl _
  | cons _ _ _ _ ih => exact ih.trans Finset.subset_union_left

/-- Core hierarchical inductive lifter: lifts any `(v, a)` on `S₁` through a valid
`IsRattlerPeelingSequence D S₁ rounds A`, choosing an explicit per-round scaling `M_r > 0` at each
attachment step (`a_lift = 0` off `S₁`), so every active edge in `A` with at least one endpoint
outside `S₁` is strictly first-order releasing (`0 < ⟪p - q, Δv_lift⟫` on unit struts,
`⟪p - q, Δv_lift⟫ < 0` on `D`-cables). -/
theorem exists_rattler_lifted_velocities {D : ℝ} {S₁ A : Finset Plane}
    {rounds : List (Finset Plane × (Plane → Plane))}
    (hseq : IsRattlerPeelingSequence D S₁ rounds A) (v a : Plane → Plane) :
    ∃ v_lift a_lift : Plane → Plane,
      (∀ p ∈ S₁, v_lift p = v p ∧ a_lift p = a p) ∧
      (∀ p ∈ A, p ∉ S₁ → a_lift p = 0) ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → (p ∉ S₁ ∨ q ∉ S₁) → dist p q = 1 →
        (0 : ℝ) < inner ℝ (p - q) (v_lift p - v_lift q)) ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → (p ∉ S₁ ∨ q ∉ S₁) → dist p q = D →
        inner ℝ (p - q) (v_lift p - v_lift q) < 0) := by
  classical
  induction hseq with
  | nil =>
    refine ⟨v, a, fun _ _ => ⟨rfl, rfl⟩, fun p hp hnot => absurd hp hnot, ?_, ?_⟩
    · intro p hp q hq _ hnot; rcases hnot with h | h <;> [exact absurd hp h; exact absurd hq h]
    · intro p hp q hq _ hnot; rcases hnot with h | h <;> [exact absurd hp h; exact absurd hq h]
  | @cons R w rest S_below hrest hdisj hR_strut hR_cable ih =>
    obtain ⟨v_b, a_b, hcore_b, ha0_b, hstr_b, hcab_b⟩ := ih
    have hS1_sub : S₁ ⊆ S_below := hrest.subset_core
    -- Per-round hierarchical scaling `M > 0` dominating all cross edges `R × S_below`.
    let term : Plane → Plane → ℝ := fun p q =>
      (if p ≠ q ∧ dist p q = 1 then (|inner ℝ (p - q) (v_b q)| + 1) / inner ℝ (p - q) (w p) else 0) +
      (if p ≠ q ∧ dist p q = D then (|inner ℝ (p - q) (v_b q)| + 1) / (-inner ℝ (p - q) (w p)) else 0)
    have hterm_nn : ∀ p ∈ R, ∀ q ∈ S_below, 0 ≤ term p q := by
      intro p hp q hq
      dsimp only [term]
      apply add_nonneg
      · split_ifs with h
        · have hpos := hR_strut p hp q (Finset.mem_union_left R hq) h.1 h.2
          exact div_nonneg (by linarith [abs_nonneg (inner ℝ (p - q) (v_b q))]) hpos.le
        · exact le_rfl
      · split_ifs with h
        · have hneg := hR_cable p hp q (Finset.mem_union_left R hq) h.1 h.2
          exact div_nonneg (by linarith [abs_nonneg (inner ℝ (p - q) (v_b q))]) (by linarith)
        · exact le_rfl
    set M : ℝ := 1 + ∑ p ∈ R, ∑ q ∈ S_below, term p q
    have hM_pos : 0 < M := by
      have hnn : 0 ≤ ∑ p ∈ R, ∑ q ∈ S_below, term p q :=
        Finset.sum_nonneg fun p hp => Finset.sum_nonneg fun q hq => hterm_nn p hp q hq
      dsimp only [M]; linarith
    have hM_ge_term : ∀ p ∈ R, ∀ q ∈ S_below, term p q ≤ M := by
      intro p hp q hq
      have h1 : term p q ≤ ∑ q' ∈ S_below, term p q' :=
        Finset.single_le_sum (fun q' hq' => hterm_nn p hp q' hq') hq
      have h2 : ∑ q' ∈ S_below, term p q' ≤ ∑ p' ∈ R, ∑ q' ∈ S_below, term p' q' :=
        Finset.single_le_sum (fun p' hp' => Finset.sum_nonneg fun q' hq' => hterm_nn p' hp' q' hq') hp
      dsimp only [M]; linarith
    let v' : Plane → Plane := fun p => if p ∈ R then M • w p else v_b p
    let a' : Plane → Plane := fun p => if p ∈ R then 0 else a_b p
    have hR_not_below : ∀ p ∈ R, p ∉ S_below := fun p hp hpb =>
      Finset.disjoint_left.1 hdisj hp hpb
    have hbelow_not_R : ∀ p ∈ S_below, p ∉ R := fun p hpb hpR =>
      Finset.disjoint_left.1 hdisj hpR hpb
    -- Cross-pair helper for `p ∈ R, q ∈ S_below`.
    have hcross_strut : ∀ p ∈ R, ∀ q ∈ S_below, p ≠ q → dist p q = 1 →
        (0 : ℝ) < inner ℝ (p - q) (v' p - v' q) := by
      intro p hp q hq hpq hd1
      simp only [v', hp, hbelow_not_R q hq, ↓reduceIte]
      rw [inner_sub_right, real_inner_smul_right]
      have hwp : 0 < inner ℝ (p - q) (w p) := hR_strut p hp q (Finset.mem_union_left R hq) hpq hd1
      have hterm_ge : (|inner ℝ (p - q) (v_b q)| + 1) / inner ℝ (p - q) (w p) ≤ term p q := by
        dsimp only [term]
        have h1eq : (if p ≠ q ∧ dist p q = 1 then
            (|inner ℝ (p - q) (v_b q)| + 1) / inner ℝ (p - q) (w p) else 0) =
            (|inner ℝ (p - q) (v_b q)| + 1) / inner ℝ (p - q) (w p) := by
          split_ifs with h
          · rfl
          · exact absurd ⟨hpq, hd1⟩ h
        have h2nn : 0 ≤ if p ≠ q ∧ dist p q = D then
            (|inner ℝ (p - q) (v_b q)| + 1) / (-inner ℝ (p - q) (w p)) else 0 := by
          split_ifs with h
          · have hneg := hR_cable p hp q (Finset.mem_union_left R hq) h.1 h.2
            exact div_nonneg (by linarith [abs_nonneg (inner ℝ (p - q) (v_b q))]) (by linarith)
          · exact le_rfl
        linarith
      have hM_ge : (|inner ℝ (p - q) (v_b q)| + 1) / inner ℝ (p - q) (w p) ≤ M :=
        hterm_ge.trans (hM_ge_term p hp q hq)
      have hmul : |inner ℝ (p - q) (v_b q)| + 1 ≤ M * inner ℝ (p - q) (w p) :=
        (div_le_iff₀ hwp).1 hM_ge
      linarith [le_abs_self (inner ℝ (p - q) (v_b q))]
    have hcross_cable : ∀ p ∈ R, ∀ q ∈ S_below, p ≠ q → dist p q = D →
        inner ℝ (p - q) (v' p - v' q) < 0 := by
      intro p hp q hq hpq hdD
      simp only [v', hp, hbelow_not_R q hq, ↓reduceIte]
      rw [inner_sub_right, real_inner_smul_right]
      have hwn : inner ℝ (p - q) (w p) < 0 := hR_cable p hp q (Finset.mem_union_left R hq) hpq hdD
      have hterm_ge : (|inner ℝ (p - q) (v_b q)| + 1) / (-inner ℝ (p - q) (w p)) ≤ term p q := by
        dsimp only [term]
        have h2eq : (if p ≠ q ∧ dist p q = D then
            (|inner ℝ (p - q) (v_b q)| + 1) / (-inner ℝ (p - q) (w p)) else 0) =
            (|inner ℝ (p - q) (v_b q)| + 1) / (-inner ℝ (p - q) (w p)) := by
          split_ifs with h
          · rfl
          · exact absurd ⟨hpq, hdD⟩ h
        have h1nn : 0 ≤ if p ≠ q ∧ dist p q = 1 then
            (|inner ℝ (p - q) (v_b q)| + 1) / inner ℝ (p - q) (w p) else 0 := by
          split_ifs with h
          · have hpos := hR_strut p hp q (Finset.mem_union_left R hq) h.1 h.2
            exact div_nonneg (by linarith [abs_nonneg (inner ℝ (p - q) (v_b q))]) hpos.le
          · exact le_rfl
        linarith
      have hM_ge : (|inner ℝ (p - q) (v_b q)| + 1) / (-inner ℝ (p - q) (w p)) ≤ M :=
        hterm_ge.trans (hM_ge_term p hp q hq)
      have hmul : |inner ℝ (p - q) (v_b q)| + 1 ≤ M * (-inner ℝ (p - q) (w p)) :=
        (div_le_iff₀ (by linarith)).1 hM_ge
      linarith [neg_abs_le (inner ℝ (p - q) (v_b q))]
    have hflip : ∀ p q : Plane,
        inner ℝ (p - q) (v' p - v' q) = inner ℝ (q - p) (v' q - v' p) := by
      intro p q
      rw [show p - q = -(q - p) by abel, show v' p - v' q = -(v' q - v' p) by abel,
        inner_neg_left, inner_neg_right, neg_neg]
    refine ⟨v', a', ?_, ?_, ?_, ?_⟩
    · intro p hpS1
      have hpR : p ∉ R := hbelow_not_R p (hS1_sub hpS1)
      simp only [v', a', hpR, ↓reduceIte]
      exact hcore_b p hpS1
    · intro p hpU hpNotS1
      rcases Finset.mem_union.1 hpU with hpB | hpR
      · simp only [a', hbelow_not_R p hpB, ↓reduceIte]
        exact ha0_b p hpB hpNotS1
      · simp [a', hpR]
    · intro p hpU q hqU hpq hnotS1 hd1
      rcases Finset.mem_union.1 hpU with hpB | hpR <;>
        rcases Finset.mem_union.1 hqU with hqB | hqR
      · simp only [v', hbelow_not_R p hpB, hbelow_not_R q hqB, ↓reduceIte]
        exact hstr_b p hpB q hqB hpq hnotS1 hd1
      · rw [hflip]
        exact hcross_strut q hqR p hpB hpq.symm (by rwa [dist_comm])
      · exact hcross_strut p hpR q hqB hpq hd1
      · -- Both `p, q ∈ R`: same-round mutual escapes add positively for ANY `M > 0` (`N5.2`).
        simp only [v', hpR, hqR, ↓reduceIte, ← smul_sub, real_inner_smul_right, inner_sub_right]
        have h1 : 0 < inner ℝ (p - q) (w p) := hR_strut p hpR q (Finset.mem_union_right _ hqR) hpq hd1
        have h2 : 0 < inner ℝ (q - p) (w q) :=
          hR_strut q hqR p (Finset.mem_union_right _ hpR) hpq.symm (by rwa [dist_comm])
        have hneg : inner ℝ (p - q) (w q) = -inner ℝ (q - p) (w q) := by
          rw [show p - q = -(q - p) by abel, inner_neg_left]
        rw [hneg]
        nlinarith only [hM_pos, h1, h2]
    · intro p hpU q hqU hpq hnotS1 hdD
      rcases Finset.mem_union.1 hpU with hpB | hpR <;>
        rcases Finset.mem_union.1 hqU with hqB | hqR
      · simp only [v', hbelow_not_R p hpB, hbelow_not_R q hqB, ↓reduceIte]
        exact hcab_b p hpB q hqB hpq hnotS1 hdD
      · rw [hflip]
        exact hcross_cable q hqR p hpB hpq.symm (by rwa [dist_comm])
      · exact hcross_cable p hpR q hqB hpq hdD
      · simp only [v', hpR, hqR, ↓reduceIte, ← smul_sub, real_inner_smul_right, inner_sub_right]
        have h1 : inner ℝ (p - q) (w p) < 0 := hR_cable p hpR q (Finset.mem_union_right _ hqR) hpq hdD
        have h2 : inner ℝ (q - p) (w q) < 0 :=
          hR_cable q hqR p (Finset.mem_union_right _ hpR) hpq.symm (by rwa [dist_comm])
        have hneg : inner ℝ (p - q) (w q) = -inner ℝ (q - p) (w q) := by
          rw [show p - q = -(q - p) by abel, inner_neg_left]
        rw [hneg]
        nlinarith only [hM_pos, h1, h2]

/-! ### 4b. Quadratic-Arc Helpers for Arbitrary Finite Unit-Separated `A` -/

private lemma dist_sq_qarc_local (p q vp vq ap aq : Plane) (t : ℝ) :
    dist (p + t • vp + ((1 / 2 : ℝ) * t ^ 2) • ap)
         (q + t • vq + ((1 / 2 : ℝ) * t ^ 2) • aq) ^ 2 =
      dist p q ^ 2
        + 2 * t * inner ℝ (p - q) (vp - vq)
        + t ^ 2 * (‖vp - vq‖ ^ 2 + inner ℝ (p - q) (ap - aq))
        + t ^ 3 * inner ℝ (vp - vq) (ap - aq)
        + (1 / 4 : ℝ) * t ^ 4 * ‖ap - aq‖ ^ 2 := by
  have hsub :
      (p + t • vp + ((1 / 2 : ℝ) * t ^ 2) • ap) -
      (q + t • vq + ((1 / 2 : ℝ) * t ^ 2) • aq) =
      ((p - q) + t • (vp - vq)) + ((1 / 2 : ℝ) * t ^ 2) • (ap - aq) := by
    rw [smul_sub, smul_sub]; abel
  rw [dist_eq_norm, dist_eq_norm, hsub, norm_add_sq_real, norm_add_sq_real]
  rw [inner_add_left, real_inner_smul_right, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs]
  ring

private lemma dist_qarc_disp_local (p q vp vq ap aq : Plane) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ‖((p + t • vp + ((1 / 2 : ℝ) * t ^ 2) • ap) -
      (q + t • vq + ((1 / 2 : ℝ) * t ^ 2) • aq)) - (p - q)‖ ≤
      t * (‖vp - vq‖ + ‖ap - aq‖) := by
  have hsub :
      ((p + t • vp + ((1 / 2 : ℝ) * t ^ 2) • ap) -
       (q + t • vq + ((1 / 2 : ℝ) * t ^ 2) • aq)) - (p - q) =
      t • (vp - vq) + ((1 / 2 : ℝ) * t ^ 2) • (ap - aq) := by
    rw [smul_sub, smul_sub]; abel
  rw [hsub]
  calc ‖t • (vp - vq) + ((1 / 2 : ℝ) * t ^ 2) • (ap - aq)‖
      ≤ ‖t • (vp - vq)‖ + ‖((1 / 2 : ℝ) * t ^ 2) • (ap - aq)‖ := norm_add_le _ _
    _ = t * ‖vp - vq‖ + ((1 / 2 : ℝ) * t ^ 2) * ‖ap - aq‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos ht0, abs_of_nonneg (by positivity)]
    _ ≤ t * (‖vp - vq‖ + ‖ap - aq‖) := by
          have ht2 : (1 / 2 : ℝ) * t ^ 2 ≤ t := by nlinarith only [ht0, ht1]
          nlinarith only [ht2, norm_nonneg (ap - aq)]

/-- **Hierarchical Rattler-Lifted Quadratic Release (`2C.1`, arbitrary finite unit-separated `A`):**
Given ANY finite unit-separated point set `A` (`IsSeparated' 1 (A : Set Plane)` — NO `IsMinimiser`
hypothesis), a valid `IsRattlerPeelingSequence (Metric.diam A) S₁ rounds A`, and core `(v, a)` on
`S₁` satisfying the `S₁`-internal quadratic strut & cable release conditions, there exist lifted
fields `(v_lift, a_lift)` extending `(v, a)` on `S₁` with `a_lift = 0` on `A \ S₁` such that ALL
full-`A` quadratic strut & cable release conditions hold simultaneously. Moreover, whenever `(v_lift, a_lift)` is non-constant on `A`, there exists `δ > 0` such that
for all `t ∈ (0, δ)`, `A.image (γ t)` is unit-separated with `A.card` points and
`diam (A.image (γ t)) ≤ diam A`; on minimisers this yields `h n = ⊤` (see `lift_rattlers_h_eq_top`). -/
theorem lift_rattlers_quadratic_release {S₁ A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane))
    {rounds : List (Finset Plane × (Plane → Plane))}
    (hseq : IsRattlerPeelingSequence (Metric.diam (A : Set Plane)) S₁ rounds A)
    (v a : Plane → Plane)
    (hstrut_S1 : ∀ p ∈ S₁, ∀ q ∈ S₁, p ≠ q → dist p q = 1 →
      (0 : ℝ) < inner ℝ (p - q) (v p - v q) ∨
      (inner ℝ (p - q) (v p - v q) = 0 ∧
        ((0 : ℝ) < ‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) ∨
         (‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) = 0 ∧
          (0 : ℝ) ≤ inner ℝ (v p - v q) (a p - a q)))))
    (hcable_S1 : ∀ p ∈ S₁, ∀ q ∈ S₁, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
      inner ℝ (p - q) (v p - v q) < 0 ∨
      (inner ℝ (p - q) (v p - v q) = 0 ∧
        ‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) < 0) ∨
      (v p = v q ∧ a p = a q)) :
    ∃ v_lift a_lift : Plane → Plane,
      (∀ p ∈ S₁, v_lift p = v p ∧ a_lift p = a p) ∧
      (∀ p ∈ A, p ∉ S₁ → a_lift p = 0) ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 →
        (0 : ℝ) < inner ℝ (p - q) (v_lift p - v_lift q) ∨
        (inner ℝ (p - q) (v_lift p - v_lift q) = 0 ∧
          ((0 : ℝ) < ‖v_lift p - v_lift q‖ ^ 2 + inner ℝ (p - q) (a_lift p - a_lift q) ∨
           (‖v_lift p - v_lift q‖ ^ 2 + inner ℝ (p - q) (a_lift p - a_lift q) = 0 ∧
            (0 : ℝ) ≤ inner ℝ (v_lift p - v_lift q) (a_lift p - a_lift q))))) ∧
      (∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
        inner ℝ (p - q) (v_lift p - v_lift q) < 0 ∨
        (inner ℝ (p - q) (v_lift p - v_lift q) = 0 ∧
          ‖v_lift p - v_lift q‖ ^ 2 + inner ℝ (p - q) (a_lift p - a_lift q) < 0) ∨
        (v_lift p = v_lift q ∧ a_lift p = a_lift q)) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo 0 δ,
        let γ : Plane → Plane := fun p => p + t • v_lift p + ((1 / 2 : ℝ) * t ^ 2) • a_lift p
        A.image γ ∈ separatedSets A.card ∧
        Metric.diam ((A.image γ : Finset Plane) : Set Plane) ≤ Metric.diam (A : Set Plane)) := by
  classical
  obtain ⟨v_lift, a_lift, hcore, ha0, hstr_out, hcab_out⟩ :=
    exists_rattler_lifted_velocities hseq v a
  have hstrut_A : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 →
      (0 : ℝ) < inner ℝ (p - q) (v_lift p - v_lift q) ∨
      (inner ℝ (p - q) (v_lift p - v_lift q) = 0 ∧
        ((0 : ℝ) < ‖v_lift p - v_lift q‖ ^ 2 + inner ℝ (p - q) (a_lift p - a_lift q) ∨
         (‖v_lift p - v_lift q‖ ^ 2 + inner ℝ (p - q) (a_lift p - a_lift q) = 0 ∧
          (0 : ℝ) ≤ inner ℝ (v_lift p - v_lift q) (a_lift p - a_lift q)))) := by
    intro p hp q hq hpq hd1
    by_cases hboth : p ∈ S₁ ∧ q ∈ S₁
    · rw [(hcore p hboth.1).1, (hcore q hboth.2).1, (hcore p hboth.1).2, (hcore q hboth.2).2]
      exact hstrut_S1 p hboth.1 q hboth.2 hpq hd1
    · have hnot : p ∉ S₁ ∨ q ∉ S₁ := by tauto
      exact Or.inl (hstr_out p hp q hq hpq hnot hd1)
  have hcable_A : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
      inner ℝ (p - q) (v_lift p - v_lift q) < 0 ∨
      (inner ℝ (p - q) (v_lift p - v_lift q) = 0 ∧
        ‖v_lift p - v_lift q‖ ^ 2 + inner ℝ (p - q) (a_lift p - a_lift q) < 0) ∨
      (v_lift p = v_lift q ∧ a_lift p = a_lift q) := by
    intro p hp q hq hpq hdD
    by_cases hboth : p ∈ S₁ ∧ q ∈ S₁
    · rw [(hcore p hboth.1).1, (hcore q hboth.2).1, (hcore p hboth.1).2, (hcore q hboth.2).2]
      exact hcable_S1 p hboth.1 q hboth.2 hpq hdD
    · have hnot : p ∉ S₁ ∨ q ∉ S₁ := by tauto
      exact Or.inl (hcab_out p hp q hq hpq hnot hdD)
  refine ⟨v_lift, a_lift, hcore, ha0, hstrut_A, hcable_A, ?_⟩
  set D : ℝ := Metric.diam (A : Set Plane)
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  have hAsep := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep
  set P : Finset (Plane × Plane) := (A ×ˢ A).filter (fun e => e.1 ≠ e.2)
  by_cases hP_ne : P.Nonempty
  · let pairBound : Plane × Plane → ℝ := fun e =>
      let d := dist e.1 e.2
      let b1 := inner ℝ (e.1 - e.2) (v_lift e.1 - v_lift e.2)
      let b2 := ‖v_lift e.1 - v_lift e.2‖ ^ 2 + inner ℝ (e.1 - e.2) (a_lift e.1 - a_lift e.2)
      let b3 := inner ℝ (v_lift e.1 - v_lift e.2) (a_lift e.1 - a_lift e.2)
      let b4 := (1 / 4 : ℝ) * ‖a_lift e.1 - a_lift e.2‖ ^ 2
      let Mlin := ‖v_lift e.1 - v_lift e.2‖ + ‖a_lift e.1 - a_lift e.2‖ + 1
      let sepB :=
        if d = 1 then
          if 0 < b1 then min 1 (2 * b1 / (|b2| + |b3| + 1))
          else if 0 < b2 then min 1 (b2 / (|b3| + 1))
          else 1
        else min 1 ((d - 1) / Mlin)
      let cabB :=
        if d = D then
          if b1 < 0 then min 1 ((-2 * b1) / (|b2| + |b3| + b4 + 1))
          else if b2 < 0 then min 1 ((-b2) / (|b3| + b4 + 1))
          else 1
        else min 1 ((D - d) / Mlin)
      min sepB cabB
    have hpb_pos : ∀ e ∈ P, 0 < pairBound e := by
      intro e he
      rcases Finset.mem_filter.1 he with ⟨hmem, hne⟩
      rcases Finset.mem_product.1 hmem with ⟨hp, hq⟩
      have hd_ge1 : 1 ≤ dist e.1 e.2 := hAsep hp hq hne
      have hd_leD : dist e.1 e.2 ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
      have hMlin : 0 < ‖v_lift e.1 - v_lift e.2‖ + ‖a_lift e.1 - a_lift e.2‖ + 1 := by
        linarith [norm_nonneg (v_lift e.1 - v_lift e.2), norm_nonneg (a_lift e.1 - a_lift e.2)]
      dsimp only [pairBound]
      apply lt_min
      · split_ifs with h1 hb1 hb2
        · exact lt_min one_pos (div_pos (by linarith) (by positivity))
        · exact lt_min one_pos (div_pos hb2 (by positivity))
        · exact one_pos
        · exact lt_min one_pos (div_pos (sub_pos.2 (lt_of_le_of_ne hd_ge1 (Ne.symm h1))) hMlin)
      · split_ifs with hD hb1 hb2
        · exact lt_min one_pos (div_pos (by linarith) (by positivity))
        · exact lt_min one_pos (div_pos (by linarith) (by positivity))
        · exact one_pos
        · exact lt_min one_pos (div_pos (sub_pos.2 (lt_of_le_of_ne hd_leD hD)) hMlin)
    set δ : ℝ := min 1 ((P.image pairBound).min' (hP_ne.image pairBound))
    have hδ_pos : 0 < δ := by
      apply lt_min one_pos
      obtain ⟨e, heP, heq⟩ := Finset.mem_image.1 ((P.image pairBound).min'_mem (hP_ne.image pairBound))
      rw [← heq]; exact hpb_pos e heP
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    refine ⟨δ, hδ_pos, fun t ht => ?_⟩
    let γ : Plane → Plane := fun p => p + t • v_lift p + ((1 / 2 : ℝ) * t ^ 2) • a_lift p
    have ht1 : t ≤ 1 := le_trans ht.2.le hδ_le1
    have hpair_ok : ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
        (1 : ℝ) ≤ dist (γ p) (γ q) ∧ dist (γ p) (γ q) ≤ D := by
      intro p hp q hq hpq
      have heP : (p, q) ∈ P := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq⟩
      have ht_lt : t < pairBound (p, q) :=
        lt_of_lt_of_le ht.2
          (le_trans (min_le_right _ _) (Finset.min'_le _ _ (Finset.mem_image_of_mem pairBound heP)))
      set b1 : ℝ := inner ℝ (p - q) (v_lift p - v_lift q)
      set b2 : ℝ := ‖v_lift p - v_lift q‖ ^ 2 + inner ℝ (p - q) (a_lift p - a_lift q)
      set b3 : ℝ := inner ℝ (v_lift p - v_lift q) (a_lift p - a_lift q)
      set b4 : ℝ := (1 / 4 : ℝ) * ‖a_lift p - a_lift q‖ ^ 2
      have hb4_nn : 0 ≤ b4 := by dsimp only [b4]; positivity
      have hflow : dist (γ p) (γ q) ^ 2 =
          dist p q ^ 2 + 2 * t * b1 + t ^ 2 * b2 + t ^ 3 * b3 + t ^ 4 * b4 := by
        have h := dist_sq_qarc_local p q (v_lift p) (v_lift q) (a_lift p) (a_lift q) t
        dsimp only [γ, b1, b2, b3, b4] at h ⊢
        linarith
      have hdisp := dist_qarc_disp_local p q (v_lift p) (v_lift q) (a_lift p) (a_lift q) ht.1 ht1
      have hMlin : 0 < ‖v_lift p - v_lift q‖ + ‖a_lift p - a_lift q‖ + 1 := by
        linarith [norm_nonneg (v_lift p - v_lift q), norm_nonneg (a_lift p - a_lift q)]
      have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith only [ht.1, ht1]
      have ht3_le2 : t ^ 3 ≤ t ^ 2 := by nlinarith only [ht.1, ht1, sq_nonneg t]
      have ht4_le2 : t ^ 4 ≤ t ^ 2 := by nlinarith only [ht2_le1, sq_nonneg t]
      have ht4_le3 : t ^ 4 ≤ t ^ 3 := by nlinarith only [ht.1, ht1, pow_nonneg ht.1.le 3]
      constructor
      · have ht_sep := lt_of_lt_of_le ht_lt (min_le_left _ _)
        dsimp only [pairBound] at ht_sep
        by_cases h1 : dist p q = 1
        · simp only [h1, ↓reduceIte] at ht_sep
          have hsq : 1 ≤ dist (γ p) (γ q) ^ 2 := by
            rw [hflow, h1, one_pow]
            rcases hstrut_A p hp q hq hpq h1 with hb1_pos | ⟨hb1_eq, hb2_pos | ⟨hb2_eq, hb3_nn⟩⟩
            · change 0 < b1 at hb1_pos
              have ht_sep' : t < if 0 < b1 then min 1 (2 * b1 / (|b2| + |b3| + 1))
                  else if 0 < b2 then min 1 (b2 / (|b3| + 1)) else 1 := ht_sep
              simp only [hb1_pos, ↓reduceIte] at ht_sep'
              have hdiv : t < 2 * b1 / (|b2| + |b3| + 1) :=
                lt_of_lt_of_le ht_sep' (min_le_right _ _)
              have hmul : t * (|b2| + |b3| + 1) < 2 * b1 := (lt_div_iff₀ (by positivity)).1 hdiv
              have h2b : -(|b2| * t ^ 2) ≤ t ^ 2 * b2 := by
                have := neg_abs_le b2; nlinarith only [this, sq_nonneg t]
              have h3b : -(|b3| * t ^ 3) ≤ t ^ 3 * b3 := by
                have := neg_abs_le b3; nlinarith only [this, pow_nonneg ht.1.le 3]
              have h3b' : |b3| * t ^ 3 ≤ |b3| * t ^ 2 :=
                mul_le_mul_of_nonneg_left ht3_le2 (abs_nonneg b3)
              have h4nn : 0 ≤ t ^ 4 * b4 := by positivity
              nlinarith only [ht.1, hmul, h2b, h3b, h3b', h4nn]
            · change b1 = 0 at hb1_eq
              change 0 < b2 at hb2_pos
              have hnot1 : ¬ (0 < b1) := by linarith
              have ht_sep' : t < if 0 < b1 then min 1 (2 * b1 / (|b2| + |b3| + 1))
                  else if 0 < b2 then min 1 (b2 / (|b3| + 1)) else 1 := ht_sep
              simp only [hnot1, hb2_pos, ↓reduceIte] at ht_sep'
              have hdiv : t < b2 / (|b3| + 1) := lt_of_lt_of_le ht_sep' (min_le_right _ _)
              have hmul : t * (|b3| + 1) < b2 := (lt_div_iff₀ (by positivity)).1 hdiv
              have h3b : -(|b3| * t ^ 3) ≤ t ^ 3 * b3 := by
                have := neg_abs_le b3; nlinarith only [this, pow_nonneg ht.1.le 3]
              have h4nn : 0 ≤ t ^ 4 * b4 := by positivity
              rw [hb1_eq]
              nlinarith only [ht.1, hmul, h3b, h4nn, sq_nonneg t]
            · change b1 = 0 at hb1_eq
              change b2 = 0 at hb2_eq
              change 0 ≤ b3 at hb3_nn
              rw [hb1_eq, hb2_eq]
              have h3nn : 0 ≤ t ^ 3 * b3 := mul_nonneg (pow_nonneg ht.1.le 3) hb3_nn
              have h4nn : 0 ≤ t ^ 4 * b4 := mul_nonneg (pow_nonneg ht.1.le 4) hb4_nn
              linarith
          nlinarith only [hsq, dist_nonneg (x := γ p) (y := γ q)]
        · simp only [h1, ↓reduceIte] at ht_sep
          have hdiv : t < (dist p q - 1) / (‖v_lift p - v_lift q‖ + ‖a_lift p - a_lift q‖ + 1) :=
            lt_of_lt_of_le ht_sep (min_le_right _ _)
          have hmul : t * (‖v_lift p - v_lift q‖ + ‖a_lift p - a_lift q‖ + 1) < dist p q - 1 :=
            (lt_div_iff₀ hMlin).1 hdiv
          have htri : dist p q ≤ dist (γ p) (γ q) + t * (‖v_lift p - v_lift q‖ + ‖a_lift p - a_lift q‖) := by
            have hrev : p - q = (γ p - γ q) + -((γ p - γ q) - (p - q)) := by abel
            calc dist p q = ‖p - q‖ := dist_eq_norm p q
              _ = ‖(γ p - γ q) + -((γ p - γ q) - (p - q))‖ := by rw [← hrev]
              _ ≤ ‖γ p - γ q‖ + ‖-((γ p - γ q) - (p - q))‖ := norm_add_le _ _
              _ = dist (γ p) (γ q) + ‖(γ p - γ q) - (p - q)‖ := by rw [dist_eq_norm, norm_neg]
              _ ≤ dist (γ p) (γ q) + t * (‖v_lift p - v_lift q‖ + ‖a_lift p - a_lift q‖) := by
                    linarith [hdisp]
          nlinarith only [htri, hmul, ht.1]
      · have ht_cab := lt_of_lt_of_le ht_lt (min_le_right _ _)
        dsimp only [pairBound] at ht_cab
        by_cases hD : dist p q = D
        · simp only [hD, ↓reduceIte] at ht_cab
          rcases hcable_A p hp q hq hpq hD with hb1_neg | ⟨hb1_eq, hb2_neg⟩ | ⟨hv_eq, ha_eq⟩
          · change b1 < 0 at hb1_neg
            have ht_cab' : t < if b1 < 0 then min 1 ((-2 * b1) / (|b2| + |b3| + b4 + 1))
                else if b2 < 0 then min 1 ((-b2) / (|b3| + b4 + 1)) else 1 := ht_cab
            simp only [hb1_neg, ↓reduceIte] at ht_cab'
            have hdiv : t < (-2 * b1) / (|b2| + |b3| + b4 + 1) :=
              lt_of_lt_of_le ht_cab' (min_le_right _ _)
            have hmul : t * (|b2| + |b3| + b4 + 1) < -2 * b1 := (lt_div_iff₀ (by positivity)).1 hdiv
            have h2b : t ^ 2 * b2 ≤ t ^ 2 * |b2| :=
              mul_le_mul_of_nonneg_left (le_abs_self b2) (sq_nonneg t)
            have h3b : t ^ 3 * b3 ≤ t ^ 2 * |b3| := by
              have h3a : t ^ 3 * b3 ≤ t ^ 3 * |b3| :=
                mul_le_mul_of_nonneg_left (le_abs_self b3) (pow_nonneg ht.1.le 3)
              exact le_trans h3a (mul_le_mul_of_nonneg_right ht3_le2 (abs_nonneg b3))
            have h4b : t ^ 4 * b4 ≤ t ^ 2 * b4 := mul_le_mul_of_nonneg_right ht4_le2 hb4_nn
            have hsq : dist (γ p) (γ q) ^ 2 ≤ D ^ 2 := by
              rw [hflow, hD]; nlinarith only [ht.1, hmul, h2b, h3b, h4b]
            nlinarith only [hsq, hD_nn, dist_nonneg (x := γ p) (y := γ q)]
          · change b1 = 0 at hb1_eq
            change b2 < 0 at hb2_neg
            have hnot1 : ¬ (b1 < 0) := by linarith
            have ht_cab' : t < if b1 < 0 then min 1 ((-2 * b1) / (|b2| + |b3| + b4 + 1))
                else if b2 < 0 then min 1 ((-b2) / (|b3| + b4 + 1)) else 1 := ht_cab
            simp only [hnot1, hb2_neg, ↓reduceIte] at ht_cab'
            have hdiv : t < (-b2) / (|b3| + b4 + 1) := lt_of_lt_of_le ht_cab' (min_le_right _ _)
            have hmul : t * (|b3| + b4 + 1) < -b2 := (lt_div_iff₀ (by positivity)).1 hdiv
            have h3b : t ^ 3 * b3 ≤ t ^ 3 * |b3| :=
              mul_le_mul_of_nonneg_left (le_abs_self b3) (pow_nonneg ht.1.le 3)
            have h4b : t ^ 4 * b4 ≤ t ^ 3 * b4 := mul_le_mul_of_nonneg_right ht4_le3 hb4_nn
            have hsq : dist (γ p) (γ q) ^ 2 ≤ D ^ 2 := by
              rw [hflow, hD, hb1_eq]; nlinarith only [ht.1, hmul, h3b, h4b, sq_nonneg t]
            nlinarith only [hsq, hD_nn, dist_nonneg (x := γ p) (y := γ q)]
          · have hsub : γ p - γ q = p - q := by dsimp only [γ]; rw [hv_eq, ha_eq]; abel
            rw [dist_eq_norm, hsub, ← dist_eq_norm, hD]
        · simp only [hD, ↓reduceIte] at ht_cab
          have hdiv : t < (D - dist p q) / (‖v_lift p - v_lift q‖ + ‖a_lift p - a_lift q‖ + 1) :=
            lt_of_lt_of_le ht_cab (min_le_right _ _)
          have hmul : t * (‖v_lift p - v_lift q‖ + ‖a_lift p - a_lift q‖ + 1) < D - dist p q :=
            (lt_div_iff₀ hMlin).1 hdiv
          have htri : dist (γ p) (γ q) ≤ dist p q + t * (‖v_lift p - v_lift q‖ + ‖a_lift p - a_lift q‖) := by
            have hrev : γ p - γ q = (p - q) + ((γ p - γ q) - (p - q)) := by abel
            calc dist (γ p) (γ q) = ‖(p - q) + ((γ p - γ q) - (p - q))‖ := by
                  rw [dist_eq_norm, ← hrev]
              _ ≤ ‖p - q‖ + ‖(γ p - γ q) - (p - q)‖ := norm_add_le _ _
              _ = dist p q + ‖(γ p - γ q) - (p - q)‖ := by rw [dist_eq_norm]
              _ ≤ dist p q + t * (‖v_lift p - v_lift q‖ + ‖a_lift p - a_lift q‖) := by linarith [hdisp]
          nlinarith only [htri, hmul, ht.1]
    have hinj : Set.InjOn γ (A : Set Plane) := by
      intro p hp q hq heq
      by_contra hpq
      have h1 := (hpair_ok p hp q hq hpq).1
      rw [heq, dist_self] at h1
      linarith
    refine ⟨⟨by rw [Finset.card_image_of_injOn hinj], ?_⟩, ?_⟩
    · rw [isSeparated'_one_iff_dist]
      intro x hx y hy hxy
      rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.1 hy with ⟨q, hq, rfl⟩
      exact (hpair_ok p hp q hq (fun h => hxy (by rw [h]))).1
    · refine Metric.diam_le_of_forall_dist_le hD_nn fun x hx y hy => ?_
      rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.1 hy with ⟨q, hq, rfl⟩
      by_cases hpq : p = q
      · rw [hpq, dist_self]; exact hD_nn
      · exact (hpair_ok p hp q hq hpq).2
  · -- Degenerate case `A.card ≤ 1` (`P = ∅`): `A.image γ` has `≤ 1` point, trivially separated with `diam = 0`.
    refine ⟨1, one_pos, fun t _ => ?_⟩
    have hcard_le1 : A.card ≤ 1 := by
      by_contra hgt
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < A.card)
      exact hP_ne ⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq⟩⟩
    have hinj : Set.InjOn (fun p => p + t • v_lift p + ((1 / 2 : ℝ) * t ^ 2) • a_lift p) (A : Set Plane) := by
      intro p hp q hq _
      exact Finset.card_le_one.1 hcard_le1 p hp q hq
    refine ⟨⟨by rw [Finset.card_image_of_injOn hinj], ?_⟩, ?_⟩
    · rw [isSeparated'_one_iff_dist]
      intro x hx y hy hxy
      rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.1 hy with ⟨q, hq, rfl⟩
      exact absurd (show p + t • v_lift p + ((1 / 2 : ℝ) * t ^ 2) • a_lift p =
        q + t • v_lift q + ((1 / 2 : ℝ) * t ^ 2) • a_lift q by
          rw [Finset.card_le_one.1 hcard_le1 p hp q hq]) hxy
    · refine Metric.diam_le_of_forall_dist_le hD_nn fun x hx y hy => ?_
      rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
      rcases Finset.mem_image.1 hy with ⟨q, hq, rfl⟩
      rw [Finset.card_le_one.1 hcard_le1 p hp q hq, dist_self]
      exact hD_nn

/-- Corollary of `lift_rattlers_quadratic_release`: on an `n`-minimiser `A`, any nontrivial
core quadratic release on `S₁` (with `v` or `a` non-constant on `S₁`, or `a ≠ 0` on `S₁ ⊂ A`)
lifts through a valid rattler peeling sequence to force `h n = ⊤`. -/
theorem lift_rattlers_h_eq_top {n : ℕ} {S₁ A : Finset Plane} (hA : IsMinimiser n A)
    {rounds : List (Finset Plane × (Plane → Plane))}
    (hseq : IsRattlerPeelingSequence (Metric.diam (A : Set Plane)) S₁ rounds A)
    (v a : Plane → Plane)
    (hnontriv : (∃ p ∈ S₁, ∃ q ∈ S₁, v p ≠ v q ∨ a p ≠ a q) ∨
      (∃ p ∈ S₁, a p ≠ 0 ∧ ∃ q ∈ A, q ∉ S₁))
    (hstrut_S1 : ∀ p ∈ S₁, ∀ q ∈ S₁, p ≠ q → dist p q = 1 →
      (0 : ℝ) < inner ℝ (p - q) (v p - v q) ∨
      (inner ℝ (p - q) (v p - v q) = 0 ∧
        ((0 : ℝ) < ‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) ∨
         (‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) = 0 ∧
          (0 : ℝ) ≤ inner ℝ (v p - v q) (a p - a q)))))
    (hcable_S1 : ∀ p ∈ S₁, ∀ q ∈ S₁, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
      inner ℝ (p - q) (v p - v q) < 0 ∨
      (inner ℝ (p - q) (v p - v q) = 0 ∧
        ‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) < 0) ∨
      (v p = v q ∧ a p = a q)) :
    h n = ⊤ := by
  obtain ⟨v_lift, a_lift, hcore, ha0, hstrut_A, hcable_A, _⟩ :=
    lift_rattlers_quadratic_release hA.1.2 hseq v a hstrut_S1 hcable_S1
  have hS1_sub : S₁ ⊆ A := hseq.subset_core
  have hnt : ∃ p ∈ A, ∃ q ∈ A, v_lift p ≠ v_lift q ∨ a_lift p ≠ a_lift q := by
    rcases hnontriv with ⟨p, hp, q, hq, hne⟩ | ⟨p, hp, hap, q, hqA, hqnot⟩
    · refine ⟨p, hS1_sub hp, q, hS1_sub hq, ?_⟩
      rwa [(hcore p hp).1, (hcore q hq).1, (hcore p hp).2, (hcore q hq).2]
    · refine ⟨p, hS1_sub hp, q, hqA, Or.inr ?_⟩
      rw [(hcore p hp).2, ha0 q hqA hqnot]
      exact hap
  exact collective_quadratic_release_h_eq_top hA v_lift a_lift hnt hstrut_A hcable_A

/-- **Hierarchical Rattler-Lifted Strict Diameter Decrease (`2C.2`, arbitrary finite unit-separated `A`):**
Given ANY finite unit-separated point set `A` with `2 ≤ A.card` (NO `IsMinimiser` hypothesis),
a valid `IsRattlerPeelingSequence (Metric.diam A) S₁ rounds A`, and core `(v, a)` on `S₁` such that:
- every `S₁`-internal unit strut satisfies one of the three non-shrinking quadratic conditions
  (explicitly allowing `Δv = Δa = 0` on `S₁`-internal struts, e.g. `(v, a) = (0, 0)` when `S₁` has
  no diametral pairs), and
- every `S₁`-internal diametral cable shrinks strictly at first or second order,
there exists `t > 0` and a unit-separated `A.card`-point set `B` with `Metric.diam B < Metric.diam A`. -/
theorem lift_rattlers_strict_diam_decrease {S₁ A : Finset Plane}
    (hcard : 2 ≤ A.card) (hsep : IsSeparated' 1 (A : Set Plane))
    {rounds : List (Finset Plane × (Plane → Plane))}
    (hseq : IsRattlerPeelingSequence (Metric.diam (A : Set Plane)) S₁ rounds A)
    (v a : Plane → Plane)
    (hstrut_S1 : ∀ p ∈ S₁, ∀ q ∈ S₁, p ≠ q → dist p q = 1 →
      (0 : ℝ) < inner ℝ (p - q) (v p - v q) ∨
      (inner ℝ (p - q) (v p - v q) = 0 ∧
        ((0 : ℝ) < ‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) ∨
         (‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) = 0 ∧
          (0 : ℝ) ≤ inner ℝ (v p - v q) (a p - a q)))))
    (hcable_S1 : ∀ p ∈ S₁, ∀ q ∈ S₁, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
      inner ℝ (p - q) (v p - v q) < 0 ∨
      (inner ℝ (p - q) (v p - v q) = 0 ∧
        ‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) < 0)) :
    ∃ B : Finset Plane, B ∈ separatedSets A.card ∧
      Metric.diam (B : Set Plane) < Metric.diam (A : Set Plane) := by
  classical
  set D : ℝ := Metric.diam (A : Set Plane)
  have hAsep := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep
  have hD_pos : 0 < D := by
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < A.card)
    have h1 : 1 ≤ dist p q := hAsep hp hq hpq
    have hle : dist p q ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
    linarith
  obtain ⟨v_lift, a_lift, hcore, _, hstr_out, hcab_out⟩ :=
    exists_rattler_lifted_velocities hseq v a
  have hstrut_A : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = 1 →
      (0 : ℝ) < inner ℝ (p - q) (v_lift p - v_lift q) ∨
      (inner ℝ (p - q) (v_lift p - v_lift q) = 0 ∧
        ((0 : ℝ) < ‖v_lift p - v_lift q‖ ^ 2 + inner ℝ (p - q) (a_lift p - a_lift q) ∨
         (‖v_lift p - v_lift q‖ ^ 2 + inner ℝ (p - q) (a_lift p - a_lift q) = 0 ∧
          (0 : ℝ) ≤ inner ℝ (v_lift p - v_lift q) (a_lift p - a_lift q)))) := by
    intro p hp q hq hpq hd1
    by_cases hboth : p ∈ S₁ ∧ q ∈ S₁
    · rw [(hcore p hboth.1).1, (hcore q hboth.2).1, (hcore p hboth.1).2, (hcore q hboth.2).2]
      exact hstrut_S1 p hboth.1 q hboth.2 hpq hd1
    · exact Or.inl (hstr_out p hp q hq hpq (by tauto) hd1)
  have hcable_A : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → dist p q = D →
      inner ℝ (p - q) (v_lift p - v_lift q) < 0 ∨
      (inner ℝ (p - q) (v_lift p - v_lift q) = 0 ∧
        ‖v_lift p - v_lift q‖ ^ 2 + inner ℝ (p - q) (a_lift p - a_lift q) < 0) := by
    intro p hp q hq hpq hdD
    by_cases hboth : p ∈ S₁ ∧ q ∈ S₁
    · rw [(hcore p hboth.1).1, (hcore q hboth.2).1, (hcore p hboth.1).2, (hcore q hboth.2).2]
      exact hcable_S1 p hboth.1 q hboth.2 hpq hdD
    · exact Or.inl (hcab_out p hp q hq hpq (by tauto) hdD)
  set P : Finset (Plane × Plane) := (A ×ˢ A).filter (fun e => e.1 ≠ e.2)
  have hP_ne : P.Nonempty := by
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (by omega : 1 < A.card)
    exact ⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq⟩⟩
  let γ : ℝ → Plane → Plane := fun t p => p + t • v_lift p + ((1 / 2 : ℝ) * t ^ 2) • a_lift p
  let pairBound : Plane × Plane → ℝ := fun e =>
    let d := dist e.1 e.2
    let b1 := inner ℝ (e.1 - e.2) (v_lift e.1 - v_lift e.2)
    let b2 := ‖v_lift e.1 - v_lift e.2‖ ^ 2 + inner ℝ (e.1 - e.2) (a_lift e.1 - a_lift e.2)
    let b3 := inner ℝ (v_lift e.1 - v_lift e.2) (a_lift e.1 - a_lift e.2)
    let b4 := (1 / 4 : ℝ) * ‖a_lift e.1 - a_lift e.2‖ ^ 2
    let Mlin := ‖v_lift e.1 - v_lift e.2‖ + ‖a_lift e.1 - a_lift e.2‖ + 1
    let sepB :=
      if d = 1 then
        if 0 < b1 then min 1 (2 * b1 / (|b2| + |b3| + 1))
        else if 0 < b2 then min 1 (b2 / (|b3| + 1))
        else 1
      else min 1 ((d - 1) / Mlin)
    let cabB :=
      if d = D then
        if b1 < 0 then min 1 ((-2 * b1) / (|b2| + |b3| + b4 + 1))
        else min 1 ((-b2) / (|b3| + b4 + 1))
      else min 1 ((D - d) / Mlin)
    min sepB cabB
  have hpb_pos : ∀ e ∈ P, 0 < pairBound e := by
    intro e he
    rcases Finset.mem_filter.1 he with ⟨hmem, hne⟩
    rcases Finset.mem_product.1 hmem with ⟨hp, hq⟩
    have hd_ge1 : 1 ≤ dist e.1 e.2 := hAsep hp hq hne
    have hd_leD : dist e.1 e.2 ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
    have hMlin : 0 < ‖v_lift e.1 - v_lift e.2‖ + ‖a_lift e.1 - a_lift e.2‖ + 1 := by
      linarith [norm_nonneg (v_lift e.1 - v_lift e.2), norm_nonneg (a_lift e.1 - a_lift e.2)]
    dsimp only [pairBound]
    apply lt_min
    · split_ifs with h1 hb1 hb2
      · exact lt_min one_pos (div_pos (by linarith) (by positivity))
      · exact lt_min one_pos (div_pos hb2 (by positivity))
      · exact one_pos
      · exact lt_min one_pos (div_pos (sub_pos.2 (lt_of_le_of_ne hd_ge1 (Ne.symm h1))) hMlin)
    · split_ifs with hD hb1
      · exact lt_min one_pos (div_pos (by linarith) (by positivity))
      · rcases hcable_A e.1 hp e.2 hq hne hD with hlt | ⟨_, hb2_neg⟩
        · exact absurd hlt hb1
        · exact lt_min one_pos (div_pos (by linarith) (by positivity))
      · exact lt_min one_pos (div_pos (sub_pos.2 (lt_of_le_of_ne hd_leD hD)) hMlin)
  set δ : ℝ := min 1 ((P.image pairBound).min' (hP_ne.image pairBound))
  have hδ_pos : 0 < δ := by
    apply lt_min one_pos
    obtain ⟨e, heP, heq⟩ := Finset.mem_image.1 ((P.image pairBound).min'_mem (hP_ne.image pairBound))
    rw [← heq]; exact hpb_pos e heP
  set t : ℝ := δ / 2
  have ht_pos : 0 < t := div_pos hδ_pos (by norm_num)
  have ht1 : t ≤ 1 := by
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    dsimp only [t]; linarith
  have ht_lt : ∀ e ∈ P, t < pairBound e := fun e he =>
    lt_of_lt_of_le (show t < δ by dsimp only [t]; linarith)
      (le_trans (min_le_right _ _) (Finset.min'_le _ _ (Finset.mem_image_of_mem pairBound he)))
  have hpair_strict : ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
      (1 : ℝ) ≤ dist (γ t p) (γ t q) ∧ dist (γ t p) (γ t q) < D := by
    intro p hp q hq hpq
    have heP : (p, q) ∈ P := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq⟩
    have ht_le := ht_lt (p, q) heP
    set b1 : ℝ := inner ℝ (p - q) (v_lift p - v_lift q)
    set b2 : ℝ := ‖v_lift p - v_lift q‖ ^ 2 + inner ℝ (p - q) (a_lift p - a_lift q)
    set b3 : ℝ := inner ℝ (v_lift p - v_lift q) (a_lift p - a_lift q)
    set b4 : ℝ := (1 / 4 : ℝ) * ‖a_lift p - a_lift q‖ ^ 2
    have hb4_nn : 0 ≤ b4 := by dsimp only [b4]; positivity
    have hflow : dist (γ t p) (γ t q) ^ 2 =
        dist p q ^ 2 + 2 * t * b1 + t ^ 2 * b2 + t ^ 3 * b3 + t ^ 4 * b4 := by
      have h := dist_sq_qarc_local p q (v_lift p) (v_lift q) (a_lift p) (a_lift q) t
      dsimp only [γ, b1, b2, b3, b4] at h ⊢
      linarith
    have hdisp := dist_qarc_disp_local p q (v_lift p) (v_lift q) (a_lift p) (a_lift q) ht_pos ht1
    have hMlin : 0 < ‖v_lift p - v_lift q‖ + ‖a_lift p - a_lift q‖ + 1 := by
      linarith [norm_nonneg (v_lift p - v_lift q), norm_nonneg (a_lift p - a_lift q)]
    have ht2_le1 : t ^ 2 ≤ 1 := by nlinarith only [ht_pos, ht1]
    have ht3_le2 : t ^ 3 ≤ t ^ 2 := by nlinarith only [ht_pos, ht1, sq_nonneg t]
    have ht4_le2 : t ^ 4 ≤ t ^ 2 := by nlinarith only [ht2_le1, sq_nonneg t]
    have ht4_le3 : t ^ 4 ≤ t ^ 3 := by nlinarith only [ht_pos, ht1, pow_nonneg ht_pos.le 3]
    constructor
    · have ht_sep := lt_of_lt_of_le ht_le (min_le_left _ _)
      dsimp only [pairBound] at ht_sep
      by_cases h1 : dist p q = 1
      · simp only [h1, ↓reduceIte] at ht_sep
        have hsq : 1 ≤ dist (γ t p) (γ t q) ^ 2 := by
          rw [hflow, h1, one_pow]
          rcases hstrut_A p hp q hq hpq h1 with hb1_pos | ⟨hb1_eq, hb2_pos | ⟨hb2_eq, hb3_nn⟩⟩
          · change 0 < b1 at hb1_pos
            have ht_sep' : t < if 0 < b1 then min 1 (2 * b1 / (|b2| + |b3| + 1))
                else if 0 < b2 then min 1 (b2 / (|b3| + 1)) else 1 := ht_sep
            simp only [hb1_pos, ↓reduceIte] at ht_sep'
            have hdiv : t < 2 * b1 / (|b2| + |b3| + 1) :=
              lt_of_lt_of_le ht_sep' (min_le_right _ _)
            have hmul : t * (|b2| + |b3| + 1) < 2 * b1 := (lt_div_iff₀ (by positivity)).1 hdiv
            have h2b : -(|b2| * t ^ 2) ≤ t ^ 2 * b2 := by
              have := neg_abs_le b2; nlinarith only [this, sq_nonneg t]
            have h3b : -(|b3| * t ^ 3) ≤ t ^ 3 * b3 := by
              have := neg_abs_le b3; nlinarith only [this, pow_nonneg ht_pos.le 3]
            have h3b' : |b3| * t ^ 3 ≤ |b3| * t ^ 2 :=
              mul_le_mul_of_nonneg_left ht3_le2 (abs_nonneg b3)
            have h4nn : 0 ≤ t ^ 4 * b4 := by positivity
            nlinarith only [ht_pos, hmul, h2b, h3b, h3b', h4nn]
          · change b1 = 0 at hb1_eq
            change 0 < b2 at hb2_pos
            have hnot1 : ¬ (0 < b1) := by linarith
            have ht_sep' : t < if 0 < b1 then min 1 (2 * b1 / (|b2| + |b3| + 1))
                else if 0 < b2 then min 1 (b2 / (|b3| + 1)) else 1 := ht_sep
            simp only [hnot1, hb2_pos, ↓reduceIte] at ht_sep'
            have hdiv : t < b2 / (|b3| + 1) := lt_of_lt_of_le ht_sep' (min_le_right _ _)
            have hmul : t * (|b3| + 1) < b2 := (lt_div_iff₀ (by positivity)).1 hdiv
            have h3b : -(|b3| * t ^ 3) ≤ t ^ 3 * b3 := by
              have := neg_abs_le b3; nlinarith only [this, pow_nonneg ht_pos.le 3]
            have h4nn : 0 ≤ t ^ 4 * b4 := by positivity
            rw [hb1_eq]; nlinarith only [ht_pos, hmul, h3b, h4nn, sq_nonneg t]
          · change b1 = 0 at hb1_eq
            change b2 = 0 at hb2_eq
            change 0 ≤ b3 at hb3_nn
            rw [hb1_eq, hb2_eq]
            have h3nn : 0 ≤ t ^ 3 * b3 := mul_nonneg (pow_nonneg ht_pos.le 3) hb3_nn
            have h4nn : 0 ≤ t ^ 4 * b4 := mul_nonneg (pow_nonneg ht_pos.le 4) hb4_nn
            linarith
        nlinarith only [hsq, dist_nonneg (x := γ t p) (y := γ t q)]
      · simp only [h1, ↓reduceIte] at ht_sep
        have hdiv : t < (dist p q - 1) / (‖v_lift p - v_lift q‖ + ‖a_lift p - a_lift q‖ + 1) :=
          lt_of_lt_of_le ht_sep (min_le_right _ _)
        have hmul : t * (‖v_lift p - v_lift q‖ + ‖a_lift p - a_lift q‖ + 1) < dist p q - 1 :=
          (lt_div_iff₀ hMlin).1 hdiv
        have htri : dist p q ≤ dist (γ t p) (γ t q) +
            t * (‖v_lift p - v_lift q‖ + ‖a_lift p - a_lift q‖) := by
          have hrev : p - q = (γ t p - γ t q) + -((γ t p - γ t q) - (p - q)) := by abel
          calc dist p q = ‖p - q‖ := dist_eq_norm p q
            _ = ‖(γ t p - γ t q) + -((γ t p - γ t q) - (p - q))‖ := by rw [← hrev]
            _ ≤ ‖γ t p - γ t q‖ + ‖-((γ t p - γ t q) - (p - q))‖ := norm_add_le _ _
            _ = dist (γ t p) (γ t q) + ‖(γ t p - γ t q) - (p - q)‖ := by rw [dist_eq_norm, norm_neg]
            _ ≤ dist (γ t p) (γ t q) + t * (‖v_lift p - v_lift q‖ + ‖a_lift p - a_lift q‖) := by
                  linarith [hdisp]
        nlinarith only [htri, hmul, ht_pos]
    · have ht_cab := lt_of_lt_of_le ht_le (min_le_right _ _)
      dsimp only [pairBound] at ht_cab
      by_cases hD : dist p q = D
      · simp only [hD, ↓reduceIte] at ht_cab
        have hsq : dist (γ t p) (γ t q) ^ 2 < D ^ 2 := by
          rw [hflow, hD]
          rcases hcable_A p hp q hq hpq hD with hb1_neg | ⟨hb1_eq, hb2_neg⟩
          · change b1 < 0 at hb1_neg
            have ht_cab' : t < if b1 < 0 then min 1 ((-2 * b1) / (|b2| + |b3| + b4 + 1))
                else min 1 ((-b2) / (|b3| + b4 + 1)) := ht_cab
            simp only [hb1_neg, ↓reduceIte] at ht_cab'
            have hdiv : t < (-2 * b1) / (|b2| + |b3| + b4 + 1) :=
              lt_of_lt_of_le ht_cab' (min_le_right _ _)
            have hmul : t * (|b2| + |b3| + b4 + 1) < -2 * b1 := (lt_div_iff₀ (by positivity)).1 hdiv
            have h2b : t ^ 2 * b2 ≤ t ^ 2 * |b2| :=
              mul_le_mul_of_nonneg_left (le_abs_self b2) (sq_nonneg t)
            have h3b : t ^ 3 * b3 ≤ t ^ 2 * |b3| := by
              have h3a : t ^ 3 * b3 ≤ t ^ 3 * |b3| :=
                mul_le_mul_of_nonneg_left (le_abs_self b3) (pow_nonneg ht_pos.le 3)
              exact le_trans h3a (mul_le_mul_of_nonneg_right ht3_le2 (abs_nonneg b3))
            have h4b : t ^ 4 * b4 ≤ t ^ 2 * b4 := mul_le_mul_of_nonneg_right ht4_le2 hb4_nn
            nlinarith only [ht_pos, hmul, h2b, h3b, h4b]
          · change b1 = 0 at hb1_eq
            change b2 < 0 at hb2_neg
            have hnot1 : ¬ (b1 < 0) := by linarith
            have ht_cab' : t < if b1 < 0 then min 1 ((-2 * b1) / (|b2| + |b3| + b4 + 1))
                else min 1 ((-b2) / (|b3| + b4 + 1)) := ht_cab
            simp only [hnot1, ↓reduceIte] at ht_cab'
            have hdiv : t < (-b2) / (|b3| + b4 + 1) := lt_of_lt_of_le ht_cab' (min_le_right _ _)
            have hmul : t * (|b3| + b4 + 1) < -b2 := (lt_div_iff₀ (by positivity)).1 hdiv
            have h3b : t ^ 3 * b3 ≤ t ^ 3 * |b3| :=
              mul_le_mul_of_nonneg_left (le_abs_self b3) (pow_nonneg ht_pos.le 3)
            have h4b : t ^ 4 * b4 ≤ t ^ 3 * b4 := mul_le_mul_of_nonneg_right ht4_le3 hb4_nn
            rw [hb1_eq]
            have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
            nlinarith only [ht_pos, ht2_pos, hmul, h3b, h4b]
        nlinarith only [hsq, hD_pos, dist_nonneg (x := γ t p) (y := γ t q)]
      · simp only [hD, ↓reduceIte] at ht_cab
        have hdiv : t < (D - dist p q) / (‖v_lift p - v_lift q‖ + ‖a_lift p - a_lift q‖ + 1) :=
          lt_of_lt_of_le ht_cab (min_le_right _ _)
        have hmul : t * (‖v_lift p - v_lift q‖ + ‖a_lift p - a_lift q‖ + 1) < D - dist p q :=
          (lt_div_iff₀ hMlin).1 hdiv
        have htri : dist (γ t p) (γ t q) ≤ dist p q +
            t * (‖v_lift p - v_lift q‖ + ‖a_lift p - a_lift q‖) := by
          have hrev : γ t p - γ t q = (p - q) + ((γ t p - γ t q) - (p - q)) := by abel
          calc dist (γ t p) (γ t q) = ‖(p - q) + ((γ t p - γ t q) - (p - q))‖ := by
                rw [dist_eq_norm, ← hrev]
            _ ≤ ‖p - q‖ + ‖(γ t p - γ t q) - (p - q)‖ := norm_add_le _ _
            _ = dist p q + ‖(γ t p - γ t q) - (p - q)‖ := by rw [dist_eq_norm]
            _ ≤ dist p q + t * (‖v_lift p - v_lift q‖ + ‖a_lift p - a_lift q‖) := by linarith [hdisp]
        nlinarith only [htri, hmul, ht_pos]
  let B : Finset Plane := A.image (γ t)
  have hinj : Set.InjOn (γ t) (A : Set Plane) := by
    intro p hp q hq heq
    by_contra hpq
    have h1 := (hpair_strict p hp q hq hpq).1
    rw [heq, dist_self] at h1
    linarith
  have hB_mem : B ∈ separatedSets A.card := by
    refine ⟨by rw [Finset.card_image_of_injOn hinj], ?_⟩
    rw [isSeparated'_one_iff_dist]
    intro x hx y hy hxy
    rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.1 hy with ⟨q, hq, rfl⟩
    exact (hpair_strict p hp q hq (fun h => hxy (by rw [h]))).1
  let d_t : Plane × Plane → ℝ := fun e => dist (γ t e.1) (γ t e.2)
  set D' : ℝ := (P.image d_t).max' (hP_ne.image d_t)
  have hD'_lt : D' < D := by
    obtain ⟨e, heP, heq⟩ := Finset.mem_image.1 ((P.image d_t).max'_mem (hP_ne.image d_t))
    rcases Finset.mem_filter.1 heP with ⟨hmem, hne⟩
    rcases Finset.mem_product.1 hmem with ⟨hp, hq⟩
    dsimp only [D']
    rw [← heq]
    exact (hpair_strict e.1 hp e.2 hq hne).2
  have hD'_nn : 0 ≤ D' := by
    obtain ⟨e, heP⟩ := hP_ne
    exact le_trans dist_nonneg (Finset.le_max' (P.image d_t) (d_t e) (Finset.mem_image_of_mem d_t heP))
  have hdiam_le : Metric.diam (B : Set Plane) ≤ D' := by
    refine Metric.diam_le_of_forall_dist_le hD'_nn fun x hx y hy => ?_
    rcases Finset.mem_image.1 hx with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.1 hy with ⟨q, hq, rfl⟩
    by_cases hpq : p = q
    · rw [hpq, dist_self]; exact hD'_nn
    · have heP : (p, q) ∈ P := Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hpq⟩
      exact Finset.le_max' (P.image d_t) (d_t (p, q)) (Finset.mem_image_of_mem d_t heP)
  exact ⟨B, hB_mem, lt_of_le_of_lt hdiam_le hD'_lt⟩

/-- Immediate corollary of `lift_rattlers_strict_diam_decrease`: a unit-separated configuration `A`
admitting a rattler-lifted strict quadratic diameter contraction cannot be an `A.card`-minimiser. -/
theorem not_isMinimiser_of_lift_rattlers_strict_diam_decrease {S₁ A : Finset Plane}
    (hcard : 2 ≤ A.card) (hsep : IsSeparated' 1 (A : Set Plane))
    {rounds : List (Finset Plane × (Plane → Plane))}
    (hseq : IsRattlerPeelingSequence (Metric.diam (A : Set Plane)) S₁ rounds A)
    (v a : Plane → Plane)
    (hstrut_S1 : ∀ p ∈ S₁, ∀ q ∈ S₁, p ≠ q → dist p q = 1 →
      (0 : ℝ) < inner ℝ (p - q) (v p - v q) ∨
      (inner ℝ (p - q) (v p - v q) = 0 ∧
        ((0 : ℝ) < ‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) ∨
         (‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) = 0 ∧
          (0 : ℝ) ≤ inner ℝ (v p - v q) (a p - a q)))))
    (hcable_S1 : ∀ p ∈ S₁, ∀ q ∈ S₁, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
      inner ℝ (p - q) (v p - v q) < 0 ∨
      (inner ℝ (p - q) (v p - v q) = 0 ∧
        ‖v p - v q‖ ^ 2 + inner ℝ (p - q) (a p - a q) < 0)) :
    ¬ IsMinimiser A.card A := by
  intro hmin
  obtain ⟨B, hB_mem, hB_lt⟩ :=
    lift_rattlers_strict_diam_decrease hcard hsep hseq v a hstrut_S1 hcable_S1
  have hle : Metric.diam (A : Set Plane) ≤ Metric.diam (B : Set Plane) := hmin.2 hB_mem
  linarith

end Erdos103
