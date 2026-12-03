/-
Copyright (c) 2026 Mingyu Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Tensegrity2Local
public import Erdos103.DegreeTwoContractionAndStressDuality
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

/-!
# Second-Order Connelly Prestress Duality & Sub-Tensegrity Buckling Escape (`ConnellyPrestressAndBucklingEscape`)

Self-contained `sorry`-free formalization (Cycle 27 Track 27-1C; zero edits to frozen modules,
zero `native_decide`; adapting Roth–Whiteley 1981, Connelly 1982, *Invent. Math.* 66, 11–33, and
Connelly–Whiteley 1996, *SIAM J. Discrete Math.* 9(3), 453–491 directly to Erdős #103):

1. `subPrestressForm`: reduced second-order Connelly stress quadratic form
   `∑_{p,q ∈ V} c p q * ‖v p - v q‖^2 - ∑_{p,q ∈ V} s p q * ‖v p - v q‖^2`.
2. `no_nonzero_nonneg_pure_strut_subEquilibriumStress`: 3-line scalar Virial proof that no nonzero
   non-negative pure-strut (`c ≡ 0`) equilibrium self-stress exists on any valid sub-tensegrity
   `(V, S, C)`.
3. `not_isMinimiser_of_sub_buckling_escape`: second-order buckling-escape non-optimality theorem
   on an active core `V` whose complement peels as rattlers (`IsRattlerPeelingSequence`), with
   explicit `O(t³)` guard on moving struts (`b₂ > 0`) vs rigid co-moving struts (`Δv = Δa = 0`).
4. `exists_sub_blocking_prestress_of_isMinimiser`: Hahn–Banach / Connelly–Whiteley second-order
   blocking-stress duality on `(V, S, C)` for every `n`-minimiser (`2 ≤ n`, zero `h n < ⊤` needed),
   guaranteeing a non-negative `v`-tight `IsSubEquilibriumStress V S C s c` with `∑ c = 2` and
   `0 ≤ subPrestressForm V s c v`.
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

/-! ### 1. Public Definition & Pure-Strut Virial Impossibility -/

/-- Reduced second-order Connelly prestress quadratic form on a sub-tensegrity core `V`:
`Q_{s,c}(v) = ∑_{p,q ∈ V} c p q * ‖v p - v q‖^2 - ∑_{p,q ∈ V} s p q * ‖v p - v q‖^2`. -/
noncomputable def subPrestressForm (V : Finset Plane) (s c : Plane → Plane → ℝ)
    (v : V → Plane) : ℝ :=
  (∑ p : V, ∑ q : V, c p.1 q.1 * ‖v p - v q‖ ^ 2) -
    (∑ p : V, ∑ q : V, s p.1 q.1 * ‖v p - v q‖ ^ 2)

/-- **Pure-Strut Virial Impossibility (`∀ (V, S, C)` valid sub-tensegrity):**
No nonzero non-negative equilibrium stress with zero cable weights (`c ≡ 0`) can exist on a valid
(loopless) sub-tensegrity `(V, S, C)`. -/
theorem no_nonzero_nonneg_pure_strut_subEquilibriumStress
    {V : Finset Plane} {S C : Finset (Plane × Plane)}
    (hvalid : IsValidSubTensegrity V S C)
    {s : Plane → Plane → ℝ}
    (hnn : ∀ x y, 0 ≤ s x y)
    (heq : IsSubEquilibriumStress V S C s (fun _ _ => 0)) :
    ∀ x y, s x y = 0 := by
  have hsym : ∀ x y, s x y = s y x := heq.1
  have hsupp : ∀ x y, (x, y) ∉ S → s x y = 0 := heq.2.2.1
  have hbal : ∀ p ∈ V, ∑ q ∈ V, s p q • (p - q) = 0 := by
    intro p hp
    have h := heq.2.2.2.2 p hp
    simpa only [sub_zero] using h
  -- Scalar Virial identity: `0 = ∑_{p∈V} ⟪p, ∑_{q∈V} s(p,q)•(p-q)⟫ = (1/2) ∑_{p,q∈V} s(p,q) ‖p-q‖²`.
  have hsum0 : ∑ p ∈ V, ∑ q ∈ V, s p q * inner ℝ p (p - q) = 0 := by
    calc ∑ p ∈ V, ∑ q ∈ V, s p q * inner ℝ p (p - q)
        = ∑ p ∈ V, inner ℝ p (∑ q ∈ V, s p q • (p - q)) := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [inner_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [real_inner_smul_right]
      _ = ∑ p ∈ V, inner ℝ p (0 : Plane) :=
            Finset.sum_congr rfl fun p hp => by rw [hbal p hp]
      _ = 0 := by simp
  have hsum_swap : ∑ p ∈ V, ∑ q ∈ V, s p q * inner ℝ q (q - p) = 0 := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun p _ => by rw [hsym p q]).trans hsum0
  have hvirial : ∑ p ∈ V, ∑ q ∈ V, s p q * ‖p - q‖ ^ 2 = 0 := by
    have hadd : (∑ p ∈ V, ∑ q ∈ V, s p q * inner ℝ p (p - q)) +
        (∑ p ∈ V, ∑ q ∈ V, s p q * inner ℝ q (q - p)) =
        ∑ p ∈ V, ∑ q ∈ V, s p q * ‖p - q‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hsub : q - p = -(p - q) := by abel
      rw [hsub, inner_neg_right, ← real_inner_self_eq_norm_sq, inner_sub_left]
      ring
    linarith [hsum0, hsum_swap, hadd]
  intro x y
  by_cases hxyS : (x, y) ∈ S
  · have hxV : x ∈ V := (Finset.mem_product.1 (hvalid.1 hxyS)).1
    have hyV : y ∈ V := (Finset.mem_product.1 (hvalid.1 hxyS)).2
    have hne : x ≠ y := (hvalid.2.2.2.1 (x, y) hxyS).1
    have hterm_nn : ∀ p ∈ V, 0 ≤ ∑ q ∈ V, s p q * ‖p - q‖ ^ 2 := fun p _ =>
      Finset.sum_nonneg fun q _ => mul_nonneg (hnn p q) (sq_nonneg _)
    have hrow0 : ∑ q ∈ V, s x q * ‖x - q‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).1 hvirial x hxV
    have hxy0 : s x y * ‖x - y‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => mul_nonneg (hnn x q) (sq_nonneg _))).1 hrow0 y hyV
    have hnorm_pos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne))
    rcases mul_eq_zero.1 hxy0 with hs0 | hn0
    · exact hs0
    · exact absurd hn0 hnorm_pos.ne'
  · exact hsupp x y hxyS

/-! ### 2. Primal Second-Order Sub-Tensegrity Buckling Escape (`¬ IsMinimiser`) -/

/-- **Second-Order Sub-Tensegrity Buckling Escape (`¬ IsMinimiser A.card A`):**
If an active sub-tensegrity `(V, S, C)` of `A` (with `A \ V` peeling via `IsRattlerPeelingSequence`)
admits velocity `v` and acceleration `a` strictly contracting all active cables (at 1st or 2nd order)
while preserving all active struts (`b₁ > 0`, or `b₁ = 0 ∧ b₂ > 0`, or rigid co-motion
`v e.1 = v e.2 ∧ a e.1 = a e.2`), then `A` is NOT a diameter minimiser. -/
theorem not_isMinimiser_of_sub_buckling_escape
    {V A : Finset Plane} {S C : Finset (Plane × Plane)}
    (hcard : 2 ≤ A.card) (hsep : IsSeparated' 1 (A : Set Plane))
    {rounds : List (Finset Plane × (Plane → Plane))}
    (hseq : IsRattlerPeelingSequence (Metric.diam (A : Set Plane)) V rounds A)
    (v a : Plane → Plane)
    (hS_cover : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → dist p q = 1 →
      (p, q) ∈ S ∨ (0 : ℝ) < inner ℝ (p - q) (v p - v q))
    (hC_cover : ∀ p ∈ V, ∀ q ∈ V, p ≠ q → dist p q = Metric.diam (A : Set Plane) →
      (p, q) ∈ C ∨ inner ℝ (p - q) (v p - v q) < 0)
    (hstrut : ∀ e ∈ S,
      (0 : ℝ) < inner ℝ (e.1 - e.2) (v e.1 - v e.2) ∨
      (inner ℝ (e.1 - e.2) (v e.1 - v e.2) = 0 ∧
        (0 : ℝ) < ‖v e.1 - v e.2‖ ^ 2 + inner ℝ (e.1 - e.2) (a e.1 - a e.2)) ∨
      (v e.1 = v e.2 ∧ a e.1 = a e.2))
    (hcable : ∀ e ∈ C,
      inner ℝ (e.1 - e.2) (v e.1 - v e.2) < 0 ∨
      (inner ℝ (e.1 - e.2) (v e.1 - v e.2) = 0 ∧
        ‖v e.1 - v e.2‖ ^ 2 + inner ℝ (e.1 - e.2) (a e.1 - a e.2) < 0)) :
    ¬ IsMinimiser A.card A := by
  refine not_isMinimiser_of_lift_rattlers_strict_diam_decrease hcard hsep hseq v a ?_ ?_
  · intro p hp q hq hpq hd1
    rcases hS_cover p hp q hq hpq hd1 with hmem | hpos
    · rcases hstrut (p, q) hmem with h1 | ⟨h1, h2⟩ | ⟨hv, ha⟩
      · exact Or.inl h1
      · exact Or.inr ⟨h1, Or.inl h2⟩
      · right
        dsimp only at hv ha
        rw [hv, ha, sub_self, sub_self, inner_zero_right, inner_zero_right, norm_zero,
          zero_pow (by norm_num), zero_add]
        exact ⟨rfl, Or.inr ⟨rfl, le_rfl⟩⟩
    · exact Or.inl hpos
  · intro p hp q hq hpq hdD
    rcases hC_cover p hp q hq hpq hdD with hmem | hneg
    · exact hcable (p, q) hmem
    · exact Or.inl hneg

/-! ### 3. Hahn–Banach Second-Order Blocking-Prestress Duality on `(V, S, C)` -/

private noncomputable def dotConfig_cp {ι : Type*} [Fintype ι] (f g : ι → Plane) : ℝ :=
  ∑ i : ι, inner ℝ (f i) (g i)

private lemma exists_repr_prod_clm_cp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : ((ι → Plane) × ℝ) →L[ℝ] ℝ) :
    ∃ (a : ι → Plane) (lam : ℝ),
      ∀ z : (ι → Plane) × ℝ, L z = dotConfig_cp z.1 a + lam * z.2 := by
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
  dsimp only [dotConfig_cp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_add, map_smul, map_smul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two]
  simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, smul_eq_mul]
  ring

private noncomputable def dipoleOn_cp {V : Finset Plane} (p q : Plane) : V → Plane :=
  fun x => (if x.1 = p then p - q else 0) + (if x.1 = q then q - p else 0)

private lemma dotConfig_dipoleOn_cp {V : Finset Plane} {p q : Plane}
    (hp : p ∈ V) (hq : q ∈ V) (a : V → Plane) :
    dotConfig_cp (dipoleOn_cp (V := V) p q) a =
      inner ℝ (p - q) (a ⟨p, hp⟩ - a ⟨q, hq⟩) := by
  dsimp only [dotConfig_cp, dipoleOn_cp]
  simp_rw [inner_add_left]
  rw [Finset.sum_add_distrib]
  have h1 : ∑ x : V, inner ℝ (if x.1 = p then p - q else 0) (a x) =
      inner ℝ (p - q) (a ⟨p, hp⟩) := by
    rw [Finset.sum_eq_single ⟨p, hp⟩]
    · simp
    · intro x _ hx
      have hne : x.1 ≠ p := fun h => hx (Subtype.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∑ x : V, inner ℝ (if x.1 = q then q - p else 0) (a x) =
      inner ℝ (q - p) (a ⟨q, hq⟩) := by
    rw [Finset.sum_eq_single ⟨q, hq⟩]
    · simp
    · intro x _ hx
      have hne : x.1 ≠ q := fun h => hx (Subtype.ext h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, h2, inner_sub_right]
  have hneg : q - p = -(p - q) := by abel
  rw [hneg, inner_neg_left]
  ring

/-- **Sub-Tensegrity Second-Order Blocking-Prestress Duality (`∀ n ≥ 2`, Zero `h n < ⊤` Needed):**
On any valid active sub-tensegrity `(V, S, C)` of an `n`-minimiser `A` whose complement peels as
rattlers (`IsRattlerPeelingSequence`), every unilateral first-order flex `v : V → Plane` admits a
non-negative `v`-tight `IsSubEquilibriumStress V S C s c` with `∑_{p,q∈V} c p q = 2` and
`0 ≤ subPrestressForm V s c v`. Contrapositively, `β* = sup_{ω ∈ W_+} Q_ω(v) < 0` implies
`¬ IsMinimiser n A`. -/
theorem exists_sub_blocking_prestress_of_isMinimiser {n : ℕ} (hn : 2 ≤ n)
    {V A : Finset Plane} {S C : Finset (Plane × Plane)}
    (hA : IsMinimiser n A) (hvalid : IsValidSubTensegrity V S C)
    {rounds : List (Finset Plane × (Plane → Plane))}
    (hseq : IsRattlerPeelingSequence (Metric.diam (A : Set Plane)) V rounds A)
    (v : V → Plane)
    (hS_cover : ∀ p ∈ V, ∀ (hp : p ∈ V), ∀ q ∈ V, ∀ (hq : q ∈ V), p ≠ q → dist p q = 1 →
      (p, q) ∈ S ∨ (0 : ℝ) < inner ℝ (p - q) (v ⟨p, hp⟩ - v ⟨q, hq⟩))
    (hC_cover : ∀ p ∈ V, ∀ (hp : p ∈ V), ∀ q ∈ V, ∀ (hq : q ∈ V), p ≠ q →
      dist p q = Metric.diam (A : Set Plane) →
      (p, q) ∈ C ∨ inner ℝ (p - q) (v ⟨p, hp⟩ - v ⟨q, hq⟩) < 0)
    (hv_S : ∀ e ∈ S, ∀ (h1 : e.1 ∈ V) (h2 : e.2 ∈ V),
      0 ≤ inner ℝ (e.1 - e.2) (v ⟨e.1, h1⟩ - v ⟨e.2, h2⟩))
    (hv_C : ∀ e ∈ C, ∀ (h1 : e.1 ∈ V) (h2 : e.2 ∈ V),
      inner ℝ (e.1 - e.2) (v ⟨e.1, h1⟩ - v ⟨e.2, h2⟩) ≤ 0) :
    ∃ s c : Plane → Plane → ℝ,
      (∀ x y, 0 ≤ s x y) ∧ (∀ x y, 0 ≤ c x y) ∧
      IsSubEquilibriumStress V S C s c ∧
      (∀ x y, s x y ≠ 0 → ∃ (hx : x ∈ V) (hy : y ∈ V),
        inner ℝ (x - y) (v ⟨x, hx⟩ - v ⟨y, hy⟩) = 0) ∧
      (∀ x y, c x y ≠ 0 → ∃ (hx : x ∈ V) (hy : y ∈ V),
        inner ℝ (x - y) (v ⟨x, hx⟩ - v ⟨y, hy⟩) = 0) ∧
      (∑ p ∈ V, ∑ q ∈ V, c p q = 2) ∧
      0 ≤ subPrestressForm V s c v := by
  classical
  let vTot : Plane → Plane := fun x => if hx : x ∈ V then v ⟨x, hx⟩ else 0
  have hvTot_eq : ∀ {x : Plane} (hx : x ∈ V), vTot x = v ⟨x, hx⟩ := fun hx => by
    dsimp only [vTot]; rw [dite_eq_left hx]
  set S_t : Finset (Plane × Plane) :=
    S.filter (fun e => inner ℝ (e.1 - e.2) (vTot e.1 - vTot e.2) = 0)
  set C_t : Finset (Plane × Plane) :=
    C.filter (fun e => inner ℝ (e.1 - e.2) (vTot e.1 - vTot e.2) = 0)
  -- Disjoint 3-way finite generator `(S_t ⊕ C_t) ⊕ Unit` with positivity slack `(0, 1)`:
  -- compactness of `convexHull ℝ (Set.range gen)` forces `lam > 0` automatically on separation!
  let gen : (S_t ⊕ C_t) ⊕ Unit → (V → Plane) × ℝ := fun idx =>
    match idx with
    | Sum.inl (Sum.inl e) => (dipoleOn_cp (V := V) e.1.1 e.1.2, ‖vTot e.1.1 - vTot e.1.2‖ ^ 2)
    | Sum.inl (Sum.inr e) => (-dipoleOn_cp (V := V) e.1.1 e.1.2, -(‖vTot e.1.1 - vTot e.1.2‖ ^ 2))
    | Sum.inr () => ((0 : V → Plane), (1 : ℝ))
  set K : Set ((V → Plane) × ℝ) := convexHull ℝ (Set.range gen)
  have h0_mem : ((0 : V → Plane), (0 : ℝ)) ∈ K := by
    by_contra hnot
    have hfin : (Set.range gen).Finite := Set.finite_range gen
    have hclosed : IsClosed K := (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed
    obtain ⟨L, u, hL0, hLK⟩ :=
      geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hclosed hnot
    rw [show ((0 : V → Plane), (0 : ℝ)) = (0 : (V → Plane) × ℝ) from rfl, map_zero] at hL0
    obtain ⟨aV, lam, hL_eq⟩ := exists_repr_prod_clm_cp L
    have hlam_pos : 0 < lam := by
      have hmem : gen (Sum.inr ()) ∈ K :=
        subset_convexHull ℝ _ (Set.mem_range_self (f := gen) (Sum.inr ()))
      have hpos : 0 < L (gen (Sum.inr ())) := hL0.trans (hLK _ hmem)
      rw [hL_eq] at hpos
      dsimp only [gen, dotConfig_cp] at hpos
      simp only [Pi.zero_apply, inner_zero_left, Finset.sum_const_zero, zero_add, mul_one] at hpos
      exact hpos
    let aTot : Plane → Plane := fun x => if hx : x ∈ V then (1 / lam) • aV ⟨x, hx⟩ else 0
    have hcardA : 2 ≤ A.card := by rw [hA.1.1]; exact hn
    have hA_min : IsMinimiser A.card A := by rw [hA.1.1]; exact hA
    apply not_isMinimiser_of_sub_buckling_escape (S := S) (C := C)
      hcardA hA.1.2 hseq vTot aTot _ _ _ _ hA_min
    · intro p hp q hq hpq hd1
      rcases hS_cover p hp hp q hq hq hpq hd1 with hmem | hpos
      · exact Or.inl hmem
      · right; rwa [hvTot_eq hp, hvTot_eq hq]
    · intro p hp q hq hpq hdD
      rcases hC_cover p hp hp q hq hq hpq hdD with hmem | hneg
      · exact Or.inl hmem
      · right; rwa [hvTot_eq hp, hvTot_eq hq]
    · intro e heS
      have h1 : e.1 ∈ V := (Finset.mem_product.1 (hvalid.1 heS)).1
      have h2 : e.2 ∈ V := (Finset.mem_product.1 (hvalid.1 heS)).2
      have hge : 0 ≤ inner ℝ (e.1 - e.2) (vTot e.1 - vTot e.2) := by
        rw [hvTot_eq h1, hvTot_eq h2]; exact hv_S e heS h1 h2
      rcases lt_or_eq_of_le hge with hpos | heq0
      · exact Or.inl hpos
      · right; left
        refine ⟨heq0.symm, ?_⟩
        have het : e ∈ S_t := Finset.mem_filter.2 ⟨heS, heq0.symm⟩
        have hmem : gen (Sum.inl (Sum.inl ⟨e, het⟩)) ∈ K :=
          subset_convexHull ℝ _ (Set.mem_range_self (f := gen) (Sum.inl (Sum.inl ⟨e, het⟩)))
        have hposL : 0 < L (gen (Sum.inl (Sum.inl ⟨e, het⟩))) := hL0.trans (hLK _ hmem)
        rw [hL_eq] at hposL
        dsimp only [gen] at hposL
        rw [dotConfig_dipoleOn_cp h1 h2 aV] at hposL
        have ha_eq : aTot e.1 - aTot e.2 = (1 / lam) • (aV ⟨e.1, h1⟩ - aV ⟨e.2, h2⟩) := by
          dsimp only [aTot]; rw [dite_eq_left h1, dite_eq_left h2, smul_sub]
        rw [ha_eq, real_inner_smul_right]
        have hmul := mul_pos (inv_pos.2 hlam_pos) hposL
        have hrew : lam⁻¹ * (inner ℝ (e.1 - e.2) (aV ⟨e.1, h1⟩ - aV ⟨e.2, h2⟩) +
            lam * ‖vTot e.1 - vTot e.2‖ ^ 2) =
            ‖vTot e.1 - vTot e.2‖ ^ 2 + (1 / lam) * inner ℝ (e.1 - e.2) (aV ⟨e.1, h1⟩ - aV ⟨e.2, h2⟩) := by
          field_simp [hlam_pos.ne']; ring
        linarith
    · intro e heC
      have h1 : e.1 ∈ V := (Finset.mem_product.1 (hvalid.2.1 heC)).1
      have h2 : e.2 ∈ V := (Finset.mem_product.1 (hvalid.2.1 heC)).2
      have hle : inner ℝ (e.1 - e.2) (vTot e.1 - vTot e.2) ≤ 0 := by
        rw [hvTot_eq h1, hvTot_eq h2]; exact hv_C e heC h1 h2
      rcases lt_or_eq_of_le hle with hneg | heq0
      · exact Or.inl hneg
      · right
        refine ⟨heq0, ?_⟩
        have het : e ∈ C_t := Finset.mem_filter.2 ⟨heC, heq0⟩
        have hmem : gen (Sum.inl (Sum.inr ⟨e, het⟩)) ∈ K :=
          subset_convexHull ℝ _ (Set.mem_range_self (f := gen) (Sum.inl (Sum.inr ⟨e, het⟩)))
        have hposL : 0 < L (gen (Sum.inl (Sum.inr ⟨e, het⟩))) := hL0.trans (hLK _ hmem)
        rw [hL_eq] at hposL
        dsimp only [gen] at hposL
        have hdot_neg : dotConfig_cp (-dipoleOn_cp (V := V) e.1 e.2) aV =
            -dotConfig_cp (dipoleOn_cp (V := V) e.1 e.2) aV := by
          dsimp only [dotConfig_cp]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [Pi.neg_apply, inner_neg_left]
        rw [hdot_neg, dotConfig_dipoleOn_cp h1 h2 aV] at hposL
        have ha_eq : aTot e.1 - aTot e.2 = (1 / lam) • (aV ⟨e.1, h1⟩ - aV ⟨e.2, h2⟩) := by
          dsimp only [aTot]; rw [dite_eq_left h1, dite_eq_left h2, smul_sub]
        rw [ha_eq, real_inner_smul_right]
        have hmul := mul_pos (inv_pos.2 hlam_pos) hposL
        have hrew : lam⁻¹ * (-inner ℝ (e.1 - e.2) (aV ⟨e.1, h1⟩ - aV ⟨e.2, h2⟩) +
            lam * -(‖vTot e.1 - vTot e.2‖ ^ 2)) =
            -(‖vTot e.1 - vTot e.2‖ ^ 2 + (1 / lam) * inner ℝ (e.1 - e.2) (aV ⟨e.1, h1⟩ - aV ⟨e.2, h2⟩)) := by
          field_simp [hlam_pos.ne']; ring
        linarith
  -- Extract convex weights from `(0, 0) ∈ convexHull ℝ (Set.range gen)`.
  dsimp only [K] at h0_mem
  rw [convexHull_range_eq_exists_affineCombination] at h0_mem
  obtain ⟨ι_fin, w_raw, hw_raw_nn, hw_raw_sum, hcomb⟩ := h0_mem
  have hvec_zero : ∑ idx ∈ ι_fin, w_raw idx • gen idx = ((0 : V → Plane), (0 : ℝ)) := by
    have hlin := Finset.affineCombination_eq_linear_combination ι_fin gen w_raw hw_raw_sum
    rwa [hlin] at hcomb
  let w : (S_t ⊕ C_t) ⊕ Unit → ℝ := fun idx => if idx ∈ ι_fin then w_raw idx else 0
  have hw_nn : ∀ idx, 0 ≤ w idx := fun idx => by
    dsimp only [w]; split_ifs with h; exact hw_raw_nn idx h; exact le_rfl
  have hw_sum1 : ∑ idx : (S_t ⊕ C_t) ⊕ Unit, w idx = 1 := by
    dsimp only [w]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact hw_raw_sum
  have hw_eq0 : ∑ idx : (S_t ⊕ C_t) ⊕ Unit, w idx • gen idx = ((0 : V → Plane), (0 : ℝ)) := by
    calc ∑ idx : (S_t ⊕ C_t) ⊕ Unit, w idx • gen idx
        = ∑ idx : (S_t ⊕ C_t) ⊕ Unit, if idx ∈ ι_fin then w_raw idx • gen idx else 0 := by
          refine Finset.sum_congr rfl fun idx _ => ?_
          dsimp only [w]; split_ifs <;> simp
      _ = ∑ idx ∈ ι_fin, w_raw idx • gen idx := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = ((0 : V → Plane), (0 : ℝ)) := hvec_zero
  -- Unpack raw directed weights on `S_t` and `C_t` and symmetrize.
  let ws : Plane → Plane → ℝ := fun x y =>
    if hxy : (x, y) ∈ S_t then w (Sum.inl (Sum.inl ⟨(x, y), hxy⟩)) else 0
  let wc : Plane → Plane → ℝ := fun x y =>
    if hxy : (x, y) ∈ C_t then w (Sum.inl (Sum.inr ⟨(x, y), hxy⟩)) else 0
  let s0 : Plane → Plane → ℝ := fun x y => (ws x y + ws y x) / 2
  let c0 : Plane → Plane → ℝ := fun x y => (wc x y + wc y x) / 2
  have hws_nn : ∀ x y, 0 ≤ ws x y := fun x y => by
    dsimp only [ws]; split_ifs with hxy; exact hw_nn _; exact le_rfl
  have hwc_nn : ∀ x y, 0 ≤ wc x y := fun x y => by
    dsimp only [wc]; split_ifs with hxy; exact hw_nn _; exact le_rfl
  have hs0_nn : ∀ x y, 0 ≤ s0 x y := fun x y => by dsimp only [s0]; linarith [hws_nn x y, hws_nn y x]
  have hc0_nn : ∀ x y, 0 ≤ c0 x y := fun x y => by dsimp only [c0]; linarith [hwc_nn x y, hwc_nn y x]
  have hs0_sym : ∀ x y, s0 x y = s0 y x := fun x y => by dsimp only [s0]; ring
  have hc0_sym : ∀ x y, c0 x y = c0 y x := fun x y => by dsimp only [c0]; ring
  have hSt_rev : ∀ x y, (x, y) ∈ S_t → (y, x) ∈ S_t := fun x y hxy => by
    rcases Finset.mem_filter.1 hxy with ⟨hS, ht⟩
    refine Finset.mem_filter.2 ⟨(hvalid.2.2.2.1 (x, y) hS).2, ?_⟩
    have h1 : y - x = -(x - y) := by abel
    have h2 : vTot y - vTot x = -(vTot x - vTot y) := by abel
    rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg, ht]
  have hCt_rev : ∀ x y, (x, y) ∈ C_t → (y, x) ∈ C_t := fun x y hxy => by
    rcases Finset.mem_filter.1 hxy with ⟨hC, ht⟩
    refine Finset.mem_filter.2 ⟨(hvalid.2.2.2.2 (x, y) hC).2, ?_⟩
    have h1 : y - x = -(x - y) := by abel
    have h2 : vTot y - vTot x = -(vTot x - vTot y) := by abel
    rw [h1, h2, inner_neg_left, inner_neg_right, neg_neg, ht]
  have hs0_suppS : ∀ x y, (x, y) ∉ S → s0 x y = 0 := fun x y hnot => by
    have h1 : (x, y) ∉ S_t := fun h => hnot (Finset.mem_filter.1 h).1
    have h2 : (y, x) ∉ S_t := fun h => h1 (hSt_rev y x h)
    dsimp only [s0, ws]; rw [dite_eq_right h1, dite_eq_right h2]; ring
  have hc0_suppC : ∀ x y, (x, y) ∉ C → c0 x y = 0 := fun x y hnot => by
    have h1 : (x, y) ∉ C_t := fun h => hnot (Finset.mem_filter.1 h).1
    have h2 : (y, x) ∉ C_t := fun h => h1 (hCt_rev y x h)
    dsimp only [c0, wc]; rw [dite_eq_right h1, dite_eq_right h2]; ring
  have hs0_tight : ∀ x y, s0 x y ≠ 0 → ∃ (hx : x ∈ V) (hy : y ∈ V),
      inner ℝ (x - y) (v ⟨x, hx⟩ - v ⟨y, hy⟩) = 0 := by
    intro x y hne
    have hxySt : (x, y) ∈ S_t := by
      by_contra hnot
      have h2 : (y, x) ∉ S_t := fun h => hnot (hSt_rev y x h)
      apply hne; dsimp only [s0, ws]; rw [dite_eq_right hnot, dite_eq_right h2]; ring
    rcases Finset.mem_filter.1 hxySt with ⟨hS, ht⟩
    have hx : x ∈ V := (Finset.mem_product.1 (hvalid.1 hS)).1
    have hy : y ∈ V := (Finset.mem_product.1 (hvalid.1 hS)).2
    refine ⟨hx, hy, ?_⟩
    rwa [hvTot_eq hx, hvTot_eq hy] at ht
  have hc0_tight : ∀ x y, c0 x y ≠ 0 → ∃ (hx : x ∈ V) (hy : y ∈ V),
      inner ℝ (x - y) (v ⟨x, hx⟩ - v ⟨y, hy⟩) = 0 := by
    intro x y hne
    have hxyCt : (x, y) ∈ C_t := by
      by_contra hnot
      have h2 : (y, x) ∉ C_t := fun h => hnot (hCt_rev y x h)
      apply hne; dsimp only [c0, wc]; rw [dite_eq_right hnot, dite_eq_right h2]; ring
    rcases Finset.mem_filter.1 hxyCt with ⟨hC, ht⟩
    have hx : x ∈ V := (Finset.mem_product.1 (hvalid.2.1 hC)).1
    have hy : y ∈ V := (Finset.mem_product.1 (hvalid.2.1 hC)).2
    refine ⟨hx, hy, ?_⟩
    rwa [hvTot_eq hx, hvTot_eq hy] at ht
  -- Split `hw_eq0` into vertex equilibrium and scalar prestress inequality.
  have hsum_split_fst :
      (∑ e : S_t, w (Sum.inl (Sum.inl e)) • dipoleOn_cp (V := V) e.1.1 e.1.2) -
      (∑ e : C_t, w (Sum.inl (Sum.inr e)) • dipoleOn_cp (V := V) e.1.1 e.1.2) = 0 := by
    have h1 := congrArg Prod.fst hw_eq0
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h1
    simp only [Fintype.sum_unique, Prod.fst_add, Prod.fst_sum, Prod.smul_fst, gen,
      smul_neg, Finset.sum_neg_distrib, smul_zero, add_zero] at h1
    rw [sub_eq_add_neg]; exact h1
  have hsum_split_snd :
      (∑ e : S_t, w (Sum.inl (Sum.inl e)) * ‖vTot e.1.1 - vTot e.1.2‖ ^ 2) -
      (∑ e : C_t, w (Sum.inl (Sum.inr e)) * ‖vTot e.1.1 - vTot e.1.2‖ ^ 2) +
      w (Sum.inr ()) = 0 := by
    have h2 := congrArg Prod.snd hw_eq0
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h2
    simp only [Fintype.sum_unique, Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, gen,
      mul_neg, Finset.sum_neg_distrib, mul_one] at h2
    rw [show (default : Unit) = () from rfl] at h2
    rw [sub_eq_add_neg]; exact h2
  -- Helper: convert `∑ e : S_t` into `∑ p ∈ V, ∑ q ∈ V` over `s0` (and likewise `C_t` / `c0`).
  have hdip_sum_S : ∀ p : V,
      (∑ e : S_t, w (Sum.inl (Sum.inl e)) • dipoleOn_cp (V := V) e.1.1 e.1.2) p =
        (2 : ℝ) • ∑ q ∈ V, s0 p.1 q • (p.1 - q) := by
    intro p
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, dipoleOn_cp, smul_add]
    rw [Finset.sum_add_distrib]
    have hpart1 : ∑ e : S_t, w (Sum.inl (Sum.inl e)) • (if p.1 = e.1.1 then e.1.1 - e.1.2 else 0) =
        ∑ q ∈ V, ws p.1 q • (p.1 - q) := by
      have hattach : ∑ e : S_t, w (Sum.inl (Sum.inl e)) • (if p.1 = e.1.1 then e.1.1 - e.1.2 else 0) =
          ∑ e ∈ S_t, ws e.1 e.2 • (if p.1 = e.1 then e.1 - e.2 else 0) := by
        rw [← Finset.sum_attach S_t]
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only [ws]; rw [dite_eq_left e.2]
      rw [hattach]
      have hsubV : S_t ⊆ V ×ˢ V := (Finset.filter_subset _ S).trans hvalid.1
      rw [Finset.sum_subset hsubV (fun e _ hnot => by
        dsimp only [ws]; rw [dite_eq_right hnot, zero_smul])]
      rw [Finset.sum_product, Finset.sum_eq_single p.1]
      · refine Finset.sum_congr rfl fun q _ => by simp
      · intro x _ hxp
        refine Finset.sum_eq_zero fun q _ => ?_
        simp [Ne.symm hxp]
      · intro h; exact absurd p.2 h
    have hpart2 : ∑ e : S_t, w (Sum.inl (Sum.inl e)) • (if p.1 = e.1.2 then e.1.2 - e.1.1 else 0) =
        ∑ q ∈ V, ws q p.1 • (p.1 - q) := by
      have hattach : ∑ e : S_t, w (Sum.inl (Sum.inl e)) • (if p.1 = e.1.2 then e.1.2 - e.1.1 else 0) =
          ∑ e ∈ S_t, ws e.1 e.2 • (if p.1 = e.2 then e.2 - e.1 else 0) := by
        rw [← Finset.sum_attach S_t]
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only [ws]; rw [dite_eq_left e.2]
      rw [hattach]
      have hsubV : S_t ⊆ V ×ˢ V := (Finset.filter_subset _ S).trans hvalid.1
      rw [Finset.sum_subset hsubV (fun e _ hnot => by
        dsimp only [ws]; rw [dite_eq_right hnot, zero_smul])]
      rw [Finset.sum_product_right, Finset.sum_eq_single p.1]
      · refine Finset.sum_congr rfl fun q _ => by simp
      · intro x _ hxp
        refine Finset.sum_eq_zero fun q _ => ?_
        simp [Ne.symm hxp]
      · intro h; exact absurd p.2 h
    rw [hpart1, hpart2, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [s0]
    rw [← add_smul, smul_smul]
    congr 1; ring
  have hdip_sum_C : ∀ p : V,
      (∑ e : C_t, w (Sum.inl (Sum.inr e)) • dipoleOn_cp (V := V) e.1.1 e.1.2) p =
        (2 : ℝ) • ∑ q ∈ V, c0 p.1 q • (p.1 - q) := by
    intro p
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, dipoleOn_cp, smul_add]
    rw [Finset.sum_add_distrib]
    have hpart1 : ∑ e : C_t, w (Sum.inl (Sum.inr e)) • (if p.1 = e.1.1 then e.1.1 - e.1.2 else 0) =
        ∑ q ∈ V, wc p.1 q • (p.1 - q) := by
      have hattach : ∑ e : C_t, w (Sum.inl (Sum.inr e)) • (if p.1 = e.1.1 then e.1.1 - e.1.2 else 0) =
          ∑ e ∈ C_t, wc e.1 e.2 • (if p.1 = e.1 then e.1 - e.2 else 0) := by
        rw [← Finset.sum_attach C_t]
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only [wc]; rw [dite_eq_left e.2]
      rw [hattach]
      have hsubV : C_t ⊆ V ×ˢ V := (Finset.filter_subset _ C).trans hvalid.2.1
      rw [Finset.sum_subset hsubV (fun e _ hnot => by
        dsimp only [wc]; rw [dite_eq_right hnot, zero_smul])]
      rw [Finset.sum_product, Finset.sum_eq_single p.1]
      · refine Finset.sum_congr rfl fun q _ => by simp
      · intro x _ hxp
        refine Finset.sum_eq_zero fun q _ => ?_
        simp [Ne.symm hxp]
      · intro h; exact absurd p.2 h
    have hpart2 : ∑ e : C_t, w (Sum.inl (Sum.inr e)) • (if p.1 = e.1.2 then e.1.2 - e.1.1 else 0) =
        ∑ q ∈ V, wc q p.1 • (p.1 - q) := by
      have hattach : ∑ e : C_t, w (Sum.inl (Sum.inr e)) • (if p.1 = e.1.2 then e.1.2 - e.1.1 else 0) =
          ∑ e ∈ C_t, wc e.1 e.2 • (if p.1 = e.2 then e.2 - e.1 else 0) := by
        rw [← Finset.sum_attach C_t]
        refine Finset.sum_congr rfl fun e _ => ?_
        dsimp only [wc]; rw [dite_eq_left e.2]
      rw [hattach]
      have hsubV : C_t ⊆ V ×ˢ V := (Finset.filter_subset _ C).trans hvalid.2.1
      rw [Finset.sum_subset hsubV (fun e _ hnot => by
        dsimp only [wc]; rw [dite_eq_right hnot, zero_smul])]
      rw [Finset.sum_product_right, Finset.sum_eq_single p.1]
      · refine Finset.sum_congr rfl fun q _ => by simp
      · intro x _ hxp
        refine Finset.sum_eq_zero fun q _ => ?_
        simp [Ne.symm hxp]
      · intro h; exact absurd p.2 h
    rw [hpart1, hpart2, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [c0]
    rw [← add_smul, smul_smul]
    congr 1; ring
  have hs0_bal : ∀ p ∈ V, ∑ q ∈ V, (s0 p q - c0 p q) • (p - q) = 0 := by
    intro p hp
    have hev := congrFun hsum_split_fst ⟨p, hp⟩
    simp only [Pi.sub_apply, Pi.zero_apply] at hev
    rw [hdip_sum_S ⟨p, hp⟩, hdip_sum_C ⟨p, hp⟩, ← smul_sub] at hev
    have hsub0 : (∑ q ∈ V, s0 p q • (p - q)) - (∑ q ∈ V, c0 p q • (p - q)) = 0 :=
      (smul_eq_zero.1 hev).resolve_left (by norm_num)
    rw [← Finset.sum_sub_distrib] at hsub0
    simpa only [sub_smul] using hsub0
  have heq0 : IsSubEquilibriumStress V S C s0 c0 :=
    ⟨hs0_sym, hc0_sym, hs0_suppS, hc0_suppC, hs0_bal⟩
  -- Rewrite `subPrestressForm V s0 c0 v` in terms of `w`!
  have hQ_S : ∑ p : V, ∑ q : V, s0 p.1 q.1 * ‖v p - v q‖ ^ 2 =
      ∑ e : S_t, w (Sum.inl (Sum.inl e)) * ‖vTot e.1.1 - vTot e.1.2‖ ^ 2 := by
    have hattach : ∑ e : S_t, w (Sum.inl (Sum.inl e)) * ‖vTot e.1.1 - vTot e.1.2‖ ^ 2 =
        ∑ e ∈ S_t, ws e.1 e.2 * ‖vTot e.1 - vTot e.2‖ ^ 2 := by
      rw [← Finset.sum_attach S_t]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [ws]; rw [dite_eq_left e.2]
    rw [hattach]
    have hsubV : S_t ⊆ V ×ˢ V := (Finset.filter_subset _ S).trans hvalid.1
    rw [Finset.sum_subset hsubV (fun e _ hnot => by
      dsimp only [ws]; rw [dite_eq_right hnot, zero_mul])]
    rw [Finset.sum_product]
    have hcoe : ∑ p : V, ∑ q : V, s0 p.1 q.1 * ‖v p - v q‖ ^ 2 =
        ∑ p ∈ V, ∑ q ∈ V, s0 p q * ‖vTot p - vTot q‖ ^ 2 := by
      rw [← Finset.sum_attach V]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_attach V]
      refine Finset.sum_congr rfl fun q _ => by rw [hvTot_eq p.2, hvTot_eq q.2]
    rw [hcoe]
    have hswap : ∑ p ∈ V, ∑ q ∈ V, ws q p * ‖vTot p - vTot q‖ ^ 2 =
        ∑ p ∈ V, ∑ q ∈ V, ws p q * ‖vTot p - vTot q‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [norm_sub_rev]
    have havg : ∑ p ∈ V, ∑ q ∈ V, s0 p q * ‖vTot p - vTot q‖ ^ 2 =
        ((∑ p ∈ V, ∑ q ∈ V, ws p q * ‖vTot p - vTot q‖ ^ 2) +
         (∑ p ∈ V, ∑ q ∈ V, ws q p * ‖vTot p - vTot q‖ ^ 2)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => by dsimp only [s0]; ring
    linarith [havg, hswap]
  have hQ_C : ∑ p : V, ∑ q : V, c0 p.1 q.1 * ‖v p - v q‖ ^ 2 =
      ∑ e : C_t, w (Sum.inl (Sum.inr e)) * ‖vTot e.1.1 - vTot e.1.2‖ ^ 2 := by
    have hattach : ∑ e : C_t, w (Sum.inl (Sum.inr e)) * ‖vTot e.1.1 - vTot e.1.2‖ ^ 2 =
        ∑ e ∈ C_t, wc e.1 e.2 * ‖vTot e.1 - vTot e.2‖ ^ 2 := by
      rw [← Finset.sum_attach C_t]
      refine Finset.sum_congr rfl fun e _ => ?_
      dsimp only [wc]; rw [dite_eq_left e.2]
    rw [hattach]
    have hsubV : C_t ⊆ V ×ˢ V := (Finset.filter_subset _ C).trans hvalid.2.1
    rw [Finset.sum_subset hsubV (fun e _ hnot => by
      dsimp only [wc]; rw [dite_eq_right hnot, zero_mul])]
    rw [Finset.sum_product]
    have hcoe : ∑ p : V, ∑ q : V, c0 p.1 q.1 * ‖v p - v q‖ ^ 2 =
        ∑ p ∈ V, ∑ q ∈ V, c0 p q * ‖vTot p - vTot q‖ ^ 2 := by
      rw [← Finset.sum_attach V]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_attach V]
      refine Finset.sum_congr rfl fun q _ => by rw [hvTot_eq p.2, hvTot_eq q.2]
    rw [hcoe]
    have hswap : ∑ p ∈ V, ∑ q ∈ V, wc q p * ‖vTot p - vTot q‖ ^ 2 =
        ∑ p ∈ V, ∑ q ∈ V, wc p q * ‖vTot p - vTot q‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [norm_sub_rev]
    have havg : ∑ p ∈ V, ∑ q ∈ V, c0 p q * ‖vTot p - vTot q‖ ^ 2 =
        ((∑ p ∈ V, ∑ q ∈ V, wc p q * ‖vTot p - vTot q‖ ^ 2) +
         (∑ p ∈ V, ∑ q ∈ V, wc q p * ‖vTot p - vTot q‖ ^ 2)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ => by dsimp only [c0]; ring
    linarith [havg, hswap]
  have hQ0_nn : 0 ≤ subPrestressForm V s0 c0 v := by
    unfold subPrestressForm
    rw [hQ_C, hQ_S]
    linarith [hsum_split_snd, hw_nn (Sum.inr ())]
  -- Prove `Ctot := ∑ p ∈ V, ∑ q ∈ V, c0 p q > 0` via `no_nonzero_nonneg_pure_strut_subEquilibriumStress`!
  set Ctot : ℝ := ∑ p ∈ V, ∑ q ∈ V, c0 p q
  have hCtot_nn : 0 ≤ Ctot := Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun q _ => hc0_nn p q
  have hCtot_pos : 0 < Ctot := by
    refine lt_of_le_of_ne hCtot_nn ?_
    intro h0
    have hc0_zero : ∀ x y, c0 x y = 0 := by
      intro x y
      by_cases hxyC : (x, y) ∈ C
      · have hx : x ∈ V := (Finset.mem_product.1 (hvalid.2.1 hxyC)).1
        have hy : y ∈ V := (Finset.mem_product.1 (hvalid.2.1 hxyC)).2
        have hrow0 : ∑ q ∈ V, c0 x q = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun p _ =>
            Finset.sum_nonneg fun q _ => hc0_nn p q)).1 h0.symm x hx
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun q _ => hc0_nn x q)).1 hrow0 y hy
      · exact hc0_suppC x y hxyC
    have heq_pure : IsSubEquilibriumStress V S C s0 (fun _ _ => 0) := by
      refine ⟨hs0_sym, fun _ _ => rfl, hs0_suppS, fun _ _ _ => rfl, fun p hp => ?_⟩
      have hb := hs0_bal p hp
      have hcongr : ∑ q ∈ V, (s0 p q - 0) • (p - q) = ∑ q ∈ V, (s0 p q - c0 p q) • (p - q) :=
        Finset.sum_congr rfl fun q _ => by rw [hc0_zero p q]
      rw [hcongr]; exact hb
    have hs0_zero : ∀ x y, s0 x y = 0 :=
      no_nonzero_nonneg_pure_strut_subEquilibriumStress hvalid hs0_nn heq_pure
    -- Both `ws` and `wc` vanish identically, forcing `w (Sum.inr ()) = 1`, contradicting `hsum_split_snd`!
    have hw_S_zero : ∀ e : S_t, w (Sum.inl (Sum.inl e)) = 0 := fun e => by
      have h := hs0_zero e.1.1 e.1.2
      dsimp only [s0, ws] at h
      rw [dite_eq_left e.2] at h
      have h2 := hws_nn e.1.2 e.1.1
      dsimp only [ws] at h2
      linarith [hw_nn (Sum.inl (Sum.inl e))]
    have hw_C_zero : ∀ e : C_t, w (Sum.inl (Sum.inr e)) = 0 := fun e => by
      have h := hc0_zero e.1.1 e.1.2
      dsimp only [c0, wc] at h
      rw [dite_eq_left e.2] at h
      have h2 := hwc_nn e.1.2 e.1.1
      dsimp only [wc] at h2
      linarith [hw_nn (Sum.inl (Sum.inr e))]
    have hw1 : w (Sum.inr ()) = 1 := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at hw_sum1
      simp only [Fintype.sum_unique, hw_S_zero, hw_C_zero, Finset.sum_const_zero, zero_add] at hw_sum1
      rw [show (default : Unit) = () from rfl] at hw_sum1
      exact hw_sum1
    simp only [hw_S_zero, hw_C_zero, zero_mul, Finset.sum_const_zero, sub_self, zero_add, hw1] at hsum_split_snd
    norm_num at hsum_split_snd
  -- Rescale `(s0, c0)` by `α := 2 / Ctot > 0`.
  set α : ℝ := 2 / Ctot
  have hα_pos : 0 < α := div_pos (by norm_num) hCtot_pos
  refine ⟨fun x y => α * s0 x y, fun x y => α * c0 x y,
    fun x y => mul_nonneg hα_pos.le (hs0_nn x y),
    fun x y => mul_nonneg hα_pos.le (hc0_nn x y),
    ⟨fun x y => by dsimp only; rw [hs0_sym], fun x y => by dsimp only; rw [hc0_sym],
     fun x y h => by dsimp only; rw [hs0_suppS x y h, mul_zero],
     fun x y h => by dsimp only; rw [hc0_suppC x y h, mul_zero],
     fun p hp => by
       have hrew : ∑ q ∈ V, (α * s0 p q - α * c0 p q) • (p - q) =
           α • ∑ q ∈ V, (s0 p q - c0 p q) • (p - q) := by
         rw [Finset.smul_sum]
         refine Finset.sum_congr rfl fun q _ => by rw [← mul_sub, mul_smul]
       rw [hrew, hs0_bal p hp, smul_zero]⟩,
    fun x y hne => hs0_tight x y (fun h0 => hne (by dsimp only; rw [h0, mul_zero])),
    fun x y hne => hc0_tight x y (fun h0 => hne (by dsimp only; rw [h0, mul_zero])), ?_, ?_⟩
  · have hsum_c : ∑ p ∈ V, ∑ q ∈ V, α * c0 p q = α * Ctot := by
      dsimp only [Ctot]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    rw [hsum_c]
    dsimp only [α]
    field_simp [hCtot_pos.ne']
  · unfold subPrestressForm at hQ0_nn ⊢
    have hmul_c : ∑ p : V, ∑ q : V, α * c0 p.1 q.1 * ‖v p - v q‖ ^ 2 =
        α * ∑ p : V, ∑ q : V, c0 p.1 q.1 * ‖v p - v q‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    have hmul_s : ∑ p : V, ∑ q : V, α * s0 p.1 q.1 * ‖v p - v q‖ ^ 2 =
        α * ∑ p : V, ∑ q : V, s0 p.1 q.1 * ‖v p - v q‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by ring
    rw [hmul_c, hmul_s, ← mul_sub]
    exact mul_nonneg hα_pos.le hQ0_nn

end Erdos103
