module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.BezdekFodor8
public import Erdos103.HullDefectScaling
public import Erdos103.Caging
public import Erdos103.UnifiedCaging
public import Erdos103.Tensegrity
public import Erdos103.PlateauCollapse
public import Erdos103.UnitContactAndDegreeBounds
public import Erdos103.K3DomainsAndCrystallinity
public import Erdos103.InfinitesimalRigidityAndSharpMaxwell
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Interior Low-Degree Sparsity, Forest Structure on `I₃`, & Sharp Global Degree-3 Defect Laws (`InteriorSparsityAndDegreeLaws`)

This module (Cycle 23 Track 1B) is strictly `sorry`-free (zero edits to any frozen module,
zero `native_decide`) and establishes the exact combinatorial sparsity and global degree-accounting
laws governing low-degree interior vertices under `h n < ⊤`:

1. **`(2, 1)`-Sparsity & Boundary-Exit Law on `I_{≤4}` (`4 ≤ n`, `h n < ⊤`; cf. Maxwell 1864,
   Laman 1970, Roth–Whiteley 1981, Streinu–Theran 2010 for pinned rigidity sparsity):**
   - `interiorDegThree`, `interiorDegLeFour`: strictly non-extreme vertices of unit degree `3`
     and `≤ 4` respectively.
   - `sparsity_and_boundary_of_subset_interiorDegLeFour`: every nonempty `S ⊆ I_{≤4}` satisfies
     `|E(S, S)| + |S ∩ I₃| + 1 ≤ 2 |S|` and `|S ∩ I₃| + 2 ≤ |E(A, S) \ E(S, S)|`.
2. **Strict Forest Sparsity, Peelable Leaves, & Full Cycle-Freeness of `I₃` (`4 ≤ n`, `h n < ⊤`):**
   - `forest_sparsity_of_subset_interiorDegThree`: `|E(S, S)| + 1 ≤ |S|` and `|S| + 2 ≤ |E(A, S) \ E(S, S)|`.
   - `exists_le_one_internal_deg_of_subset_interiorDegThree`: every nonempty `S ⊆ I₃` has a leaf
     `p ∈ S` with `deg_S(p) ≤ 1` and `deg_{A \ S}(p) ≥ 2`.
   - `no_injective_unitCycle_in_interiorDegThree`: `I₃` contains NO injective unit-distance cycle
     of any length `m ≥ 3`.
   - `no_unitTriangle_subset_interiorDegThree`: no unit triangle `T ∈ unitTriangles A` lies in `I₃`.
3. **Sharp Global Interior Degree-3 Defect Laws (`∀ n ≥ 3`, `h n < ⊤`):**
   - `card_interiorDegThree_add_two_le_sum_ext_add_highDeg_of_h_lt_top`:
     `|I₃| + 2 ≤ (∑_{v ∈ ext(A)} d₁(v)) + |A₅| + 2 |A₆|`.
   - `card_interiorDegThree_add_two_le_three_mul_ext_add_highDeg_of_h_lt_top`:
     `|I₃| + 2 ≤ 3 |ext(A)| + |A₅| + 2 |A₆|`.
-/

open scoped BigOperators Classical

@[expose] public section

namespace Erdos103

open BezdekFodor8

/-! ### 0. Definitions & Subset Handshake Double-Counting -/

/-- Strictly non-extreme vertices of `A` having exact unit-distance degree `3`. -/
noncomputable def interiorDegThree (A : Finset Plane) : Finset Plane :=
  (A \ BezdekFodor8.extremePts A).filter (fun p => (unitNeighbors A p).card = 3)

/-- Strictly non-extreme vertices of `A` having unit-distance degree `≤ 4`. -/
noncomputable def interiorDegLeFour (A : Finset Plane) : Finset Plane :=
  (A \ BezdekFodor8.extremePts A).filter (fun p => (unitNeighbors A p).card ≤ 4)

private lemma incidentUnitEdges_subset_of_subset {A S : Finset Plane} (hSA : S ⊆ A) :
    incidentUnitEdges S S ⊆ incidentUnitEdges A S := by
  intro e he
  induction e using Sym2.ind with
  | _ p q =>
    rcases mem_incidentUnitEdges_iff.1 he with ⟨hpS, hqS, hpq, hd, _⟩
    exact mem_incidentUnitEdges_iff.2 ⟨hSA hpS, hSA hqS, hpq, hd, Or.inl hpS⟩

/-- Internal handshake: `∑ p ∈ S, (unitNeighbors S p).card = 2 * (incidentUnitEdges S S).card`. -/
private lemma sum_unitNeighbors_internal (S : Finset Plane) :
    ∑ p ∈ S, (unitNeighbors S p).card = 2 * (incidentUnitEdges S S).card := by
  set D_in : Finset (Plane × Plane) := (S ×ˢ S).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 = 1)
  have hD_card : D_in.card = ∑ p ∈ S, (unitNeighbors S p).card := by
    have hbij : D_in.card = ∑ p ∈ S, (D_in.filter (fun e => e.1 = p)).card := by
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
      rcases mem_unitNeighbors.1 hq with ⟨hqS, hqp, hd⟩
      refine ⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨hp, hqS⟩, hqp.symm, hd⟩, rfl⟩, rfl⟩
  have hfiber : D_in.card = 2 * (incidentUnitEdges S S).card := by
    have hmap := Finset.card_eq_sum_card_fiberwise (s := D_in) (t := incidentUnitEdges S S)
      (f := fun e : Plane × Plane => s(e.1, e.2)) (by
        intro ⟨p, q⟩ he
        rcases Finset.mem_filter.1 he with ⟨hpq, hne, hd⟩
        rcases Finset.mem_product.1 hpq with ⟨hpS, hqS⟩
        exact mem_incidentUnitEdges_iff.2 ⟨hpS, hqS, hne, hd, Or.inl hpS⟩)
    rw [hmap]
    have hconst : ∀ e ∈ incidentUnitEdges S S,
        ({x ∈ D_in | s(x.1, x.2) = e} : Finset (Plane × Plane)).card = 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ p q =>
        rcases mem_incidentUnitEdges_iff.1 he with ⟨hpS, hqS, hpq, hd, _⟩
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
            · exact ⟨⟨⟨hpS, hqS⟩, hpq, hd⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨⟨hqS, hpS⟩, hpq.symm, by rwa [dist_comm]⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [heq_set, Finset.card_pair]
        intro hswap
        exact hpq (Prod.mk.inj hswap).1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Crossing handshake: `∑ p ∈ S, (unitNeighbors (A \ S) p).card = |(incidentUnitEdges A S) \ (incidentUnitEdges S S)|`. -/
private lemma sum_unitNeighbors_crossing {A S : Finset Plane} (hSA : S ⊆ A) :
    ∑ p ∈ S, (unitNeighbors (A \ S) p).card =
      ((incidentUnitEdges A S) \ (incidentUnitEdges S S)).card := by
  set D_out : Finset (Plane × Plane) :=
    (S ×ˢ (A \ S)).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 = 1)
  have hD_card : D_out.card = ∑ p ∈ S, (unitNeighbors (A \ S) p).card := by
    have hbij : D_out.card = ∑ p ∈ S, (D_out.filter (fun e => e.1 = p)).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext ⟨a, b⟩
        simp only [D_out, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_product]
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
      exact Prod.ext ((Finset.mem_filter.1 h₁).2.trans (Finset.mem_filter.1 h₂).2.symm) hbe
    · intro q hq
      rcases mem_unitNeighbors.1 hq with ⟨hqAS, hqp, hd⟩
      refine ⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨hp, hqAS⟩, hqp.symm, hd⟩, rfl⟩, rfl⟩
  rw [← hD_card]
  refine Finset.card_bij (fun e _ => s(e.1, e.2)) ?_ ?_ ?_
  · intro ⟨p, q⟩ he
    rcases Finset.mem_filter.1 he with ⟨hpq, hne, hd⟩
    rcases Finset.mem_product.1 hpq with ⟨hpS, hqAS⟩
    rcases Finset.mem_sdiff.1 hqAS with ⟨hqA, hqS⟩
    refine Finset.mem_sdiff.2 ⟨mem_incidentUnitEdges_iff.2 ⟨hSA hpS, hqA, hne, hd, Or.inl hpS⟩, ?_⟩
    intro hmem
    rcases mem_incidentUnitEdges_iff.1 hmem with ⟨_, hqS', _, _, _⟩
    exact hqS hqS'
  · intro ⟨p₁, q₁⟩ h₁ ⟨p₂, q₂⟩ h₂ heq
    rcases Finset.mem_filter.1 h₁ with ⟨h1p, _, _⟩
    rcases Finset.mem_product.1 h1p with ⟨hp₁S, hq₁AS⟩
    rcases Finset.mem_filter.1 h₂ with ⟨h2p, _, _⟩
    rcases Finset.mem_product.1 h2p with ⟨hp₂S, hq₂AS⟩
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim ((Finset.mem_sdiff.1 hq₁AS).2 hp₂S)
  · intro e he
    induction e using Sym2.ind with
    | _ p q =>
      rcases Finset.mem_sdiff.1 he with ⟨heAS, heSS⟩
      rcases mem_incidentUnitEdges_iff.1 heAS with ⟨hpA, hqA, hpq, hd, hpS | hqS⟩
      · have hqS : q ∉ S := fun hqS' =>
          heSS (mem_incidentUnitEdges_iff.2 ⟨hpS, hqS', hpq, hd, Or.inl hpS⟩)
        refine ⟨(p, q), Finset.mem_filter.2
          ⟨Finset.mem_product.2 ⟨hpS, Finset.mem_sdiff.2 ⟨hqA, hqS⟩⟩, hpq, hd⟩, rfl⟩
      · have hpS : p ∉ S := fun hpS' =>
          heSS (mem_incidentUnitEdges_iff.2 ⟨hpS', hqS, hpq, hd, Or.inl hpS'⟩)
        refine ⟨(q, p), Finset.mem_filter.2
          ⟨Finset.mem_product.2 ⟨hqS, Finset.mem_sdiff.2 ⟨hpA, hpS⟩⟩, hpq.symm,
            by rwa [dist_comm]⟩, Sym2.eq_swap⟩

/-- Degree split on any vertex `p` for `S ⊆ A`: `d_A(p) = d_S(p) + d_{A \ S}(p)`. -/
private lemma card_unitNeighbors_split {A S : Finset Plane} (hSA : S ⊆ A) (p : Plane) :
    (unitNeighbors A p).card = (unitNeighbors S p).card + (unitNeighbors (A \ S) p).card := by
  have hunion : unitNeighbors S p ∪ unitNeighbors (A \ S) p = unitNeighbors A p := by
    ext q
    simp only [Finset.mem_union, mem_unitNeighbors, Finset.mem_sdiff]
    constructor
    · rintro (⟨hqS, hqp, hd⟩ | ⟨⟨hqA, _⟩, hqp, hd⟩)
      · exact ⟨hSA hqS, hqp, hd⟩
      · exact ⟨hqA, hqp, hd⟩
    · rintro ⟨hqA, hqp, hd⟩
      by_cases hqS : q ∈ S
      · exact Or.inl ⟨hqS, hqp, hd⟩
      · exact Or.inr ⟨⟨hqA, hqS⟩, hqp, hd⟩
  have hdisj : Disjoint (unitNeighbors S p) (unitNeighbors (A \ S) p) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    exact (Finset.mem_sdiff.1 (mem_unitNeighbors.1 hq2).1).2 (mem_unitNeighbors.1 hq1).1
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

/-- Subset double-counting identity:
`∑ p ∈ S, d_A(p) = |E(A, S)| + |E(S, S)|` and `2 |E(A, S)| = ∑ p ∈ S, d_A(p) + |E(A, S) \ E(S, S)|`. -/
private lemma subset_degree_double_count {A S : Finset Plane} (hSA : S ⊆ A) :
    ∑ p ∈ S, (unitNeighbors A p).card =
      (incidentUnitEdges A S).card + (incidentUnitEdges S S).card ∧
    2 * (incidentUnitEdges A S).card =
      (∑ p ∈ S, (unitNeighbors A p).card) +
        ((incidentUnitEdges A S) \ (incidentUnitEdges S S)).card := by
  have hsplit : ∑ p ∈ S, (unitNeighbors A p).card =
      (∑ p ∈ S, (unitNeighbors S p).card) + ∑ p ∈ S, (unitNeighbors (A \ S) p).card := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => card_unitNeighbors_split hSA p
  rw [sum_unitNeighbors_internal, sum_unitNeighbors_crossing hSA] at hsplit
  have hsub := incidentUnitEdges_subset_of_subset hSA
  have hcard_sdiff := Finset.card_sdiff_add_card_eq_card hsub
  omega

/-- Under `4 ≤ n` and `h n < ⊤`, every strictly non-extreme vertex `p ∈ A \ extremePts A`
has unit-distance degree `3 ≤ d₁(p) ≤ 6`. -/
private lemma interior_degree_bounds_of_h_lt_top {n : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane}
    (hp : p ∈ A \ BezdekFodor8.extremePts A) :
    3 ≤ (unitNeighbors A p).card ∧ (unitNeighbors A p).card ≤ 6 := by
  rcases Finset.mem_sdiff.1 hp with ⟨hpA, hp_nExt⟩
  have hfront : A.filter (fun x => x ∈ frontier (convexHull ℝ (A : Set Plane))) =
      BezdekFodor8.extremePts A :=
    frontier_eq_extremePts_of_h_lt_top hn hh hA
  have hp_nFront : p ∉ frontier (convexHull ℝ (A : Set Plane)) := by
    intro hpf
    have : p ∈ BezdekFodor8.extremePts A := by
      rw [← hfront]; exact Finset.mem_filter.2 ⟨hpA, hpf⟩
    exact hp_nExt this
  have hp_int : p ∈ interior (convexHull ℝ (A : Set Plane)) :=
    (mem_interior_convexHull_iff_not_mem_frontier hpA).2 hp_nFront
  have hge3 : 3 ≤ (unitNeighbors A p).card :=
    three_le_unitNeighbor_card_of_interior (by omega) hh hA hpA hp_int
  have hle6 : (unitNeighbors A p).card ≤ 6 :=
    unitNeighbor_card_le_six hA.1.2
  exact ⟨hge3, hle6⟩

/-! ### 1. `(2, 1)`-Sparsity & Boundary-Exit Law on `I_{≤4}` -/

/-- **`(2, 1)`-Sparsity & Boundary-Exit Law on `I_{≤4}` (`4 ≤ n`, `h n < ⊤`):**
For every nonempty `S ⊆ interiorDegLeFour A`,
`|E(S, S)| + |S ∩ I₃| + 1 ≤ 2 |S|` and `|S ∩ I₃| + 2 ≤ |E(A, S) \ E(S, S)|`. -/
theorem sparsity_and_boundary_of_subset_interiorDegLeFour {n : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    {A S : Finset Plane} (hA : IsMinimiser n A)
    (hSne : S.Nonempty) (hS : S ⊆ interiorDegLeFour A) :
    (incidentUnitEdges S S).card + (S ∩ interiorDegThree A).card + 1 ≤ 2 * S.card ∧
    (S ∩ interiorDegThree A).card + 2 ≤ ((incidentUnitEdges A S) \ (incidentUnitEdges S S)).card := by
  have hS_int : S ⊆ A \ BezdekFodor8.extremePts A :=
    hS.trans (Finset.filter_subset _ _)
  have hSA : S ⊆ A := hS_int.trans Finset.sdiff_subset
  have hmaxwell : 2 * S.card + 1 ≤ (incidentUnitEdges A S).card :=
    pinned_interior_maxwell_bound hn hh hA hSne hS_int
  have hsum_deg : (∑ p ∈ S, (unitNeighbors A p).card) + (S ∩ interiorDegThree A).card =
      4 * S.card := by
    have hpt : ∀ p ∈ S, (unitNeighbors A p).card +
        (if p ∈ interiorDegThree A then 1 else 0) = 4 := by
      intro p hpS
      have hp4 := Finset.mem_filter.1 (hS hpS)
      have hge3 := (interior_degree_bounds_of_h_lt_top hn hh hA hp4.1).1
      by_cases h3 : (unitNeighbors A p).card = 3
      · have hp3 : p ∈ interiorDegThree A := Finset.mem_filter.2 ⟨hp4.1, h3⟩
        simp [hp3, h3]
      · have hp3 : p ∉ interiorDegThree A := fun h => h3 (Finset.mem_filter.1 h).2
        simp only [hp3, ↓reduceIte, add_zero]
        omega
    have hsum_eq := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, smul_eq_mul, mul_comm] at hsum_eq
    have hfilter_eq : (S.filter (fun p => p ∈ interiorDegThree A)) = S ∩ interiorDegThree A := by
      ext x; simp [Finset.mem_inter]
    rw [hfilter_eq] at hsum_eq
    exact hsum_eq
  rcases subset_degree_double_count hSA with ⟨hdc1, hdc2⟩
  omega

/-! ### 2. Strict Forest Sparsity, Peelable Leaves, & Full Cycle-Freeness on `I₃` -/

/-- **Strict Forest Sparsity & `|S| + 2` Exit Struts on `I₃` (`4 ≤ n`, `h n < ⊤`):** -/
theorem forest_sparsity_of_subset_interiorDegThree {n : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    {A S : Finset Plane} (hA : IsMinimiser n A)
    (hSne : S.Nonempty) (hS : S ⊆ interiorDegThree A) :
    (incidentUnitEdges S S).card + 1 ≤ S.card ∧
    S.card + 2 ≤ ((incidentUnitEdges A S) \ (incidentUnitEdges S S)).card := by
  have hS4 : S ⊆ interiorDegLeFour A := by
    intro p hp
    rcases Finset.mem_filter.1 (hS hp) with ⟨hpI, h3⟩
    exact Finset.mem_filter.2 ⟨hpI, by omega⟩
  have hsp := sparsity_and_boundary_of_subset_interiorDegLeFour hn hh hA hSne hS4
  have hinter : S ∩ interiorDegThree A = S := Finset.inter_eq_left.2 hS
  rw [hinter] at hsp
  omega

/-- **Peelable Leaf in Every Nonempty Subset of `I₃` (`4 ≤ n`, `h n < ⊤`):**
Every nonempty `S ⊆ I₃` contains a vertex `p ∈ S` with at most `1` internal unit neighbor in `S`
and at least `2` exit unit neighbors in `A \ S`. -/
theorem exists_le_one_internal_deg_of_subset_interiorDegThree {n : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    {A S : Finset Plane} (hA : IsMinimiser n A)
    (hSne : S.Nonempty) (hS : S ⊆ interiorDegThree A) :
    ∃ p ∈ S, (unitNeighbors S p).card ≤ 1 ∧ 2 ≤ (unitNeighbors (A \ S) p).card := by
  have hSA : S ⊆ A := (hS.trans (Finset.filter_subset _ _)).trans Finset.sdiff_subset
  have hfor := (forest_sparsity_of_subset_interiorDegThree hn hh hA hSne hS).1
  have hsum : ∑ p ∈ S, (unitNeighbors S p).card < 2 * S.card := by
    rw [sum_unitNeighbors_internal]
    omega
  have hex : ∃ p ∈ S, (unitNeighbors S p).card < 2 := by
    by_contra hall
    push Not at hall
    have hge : 2 * S.card ≤ ∑ p ∈ S, (unitNeighbors S p).card := by
      calc 2 * S.card = ∑ _p ∈ S, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ p ∈ S, (unitNeighbors S p).card := Finset.sum_le_sum hall
    omega
  rcases hex with ⟨p, hpS, hp_lt2⟩
  have hp3 : (unitNeighbors A p).card = 3 := (Finset.mem_filter.1 (hS hpS)).2
  have hsplit := card_unitNeighbors_split hSA p
  exact ⟨p, hpS, by omega, by omega⟩

/-- **Full Cycle-Freeness of `I₃` (`4 ≤ n`, `h n < ⊤`):**
No injective unit-distance cycle of length `m ≥ 3` can be contained in `interiorDegThree A`. -/
theorem no_injective_unitCycle_in_interiorDegThree {n m : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    (hm : 3 ≤ m) {A : Finset Plane} (hA : IsMinimiser n A)
    (γ : Fin m → Plane) (hinj : Function.Injective γ)
    (hstep : ∀ i : Fin m, dist (γ i) (γ ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩) = 1) :
    ∃ i : Fin m, γ i ∉ interiorDegThree A := by
  by_contra hall
  push Not at hall
  set S : Finset Plane := Finset.univ.image γ
  have hSne : S.Nonempty := ⟨γ ⟨0, by omega⟩, Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
  have hS : S ⊆ interiorDegThree A := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
    exact hall i
  obtain ⟨p, hpS, hp_le1, _⟩ :=
    exists_le_one_internal_deg_of_subset_interiorDegThree hn hh hA hSne hS
  rcases Finset.mem_image.1 hpS with ⟨i, _, rfl⟩
  let i_next : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
  let i_prev : Fin m := ⟨(i.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  have hnext_ne_i : i_next ≠ i := by
    intro h
    have hv : (i.1 + 1) % m = i.1 := congrArg Fin.val h
    have hi : i.1 < m := i.2
    by_cases hlast : i.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hlast] at hv; omega
    · have : i.1 + 1 = m := by omega
      rw [this, Nat.mod_self] at hv; omega
  have hprev_ne_i : i_prev ≠ i := by
    intro h
    have hv : (i.1 + m - 1) % m = i.1 := congrArg Fin.val h
    have hi : i.1 < m := i.2
    by_cases hzero : i.1 = 0
    · rw [hzero] at hv
      have hlt : 0 + m - 1 < m := by omega
      rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · have hmod : (i.1 + m - 1) % m = i.1 - 1 := by
        have heq : i.1 + m - 1 = (i.1 - 1) + m := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod] at hv; omega
  have hnext_ne_prev : i_next ≠ i_prev := by
    intro h
    have hv : (i.1 + 1) % m = (i.1 + m - 1) % m := congrArg Fin.val h
    have hi : i.1 < m := i.2
    by_cases hzero : i.1 = 0
    · rw [hzero] at hv
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · have hmod_p : (i.1 + m - 1) % m = i.1 - 1 := by
        have heq : i.1 + m - 1 = (i.1 - 1) + m := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod_p] at hv
      by_cases hlast : i.1 + 1 < m
      · rw [Nat.mod_eq_of_lt hlast] at hv; omega
      · have : i.1 + 1 = m := by omega
        rw [this, Nat.mod_self] at hv; omega
  have hprev_next : (⟨(i_prev.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i := by
    ext
    dsimp only [i_prev]
    have hi : i.1 < m := i.2
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq : i.1 + m - 1 + 1 = i.1 + m := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hd_next : dist (γ i) (γ i_next) = 1 := hstep i
  have hd_prev : dist (γ i) (γ i_prev) = 1 := by
    have hst := hstep i_prev
    rw [hprev_next, dist_comm] at hst
    exact hst
  have hmem_next : γ i_next ∈ unitNeighbors S (γ i) :=
    mem_unitNeighbors.2 ⟨Finset.mem_image.2 ⟨i_next, Finset.mem_univ _, rfl⟩,
      fun h => hnext_ne_i (hinj h), hd_next⟩
  have hmem_prev : γ i_prev ∈ unitNeighbors S (γ i) :=
    mem_unitNeighbors.2 ⟨Finset.mem_image.2 ⟨i_prev, Finset.mem_univ _, rfl⟩,
      fun h => hprev_ne_i (hinj h), hd_prev⟩
  have hsub2 : ({γ i_next, γ i_prev} : Finset Plane) ⊆ unitNeighbors S (γ i) := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx'
    · exact hmem_next
    · rcases Finset.mem_singleton.1 hx' with rfl; exact hmem_prev
  have hcard2 : 2 ≤ (unitNeighbors S (γ i)).card := by
    calc 2 = ({γ i_next, γ i_prev} : Finset Plane).card :=
          (Finset.card_pair (fun h => hnext_ne_prev (hinj h))).symm
      _ ≤ (unitNeighbors S (γ i)).card := Finset.card_le_card hsub2
  omega

/-- **No Unit Triangle in `I₃` (`4 ≤ n`, `h n < ⊤`):** -/
theorem no_unitTriangle_subset_interiorDegThree {n : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    {A T : Finset Plane} (hA : IsMinimiser n A) (hT : T ∈ unitTriangles A) :
    ¬ (T ⊆ interiorDegThree A) := by
  intro hsub
  rcases Finset.mem_filter.1 hT with ⟨hTpow, hTpair⟩
  rcases Finset.mem_powersetCard.1 hTpow with ⟨_, hTcard⟩
  rcases Finset.card_eq_three.1 hTcard with ⟨a, b, c, hab, hac, hbc, rfl⟩
  let γ : Fin 3 → Plane := ![a, b, c]
  have hinj : Function.Injective γ := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [γ] at hij ⊢
    · exact False.elim (hab hij)
    · exact False.elim (hac hij)
    · exact False.elim (hab hij.symm)
    · exact False.elim (hbc hij)
    · exact False.elim (hac hij.symm)
    · exact False.elim (hbc hij.symm)
  have hstep : ∀ i : Fin 3, dist (γ i) (γ ⟨(i.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩) = 1 := by
    intro i
    fin_cases i
    · exact hTpair a (by simp) b (by simp) hab
    · exact hTpair b (by simp) c (by simp) hbc
    · exact hTpair c (by simp) a (by simp) hac.symm
  obtain ⟨i, hi⟩ := no_injective_unitCycle_in_interiorDegThree hn hh (le_refl 3) hA γ hinj hstep
  have hmem : γ i ∈ ({a, b, c} : Finset Plane) := by
    fin_cases i <;> simp [γ]
  exact hi (hsub hmem)

/-! ### 3. Sharp Global Interior Degree-3 Defect Laws (`∀ n ≥ 3`, `h n < ⊤`) -/

/-- **Sharp Global Interior Degree-3 Defect Law (`∀ n ≥ 3`, `h n < ⊤`):**
Directly combining Cycle 22's `+3`-upgraded Maxwell bound
`2n - 2|ext(A)| + 1 ≤ |E_unit(A)|` with the degree partition of `A \ ext(A)` proves
`|I₃| + 2 ≤ (∑_{v ∈ ext(A)} d₁(v)) + |A₅| + 2 |A₆|` for all `n ≥ 3`. -/
theorem card_interiorDegThree_add_two_le_sum_ext_add_highDeg_of_h_lt_top {n : ℕ}
    (hn : 3 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    (interiorDegThree A).card + 2 ≤
      (∑ v ∈ BezdekFodor8.extremePts A, (unitNeighbors A v).card) +
      (A.filter (fun p => (unitNeighbors A p).card = 5)).card +
      2 * (A.filter (fun p => (unitNeighbors A p).card = 6)).card := by
  have hext_sub : BezdekFodor8.extremePts A ⊆ A := extremePts_subset A
  set E : Finset Plane := BezdekFodor8.extremePts A
  set I : Finset Plane := A \ E
  have hmax := two_mul_card_sub_two_mul_extremePts_add_one_le_unitEdges_of_h_lt_top hn hh hA
  have hhand : ∑ p ∈ A, (unitNeighbors A p).card = 2 * (incidentUnitEdges A A).card :=
    sum_unitNeighbors_internal A
  have hcard_split : E.card + I.card = n := by
    rw [Finset.card_sdiff_of_subset hext_sub, hA.1.1]
    have hext_le : E.card ≤ n := by rw [← hA.1.1]; exact Finset.card_le_card hext_sub
    omega
  have hsum_split : ∑ p ∈ A, (unitNeighbors A p).card =
      (∑ v ∈ E, (unitNeighbors A v).card) + ∑ p ∈ I, (unitNeighbors A p).card := by
    have hunion : E ∪ I = A := Finset.union_sdiff_of_subset hext_sub
    have hdisj : Disjoint E I := Finset.disjoint_sdiff
    rw [← hunion, Finset.sum_union hdisj]
  by_cases hI : I.Nonempty
  · have hncol : ¬ Collinear ℝ (A : Set Plane) := not_collinear_of_isMinimiser_three hn hA
    have hm3 : 3 ≤ E.card := three_le_card_extremePts_of_not_collinear hncol
    have hI_pos : 1 ≤ I.card := Finset.one_le_card.2 hI
    have hn4 : 4 ≤ n := by omega
    -- Pointwise integer inequality on `I`: for every `p ∈ I`, `3 ≤ d₁(p) ≤ 6`, so
    -- `d₁(p) + [d₁(p) = 3] = 4 + [d₁(p) = 5] + 2 * [d₁(p) = 6]`.
    have hpt : ∀ p ∈ I,
        (unitNeighbors A p).card + (if (unitNeighbors A p).card = 3 then 1 else 0) =
          4 + (if (unitNeighbors A p).card = 5 then 1 else 0) +
            2 * (if (unitNeighbors A p).card = 6 then 1 else 0) := by
      intro p hpI
      rcases interior_degree_bounds_of_h_lt_top hn4 hh hA hpI with ⟨h3, h6⟩
      interval_cases (unitNeighbors A p).card <;> simp
    have hsumI := Finset.sum_congr rfl hpt
    simp only [Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id, Finset.sum_const,
      smul_eq_mul, ← Finset.mul_sum] at hsumI
    -- Relate `I.filter (deg = 5/6)` to `A.filter (deg = 5/6)` by subset monotonicity
    have hI5_le : (I.filter (fun p => (unitNeighbors A p).card = 5)).card ≤
        (A.filter (fun p => (unitNeighbors A p).card = 5)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
    have hI6_le : (I.filter (fun p => (unitNeighbors A p).card = 6)).card ≤
        (A.filter (fun p => (unitNeighbors A p).card = 6)).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ Finset.sdiff_subset)
    have hI3_eq : (I.filter (fun p => (unitNeighbors A p).card = 3)).card =
        (interiorDegThree A).card := rfl
    have hE_eq : E.card = (BezdekFodor8.extremePts A).card := rfl
    rw [hI3_eq] at hsumI
    omega
  · -- `I = ∅` (covers `n = 3` and any convex-position minimiser)
    rw [Finset.not_nonempty_iff_eq_empty] at hI
    have hI3_empty : interiorDegThree A = ∅ := by
      dsimp only [interiorDegThree]
      change I.filter _ = ∅
      rw [hI, Finset.filter_empty]
    have hI0 : I.card = 0 := by rw [hI, Finset.card_empty]
    have hsumI0 : ∑ p ∈ I, (unitNeighbors A p).card = 0 := by rw [hI, Finset.sum_empty]
    rw [hI3_empty, Finset.card_empty]
    omega

/-- **Extreme-Point Cardinality Form of the Global Interior Degree-3 Defect Law (`∀ n ≥ 3`, `h n < ⊤`):**
`|I₃| + 2 ≤ 3 |ext(A)| + |A₅| + 2 |A₆|`. -/
theorem card_interiorDegThree_add_two_le_three_mul_ext_add_highDeg_of_h_lt_top {n : ℕ}
    (hn : 3 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    (interiorDegThree A).card + 2 ≤
      3 * (BezdekFodor8.extremePts A).card +
      (A.filter (fun p => (unitNeighbors A p).card = 5)).card +
      2 * (A.filter (fun p => (unitNeighbors A p).card = 6)).card := by
  have h1 := card_interiorDegThree_add_two_le_sum_ext_add_highDeg_of_h_lt_top hn hh hA
  have hncol : ¬ Collinear ℝ (A : Set Plane) := not_collinear_of_isMinimiser_three hn hA
  have hsum_le : ∑ v ∈ BezdekFodor8.extremePts A, (unitNeighbors A v).card ≤
      3 * (BezdekFodor8.extremePts A).card := by
    calc ∑ v ∈ BezdekFodor8.extremePts A, (unitNeighbors A v).card
        ≤ ∑ _v ∈ BezdekFodor8.extremePts A, 3 :=
          Finset.sum_le_sum fun v hv =>
            card_unitNeighbors_le_three_of_mem_extremePts hA.1.2 hncol hv
      _ = 3 * (BezdekFodor8.extremePts A).card := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
  omega

end Erdos103
