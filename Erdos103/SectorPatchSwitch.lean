/-
Copyright (c) 2026 Mingyu Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.PocketSwitchObstructions
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic

/-!
# Collective Free-Space Finiteness & Chiral Sector-Patch Switching (`SectorPatchSwitch`)

Self-contained `sorry`-free formalization (Cycle 29 Track 29-1; zero edits to all 57 frozen
modules, zero `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only):

### Part I — Multi-Vertex Collective Free Spaces Under `h(n) < ⊤`
1. `finite_collectiveFreeSpace_of_h_lt_top`: For any `n`-minimiser `A`, scaffold `B ⊆ A` with
   `2 ≤ B.card` and `B.card + k = n`, `h(n) < ⊤` forces the `k`-vertex simultaneous feasible
   configuration space `collectiveFreeSpace B k (minDiam n) ⊆ (Fin k → ℝ²)` to be **finite**.
2. `not_joinedIn_collectiveFreeSpace_of_h_lt_top`: No two distinct `k`-tuples in
   `collectiveFreeSpace B k (minDiam n)` can be joined by any continuous collective path.
3. `h_eq_top_of_strict_collective_clearance`: Contrapositive rattler-to-`h(n) = ⊤` bridge —
   any nonempty sub-cluster `S ⊆ A` (`2 ≤ (A \ S).card`) with strict clearance
   `1 < dist p b < minDiam n` against `A \ S` forces `h(n) = ⊤` unconditionally via rigid
   translation of `S`.

### Part II — Chiral Sector-Patch Switching (`D_3` Decoupling & `2^k` Counting)
4. `isMinimiser_of_sectorPatchSwitch`: Given a scaffold `B` and `k` disjoint chiral patches `P_j`
   with scaffold-fixing local isometries `σ_j` (`σ_j '' B = B`, `P_j.image σ_j ≠ P_j`) and
   cross-slot separation/diameter bounds, `A₀ ∈ ℳ_n` implies all `2^k` switched states `A_ε ∈ ℳ_n`.
5. `patchState_injective`: The `2^k` switched point sets `patchState B P σ ε` are pairwise
   distinct `Finset Plane` configurations.
6. `two_le_h_of_orderThree_chiral_sectorSwitch`: Order-3 symmetry (`HasOrderThreeSymmetry`) is a
   congruence invariant, so a `C_3`-symmetric minimiser `A₀` paired with an asymmetric switched
   minimiser `A₁` unconditionally yields `¬ Congruent A₀ A₁ ∧ (2 : ℕ∞) ≤ h n`.
7. `pow_two_le_mul_h_of_scaffold_stabilizer_bound`: Whenever congruences between the `2^k`
   switched states lie in a finite stabilizer set `G` of size `≤ M`, `2^k ≤ M · h(n)`.
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

/-! ### 1. Private Helpers (Congruence Representatives, Transitivity, Two-Circle Finiteness) -/

private lemma dist_sq_plane_sps (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private lemma congruent_trans_sps {A B C : Finset Plane}
    (hAB : Congruent A B) (hBC : Congruent B C) : Congruent A C := by
  rcases hAB with ⟨f, hf⟩
  rcases hBC with ⟨g, hg⟩
  refine ⟨f.trans g, ?_⟩
  change (g ∘ f) '' (A : Set Plane) = (C : Set Plane)
  rw [Set.image_comp, hf, hg]

private lemma exists_finset_congruent_reps_sps {n : ℕ} (hh : h n < ⊤) :
    ∃ R : Finset (Finset Plane),
      (∀ C ∈ R, IsMinimiser n C) ∧
      (∀ C ∈ R, ∀ D ∈ R, C ≠ D → ¬ Congruent C D) ∧
      ∀ A : Finset Plane, IsMinimiser n A → ∃ C ∈ R, Congruent A C := by
  rcases ENat.ne_top_iff_exists.1 hh.ne with ⟨M, hM⟩
  let P : ℕ → Prop := fun k =>
    ∃ S : Finset (Finset Plane), S.card = k ∧
      (∀ C ∈ S, IsMinimiser n C) ∧
      ∀ C ∈ S, ∀ D ∈ S, C ≠ D → ¬ Congruent C D
  have hP0 : P 0 := ⟨∅, rfl, by simp, by simp⟩
  have hbound : ∀ k, P k → k ≤ M := by
    rintro k ⟨S, hcard, hmin, hnc⟩
    have hle : (S.card : ℕ∞) ≤ h n :=
      le_iSup₂_of_le S ⟨hmin, hnc⟩ (le_refl _)
    rw [hcard, ← hM] at hle
    exact_mod_cast hle
  let T : Finset ℕ := (Finset.range (M + 1)).filter P
  have hTne : T.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos M), hP0⟩⟩
  let kMax := T.max' hTne
  have hkMax_P : P kMax := (Finset.mem_filter.1 (Finset.max'_mem T hTne)).2
  rcases hkMax_P with ⟨R, hRcard, hRmin, hRnc⟩
  refine ⟨R, hRmin, hRnc, fun A hAmin => ?_⟩
  by_contra hno
  push Not at hno
  have hAnot : A ∉ R := fun hAR => hno A hAR (congruent_refl A)
  have hPsucc : P (kMax + 1) := by
    refine ⟨insert A R, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hAnot, hRcard]
    · intro C hC
      rcases Finset.mem_insert.1 hC with rfl | hCR
      · exact hAmin
      · exact hRmin C hCR
    · intro C hC D hD hCD
      rcases Finset.mem_insert.1 hC with rfl | hCR <;>
        rcases Finset.mem_insert.1 hD with rfl | hDR
      · exact absurd rfl hCD
      · exact hno D hDR
      · intro hcong; exact hno C hCR (congruent_symm hcong)
      · exact hRnc C hCR D hDR hCD
  have hleM : kMax + 1 ≤ M := hbound (kMax + 1) hPsucc
  have hsucc_mem : kMax + 1 ∈ T :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hleM), hPsucc⟩
  have hle_max : kMax + 1 ≤ kMax := Finset.le_max' T (kMax + 1) hsucc_mem
  omega

private lemma finite_inter_two_circles_sps {b₁ b₂ : Plane} (hne : b₁ ≠ b₂) (r₁ r₂ : ℝ) :
    ({x : Plane | dist x b₁ = r₁ ∧ dist x b₂ = r₂}).Finite := by
  let u0 : ℝ := b₂ 0 - b₁ 0
  let u1 : ℝ := b₂ 1 - b₁ 1
  let d2 : ℝ := u0 ^ 2 + u1 ^ 2
  have hd2_pos : 0 < d2 := by
    have hdist_pos : 0 < dist b₂ b₁ := dist_pos.2 hne.symm
    have hsq : dist b₂ b₁ ^ 2 = d2 := dist_sq_plane_sps b₂ b₁
    nlinarith [sq_pos_of_pos hdist_pos]
  let α : ℝ := (r₁ ^ 2 + d2 - r₂ ^ 2) / 2
  let c : ℝ := d2 * r₁ ^ 2 - α ^ 2
  let s : ℝ := Real.sqrt c
  let xPlus : Plane := !₂[b₁ 0 + (α * u0 - s * u1) / d2, b₁ 1 + (α * u1 + s * u0) / d2]
  let xMinus : Plane := !₂[b₁ 0 + (α * u0 - (-s) * u1) / d2, b₁ 1 + (α * u1 + (-s) * u0) / d2]
  refine (Set.toFinite ({xPlus, xMinus} : Set Plane)).subset ?_
  intro x ⟨h1, h2⟩
  let y0 : ℝ := x 0 - b₁ 0
  let y1 : ℝ := x 1 - b₁ 1
  have hy1 : y0 ^ 2 + y1 ^ 2 = r₁ ^ 2 := by
    have h := dist_sq_plane_sps x b₁
    rw [h1] at h
    linarith
  have hy2 : (y0 - u0) ^ 2 + (y1 - u1) ^ 2 = r₂ ^ 2 := by
    have h := dist_sq_plane_sps x b₂
    rw [h2] at h
    have heq0 : x 0 - b₂ 0 = y0 - u0 := by dsimp [y0, u0]; ring
    have heq1 : x 1 - b₂ 1 = y1 - u1 := by dsimp [y1, u1]; ring
    rw [heq0, heq1] at h
    linarith
  have hα : y0 * u0 + y1 * u1 = α := by
    dsimp [α, d2]
    linarith [hy1, hy2]
  let β : ℝ := -y0 * u1 + y1 * u0
  have hβ_sq : β ^ 2 = c := by
    dsimp [β, c, d2]
    have hlag : (y0 * u0 + y1 * u1) ^ 2 + (-y0 * u1 + y1 * u0) ^ 2 =
        (u0 ^ 2 + u1 ^ 2) * (y0 ^ 2 + y1 ^ 2) := by ring
    rw [hα, hy1] at hlag
    linarith
  have hc_nonneg : 0 ≤ c := by rw [← hβ_sq]; exact sq_nonneg β
  have hβ_cases : β = s ∨ β = -s := by
    have hsq_eq : β ^ 2 = s ^ 2 := by rw [hβ_sq, Real.sq_sqrt hc_nonneg]
    exact sq_eq_sq_iff_eq_or_eq_neg.1 hsq_eq
  have hsolve0 : x 0 = b₁ 0 + (α * u0 - β * u1) / d2 := by
    have hnum : α * u0 - β * u1 = y0 * d2 := by
      rw [← hα]; dsimp [β, d2]; ring
    rw [hnum, mul_div_cancel_right₀ y0 hd2_pos.ne']
    dsimp [y0]; ring
  have hsolve1 : x 1 = b₁ 1 + (α * u1 + β * u0) / d2 := by
    have hnum : α * u1 + β * u0 = y1 * d2 := by
      rw [← hα]; dsimp [β, d2]; ring
    rw [hnum, mul_div_cancel_right₀ y1 hd2_pos.ne']
    dsimp [y1]; ring
  rcases hβ_cases with hβs | hβns
  · left
    ext i
    fin_cases i
    · simpa [xPlus, hβs] using hsolve0
    · simpa [xPlus, hβs] using hsolve1
  · right
    ext i
    fin_cases i
    · simpa [xMinus, hβns] using hsolve0
    · simpa [xMinus, hβns] using hsolve1

/-! ### 2. Part I: Multi-Vertex Collective Free Spaces Under `h(n) < ⊤` -/

/-- The `k`-vertex simultaneous feasible configuration space `F_k(B, D) ⊆ (Fin k → ℝ²)` against a
fixed scaffold `B`. -/
def collectiveFreeSpace (B : Finset Plane) (k : ℕ) (D : ℝ) : Set (Fin k → Plane) :=
  {x : Fin k → Plane |
    (∀ i : Fin k, ∀ b ∈ B, 1 ≤ dist (x i) b ∧ dist (x i) b ≤ D) ∧
    (∀ i j : Fin k, i ≠ j → 1 ≤ dist (x i) (x j) ∧ dist (x i) (x j) ≤ D)}

private lemma isMinimiser_union_of_mem_collectiveFreeSpace {n k : ℕ}
    {A B : Finset Plane} (hA : IsMinimiser n A) (hBA : B ⊆ A) (hcard : B.card + k = n)
    {x : Fin k → Plane} (hx : x ∈ collectiveFreeSpace B k (minDiam n)) :
    IsMinimiser n (B ∪ Finset.univ.image x) := by
  have hsepD := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
  have hx_inj : Function.Injective x := by
    intro i j hij
    by_contra hne
    have h1 : (1 : ℝ) ≤ dist (x i) (x j) := (hx.2 i j hne).1
    rw [hij, dist_self] at h1
    linarith
  have hdisj : Disjoint B (Finset.univ.image x) := by
    rw [Finset.disjoint_left]
    intro b hb hbx
    rcases Finset.mem_image.1 hbx with ⟨i, _, rfl⟩
    have h1 : (1 : ℝ) ≤ dist (x i) (x i) := (hx.1 i (x i) hb).1
    rw [dist_self] at h1
    linarith
  have hCcard : (B ∪ Finset.univ.image x).card = n := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hx_inj,
      Finset.card_univ, Fintype.card_fin, hcard]
  have hCsep : IsSeparated' 1 ((B ∪ Finset.univ.image x : Finset Plane) : Set Plane) := by
    rw [isSeparated'_one_iff_dist]
    intro u hu v hv huv
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image, Finset.mem_univ,
      true_and] at hu hv
    rcases hu with huB | ⟨i, rfl⟩ <;> rcases hv with hvB | ⟨j, rfl⟩
    · exact hsepD (hBA huB) (hBA hvB) huv
    · rw [dist_comm]; exact (hx.1 j u huB).1
    · exact (hx.1 i v hvB).1
    · have hij : i ≠ j := fun h => huv (congrArg x h)
      exact (hx.2 i j hij).1
  have hCmem : B ∪ Finset.univ.image x ∈ separatedSets n := ⟨hCcard, hCsep⟩
  have hCdiam_le : Metric.diam ((B ∪ Finset.univ.image x : Finset Plane) : Set Plane) ≤ minDiam n := by
    refine Metric.diam_le_of_forall_dist_le (minDiam_nonneg n) fun u hu v hv => ?_
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image, Finset.mem_univ,
      true_and] at hu hv
    rcases hu with huB | ⟨i, rfl⟩ <;> rcases hv with hvB | ⟨j, rfl⟩
    · rw [← hA.diam_eq]
      exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (hBA huB) (hBA hvB)
    · rw [dist_comm]; exact (hx.1 j u huB).2
    · exact (hx.1 i v hvB).2
    · by_cases hij : i = j
      · subst hij; rw [dist_self]; exact minDiam_nonneg n
      · exact (hx.2 i j hij).2
  have hCdiam_ge : minDiam n ≤ Metric.diam ((B ∪ Finset.univ.image x : Finset Plane) : Set Plane) :=
    minDiam_le_of_mem hCmem
  exact isMinimiser_iff_diam_eq.2 ⟨hCmem, le_antisymm hCdiam_le hCdiam_ge⟩

/-- **Theorem 1 (Finiteness of Collective `k`-Vertex Free Spaces):**
Under `h(n) < ⊤`, if `B ⊆ A` (`A ∈ ℳ_n`) has `2 ≤ B.card` and `B.card + k = n`, then the
`k`-vertex simultaneous feasible configuration space `collectiveFreeSpace B k (minDiam n)` is finite. -/
theorem finite_collectiveFreeSpace_of_h_lt_top {n k : ℕ}
    (hh : h n < ⊤) {A B : Finset Plane} (hA : IsMinimiser n A)
    (hBA : B ⊆ A) (hcard : B.card + k = n) (hB2 : 2 ≤ B.card) :
    (collectiveFreeSpace B k (minDiam n)).Finite := by
  rcases Finset.one_lt_card.1 (by omega : 1 < B.card) with ⟨b₁, hb₁, b₂, hb₂, hbne⟩
  rcases exists_finset_congruent_reps_sps hh with ⟨R, _, _, hRcov⟩
  let Dset : Finset ℝ := R.biUnion fun C => (C ×ˢ C).image fun q => dist q.1 q.2
  let U : Set Plane :=
    ⋃ r ∈ (Dset ×ˢ Dset : Finset (ℝ × ℝ)),
      {z : Plane | dist z b₁ = r.1 ∧ dist z b₂ = r.2}
  have hU_fin : U.Finite :=
    Set.Finite.biUnion (Finset.finite_toSet (Dset ×ˢ Dset)) fun r _ =>
      finite_inter_two_circles_sps hbne r.1 r.2
  have hsub : collectiveFreeSpace B k (minDiam n) ⊆ Set.pi Set.univ (fun _ : Fin k => U) := by
    intro x hx i _
    have hmin : IsMinimiser n (B ∪ Finset.univ.image x) :=
      isMinimiser_union_of_mem_collectiveFreeSpace hA hBA hcard hx
    rcases hRcov (B ∪ Finset.univ.image x) hmin with ⟨C, hCR, f, hf⟩
    have hfxi : f (x i) ∈ C := by
      have : f (x i) ∈ f '' ((B ∪ Finset.univ.image x : Finset Plane) : Set Plane) :=
        ⟨x i, Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩)), rfl⟩
      rwa [hf, Finset.mem_coe] at this
    have hfb₁ : f b₁ ∈ C := by
      have : f b₁ ∈ f '' ((B ∪ Finset.univ.image x : Finset Plane) : Set Plane) :=
        ⟨b₁, Finset.mem_coe.2 (Finset.mem_union_left _ hb₁), rfl⟩
      rwa [hf, Finset.mem_coe] at this
    have hfb₂ : f b₂ ∈ C := by
      have : f b₂ ∈ f '' ((B ∪ Finset.univ.image x : Finset Plane) : Set Plane) :=
        ⟨b₂, Finset.mem_coe.2 (Finset.mem_union_left _ hb₂), rfl⟩
      rwa [hf, Finset.mem_coe] at this
    have hr₁ : dist (x i) b₁ ∈ Dset := by
      refine Finset.mem_biUnion.2 ⟨C, hCR, Finset.mem_image.2 ⟨(f (x i), f b₁), ?_, ?_⟩⟩
      · exact Finset.mem_product.2 ⟨hfxi, hfb₁⟩
      · exact f.dist_eq (x i) b₁
    have hr₂ : dist (x i) b₂ ∈ Dset := by
      refine Finset.mem_biUnion.2 ⟨C, hCR, Finset.mem_image.2 ⟨(f (x i), f b₂), ?_, ?_⟩⟩
      · exact Finset.mem_product.2 ⟨hfxi, hfb₂⟩
      · exact f.dist_eq (x i) b₂
    exact Set.mem_biUnion (x := (dist (x i) b₁, dist (x i) b₂))
      (Finset.mem_product.2 ⟨hr₁, hr₂⟩) ⟨rfl, rfl⟩
  exact (Set.Finite.pi fun _ : Fin k => hU_fin).subset hsub

/-- **Theorem 2 (Total Path-Disconnectedness of Collective `k`-Vertex Free Spaces):**
Under `h(n) < ⊤`, no two distinct `k`-tuples `x₁ ≠ x₂` can be connected by any continuous path
inside `collectiveFreeSpace B k (minDiam n)`. -/
theorem not_joinedIn_collectiveFreeSpace_of_h_lt_top {n k : ℕ}
    (hh : h n < ⊤) {A B : Finset Plane} (hA : IsMinimiser n A)
    (hBA : B ⊆ A) (hcard : B.card + k = n) (hB2 : 2 ≤ B.card)
    {x₁ x₂ : Fin k → Plane} (hne : x₁ ≠ x₂) :
    ¬ JoinedIn (collectiveFreeSpace B k (minDiam n)) x₁ x₂ := by
  intro ⟨γ, hγ⟩
  rcases Function.ne_iff.1 hne with ⟨i, hi⟩
  have hfin : ((fun x : Fin k → Plane => dist (x i) (x₁ i)) ''
      collectiveFreeSpace B k (minDiam n)).Finite :=
    (finite_collectiveFreeSpace_of_h_lt_top hh hA hBA hcard hB2).image _
  let g : ℝ → ℝ := fun t => dist (γ.extend t i) (x₁ i)
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    (((continuous_apply i).comp γ.continuous_extend).dist continuous_const).continuousOn
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = dist (x₂ i) (x₁ i) := by simp [g]
  have hpos : (0 : ℝ) < dist (x₂ i) (x₁ i) := dist_pos.2 hi.symm
  have hIcc_sub : Set.Icc (0 : ℝ) (dist (x₂ i) (x₁ i)) ⊆ g '' Set.Icc (0 : ℝ) 1 := by
    have h := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont
    simpa [hg0, hg1] using h
  have himg_sub : g '' Set.Icc (0 : ℝ) 1 ⊆
      (fun x : Fin k → Plane => dist (x i) (x₁ i)) '' collectiveFreeSpace B k (minDiam n) := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨γ ⟨t, ht⟩, hγ ⟨t, ht⟩, ?_⟩
    simp [g, Path.extend_apply, ht]
  exact (Set.Icc_infinite hpos) (hfin.subset (hIcc_sub.trans himg_sub))

/-- **Theorem 3 (Strict Collective Clearance Forces `h(n) = ⊤`):**
If a minimiser `A ∈ ℳ_n` contains a nonempty sub-cluster `S ⊆ A` with `2 ≤ (A \ S).card`
such that every `p ∈ S` has strict clearance `1 < dist p b < minDiam n` from every `b ∈ A \ S`
(with NO internal strict slack required inside `S`), then rigidly translating `S` yields a
continuous collective motion and forces `h(n) = ⊤`. -/
theorem h_eq_top_of_strict_collective_clearance {n : ℕ}
    {A S : Finset Plane} (hA : IsMinimiser n A) (hSA : S ⊆ A)
    (hSne : S.Nonempty) (hB2 : 2 ≤ (A \ S).card)
    (hclr : ∀ p ∈ S, ∀ b ∈ A \ S, 1 < dist p b ∧ dist p b < minDiam n) :
    h n = ⊤ := by
  by_contra hne_top
  have hh : h n < ⊤ := lt_top_iff_ne_top.2 hne_top
  let B : Finset Plane := A \ S
  let k : ℕ := S.card
  have hBA : B ⊆ A := Finset.sdiff_subset
  have hcard : B.card + k = n := by
    have h := Finset.card_sdiff_add_card_eq_card hSA
    rw [hA.1.1] at h
    exact h
  have hBne : B.Nonempty := Finset.card_pos.1 (by dsimp [B]; omega)
  let pairs : Finset (Plane × Plane) := S ×ˢ B
  have hpairs_ne : pairs.Nonempty := Finset.Nonempty.product hSne hBne
  let loSet : Finset ℝ := pairs.image fun q => dist q.1 q.2 - 1
  let hiSet : Finset ℝ := pairs.image fun q => minDiam n - dist q.1 q.2
  have hlo_ne : loSet.Nonempty := hpairs_ne.image _
  have hhi_ne : hiSet.Nonempty := hpairs_ne.image _
  let mLo : ℝ := loSet.min' hlo_ne
  let mHi : ℝ := hiSet.min' hhi_ne
  have hmLo_pos : 0 < mLo := by
    rcases Finset.mem_image.1 (Finset.min'_mem loSet hlo_ne) with ⟨⟨p, b⟩, hpb, hval⟩
    rcases Finset.mem_product.1 hpb with ⟨hpS, hbB⟩
    have h1 := (hclr p hpS b hbB).1
    linarith
  have hmHi_pos : 0 < mHi := by
    rcases Finset.mem_image.1 (Finset.min'_mem hiSet hhi_ne) with ⟨⟨p, b⟩, hpb, hval⟩
    rcases Finset.mem_product.1 hpb with ⟨hpS, hbB⟩
    have h2 := (hclr p hpS b hbB).2
    linarith
  let δ : ℝ := min mLo mHi / 2
  have hδ_pos : 0 < δ := by
    have : 0 < min mLo mHi := lt_min hmLo_pos hmHi_pos
    dsimp [δ]; linarith
  have hδ_lo : ∀ p ∈ S, ∀ b ∈ B, 1 + δ ≤ dist p b := by
    intro p hpS b hbB
    have hmem : dist p b - 1 ∈ loSet :=
      Finset.mem_image.2 ⟨(p, b), Finset.mem_product.2 ⟨hpS, hbB⟩, rfl⟩
    have hmin_le : mLo ≤ dist p b - 1 := Finset.min'_le loSet _ hmem
    have : δ ≤ mLo := by dsimp [δ]; linarith [min_le_left mLo mHi]
    linarith
  have hδ_hi : ∀ p ∈ S, ∀ b ∈ B, dist p b ≤ minDiam n - δ := by
    intro p hpS b hbB
    have hmem : minDiam n - dist p b ∈ hiSet :=
      Finset.mem_image.2 ⟨(p, b), Finset.mem_product.2 ⟨hpS, hbB⟩, rfl⟩
    have hmin_le : mHi ≤ minDiam n - dist p b := Finset.min'_le hiSet _ hmem
    have : δ ≤ mHi := by dsimp [δ]; linarith [min_le_right mLo mHi]
    linarith
  let e : Fin k ≃ S := S.equivFin.symm
  let e₀ : Plane := !₂[(1 : ℝ), 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      have h := dist_sq_plane_sps e₀ 0
      simp only [dist_zero_right, PiLp.zero_apply, sub_zero] at h
      simpa [e₀] using h
    nlinarith [norm_nonneg e₀]
  let x₁ : Fin k → Plane := fun i => (e i : Plane)
  let x₂ : Fin k → Plane := fun i => (e i : Plane) + δ • e₀
  have hxne : x₁ ≠ x₂ := by
    have hk_pos : 0 < k := Finset.card_pos.2 hSne
    intro heq
    have h0 := congrArg (fun f : Fin k → Plane => (f ⟨0, hk_pos⟩) 0) heq
    simp [x₁, x₂, e₀] at h0
    linarith
  let γ : Path x₁ x₂ :=
    { toFun := fun t i => (e i : Plane) + ((t : ℝ) * δ) • e₀
      continuous_toFun := continuous_pi fun i => by fun_prop
      source' := by ext i; simp [x₁]
      target' := by ext i; simp [x₂] }
  have hsepD := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
  have hγ_mem : ∀ t : unitInterval, γ t ∈ collectiveFreeSpace B k (minDiam n) := by
    intro t
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hshift_norm : ‖((t : ℝ) * δ) • e₀‖ ≤ δ := by
      rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht0 hδ_pos.le)]
      nlinarith
    refine ⟨fun i b hb => ?_, fun i j hij => ?_⟩
    · have hpS : (e i : Plane) ∈ S := (e i).2
      have hdist_shift : dist (γ t i) (e i : Plane) = ‖((t : ℝ) * δ) • e₀‖ := by
        simp [γ, dist_eq_norm]
      have htri1 : dist (e i : Plane) b ≤ dist (e i : Plane) (γ t i) + dist (γ t i) b :=
        dist_triangle _ _ _
      have htri2 : dist (γ t i) b ≤ dist (γ t i) (e i : Plane) + dist (e i : Plane) b :=
        dist_triangle _ _ _
      rw [dist_comm (e i : Plane) (γ t i), hdist_shift] at htri1
      rw [hdist_shift] at htri2
      exact ⟨by linarith [hδ_lo _ hpS b hb], by linarith [hδ_hi _ hpS b hb]⟩
    · have hEq : dist (γ t i) (γ t j) = dist (e i : Plane) (e j : Plane) := by
        simp [γ]
      rw [hEq]
      have hne_pts : (e i : Plane) ≠ (e j : Plane) := fun h =>
        hij (e.injective (Subtype.ext h))
      refine ⟨hsepD (hSA (e i).2) (hSA (e j).2) hne_pts, ?_⟩
      rw [← hA.diam_eq]
      exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (hSA (e i).2) (hSA (e j).2)
  exact not_joinedIn_collectiveFreeSpace_of_h_lt_top hh hA hBA hcard hB2 hxne ⟨γ, hγ_mem⟩

/-! ### 3. Part II: Chiral Sector-Patch Switching & Symmetry-Breaking Multiplicity -/

/-- The point configuration obtained from scaffold `B` and `k` sector patches `P_j` by applying
local isometry `σ_j` on those slots where `ε j = true`. -/
noncomputable def patchState (B : Finset Plane) {k : ℕ}
    (P : Fin k → Finset Plane) (σ : Fin k → (Plane ≃ᵢ Plane))
    (ε : Fin k → Bool) : Finset Plane :=
  B ∪ Finset.univ.biUnion fun j => if ε j then (P j).image (σ j) else P j

/-- Structural conditions for `k` decoupled chiral mantle-sector patches `P_j` on a fixed scaffold
`B`: each local isometry `σ_j` fixes `B` setwise, strictly moves `P_j` (local chirality), keeps
slots pairwise disjoint from `B` and each other, and maintains `[1, D]` cross-slot bounds across
all `2^k` combinations. -/
structure IsSectorPatchFamily (B : Finset Plane) (k : ℕ) (D : ℝ)
    (P : Fin k → Finset Plane) (σ : Fin k → (Plane ≃ᵢ Plane)) : Prop where
  scaffold_fixed : ∀ j : Fin k, (σ j) '' (B : Set Plane) = (B : Set Plane)
  patch_chiral : ∀ j : Fin k, (P j).image (σ j) ≠ P j
  disjoint_scaffold : ∀ j : Fin k, Disjoint (P j) B
  disjoint_slots : ∀ i j : Fin k, i ≠ j →
    Disjoint (P i ∪ (P i).image (σ i)) (P j ∪ (P j).image (σ j))
  cross_sep : ∀ i j : Fin k, i ≠ j → ∀ (bi bj : Bool),
    ∀ x ∈ (if bi then (P i).image (σ i) else P i),
    ∀ y ∈ (if bj then (P j).image (σ j) else P j),
      1 ≤ dist x y ∧ dist x y ≤ D

/-- A finite planar set has nontrivial order-3 rotational/isometric symmetry. -/
def HasOrderThreeSymmetry (X : Finset Plane) : Prop :=
  ∃ ρ : Plane ≃ᵢ Plane, (∃ x : Plane, ρ x ≠ x) ∧ (∀ x : Plane, ρ (ρ (ρ x)) = x) ∧
    ρ '' (X : Set Plane) = (X : Set Plane)

private lemma disjoint_image_scaffold {B : Finset Plane} {k : ℕ} {D : ℝ}
    {P : Fin k → Finset Plane} {σ : Fin k → (Plane ≃ᵢ Plane)}
    (hfam : IsSectorPatchFamily B k D P σ) (j : Fin k) :
    Disjoint ((P j).image (σ j)) B := by
  rw [Finset.disjoint_left]
  intro y hyP hyB
  rcases Finset.mem_image.1 hyP with ⟨x, hxP, rfl⟩
  have hy_img : (σ j) x ∈ (σ j) '' (B : Set Plane) := by
    rw [hfam.scaffold_fixed j]; exact Finset.mem_coe.2 hyB
  rcases hy_img with ⟨b, hbB, hbx⟩
  have hxb : x = b := (σ j).injective hbx.symm
  subst hxb
  exact Finset.disjoint_left.1 (hfam.disjoint_scaffold j) hxP (Finset.mem_coe.1 hbB)

private lemma slot_disjoint_scaffold {B : Finset Plane} {k : ℕ} {D : ℝ}
    {P : Fin k → Finset Plane} {σ : Fin k → (Plane ≃ᵢ Plane)}
    (hfam : IsSectorPatchFamily B k D P σ) (ε : Fin k → Bool) (j : Fin k) :
    Disjoint (if ε j then (P j).image (σ j) else P j) B := by
  cases h : ε j
  · simp [hfam.disjoint_scaffold j]
  · simp [disjoint_image_scaffold hfam j]

private lemma slot_disjoint_slot {B : Finset Plane} {k : ℕ} {D : ℝ}
    {P : Fin k → Finset Plane} {σ : Fin k → (Plane ≃ᵢ Plane)}
    (hfam : IsSectorPatchFamily B k D P σ) (ε : Fin k → Bool) {i j : Fin k} (hij : i ≠ j) :
    Disjoint (if ε i then (P i).image (σ i) else P i) (if ε j then (P j).image (σ j) else P j) := by
  refine (hfam.disjoint_slots i j hij).mono ?_ ?_
  · cases ε i <;> simp
  · cases ε j <;> simp

private lemma card_patchState_eq {B : Finset Plane} {k : ℕ} {D : ℝ}
    {P : Fin k → Finset Plane} {σ : Fin k → (Plane ≃ᵢ Plane)}
    (hfam : IsSectorPatchFamily B k D P σ) (ε : Fin k → Bool) :
    (patchState B P σ ε).card = B.card + ∑ j : Fin k, (P j).card := by
  have hdisj_B : Disjoint B (Finset.univ.biUnion fun j => if ε j then (P j).image (σ j) else P j) := by
    rw [Finset.disjoint_biUnion_right]
    intro j _
    exact (slot_disjoint_scaffold hfam ε j).symm
  have hpw : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fun j => if ε j then (P j).image (σ j) else P j) := by
    intro i _ j _ hij
    exact slot_disjoint_slot hfam ε hij
  rw [patchState, Finset.card_union_of_disjoint hdisj_B, Finset.card_biUnion hpw]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  cases ε j
  · rfl
  · simp [Finset.card_image_of_injective _ (σ j).injective]

/-- **Theorem 4 (Exact Equal-Diameter Preservation Under Sector-Patch Switching):**
If the unswitched configuration `patchState B P σ (fun _ => false)` is an `n`-minimiser, then
every one of the `2^k` switched configurations `patchState B P σ ε` is also an `n`-minimiser. -/
theorem isMinimiser_of_sectorPatchSwitch {n k : ℕ} {B : Finset Plane}
    {P : Fin k → Finset Plane} {σ : Fin k → (Plane ≃ᵢ Plane)}
    (hfam : IsSectorPatchFamily B k (minDiam n) P σ)
    (hmin0 : IsMinimiser n (patchState B P σ (fun _ => false)))
    (ε : Fin k → Bool) :
    IsMinimiser n (patchState B P σ ε) := by
  let A₀ := patchState B P σ (fun _ => false)
  have hsep0 := (isSeparated'_one_iff_dist (A₀ : Set Plane)).1 hmin0.1.2
  have hmemB0 : ∀ b ∈ B, b ∈ A₀ := fun b hb => Finset.mem_union_left _ hb
  have hmemP0 : ∀ (j : Fin k), ∀ x ∈ P j, x ∈ A₀ := fun j x hx =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, by simpa using hx⟩)
  have hcard : (patchState B P σ ε).card = n := by
    rw [card_patchState_eq hfam ε, ← card_patchState_eq hfam (fun _ => false)]
    exact hmin0.1.1
  have hpair_bounds :
      ∀ u ∈ patchState B P σ ε, ∀ v ∈ patchState B P σ ε, u ≠ v →
        1 ≤ dist u v ∧ dist u v ≤ minDiam n := by
    intro u hu v hv huv
    simp only [patchState, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hu hv
    rcases hu with huB | ⟨i, hui⟩ <;> rcases hv with hvB | ⟨j, hvj⟩
    · refine ⟨hsep0 (hmemB0 u huB) (hmemB0 v hvB) huv, ?_⟩
      rw [← hmin0.diam_eq]
      exact Metric.dist_le_diam_of_mem A₀.finite_toSet.isBounded (hmemB0 u huB) (hmemB0 v hvB)
    · cases hεj : ε j
      · simp only [hεj, Bool.false_eq_true, ↓reduceIte] at hvj
        refine ⟨hsep0 (hmemB0 u huB) (hmemP0 j v hvj) huv, ?_⟩
        rw [← hmin0.diam_eq]
        exact Metric.dist_le_diam_of_mem A₀.finite_toSet.isBounded (hmemB0 u huB) (hmemP0 j v hvj)
      · simp only [hεj, ↓reduceIte] at hvj
        rcases Finset.mem_image.1 hvj with ⟨v₀, hv₀, rfl⟩
        have hu_img : u ∈ (σ j) '' (B : Set Plane) := by
          rw [hfam.scaffold_fixed j]; exact Finset.mem_coe.2 huB
        rcases hu_img with ⟨u₀, hu₀, rfl⟩
        have hne0 : u₀ ≠ v₀ := fun h => huv (congrArg (σ j) h)
        rw [(σ j).dist_eq u₀ v₀]
        refine ⟨hsep0 (hmemB0 u₀ (Finset.mem_coe.1 hu₀)) (hmemP0 j v₀ hv₀) hne0, ?_⟩
        rw [← hmin0.diam_eq]
        exact Metric.dist_le_diam_of_mem A₀.finite_toSet.isBounded
          (hmemB0 u₀ (Finset.mem_coe.1 hu₀)) (hmemP0 j v₀ hv₀)
    · cases hεi : ε i
      · simp only [hεi, Bool.false_eq_true, ↓reduceIte] at hui
        refine ⟨hsep0 (hmemP0 i u hui) (hmemB0 v hvB) huv, ?_⟩
        rw [← hmin0.diam_eq]
        exact Metric.dist_le_diam_of_mem A₀.finite_toSet.isBounded (hmemP0 i u hui) (hmemB0 v hvB)
      · simp only [hεi, ↓reduceIte] at hui
        rcases Finset.mem_image.1 hui with ⟨u₀, hu₀, rfl⟩
        have hv_img : v ∈ (σ i) '' (B : Set Plane) := by
          rw [hfam.scaffold_fixed i]; exact Finset.mem_coe.2 hvB
        rcases hv_img with ⟨v₀, hv₀, rfl⟩
        have hne0 : u₀ ≠ v₀ := fun h => huv (congrArg (σ i) h)
        rw [(σ i).dist_eq u₀ v₀]
        refine ⟨hsep0 (hmemP0 i u₀ hu₀) (hmemB0 v₀ (Finset.mem_coe.1 hv₀)) hne0, ?_⟩
        rw [← hmin0.diam_eq]
        exact Metric.dist_le_diam_of_mem A₀.finite_toSet.isBounded
          (hmemP0 i u₀ hu₀) (hmemB0 v₀ (Finset.mem_coe.1 hv₀))
    · by_cases hij : i = j
      · subst hij
        cases hεi : ε i
        · simp only [hεi, Bool.false_eq_true, ↓reduceIte] at hui hvj
          refine ⟨hsep0 (hmemP0 i u hui) (hmemP0 i v hvj) huv, ?_⟩
          rw [← hmin0.diam_eq]
          exact Metric.dist_le_diam_of_mem A₀.finite_toSet.isBounded (hmemP0 i u hui) (hmemP0 i v hvj)
        · simp only [hεi, ↓reduceIte] at hui hvj
          rcases Finset.mem_image.1 hui with ⟨u₀, hu₀, rfl⟩
          rcases Finset.mem_image.1 hvj with ⟨v₀, hv₀, rfl⟩
          have hne0 : u₀ ≠ v₀ := fun h => huv (congrArg (σ i) h)
          rw [(σ i).dist_eq u₀ v₀]
          refine ⟨hsep0 (hmemP0 i u₀ hu₀) (hmemP0 i v₀ hv₀) hne0, ?_⟩
          rw [← hmin0.diam_eq]
          exact Metric.dist_le_diam_of_mem A₀.finite_toSet.isBounded (hmemP0 i u₀ hu₀) (hmemP0 i v₀ hv₀)
      · exact hfam.cross_sep i j hij (ε i) (ε j) u hui v hvj
  have hsep : IsSeparated' 1 ((patchState B P σ ε : Finset Plane) : Set Plane) := by
    rw [isSeparated'_one_iff_dist]
    intro u hu v hv huv
    exact (hpair_bounds u (Finset.mem_coe.1 hu) v (Finset.mem_coe.1 hv) huv).1
  have hmem : patchState B P σ ε ∈ separatedSets n := ⟨hcard, hsep⟩
  have hdiam_le : Metric.diam ((patchState B P σ ε : Finset Plane) : Set Plane) ≤ minDiam n := by
    refine Metric.diam_le_of_forall_dist_le (minDiam_nonneg n) fun u hu v hv => ?_
    by_cases huv : u = v
    · subst huv; rw [dist_self]; exact minDiam_nonneg n
    · exact (hpair_bounds u (Finset.mem_coe.1 hu) v (Finset.mem_coe.1 hv) huv).2
  exact isMinimiser_iff_diam_eq.2 ⟨hmem, le_antisymm hdiam_le (minDiam_le_of_mem hmem)⟩

/-- **Theorem 5 (Injectivity of `patchState`):**
Distinct switching bitvectors `ε₁ ≠ ε₂ : Fin k → Bool` produce distinct point sets
`patchState B P σ ε₁ ≠ patchState B P σ ε₂`. -/
theorem patchState_injective {B : Finset Plane} {k : ℕ} {D : ℝ}
    {P : Fin k → Finset Plane} {σ : Fin k → (Plane ≃ᵢ Plane)}
    (hfam : IsSectorPatchFamily B k D P σ) :
    Function.Injective (patchState B P σ) := by
  intro ε₁ ε₂ heq
  ext j
  by_contra hne
  have hslot_inter : ∀ (ε : Fin k → Bool),
      patchState B P σ ε ∩ (P j ∪ (P j).image (σ j)) =
        if ε j then (P j).image (σ j) else P j := by
    intro ε
    ext x
    simp only [Finset.mem_inter, patchState, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxB | ⟨i, hxi⟩, hxslot⟩
      · rcases hxslot with hxP | hxσP
        · exact absurd hxB (Finset.disjoint_left.1 (hfam.disjoint_scaffold j) hxP)
        · exact absurd hxB (Finset.disjoint_left.1 (disjoint_image_scaffold hfam j) hxσP)
      · by_cases hij : i = j
        · subst hij; exact hxi
        · have hx_in_i : x ∈ P i ∪ (P i).image (σ i) := by
            cases hεi : ε i
            · simp only [hεi, Bool.false_eq_true, ↓reduceIte] at hxi
              exact Finset.mem_union_left _ hxi
            · simp only [hεi, ↓reduceIte] at hxi
              exact Finset.mem_union_right _ hxi
          have hx_in_j : x ∈ P j ∪ (P j).image (σ j) := by
            simpa [Finset.mem_union] using hxslot
          exact absurd hx_in_j (Finset.disjoint_left.1 (hfam.disjoint_slots i j hij) hx_in_i)
    · intro hxj
      refine ⟨Or.inr ⟨j, hxj⟩, ?_⟩
      cases hεj : ε j
      · simp only [hεj, Bool.false_eq_true, ↓reduceIte] at hxj
        exact Or.inl hxj
      · simp only [hεj, ↓reduceIte] at hxj
        exact Or.inr hxj
  have hsame : (if ε₁ j then (P j).image (σ j) else P j) =
      (if ε₂ j then (P j).image (σ j) else P j) := by
    rw [← hslot_inter ε₁, ← hslot_inter ε₂, heq]
  cases h1 : ε₁ j <;> cases h2 : ε₂ j
  · exact hne (h1.trans h2.symm)
  · simp [h1, h2] at hsame
    exact hfam.patch_chiral j hsame.symm
  · simp [h1, h2] at hsame
    exact hfam.patch_chiral j hsame
  · exact hne (h1.trans h2.symm)

private lemma congruent_preserves_hasOrderThreeSymmetry {A₀ A₁ : Finset Plane}
    (hcong : Congruent A₀ A₁) (hsym : HasOrderThreeSymmetry A₀) :
    HasOrderThreeSymmetry A₁ := by
  rcases hcong with ⟨f, hf⟩
  rcases hsym with ⟨ρ, ⟨x₀, hx₀⟩, hρ3, hρA₀⟩
  let ρ' : Plane ≃ᵢ Plane := (f.symm.trans ρ).trans f
  refine ⟨ρ', ⟨f x₀, ?_⟩, ?_, ?_⟩
  · intro heq
    have h1 : f (ρ x₀) = f x₀ := by simpa [ρ'] using heq
    exact hx₀ (f.injective h1)
  · intro y
    change f (ρ (f.symm (f (ρ (f.symm (f (ρ (f.symm y)))))))) = y
    simp only [IsometryEquiv.symm_apply_apply, hρ3, IsometryEquiv.apply_symm_apply]
  · rw [← hf]
    ext y
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      have hρa : ρ a ∈ (A₀ : Set Plane) := by rw [← hρA₀]; exact ⟨a, ha, rfl⟩
      exact ⟨ρ a, hρa, by simp [ρ']⟩
    · rintro ⟨a, ha, rfl⟩
      have ha' : a ∈ ρ '' (A₀ : Set Plane) := by rwa [hρA₀]
      rcases ha' with ⟨b, hb, rfl⟩
      exact ⟨f b, ⟨b, hb, rfl⟩, by simp [ρ']⟩

/-- **Theorem 6 (Unconditional Symmetry-Breaking Multiplicity `2 ≤ h(n)`):**
If `A₀` and `A₁` are `n`-minimisers where `A₀` has nontrivial order-3 symmetry and `A₁` does not
(e.g., `C_3`-symmetric `(L,L,L)` vs asymmetric `(L,L,R)`), then `¬ Congruent A₀ A₁` and `2 ≤ h(n)`. -/
theorem two_le_h_of_orderThree_chiral_sectorSwitch {n : ℕ} {A₀ A₁ : Finset Plane}
    (hA₀ : IsMinimiser n A₀) (hA₁ : IsMinimiser n A₁)
    (hsym₀ : HasOrderThreeSymmetry A₀) (hnsym₁ : ¬ HasOrderThreeSymmetry A₁) :
    ¬ Congruent A₀ A₁ ∧ (2 : ℕ∞) ≤ h n := by
  have hnc : ¬ Congruent A₀ A₁ := fun hcong =>
    hnsym₁ (congruent_preserves_hasOrderThreeSymmetry hcong hsym₀)
  have hne : A₀ ≠ A₁ := fun heq => hnc (heq ▸ congruent_refl A₀)
  refine ⟨hnc, ?_⟩
  let S : Finset (Finset Plane) := {A₀, A₁}
  have hScard : S.card = 2 := Finset.card_pair hne
  have hSmin : ∀ C ∈ S, IsMinimiser n C := by
    intro C hC
    rcases Finset.mem_insert.1 hC with rfl | hC1
    · exact hA₀
    · rw [Finset.mem_singleton.1 hC1]; exact hA₁
  have hSnc : ∀ C ∈ S, ∀ D ∈ S, C ≠ D → ¬ Congruent C D := by
    intro C hC D hD hCD
    rcases Finset.mem_insert.1 hC with rfl | hC1 <;>
      rcases Finset.mem_insert.1 hD with rfl | hD1
    · exact absurd rfl hCD
    · rw [Finset.mem_singleton.1 hD1]; exact hnc
    · rw [Finset.mem_singleton.1 hC1]; intro hc; exact hnc (congruent_symm hc)
    · rw [Finset.mem_singleton.1 hC1, Finset.mem_singleton.1 hD1] at hCD; exact absurd rfl hCD
  have hle : (S.card : ℕ∞) ≤ h n := le_iSup₂_of_le S ⟨hSmin, hSnc⟩ (le_refl _)
  simpa [hScard] using hle

/-- **Theorem 7 (`2^k ≤ M · h(n)` Scaffold-Stabilizer Quotient Bound):**
For any `k`-slot chiral sector-patch family whose unswitched configuration is an `n`-minimiser,
if every congruence between switched states belongs to a finite stabilizer set `G` of size `≤ M`,
then `2^k ≤ M · h(n)`. -/
theorem pow_two_le_mul_h_of_scaffold_stabilizer_bound {n k M : ℕ} {B : Finset Plane}
    {P : Fin k → Finset Plane} {σ : Fin k → (Plane ≃ᵢ Plane)}
    (hfam : IsSectorPatchFamily B k (minDiam n) P σ)
    (hmin0 : IsMinimiser n (patchState B P σ (fun _ => false)))
    (G : Finset (Plane ≃ᵢ Plane)) (hGcard : G.card ≤ M)
    (hanchor : ∀ ε₁ ε₂ : Fin k → Bool, ∀ f : Plane ≃ᵢ Plane,
      f '' ((patchState B P σ ε₁ : Finset Plane) : Set Plane) =
        ((patchState B P σ ε₂ : Finset Plane) : Set Plane) → f ∈ G) :
    ((2 ^ k : ℕ) : ℕ∞) ≤ (M : ℕ∞) * h n := by
  have hid_mem : IsometryEquiv.refl Plane ∈ G :=
    hanchor (fun _ => false) (fun _ => false) (IsometryEquiv.refl Plane) (Set.image_id _)
  have hM_pos : 0 < M := lt_of_lt_of_le (Finset.card_pos.2 ⟨_, hid_mem⟩) hGcard
  by_cases htop : h n = ⊤
  · rw [htop, ENat.mul_top (by exact_mod_cast hM_pos.ne')]
    exact le_top
  · have hh : h n < ⊤ := lt_top_iff_ne_top.2 htop
    rcases exists_finset_congruent_reps_sps hh with ⟨R, hRmin, hRnc, hRcov⟩
    have hR_le_h : (R.card : ℕ∞) ≤ h n := le_iSup₂_of_le R ⟨hRmin, hRnc⟩ (le_refl _)
    let F : Finset (Finset Plane) :=
      (Finset.univ : Finset (Fin k → Bool)).image (patchState B P σ)
    have hFcard : F.card = 2 ^ k := by
      rw [Finset.card_image_of_injective _ (patchState_injective hfam),
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    let bucket : Finset Plane → Finset (Finset Plane) :=
      fun C => F.filter fun X => Congruent X C
    have hFsub : F ⊆ R.biUnion bucket := by
      intro X hXF
      rcases Finset.mem_image.1 hXF with ⟨ε, _, rfl⟩
      have hminε : IsMinimiser n (patchState B P σ ε) :=
        isMinimiser_of_sectorPatchSwitch hfam hmin0 ε
      rcases hRcov _ hminε with ⟨C, hCR, hcong⟩
      exact Finset.mem_biUnion.2 ⟨C, hCR, Finset.mem_filter.2 ⟨hXF, hcong⟩⟩
    have hbucket_le : ∀ C ∈ R, (bucket C).card ≤ M := by
      intro C _
      by_cases hne : (bucket C).Nonempty
      · rcases hne with ⟨X₀, hX₀⟩
        rcases Finset.mem_filter.1 hX₀ with ⟨hX₀F, hX₀C⟩
        rcases Finset.mem_image.1 hX₀F with ⟨ε₀, _, rfl⟩
        have hsub_img : bucket C ⊆ G.image (fun f : Plane ≃ᵢ Plane =>
            (patchState B P σ ε₀).image f.symm) := by
          intro X hX
          rcases Finset.mem_filter.1 hX with ⟨hXF, hXC⟩
          rcases Finset.mem_image.1 hXF with ⟨ε, _, rfl⟩
          have hcong : Congruent (patchState B P σ ε) (patchState B P σ ε₀) :=
            congruent_trans_sps hXC (congruent_symm hX₀C)
          rcases hcong with ⟨f, hf⟩
          have hfG : f ∈ G := hanchor ε ε₀ f hf
          refine Finset.mem_image.2 ⟨f, hfG, ?_⟩
          apply Finset.coe_injective
          rw [Finset.coe_image, ← hf, Set.image_image]
          simp
        exact (Finset.card_le_card hsub_img).trans (Finset.card_image_le.trans hGcard)
      · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
        exact Nat.zero_le M
    have hnat : 2 ^ k ≤ M * R.card := by
      calc 2 ^ k = F.card := hFcard.symm
        _ ≤ (R.biUnion bucket).card := Finset.card_le_card hFsub
        _ ≤ ∑ C ∈ R, (bucket C).card := Finset.card_biUnion_le
        _ ≤ ∑ _C ∈ R, M := Finset.sum_le_sum hbucket_le
        _ = R.card * M := by rw [Finset.sum_const, smul_eq_mul]
        _ = M * R.card := Nat.mul_comm _ _
    calc ((2 ^ k : ℕ) : ℕ∞) ≤ ((M * R.card : ℕ) : ℕ∞) := by exact_mod_cast hnat
      _ = (M : ℕ∞) * (R.card : ℕ∞) := by rw [Nat.cast_mul]
      _ ≤ (M : ℕ∞) * h n := by gcongr

end Erdos103
