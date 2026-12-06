/-
Copyright (c) 2026 Mingyu Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Tensegrity2
import Mathlib.Analysis.Convex.Hull
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic

/-!
# Single-Vertex Pocket-Switch Obstructions Under `h(n) < ⊤` (`PocketSwitchObstructions`)

Self-contained `sorry`-free formalization (Cycle 28 Track 28-1; zero edits to frozen modules,
zero `native_decide`, standard axioms only) establishing exact topological, metric, and
segment-crossing obstructions on the single-vertex free space
`F(B) = {x ∈ ℝ² | (∀ b ∈ B, 1 ≤ dist x b) ∧ (∀ b ∈ B, dist x b ≤ D)}`
of a diameter minimiser `A ∈ ℳ_n` (`B = A.erase p`) under `h(n) < ⊤`:

1. `finite_singleVertexFreeSpace_of_h_lt_top`: For `n ≥ 3`, `h(n) < ⊤`, `A ∈ ℳ_n`, `p ∈ A`,
   the single-vertex free space `F(A \ {p})` is **finite** (via two-point circle-circle
   intersection across finitely many congruence classes).
2. `not_joinedIn_singleVertexFreeSpace_of_h_lt_top`: No two distinct placements in `F(A \ {p})`
   can be joined by any continuous path inside `F(A \ {p})` (`¬ JoinedIn F p₁ p₂`).
3. `exists_openSegment_lt_one_of_h_lt_top`: Every straight chord between `p` and a distinct
   placement `p' ∈ F(A \ {p})` must meet an open unit ball `B°(b, 1)` for some `b ∈ A \ {p}`.
4. `dist_lt_one_or_minDiam_lt_of_mem_singleVertexFreeSpace`: Sharp antipodal-or-subunit dichotomy
   `dist p p' < 1 ∨ minDiam n < dist p p'` for every `p' ∈ F(A \ {p})`.
5. `dist_lt_one_of_mem_convexHull_erase`: Whenever `p ∈ conv(A \ {p})` (in particular for every
   non-extreme point of `conv(A)`), every placement `p' ∈ F(A \ {p})` satisfies `dist p p' < 1`.
6. `four_le_dist_sq_add_dist_sq_of_bipartite_segment_inter`: Division-free bilinear crossing
   inequality `4 ≤ dist p₁ q₁ ^ 2 + dist p₂ q₂ ^ 2` requiring only the four bipartite
   separations `≥ 1` (without assuming `dist p₁ q₁ ≥ 1` or `dist p₂ q₂ ≥ 1`).
7. `sqrt_three_lt_dist_of_crossing_pocket_bridge`: Sharp lens-pinch bridge threshold
   `√3 < dist b₁ b₂` whenever a subunit switch segment `[p, p']` (`dist p p' < 1`) crosses a
   proximity bridge `[b₁, b₂]` with `b₁, b₂ ∈ B`.
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

/-! ### 1. Definition & Basic Membership Properties -/

/-- The single-vertex free space `F(B, D)` of all placements in `ℝ²` at distance `≥ 1` and `≤ D`
from every point of `B`. -/
def singleVertexFreeSpace (B : Finset Plane) (D : ℝ) : Set Plane :=
  {x : Plane | (∀ b ∈ B, 1 ≤ dist x b) ∧ (∀ b ∈ B, dist x b ≤ D)}

private lemma dist_sq_plane_pso (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private lemma mem_singleVertexFreeSpace_self {n : ℕ} {A : Finset Plane}
    (hA : IsMinimiser n A) {p : Plane} (hp : p ∈ A) :
    p ∈ singleVertexFreeSpace (A.erase p) (minDiam n) := by
  have hsepD := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have hbA : b ∈ A := Finset.mem_of_mem_erase hb
    have hne : p ≠ b := (Finset.ne_of_mem_erase hb).symm
    exact hsepD hp hbA hne
  · have hbA : b ∈ A := Finset.mem_of_mem_erase hb
    rw [← hA.diam_eq]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hbA

private lemma isMinimiser_insert_of_mem_singleVertexFreeSpace {n : ℕ} {A : Finset Plane}
    (hA : IsMinimiser n A) {p : Plane} (hp : p ∈ A) {x : Plane}
    (hx : x ∈ singleVertexFreeSpace (A.erase p) (minDiam n)) :
    IsMinimiser n (insert x (A.erase p)) := by
  have hsepD := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
  have hx_notMem : x ∉ A.erase p := by
    intro hxm
    have h1 : (1 : ℝ) ≤ dist x x := hx.1 x hxm
    rw [dist_self] at h1
    linarith
  have hcard : (insert x (A.erase p)).card = n := by
    rw [Finset.card_insert_of_notMem hx_notMem, Finset.card_erase_of_mem hp, hA.1.1]
    have hpos : 1 ≤ n := by
      have : 0 < A.card := Finset.card_pos.2 ⟨p, hp⟩
      have hcardA := hA.1.1
      omega
    omega
  have hsep : IsSeparated' 1 ((insert x (A.erase p) : Finset Plane) : Set Plane) := by
    rw [isSeparated'_one_iff_dist]
    intro u hu v hv huv
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
    rcases hu with rfl | huB <;> rcases hv with rfl | hvB
    · exact absurd rfl huv
    · exact hx.1 v hvB
    · rw [dist_comm]; exact hx.1 u huB
    · exact hsepD (Finset.mem_of_mem_erase huB) (Finset.mem_of_mem_erase hvB) huv
  have hmem : insert x (A.erase p) ∈ separatedSets n := ⟨hcard, hsep⟩
  have hdiam_le : Metric.diam ((insert x (A.erase p) : Finset Plane) : Set Plane) ≤ minDiam n := by
    refine Metric.diam_le_of_forall_dist_le (minDiam_nonneg n) fun u hu v hv => ?_
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
    rcases hu with rfl | huB <;> rcases hv with rfl | hvB
    · rw [dist_self]; exact minDiam_nonneg n
    · exact hx.2 v hvB
    · rw [dist_comm]; exact hx.2 u huB
    · rw [← hA.diam_eq]
      exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded
        (Finset.mem_of_mem_erase huB) (Finset.mem_of_mem_erase hvB)
  have hdiam_ge : minDiam n ≤ Metric.diam ((insert x (A.erase p) : Finset Plane) : Set Plane) :=
    minDiam_le_of_mem hmem
  exact isMinimiser_iff_diam_eq.2 ⟨hmem, le_antisymm hdiam_le hdiam_ge⟩

/-! ### 2. Finite Representatives Under `h(n) < ⊤` & Two-Circle Finiteness -/

private lemma exists_finset_congruent_reps_of_h_lt_top {n : ℕ} (hh : h n < ⊤) :
    ∃ R : Finset (Finset Plane),
      (∀ C ∈ R, IsMinimiser n C) ∧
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
  have hkMax_mem : kMax ∈ T := Finset.max'_mem T hTne
  have hkMax_P : P kMax := (Finset.mem_filter.1 hkMax_mem).2
  rcases hkMax_P with ⟨R, hRcard, hRmin, hRnc⟩
  refine ⟨R, hRmin, fun A hAmin => ?_⟩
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

private lemma finite_inter_two_circles {b₁ b₂ : Plane} (hne : b₁ ≠ b₂) (r₁ r₂ : ℝ) :
    ({x : Plane | dist x b₁ = r₁ ∧ dist x b₂ = r₂}).Finite := by
  let u0 : ℝ := b₂ 0 - b₁ 0
  let u1 : ℝ := b₂ 1 - b₁ 1
  let d2 : ℝ := u0 ^ 2 + u1 ^ 2
  have hd2_pos : 0 < d2 := by
    have hdist_pos : 0 < dist b₂ b₁ := dist_pos.2 hne.symm
    have hsq : dist b₂ b₁ ^ 2 = d2 := dist_sq_plane_pso b₂ b₁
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
    have h := dist_sq_plane_pso x b₁
    rw [h1] at h
    linarith
  have hy2 : (y0 - u0) ^ 2 + (y1 - u1) ^ 2 = r₂ ^ 2 := by
    have h := dist_sq_plane_pso x b₂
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

/-! ### 3. Main Obstruction Theorems Under `h(n) < ⊤` -/

/-- **Theorem 1 (Finiteness of the Single-Vertex Free Space):**
For any `n ≥ 3` with `h(n) < ⊤`, any diameter minimiser `A ∈ ℳ_n`, and any `p ∈ A`,
the single-vertex free space `singleVertexFreeSpace (A.erase p) (minDiam n)` is finite. -/
theorem finite_singleVertexFreeSpace_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
    (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hp : p ∈ A) :
    (singleVertexFreeSpace (A.erase p) (minDiam n)).Finite := by
  have hBcard : 1 < (A.erase p).card := by
    rw [Finset.card_erase_of_mem hp, hA.1.1]; omega
  rcases Finset.one_lt_card.1 hBcard with ⟨b₁, hb₁, b₂, hb₂, hbne⟩
  rcases exists_finset_congruent_reps_of_h_lt_top hh with ⟨R, _, hRcov⟩
  let Dset : Finset ℝ := R.biUnion fun C => (C ×ˢ C).image fun q => dist q.1 q.2
  have hsub :
      singleVertexFreeSpace (A.erase p) (minDiam n) ⊆
        ⋃ r ∈ (Dset ×ˢ Dset : Finset (ℝ × ℝ)),
          {x : Plane | dist x b₁ = r.1 ∧ dist x b₂ = r.2} := by
    intro x hx
    have hxmin : IsMinimiser n (insert x (A.erase p)) :=
      isMinimiser_insert_of_mem_singleVertexFreeSpace hA hp hx
    rcases hRcov (insert x (A.erase p)) hxmin with ⟨C, hCR, f, hf⟩
    have hfx : f x ∈ C := by
      have : f x ∈ f '' ((insert x (A.erase p) : Finset Plane) : Set Plane) :=
        ⟨x, Finset.mem_coe.2 (Finset.mem_insert_self x _), rfl⟩
      rwa [hf, Finset.mem_coe] at this
    have hfb₁ : f b₁ ∈ C := by
      have : f b₁ ∈ f '' ((insert x (A.erase p) : Finset Plane) : Set Plane) :=
        ⟨b₁, Finset.mem_coe.2 (Finset.mem_insert_of_mem hb₁), rfl⟩
      rwa [hf, Finset.mem_coe] at this
    have hfb₂ : f b₂ ∈ C := by
      have : f b₂ ∈ f '' ((insert x (A.erase p) : Finset Plane) : Set Plane) :=
        ⟨b₂, Finset.mem_coe.2 (Finset.mem_insert_of_mem hb₂), rfl⟩
      rwa [hf, Finset.mem_coe] at this
    have hr₁ : dist x b₁ ∈ Dset := by
      refine Finset.mem_biUnion.2 ⟨C, hCR, Finset.mem_image.2 ⟨(f x, f b₁), ?_, ?_⟩⟩
      · exact Finset.mem_product.2 ⟨hfx, hfb₁⟩
      · exact f.dist_eq x b₁
    have hr₂ : dist x b₂ ∈ Dset := by
      refine Finset.mem_biUnion.2 ⟨C, hCR, Finset.mem_image.2 ⟨(f x, f b₂), ?_, ?_⟩⟩
      · exact Finset.mem_product.2 ⟨hfx, hfb₂⟩
      · exact f.dist_eq x b₂
    exact Set.mem_biUnion (x := (dist x b₁, dist x b₂))
      (Finset.mem_product.2 ⟨hr₁, hr₂⟩) ⟨rfl, rfl⟩
  refine (Set.Finite.biUnion (Finset.finite_toSet (Dset ×ˢ Dset)) ?_).subset hsub
  intro r _
  exact finite_inter_two_circles hbne r.1 r.2

/-- **Theorem 2 (Total Path-Disconnectedness of the Single-Vertex Free Space):**
Under `h(n) < ⊤` (`n ≥ 3`), no two distinct valid placements `p₁ ≠ p₂` in
`singleVertexFreeSpace (A.erase p) (minDiam n)` can be connected by any continuous path
inside `singleVertexFreeSpace (A.erase p) (minDiam n)`. -/
theorem not_joinedIn_singleVertexFreeSpace_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
    (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hp : p ∈ A)
    {p₁ p₂ : Plane} (_hp₁ : p₁ ∈ singleVertexFreeSpace (A.erase p) (minDiam n))
    (_hp₂ : p₂ ∈ singleVertexFreeSpace (A.erase p) (minDiam n)) (hne : p₁ ≠ p₂) :
    ¬ JoinedIn (singleVertexFreeSpace (A.erase p) (minDiam n)) p₁ p₂ := by
  intro ⟨γ, hγ⟩
  have hfin : ((fun x : Plane => dist x p₁) ''
      singleVertexFreeSpace (A.erase p) (minDiam n)).Finite :=
    (finite_singleVertexFreeSpace_of_h_lt_top hn hh hA hp).image _
  let g : ℝ → ℝ := fun t => dist (γ.extend t) p₁
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) 1) :=
    (γ.continuous_extend.dist continuous_const).continuousOn
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = dist p₂ p₁ := by simp [g]
  have hpos : (0 : ℝ) < dist p₂ p₁ := dist_pos.2 hne.symm
  have hIcc_sub : Set.Icc (0 : ℝ) (dist p₂ p₁) ⊆ g '' Set.Icc (0 : ℝ) 1 := by
    have h := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hg_cont
    simpa [hg0, hg1] using h
  have himg_sub : g '' Set.Icc (0 : ℝ) 1 ⊆
      (fun x : Plane => dist x p₁) '' singleVertexFreeSpace (A.erase p) (minDiam n) := by
    rintro _ ⟨t, ht, rfl⟩
    refine ⟨γ ⟨t, ht⟩, hγ ⟨t, ht⟩, ?_⟩
    simp [g, Path.extend_apply, ht]
  have hinf : (Set.Icc (0 : ℝ) (dist p₂ p₁)).Infinite := Set.Icc_infinite hpos
  exact hinf (hfin.subset (hIcc_sub.trans himg_sub))

/-- **Theorem 3 (Open-Segment Obstruction):**
Under `h(n) < ⊤` (`n ≥ 3`), the open segment between `p` and any distinct valid placement
`p' ∈ singleVertexFreeSpace (A.erase p) (minDiam n)` must intersect the open unit disk `B°(b, 1)`
of at least one vertex `b ∈ A.erase p`. -/
theorem exists_openSegment_lt_one_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
    (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hp : p ∈ A)
    {p' : Plane} (hp' : p' ∈ singleVertexFreeSpace (A.erase p) (minDiam n)) (hne : p' ≠ p) :
    ∃ b ∈ A.erase p, ∃ x ∈ openSegment ℝ p p', dist x b < 1 := by
  by_contra hno
  push Not at hno
  have hp_mem : p ∈ singleVertexFreeSpace (A.erase p) (minDiam n) :=
    mem_singleVertexFreeSpace_self hA hp
  let γ : Path p p' :=
    { toFun := fun t => (1 - (t : ℝ)) • p + (t : ℝ) • p'
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hγ_mem : ∀ t : unitInterval, γ t ∈ singleVertexFreeSpace (A.erase p) (minDiam n) := by
    intro t
    have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    by_cases h0 : (t : ℝ) = 0
    · simpa [γ, h0] using hp_mem
    · by_cases h1 : (t : ℝ) = 1
      · simpa [γ, h1] using hp'
      · have hopen : γ t ∈ openSegment ℝ p p' := by
          refine ⟨1 - (t : ℝ), (t : ℝ), ?_, ?_, ?_, rfl⟩
          · exact sub_pos.2 (lt_of_le_of_ne ht1 h1)
          · exact lt_of_le_of_ne ht0 (Ne.symm h0)
          · ring
        refine ⟨fun b hb => hno b hb (γ t) hopen, fun b hb => ?_⟩
        have hconv : Convex ℝ (Metric.closedBall b (minDiam n)) := convex_closedBall b (minDiam n)
        have hmem_ball : γ t ∈ Metric.closedBall b (minDiam n) :=
          hconv (Metric.mem_closedBall.2 (hp_mem.2 b hb))
            (Metric.mem_closedBall.2 (hp'.2 b hb)) (sub_nonneg.2 ht1) ht0 (by ring)
        exact Metric.mem_closedBall.1 hmem_ball
  exact not_joinedIn_singleVertexFreeSpace_of_h_lt_top hn hh hA hp hp_mem hp' hne.symm ⟨γ, hγ_mem⟩

/-- **Theorem 4 (Sharp Antipodal-or-Subunit Dichotomy):**
Under `h(n) < ⊤` (`n ≥ 3`), any placement `p' ∈ singleVertexFreeSpace (A.erase p) (minDiam n)`
must satisfy either `dist p p' < 1` or `minDiam n < dist p p'` (unit saturation rules out
`1 ≤ dist p p' ≤ minDiam n`). -/
theorem dist_lt_one_or_minDiam_lt_of_mem_singleVertexFreeSpace {n : ℕ} (hn : 3 ≤ n)
    (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hp : p ∈ A)
    {p' : Plane} (hp' : p' ∈ singleVertexFreeSpace (A.erase p) (minDiam n)) :
    dist p p' < 1 ∨ minDiam n < dist p p' := by
  by_contra hno
  push Not at hno
  rcases hno with ⟨hge1, hleD⟩
  have hsat : IsUnitSaturated A := isUnitSaturated_of_isMinimiser_of_h_lt_top hn hh hA
  have hp'_hull : p' ∈ diamHull A := by
    intro x hx
    rw [hA.diam_eq]
    by_cases hxp : x = p
    · subst hxp; rw [dist_comm]; exact hleD
    · exact hp'.2 x (Finset.mem_erase.2 ⟨hxp, hx⟩)
  rcases hsat p' hp'_hull with ⟨x, hxA, hlt⟩
  by_cases hxp : x = p
  · subst hxp; rw [dist_comm] at hlt; linarith
  · have hge : (1 : ℝ) ≤ dist p' x := hp'.1 x (Finset.mem_erase.2 ⟨hxp, hxA⟩)
    linarith

/-- **Theorem 5 (Unconditional Subunit Bound on `conv(A \ {p})`):**
Under `h(n) < ⊤` (`n ≥ 3`), whenever `p ∈ convexHull ℝ (A.erase p : Set Plane)` (in particular
for every non-extreme point of `conv(A)`), every placement
`p' ∈ singleVertexFreeSpace (A.erase p) (minDiam n)` satisfies `dist p p' < 1`. -/
theorem dist_lt_one_of_mem_convexHull_erase {n : ℕ} (hn : 3 ≤ n)
    (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) {p : Plane} (hp : p ∈ A)
    (hconv : p ∈ convexHull ℝ (A.erase p : Set Plane))
    {p' : Plane} (hp' : p' ∈ singleVertexFreeSpace (A.erase p) (minDiam n)) :
    dist p p' < 1 := by
  have hsub : ((A.erase p : Finset Plane) : Set Plane) ⊆ Metric.closedBall p' (minDiam n) := by
    intro b hb
    rw [Metric.mem_closedBall, dist_comm]
    exact hp'.2 b (Finset.mem_coe.1 hb)
  have hp_ball : p ∈ Metric.closedBall p' (minDiam n) :=
    convexHull_min hsub (convex_closedBall p' (minDiam n)) hconv
  have hleD : dist p p' ≤ minDiam n := Metric.mem_closedBall.1 hp_ball
  rcases dist_lt_one_or_minDiam_lt_of_mem_singleVertexFreeSpace hn hh hA hp hp' with hlt | hgt
  · exact hlt
  · linarith

/-! ### 4. Bipartite Crossing-Chord Inequality & Exact `√3 < dist b₁ b₂` Bridge Gate -/

/-- **Theorem 6 (Division-Free Bipartite Crossing-Chord Inequality):**
If the closed segments `[p₁, q₁]` and `[p₂, q₂]` in `ℝ²` intersect and all four bipartite
endpoint pairs `{p₁, q₁} × {p₂, q₂}` have distance `≥ 1` (with NO lower bound assumed on
`dist p₁ q₁` or `dist p₂ q₂`), then `4 ≤ dist p₁ q₁ ^ 2 + dist p₂ q₂ ^ 2`. -/
theorem four_le_dist_sq_add_dist_sq_of_bipartite_segment_inter {p₁ q₁ p₂ q₂ : Plane}
    (h12 : 1 ≤ dist p₁ p₂) (h22 : 1 ≤ dist q₁ q₂)
    (h1q : 1 ≤ dist p₁ q₂) (hq2 : 1 ≤ dist q₁ p₂)
    (hinter : (segment ℝ p₁ q₁ ∩ segment ℝ p₂ q₂).Nonempty) :
    4 ≤ dist p₁ q₁ ^ 2 + dist p₂ q₂ ^ 2 := by
  have hd11 : 1 ≤ dist p₁ p₂ ^ 2 := by nlinarith only [h12]
  have hd22 : 1 ≤ dist q₁ q₂ ^ 2 := by nlinarith only [h22]
  have hd12 : 1 ≤ dist p₁ q₂ ^ 2 := by nlinarith only [h1q]
  have hd21 : 1 ≤ dist q₁ p₂ ^ 2 := by nlinarith only [hq2]
  rcases hinter with ⟨x, hx1, hx2⟩
  rw [segment_eq_image] at hx1 hx2
  rcases hx1 with ⟨s, ⟨hs0, hs1⟩, hxs⟩
  rcases hx2 with ⟨t, ⟨ht0, ht1⟩, hxt⟩
  have hcomb0 : (1 - s) * p₁ 0 + s * q₁ 0 = (1 - t) * p₂ 0 + t * q₂ 0 := by
    have h := congrArg (fun v : Plane => v 0) (hxs.trans hxt.symm)
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h
  have hcomb1 : (1 - s) * p₁ 1 + s * q₁ 1 = (1 - t) * p₂ 1 + t * q₂ 1 := by
    have h := congrArg (fun v : Plane => v 1) (hxs.trans hxt.symm)
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h
  have hbilin :
      4 * ((1 - s) * (1 - t) * dist p₁ p₂ ^ 2 + s * t * dist q₁ q₂ ^ 2 +
           (1 - s) * t * dist p₁ q₂ ^ 2 + s * (1 - t) * dist q₁ p₂ ^ 2) =
      4 * s * (1 - s) * dist p₁ q₁ ^ 2 + 4 * t * (1 - t) * dist p₂ q₂ ^ 2 := by
    rw [dist_sq_plane_pso p₁ p₂, dist_sq_plane_pso q₁ q₂, dist_sq_plane_pso p₁ q₂,
      dist_sq_plane_pso q₁ p₂, dist_sq_plane_pso p₁ q₁, dist_sq_plane_pso p₂ q₂]
    have h0 : ((1 - s) * p₁ 0 + s * q₁ 0 - ((1 - t) * p₂ 0 + t * q₂ 0)) ^ 2 = 0 := by
      rw [hcomb0, sub_self, zero_pow (by norm_num)]
    have h1 : ((1 - s) * p₁ 1 + s * q₁ 1 - ((1 - t) * p₂ 1 + t * q₂ 1)) ^ 2 = 0 := by
      rw [hcomb1, sub_self, zero_pow (by norm_num)]
    linear_combination 4 * h0 + 4 * h1
  have hw1 : 0 ≤ (1 - s) * (1 - t) := mul_nonneg (by linarith) (by linarith)
  have hw2 : 0 ≤ s * t := mul_nonneg hs0 ht0
  have hw3 : 0 ≤ (1 - s) * t := mul_nonneg (by linarith) ht0
  have hw4 : 0 ≤ s * (1 - t) := mul_nonneg hs0 (by linarith)
  have hlhs_ge :
      4 ≤ 4 * ((1 - s) * (1 - t) * dist p₁ p₂ ^ 2 + s * t * dist q₁ q₂ ^ 2 +
        (1 - s) * t * dist p₁ q₂ ^ 2 + s * (1 - t) * dist q₁ p₂ ^ 2) := by
    have ha := mul_le_mul_of_nonneg_left hd11 hw1
    have hb := mul_le_mul_of_nonneg_left hd22 hw2
    have hc := mul_le_mul_of_nonneg_left hd12 hw3
    have hd := mul_le_mul_of_nonneg_left hd21 hw4
    linarith
  have hs_le : 4 * s * (1 - s) ≤ 1 := by nlinarith [sq_nonneg (2 * s - 1)]
  have ht_le : 4 * t * (1 - t) ≤ 1 := by nlinarith [sq_nonneg (2 * t - 1)]
  have hrhs_le :
      4 * s * (1 - s) * dist p₁ q₁ ^ 2 + 4 * t * (1 - t) * dist p₂ q₂ ^ 2 ≤
        dist p₁ q₁ ^ 2 + dist p₂ q₂ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hs_le (sq_nonneg (dist p₁ q₁))
    have h2 := mul_le_mul_of_nonneg_right ht_le (sq_nonneg (dist p₂ q₂))
    linarith
  linarith

/-- **Theorem 7 (Sharp Lens-Pinch Bridge Threshold `√3 < dist b₁ b₂`):**
If two placements `p, p' ∈ singleVertexFreeSpace B D` satisfy `dist p p' < 1` and the segment
`[p, p']` crosses the bridge `[b₁, b₂]` between two obstacles `b₁, b₂ ∈ B`, then
`√3 < dist b₁ b₂`. -/
theorem sqrt_three_lt_dist_of_crossing_pocket_bridge {B : Finset Plane} {D : ℝ}
    {p p' b₁ b₂ : Plane}
    (hp : p ∈ singleVertexFreeSpace B D) (hp' : p' ∈ singleVertexFreeSpace B D)
    (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B) (hlt : dist p p' < 1)
    (hinter : (segment ℝ p p' ∩ segment ℝ b₁ b₂).Nonempty) :
    Real.sqrt 3 < dist b₁ b₂ := by
  have hge4 : 4 ≤ dist p p' ^ 2 + dist b₁ b₂ ^ 2 :=
    four_le_dist_sq_add_dist_sq_of_bipartite_segment_inter
      (hp.1 b₁ hb₁) (hp'.1 b₂ hb₂) (hp.1 b₂ hb₂) (hp'.1 b₁ hb₁) hinter
  have hpp'_sq : dist p p' ^ 2 < 1 := by nlinarith [dist_nonneg (x := p) (y := p')]
  have hgt3 : (3 : ℝ) < dist b₁ b₂ ^ 2 := by linarith
  have hsq : Real.sqrt 3 ^ 2 < dist b₁ b₂ ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    exact hgt3
  nlinarith [Real.sqrt_nonneg 3, dist_nonneg (x := b₁) (y := b₂)]

end Erdos103
