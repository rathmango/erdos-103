module

public import Erdos103.Defs
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Erdős Problem 103 — Existence of Minimisers, `minDiam`, and Elementary Bounds

All declarations in this file are strictly `sorry`-free and build directly on
`Erdos103/Defs.lean`.

Main results:
1. `exists_separatedSets (n : ℕ)`: unit-separated `n`-point sets exist for every `n`.
2. `exists_isMinimiser (n : ℕ)`: a diameter minimiser exists for every `n` (via compactness
   in `(Fin n → Plane)` after translating the first point to `0`).
3. `minDiam (n : ℕ) : ℝ`: the minimum achievable diameter `D(n)`, with `IsMinimiser.diam_eq`,
   `minDiam_le_of_mem`, `minDiam_nonneg`, `minDiam_mono`, and `one_le_h (n : ℕ)`.
4. `minDiam_le_sqrt_two_mul (n : ℕ)`: elementary square-grid upper bound `minDiam n ≤ √(2 * n)`
   (using an `m × m` integer grid with `m = Nat.sqrt (n - 1) + 1`, embedding `k ↦ (k / m, k % m)`).
-/

open scoped BigOperators Real ENNReal

@[expose] public section

namespace Erdos103

/-- Elementary `n`-point unit-separated set on the x-axis: `(0,0), (1,0), ..., (n-1,0)`. -/
theorem exists_separatedSets (n : ℕ) : (separatedSets n).Nonempty := by
  classical
  let f : ℕ → Plane := fun k => !₂[(k : ℝ), 0]
  have hf_dist : ∀ j k : ℕ, dist (f j) (f k) = |(j : ℝ) - (k : ℝ)| := by
    intro j k
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp [f, Real.dist_eq, Real.sqrt_sq_eq_abs]
  have hf_sep : ∀ j k : ℕ, j ≠ k → (1 : ℝ) ≤ dist (f j) (f k) := by
    intro j k hjk
    rw [hf_dist]
    have hne : (j : ℤ) ≠ (k : ℤ) := by exact_mod_cast hjk
    have h1 : (1 : ℤ) ≤ |(j : ℤ) - (k : ℤ)| := Int.one_le_abs (sub_ne_zero.2 hne)
    exact_mod_cast h1
  have hf_inj : Function.Injective f := by
    intro j k heq
    by_contra hjk
    have h1 := hf_sep j k hjk
    rw [heq, dist_self] at h1
    linarith
  refine ⟨(Finset.range n).image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_range]
  · rw [isSeparated'_one_iff_dist]
    intro p hp q hq hpq
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hq
    exact hf_sep j k (fun h => hpq (by rw [h]))

lemma diamImage_bddBelow (n : ℕ) : BddBelow (diamImage n) :=
  ⟨0, by rintro _ ⟨B, _, rfl⟩; exact Metric.diam_nonneg⟩

lemma diamImage_nonempty (n : ℕ) : (diamImage n).Nonempty :=
  (exists_separatedSets n).image _

theorem minDiam_nonneg (n : ℕ) : 0 ≤ minDiam n :=
  Real.sInf_nonneg (by rintro _ ⟨B, _, rfl⟩; exact Metric.diam_nonneg)

theorem minDiam_le_of_mem {n : ℕ} {B : Finset Plane} (hB : B ∈ separatedSets n) :
    minDiam n ≤ Metric.diam (B : Set Plane) :=
  csInf_le (diamImage_bddBelow n) ⟨B, hB, rfl⟩

theorem IsMinimiser.diam_eq {n : ℕ} {A : Finset Plane} (hA : IsMinimiser n A) :
    Metric.diam (A : Set Plane) = minDiam n :=
  le_antisymm (le_csInf (diamImage_nonempty n) (by rintro _ ⟨B, hB, rfl⟩; exact hA.2 hB))
    (minDiam_le_of_mem hA.1)

theorem isMinimiser_iff_diam_eq {n : ℕ} {A : Finset Plane} :
    IsMinimiser n A ↔ A ∈ separatedSets n ∧ Metric.diam (A : Set Plane) = minDiam n := by
  constructor
  · intro hA
    exact ⟨hA.1, hA.diam_eq⟩
  · rintro ⟨hAmem, hAdiam⟩
    exact ⟨hAmem, fun B hB => hAdiam.le.trans (minDiam_le_of_mem hB)⟩

/-- Helper: diameter of the range of `x : Fin n → Plane` equals the maximum pairwise distance. -/
private lemma diam_range_le_iff {n : ℕ} (x : Fin n → Plane) {R : ℝ} (hR : 0 ≤ R) :
    Metric.diam (Set.range x) ≤ R ↔ ∀ i j : Fin n, dist (x i) (x j) ≤ R := by
  constructor
  · intro h i j
    exact Metric.dist_le_diam_of_mem (Set.finite_range x).isBounded ⟨i, rfl⟩ ⟨j, rfl⟩ |>.trans h
  · intro h
    apply Metric.diam_le_of_forall_dist_le hR
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact h i j

/-- **Existence of Diameter Minimisers:** For every `n : ℕ`, there exists a unit-separated
`n`-point set `A ⊂ ℝ²` minimising the diameter. -/
theorem exists_isMinimiser (n : ℕ) : ∃ A : Finset Plane, IsMinimiser n A := by
  classical
  cases n with
  | zero =>
    refine ⟨∅, ⟨rfl, by simp [IsSeparated']⟩, ?_⟩
    intro B _
    simp [Metric.diam_nonneg]
  | succ m =>
    set n := m + 1
    set D := minDiam n
    have hD0 : 0 ≤ D := minDiam_nonneg n
    -- Pick a minimising sequence `B_k ∈ separatedSets n` with `diam B_k < D + 1 / (k + 1)`
    have hseq : ∀ k : ℕ, ∃ B ∈ separatedSets n,
        Metric.diam (B : Set Plane) < D + 1 / ((k : ℝ) + 1) := by
      intro k
      have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      have hlt : sInf (diamImage n) < D + 1 / ((k : ℝ) + 1) := by
        show minDiam n < D + 1 / ((k : ℝ) + 1); linarith
      obtain ⟨r, ⟨B, hB, rfl⟩, hr⟩ := exists_lt_of_csInf_lt (diamImage_nonempty n) hlt
      exact ⟨B, hB, hr⟩
    choose B hBmem hBdiam using hseq
    -- Translate each `B k` so a chosen basepoint is at `0`, and enumerate as `x k : Fin n → Plane`
    have henum : ∀ k : ℕ, ∃ x : Fin n → Plane,
        x 0 = 0 ∧
        (∀ i j : Fin n, i ≠ j → (1 : ℝ) ≤ dist (x i) (x j)) ∧
        (∀ i j : Fin n, dist (x i) (x j) ≤ D + 1 / ((k : ℝ) + 1)) := by
      intro k
      have hcard : (B k).card = n := (hBmem k).1
      have hsep : ((B k : Finset Plane) : Set Plane).Pairwise (fun p q => (1 : ℝ) ≤ dist p q) :=
        (isSeparated'_one_iff_dist _).1 (hBmem k).2
      let e : Fin n ≃ {p // p ∈ B k} := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
      let p₀ : Plane := (e 0).1
      let x : Fin n → Plane := fun i => (e i).1 - p₀
      refine ⟨x, by simp [x, p₀], ?_, ?_⟩
      · intro i j hij
        have hne : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
        simpa [x, dist_sub_right] using hsep (e i).2 (e j).2 hne
      · intro i j
        have hd : dist (x i) (x j) = dist (e i).1 (e j).1 := by simp [x]
        rw [hd]
        exact (Metric.dist_le_diam_of_mem (B k).finite_toSet.isBounded (e i).2 (e j).2).trans
          (hBdiam k).le
    choose x hx0 hxsep hxdiam using henum
    -- Every `x k` lies in the compact set `K = {y : Fin n → Plane | ∀ i, y i ∈ closedBall 0 (D + 1)}`
    let K : Set (Fin n → Plane) := Set.pi Set.univ (fun _ => Metric.closedBall (0 : Plane) (D + 1))
    have hKcomp : IsCompact K := isCompact_univ_pi (fun _ => isCompact_closedBall 0 (D + 1))
    have hxK : ∀ k : ℕ, x k ∈ K := by
      intro k i _
      rw [Metric.mem_closedBall, ← hx0 k]
      have h1 : (1 : ℝ) / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      exact (hxdiam k i 0).trans (by linarith)
    -- Extract a convergent subsequence `x (φ k) → y`
    obtain ⟨y, _, φ, hφmono, hφlim⟩ := hKcomp.tendsto_subseq hxK
    have hlim_pt : ∀ i : Fin n, Filter.Tendsto (fun k => x (φ k) i) Filter.atTop (nhds (y i)) :=
      fun i => (continuous_apply i).continuousAt.tendsto.comp hφlim
    have hysep : ∀ i j : Fin n, i ≠ j → (1 : ℝ) ≤ dist (y i) (y j) := by
      intro i j hij
      have hdist_lim : Filter.Tendsto (fun k => dist (x (φ k) i) (x (φ k) j))
          Filter.atTop (nhds (dist (y i) (y j))) :=
        (hlim_pt i).dist (hlim_pt j)
      exact ge_of_tendsto' hdist_lim (fun k => hxsep (φ k) i j hij)
    have hydiam : ∀ i j : Fin n, dist (y i) (y j) ≤ D := by
      intro i j
      have hdist_lim : Filter.Tendsto (fun k => dist (x (φ k) i) (x (φ k) j))
          Filter.atTop (nhds (dist (y i) (y j))) :=
        (hlim_pt i).dist (hlim_pt j)
      have hbound_lim : Filter.Tendsto (fun k => D + 1 / ((φ k : ℝ) + 1))
          Filter.atTop (nhds (D + 0)) := by
        refine tendsto_const_nhds.add ?_
        have hnat : Filter.Tendsto (fun k : ℕ => ((φ k : ℝ) + 1)) Filter.atTop Filter.atTop := by
          refine Filter.Tendsto.atTop_add ?_ tendsto_const_nhds
          exact tendsto_natCast_atTop_atTop.comp hφmono.tendsto_atTop
        exact tendsto_const_nhds.div_atTop hnat
      rw [add_zero] at hbound_lim
      exact le_of_tendsto_of_tendsto' hdist_lim hbound_lim (fun k => hxdiam (φ k) i j)
    have hyinj : Function.Injective y := by
      intro i j heq
      by_contra hij
      have h1 := hysep i j hij
      rw [heq, dist_self] at h1
      linarith
    set A : Finset Plane := Finset.univ.image y
    have hAcard : A.card = n := by
      rw [Finset.card_image_of_injective _ hyinj, Finset.card_fin]
    have hAsep : IsSeparated' 1 (A : Set Plane) := by
      rw [isSeparated'_one_iff_dist]
      intro p hp q hq hpq
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hq
      exact hysep i j (fun h => hpq (by rw [h]))
    have hAdiam : Metric.diam (A : Set Plane) ≤ D := by
      have hcoe : (A : Set Plane) = Set.range y := by
        ext p; simp [A]
      rw [hcoe, diam_range_le_iff y hD0]
      exact hydiam
    refine ⟨A, ⟨hAcard, hAsep⟩, ?_⟩
    intro C hC
    exact hAdiam.trans (minDiam_le_of_mem hC)

/-- Every `n : ℕ` admits at least one congruence class of diameter minimisers (`1 ≤ h n`). -/
theorem one_le_h (n : ℕ) : (1 : ℕ∞) ≤ h n := by
  obtain ⟨A, hA⟩ := exists_isMinimiser n
  have hle : (({A} : Finset (Finset Plane)).card : ℕ∞) ≤ h n := by
    refine le_iSup₂_of_le ({A} : Finset (Finset Plane)) ?_ le_rfl
    refine ⟨by simp [hA], ?_⟩
    intro X hX Y hY hne
    simp at hX hY
    exact (hne (hX.trans hY.symm)).elim
  simpa using hle

/-- `minDiam` is monotone non-decreasing: `m ≤ n → minDiam m ≤ minDiam n`. -/
theorem minDiam_mono : Monotone minDiam := by
  intro m n hmn
  obtain ⟨Y, hY⟩ := exists_isMinimiser n
  obtain ⟨X, hXsub, hXcard⟩ := Finset.exists_subset_card_eq (show m ≤ Y.card by rw [hY.1.1]; exact hmn)
  have hXsep : IsSeparated' 1 (X : Set Plane) := hY.1.2.mono (by exact_mod_cast hXsub)
  have hXmem : X ∈ separatedSets m := ⟨hXcard, hXsep⟩
  calc minDiam m ≤ Metric.diam (X : Set Plane) := minDiam_le_of_mem hXmem
    _ ≤ Metric.diam (Y : Set Plane) :=
      Metric.diam_mono (by exact_mod_cast hXsub) Y.finite_toSet.isBounded
    _ = minDiam n := hY.diam_eq

/-- Elementary `O(√n)` upper bound via an `m × m` integer grid (`m = Nat.sqrt (n - 1) + 1`):
`minDiam n ≤ √(2 * n)` for all `n : ℕ`. -/
theorem minDiam_le_sqrt_two_mul (n : ℕ) : minDiam n ≤ Real.sqrt (2 * (n : ℝ)) := by
  classical
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : minDiam 0 ≤ 0 := by
      have hmem : (∅ : Finset Plane) ∈ separatedSets 0 := ⟨rfl, by simp [IsSeparated']⟩
      simpa using minDiam_le_of_mem hmem
    exact h0.trans (Real.sqrt_nonneg _)
  set m := Nat.sqrt (n - 1) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_sq : n ≤ m * m := by
    have hlt := Nat.lt_succ_sqrt (n - 1)
    have h1 : n - 1 < m * m := by
      have hsq : Nat.sqrt (n - 1) + 1 = m := rfl
      have hlt2 := Nat.lt_succ_sqrt (n - 1)
      nlinarith
    omega
  have hm_sub : ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hle : Nat.sqrt (n - 1) * Nat.sqrt (n - 1) ≤ n :=
      (Nat.sqrt_le (n - 1)).trans (Nat.sub_le n 1)
    have hleR : ((m - 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by
      have hm1 : m - 1 = Nat.sqrt (n - 1) := by simp [m]
      rw [hm1, sq]
      exact_mod_cast hle
    exact Real.le_sqrt_of_sq_le hleR
  let pt : ℕ → Plane := fun k => !₂[((k / m : ℕ) : ℝ), ((k % m : ℕ) : ℝ)]
  have hdist_sq : ∀ j k : ℕ,
      dist (pt j) (pt k) ^ 2 =
        (((j / m : ℕ) : ℝ) - ((k / m : ℕ) : ℝ)) ^ 2 +
        (((j % m : ℕ) : ℝ) - ((k % m : ℕ) : ℝ)) ^ 2 := by
    intro j k
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
    simp [pt, Real.dist_eq, sq_abs]
  have hsep : ∀ j k : ℕ, j ≠ k → (1 : ℝ) ≤ dist (pt j) (pt k) := by
    intro j k hjk
    have hne : j / m ≠ k / m ∨ j % m ≠ k % m := by
      by_contra hboth
      push Not at hboth
      have hj := Nat.div_add_mod j m
      have hk := Nat.div_add_mod k m
      exact hjk (by rw [← hj, ← hk, hboth.1, hboth.2])
    have hsq1 : (1 : ℝ) ≤ dist (pt j) (pt k) ^ 2 := by
      rw [hdist_sq]
      rcases hne with hdiv | hmod
      · have hne_z : (j / m : ℤ) ≠ (k / m : ℤ) := by exact_mod_cast hdiv
        have h1 : (1 : ℝ) ≤ |((j / m : ℕ) : ℝ) - ((k / m : ℕ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne_z)
        have hsqa : (1 : ℝ) ≤ (((j / m : ℕ) : ℝ) - ((k / m : ℕ) : ℝ)) ^ 2 := by
          nlinarith [sq_abs (((j / m : ℕ) : ℝ) - ((k / m : ℕ) : ℝ))]
        nlinarith [sq_nonneg (((j % m : ℕ) : ℝ) - ((k % m : ℕ) : ℝ))]
      · have hne_z : (j % m : ℤ) ≠ (k % m : ℤ) := by exact_mod_cast hmod
        have h1 : (1 : ℝ) ≤ |((j % m : ℕ) : ℝ) - ((k % m : ℕ) : ℝ)| := by
          exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne_z)
        have hsqb : (1 : ℝ) ≤ (((j % m : ℕ) : ℝ) - ((k % m : ℕ) : ℝ)) ^ 2 := by
          nlinarith [sq_abs (((j % m : ℕ) : ℝ) - ((k % m : ℕ) : ℝ))]
        nlinarith [sq_nonneg (((j / m : ℕ) : ℝ) - ((k / m : ℕ) : ℝ))]
    nlinarith [dist_nonneg (x := pt j) (y := pt k)]
  have hinj : Function.Injective pt := by
    intro j k heq
    by_contra hjk
    have h1 := hsep j k hjk
    rw [heq, dist_self] at h1
    linarith
  set B : Finset Plane := (Finset.range n).image pt
  have hBmem : B ∈ separatedSets n := by
    refine ⟨by rw [Finset.card_image_of_injective _ hinj, Finset.card_range], ?_⟩
    rw [isSeparated'_one_iff_dist]
    intro p hp q hq hpq
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.1 hq
    exact hsep j k (fun h => hpq (by rw [h]))
  have hdiam : Metric.diam (B : Set Plane) ≤ Real.sqrt (2 * (n : ℝ)) := by
    apply Metric.diam_le_of_forall_dist_le (Real.sqrt_nonneg _)
    intro p hp q hq
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hq
    have hjlt : j < m * m := (Finset.mem_range.1 hj).trans_le hm_sq
    have hklt : k < m * m := (Finset.mem_range.1 hk).trans_le hm_sq
    have hjdiv : j / m ≤ m - 1 := by
      have : j / m < m := Nat.div_lt_of_lt_mul hjlt
      omega
    have hkdiv : k / m ≤ m - 1 := by
      have : k / m < m := Nat.div_lt_of_lt_mul hklt
      omega
    have hjmod : j % m ≤ m - 1 := by
      have : j % m < m := Nat.mod_lt j hm_pos
      omega
    have hkmod : k % m ≤ m - 1 := by
      have : k % m < m := Nat.mod_lt k hm_pos
      omega
    have hMsq : ((m - 1 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) := by
      have h0 : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hsq := mul_self_le_mul_self h0 hm_sub
      simpa [sq, Real.mul_self_sqrt (Nat.cast_nonneg n)] using hsq
    have hsq : dist (pt j) (pt k) ^ 2 ≤ 2 * (n : ℝ) := by
      rw [hdist_sq]
      have h1 : (((j / m : ℕ) : ℝ) - ((k / m : ℕ) : ℝ)) ^ 2 ≤ ((m - 1 : ℕ) : ℝ) ^ 2 := by
        have a1 : ((j / m : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hjdiv
        have a2 : ((k / m : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hkdiv
        have b1 : (0 : ℝ) ≤ ((j / m : ℕ) : ℝ) := Nat.cast_nonneg _
        have b2 : (0 : ℝ) ≤ ((k / m : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      have h2 : (((j % m : ℕ) : ℝ) - ((k % m : ℕ) : ℝ)) ^ 2 ≤ ((m - 1 : ℕ) : ℝ) ^ 2 := by
        have a1 : ((j % m : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hjmod
        have a2 : ((k % m : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast hkmod
        have b1 : (0 : ℝ) ≤ ((j % m : ℕ) : ℝ) := Nat.cast_nonneg _
        have b2 : (0 : ℝ) ≤ ((k % m : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      linarith
    exact Real.le_sqrt_of_sq_le hsq
  exact (minDiam_le_of_mem hBmem).trans hdiam

end Erdos103
