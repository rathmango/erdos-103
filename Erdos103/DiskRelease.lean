module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Bridge
public import Erdos103.Caging
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Infinite Norm-`(3a² + 1)` `A₂`-Disk Release Family & `n = 55` Corollary

Self-contained `sorry`-free formalization of an explicit infinite parametric family of unit-separated
triangular-lattice disks (with no asymptotic threshold `N₀`):

For every integer `a ≥ 1`, define
`X_a := {a2Vec (x, y) | x² + x y + y² ≤ 3 a² + 1} ⊂ A₂` and `n_a := |X_a|`.

Main results:
1. `sq_le_a2DiskCard` & `a2DiskCard_unbounded`: `(a + 1)² ≤ n_a` for all `a : ℕ`, so
   `{n_a : a ≥ 1}` is an explicit unbounded sequence (`n₁ = 19`, `n₂ = 55`, `n₃ = 109`, ...).
2. `diam_a2Disk`: For every `a ≥ 1`, `X_a` is unit-separated with exact diameter
   `diam X_a = 2 * √(3 a² + 1)`, attained by the antipodal pair `± a2Vec (a + 1, a - 1)`.
3. `minDiam_a2DiskCard_le` & `h_eq_top_of_minDiam_a2DiskCard_eq`:
   For every `a ≥ 1`, `minDiam n_a ≤ 2 * √(3 a² + 1)`, giving an infinite family of conditional
   release implications: if `minDiam n_a = 2 * √(3 a² + 1)` then `Erdos103.h n_a = ⊤`. The release
   proof uses the identity `4 (x² + x y + y²) = 3 (x + y)² + (x - y)²` showing that
   `p_a = a2Vec (a, a)` has no diametral partner and admits the closed half-plane escape vector
   `w = p_a`, invoking `Caging.h_eq_top_of_closed_halfplane_escape`.
   (Note on non-vacuity: the equality hypothesis `minDiam n_a = 2 * √(3 a² + 1)` is false at
   `a = 1` (`n₁ = 19`, where the curved hexagonal 12-gon has diameter `csc(π/12) ≈ 3.8637 < 4`)
   and numerically false for `a ≥ 3` (e.g. `D(109)² ≤ 111.41 < 112` at `a = 3`), leaving
   `a = 2` (`n₂ = 55`) as the unique plausibly non-vacuous instance.)
4. Explicit `n = 55` (`a = 2`) instantiation (`a2DiskCard_two`, `minDiam_55_le`,
   `h_55_eq_top_of_minDiam_eq`): `minDiam 55 ≤ 2 * √13`, and `minDiam 55 = 2 * √13 → h 55 = ⊤`.
-/

open scoped Real ENNReal Classical

@[expose] public section

namespace Erdos103

/-- The computable finite set of integer `A₂` coordinates `(x, y)` with norm `x² + xy + y² ≤ 3a² + 1`. -/
def a2DiskCoords (a : ℕ) : Finset (ℤ × ℤ) :=
  let B : ℤ := 2 * (a : ℤ) + 1
  (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B).filter fun p =>
    p.1 * p.1 + p.1 * p.2 + p.2 * p.2 ≤ 3 * (a : ℤ) ^ 2 + 1

/-- The cardinality `n_a = |{p ∈ A₂ | ‖p‖² ≤ 3a² + 1}|` (`n₁ = 19`, `n₂ = 55`, `n₃ = 109`, ...). -/
def a2DiskCard (a : ℕ) : ℕ := (a2DiskCoords a).card

/-- The planar unit-separated `A₂`-lattice disk `X_a = {p ∈ A₂ | ‖p‖² ≤ 3a² + 1}`. -/
noncomputable def a2Disk (a : ℕ) : Finset Plane :=
  (a2DiskCoords a).image a2Vec

theorem a2DiskCard_one : a2DiskCard 1 = 19 := by decide
theorem a2DiskCard_two : a2DiskCard 2 = 55 := by decide
theorem a2DiskCard_three : a2DiskCard 3 = 109 := by decide

/-- Characterization of `a2DiskCoords a`: exact norm cutoff `x² + xy + y² ≤ 3a² + 1`. -/
lemma mem_a2DiskCoords (a : ℕ) (p : ℤ × ℤ) :
    p ∈ a2DiskCoords a ↔ p.1 * p.1 + p.1 * p.2 + p.2 * p.2 ≤ 3 * (a : ℤ) ^ 2 + 1 := by
  simp only [a2DiskCoords, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · exact fun h => h.2
  · intro hle
    refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hle⟩
    · have h3 : 3 * p.1 * p.1 ≤ 12 * (a : ℤ) ^ 2 + 4 := by
        nlinarith [sq_nonneg (p.1 + 2 * p.2)]
      nlinarith
    · have h3 : 3 * p.1 * p.1 ≤ 12 * (a : ℤ) ^ 2 + 4 := by
        nlinarith [sq_nonneg (p.1 + 2 * p.2)]
      nlinarith
    · have h3 : 3 * p.2 * p.2 ≤ 12 * (a : ℤ) ^ 2 + 4 := by
        nlinarith [sq_nonneg (2 * p.1 + p.2)]
      nlinarith
    · have h3 : 3 * p.2 * p.2 ≤ 12 * (a : ℤ) ^ 2 + 4 := by
        nlinarith [sq_nonneg (2 * p.1 + p.2)]
      nlinarith

lemma a2Disk_card (a : ℕ) : (a2Disk a).card = a2DiskCard a :=
  Finset.card_image_of_injective _ a2Vec_injective

/-- Quadratic lower bound `(a + 1)² ≤ a2DiskCard a` from the sub-box `[0, a] × [0, a]`. -/
theorem sq_le_a2DiskCard (a : ℕ) : (a + 1) ^ 2 ≤ a2DiskCard a := by
  set box : Finset (ℤ × ℤ) := Finset.Icc (0 : ℤ) (a : ℤ) ×ˢ Finset.Icc (0 : ℤ) (a : ℤ)
  have hsub : box ⊆ a2DiskCoords a := by
    intro p hp
    rw [mem_a2DiskCoords]
    have h1 := Finset.mem_product.1 hp
    have hx := Finset.mem_Icc.1 h1.1
    have hy := Finset.mem_Icc.1 h1.2
    nlinarith
  have hcard : box.card = (a + 1) ^ 2 := by
    rw [Finset.card_product, Int.card_Icc, sq]
    have hnat : ((a : ℤ) + 1 - 0).toNat = a + 1 := by omega
    rw [hnat]
  calc (a + 1) ^ 2 = box.card := hcard.symm
    _ ≤ (a2DiskCoords a).card := Finset.card_le_card hsub

/-- The sequence `n_a = a2DiskCard a` (`a ≥ 1`) is unbounded. -/
theorem a2DiskCard_unbounded (N : ℕ) : ∃ a : ℕ, 1 ≤ a ∧ N ≤ a2DiskCard a := by
  refine ⟨max 1 N, le_max_left _ _, ?_⟩
  have h1 : N ≤ max 1 N := le_max_right _ _
  have h2 : max 1 N ≤ (max 1 N + 1) ^ 2 := by nlinarith
  exact h1.trans (h2.trans (sq_le_a2DiskCard (max 1 N)))

private lemma norm_sq_a2Vec_eq (p : ℤ × ℤ) :
    ‖a2Vec p‖ ^ 2 = ((p.1 * p.1 + p.1 * p.2 + p.2 * p.2 : ℤ) : ℝ) := by
  have h0 : a2Vec (0, 0) = (0 : Plane) := by
    ext i; fin_cases i <;> simp [a2Vec]
  have h := dist_a2Vec_sq p (0, 0)
  rw [h0, dist_zero_right] at h
  rw [h]
  simp only [sub_zero, EisensteinInt.natNorm, EisensteinInt.normSq]
  have hnn : (0 : ℤ) ≤ p.1 * p.1 + p.1 * p.2 + p.2 * p.2 := by
    nlinarith [sq_nonneg (2 * p.1 + p.2), sq_nonneg p.2]
  have hto : ((p.1 * p.1 + p.1 * p.2 + p.2 * p.2).toNat : ℤ) =
      p.1 * p.1 + p.1 * p.2 + p.2 * p.2 := Int.toNat_of_nonneg hnn
  exact_mod_cast hto

/-- Every `a2Disk a` is a unit-separated planar point set. -/
theorem isSeparated'_a2Disk (a : ℕ) : IsSeparated' 1 (a2Disk a : Set Plane) := by
  rw [isSeparated'_one_iff_dist]
  intro u hu v hv huv
  rcases Finset.mem_image.1 (Finset.mem_coe.1 hu) with ⟨p, _, rfl⟩
  rcases Finset.mem_image.1 (Finset.mem_coe.1 hv) with ⟨q, _, rfl⟩
  have hpq : p ≠ q := fun h => huv (congrArg a2Vec h)
  have hsq : dist (a2Vec p) (a2Vec q) ^ 2 = (EisensteinInt.natNorm ⟨p.1 - q.1, p.2 - q.2⟩ : ℝ) :=
    dist_a2Vec_sq p q
  have hpos : 1 ≤ EisensteinInt.natNorm ⟨p.1 - q.1, p.2 - q.2⟩ := by
    set dx : ℤ := p.1 - q.1
    set dy : ℤ := p.2 - q.2
    have hns : (1 : ℤ) ≤ dx * dx + dx * dy + dy * dy := by
      by_contra hlt
      push Not at hlt
      have h4 : 3 * dx * dx + (dx + 2 * dy) ^ 2 ≤ 0 := by linarith
      have hdx0 : dx = 0 := by nlinarith [sq_nonneg (dx + 2 * dy)]
      have hdy0 : dy = 0 := by nlinarith
      apply hpq
      ext <;> dsimp [dx, dy] at hdx0 hdy0 <;> omega
    have hns_eq : EisensteinInt.normSq ⟨dx, dy⟩ = dx * dx + dx * dy + dy * dy := rfl
    change 1 ≤ (EisensteinInt.normSq ⟨dx, dy⟩).toNat
    omega
  have hge1 : (1 : ℝ) ≤ dist (a2Vec p) (a2Vec q) ^ 2 := by
    rw [hsq]; exact_mod_cast hpos
  nlinarith only [hge1, dist_nonneg (x := a2Vec p) (y := a2Vec q)]

lemma a2Disk_mem_separatedSets (a : ℕ) : a2Disk a ∈ separatedSets (a2DiskCard a) :=
  ⟨a2Disk_card a, isSeparated'_a2Disk a⟩

/-- Exact Euclidean diameter `diam (a2Disk a) = 2 * √(3 a² + 1)` for every `a ≥ 1`. -/
theorem diam_a2Disk (a : ℕ) (ha : 1 ≤ a) :
    Metric.diam (a2Disk a : Set Plane) = 2 * Real.sqrt (3 * (a : ℝ) ^ 2 + 1) := by
  set R : ℝ := Real.sqrt (3 * (a : ℝ) ^ 2 + 1)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = 3 * (a : ℝ) ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hnorm_le : ∀ u ∈ a2Disk a, ‖u‖ ≤ R := by
    intro u hu
    rcases Finset.mem_image.1 hu with ⟨p, hp, rfl⟩
    have hle : p.1 * p.1 + p.1 * p.2 + p.2 * p.2 ≤ 3 * (a : ℤ) ^ 2 + 1 :=
      (mem_a2DiskCoords a p).1 hp
    have hleR : ((p.1 * p.1 + p.1 * p.2 + p.2 * p.2 : ℤ) : ℝ) ≤ 3 * (a : ℝ) ^ 2 + 1 := by
      exact_mod_cast hle
    have hsq : ‖a2Vec p‖ ^ 2 ≤ R ^ 2 := by rw [norm_sq_a2Vec_eq, hR_sq]; exact hleR
    nlinarith only [hsq, norm_nonneg (a2Vec p), hR_nn]
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (by positivity) fun u hu v hv => ?_
    have hu' := hnorm_le u (Finset.mem_coe.1 hu)
    have hv' := hnorm_le v (Finset.mem_coe.1 hv)
    calc dist u v = ‖u - v‖ := dist_eq_norm u v
      _ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
      _ ≤ 2 * R := by linarith
  · set pPos : ℤ × ℤ := ((a : ℤ) + 1, (a : ℤ) - 1)
    set pNeg : ℤ × ℤ := (-((a : ℤ) + 1), -((a : ℤ) - 1))
    have hpPos_mem : pPos ∈ a2DiskCoords a := by
      rw [mem_a2DiskCoords]; dsimp [pPos]; ring_nf; omega
    have hpNeg_mem : pNeg ∈ a2DiskCoords a := by
      rw [mem_a2DiskCoords]; dsimp [pNeg]; ring_nf; omega
    have huPos_mem : a2Vec pPos ∈ a2Disk a := Finset.mem_image_of_mem a2Vec hpPos_mem
    have huNeg_mem : a2Vec pNeg ∈ a2Disk a := Finset.mem_image_of_mem a2Vec hpNeg_mem
    have hdiff : a2Vec pPos - a2Vec pNeg = (2 : ℝ) • a2Vec pPos := by
      ext i; fin_cases i <;> simp [a2Vec, pPos, pNeg] <;> ring
    have hnormPos : ‖a2Vec pPos‖ = R := by
      have hsq : ‖a2Vec pPos‖ ^ 2 = R ^ 2 := by
        rw [norm_sq_a2Vec_eq, hR_sq]
        have hint : pPos.1 * pPos.1 + pPos.1 * pPos.2 + pPos.2 * pPos.2 = 3 * (a : ℤ) ^ 2 + 1 := by
          dsimp [pPos]; ring
        rw [hint]; push_cast; ring
      nlinarith only [hsq, norm_nonneg (a2Vec pPos), hR_nn]
    have hdist_eq : dist (a2Vec pPos) (a2Vec pNeg) = 2 * R := by
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        hnormPos]
    have hle := Metric.dist_le_diam_of_mem (a2Disk a).finite_toSet.isBounded
      (Finset.mem_coe.2 huPos_mem) (Finset.mem_coe.2 huNeg_mem)
    linarith

/-- Unconditional diameter upper bound `minDiam n_a ≤ 2 * √(3a² + 1)` for every `a ≥ 1`. -/
theorem minDiam_a2DiskCard_le (a : ℕ) (ha : 1 ≤ a) :
    minDiam (a2DiskCard a) ≤ 2 * Real.sqrt (3 * (a : ℝ) ^ 2 + 1) := by
  rw [← diam_a2Disk a ha]
  exact minDiam_le_of_mem (a2Disk_mem_separatedSets a)

/-- Elementary quadratic bound: any `(x, y) ∈ ℤ²` with `x² + xy + y² ≤ 3a² + 1` (`a ≥ 1`) satisfies
`x + y ≤ 2a` (from `3(x+y)² + (x-y)² = 4(x²+xy+y²) ≤ 12a² + 4`, since `3(2a+1)² = 12a² + 12a + 3 > 12a² + 4` for `a ≥ 1`). -/
private lemma add_le_two_mul_of_norm_le {a : ℕ} (ha : 1 ≤ a) {x y : ℤ}
    (hle : x * x + x * y + y * y ≤ 3 * (a : ℤ) ^ 2 + 1) :
    x + y ≤ 2 * (a : ℤ) := by
  by_contra hgt
  push Not at hgt
  have hid : 4 * (x * x + x * y + y * y) = 3 * (x + y) ^ 2 + (x - y) ^ 2 := by ring
  have haZ : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
  have hs : 2 * (a : ℤ) + 1 ≤ x + y := by omega
  nlinarith [sq_nonneg (x - y)]

private lemma inner_a2Vec_diag_sub (a : ℕ) (p : ℤ × ℤ) :
    inner ℝ (a2Vec ((a : ℤ), (a : ℤ)) - a2Vec p) (a2Vec ((a : ℤ), (a : ℤ))) =
      (3 / 2 : ℝ) * (a : ℝ) * (2 * (a : ℝ) - (p.1 : ℝ) - (p.2 : ℝ)) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, a2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial,
    Int.cast_natCast]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ((a : ℝ) * (Real.sqrt 3 / 2)) * ((a : ℝ) * (Real.sqrt 3 / 2) - (p.2 : ℝ) * (Real.sqrt 3 / 2)) =
      ((a : ℝ) - (p.2 : ℝ)) * (a : ℝ) * (Real.sqrt 3 ^ 2 / 4) := by ring
  rw [hsq, h3]
  ring

/-- **Infinite Conditional Norm-`(3a² + 1)` `A₂`-Disk Release Family (`∀ a ≥ 1`):**
For every integer `a ≥ 1`, if the `n_a`-point triangular-lattice disk `X_a` attains the minimum
diameter (`minDiam n_a = 2 * √(3 a² + 1)`), then `Erdos103.h n_a = ⊤`.
Proof: the point `p_a = a2Vec (a, a) ∈ X_a` has `‖p_a‖ = √(3 a²) < √(3 a² + 1)` (hence no
diametral partner in `X_a`) and satisfies `0 ≤ ⟪p_a - q, p_a⟫` for every `q ∈ X_a` via
`add_le_two_mul_of_norm_le`, triggering `Caging.h_eq_top_of_closed_halfplane_escape`.
(Only `a = 2`, i.e. `n = 55`, is plausibly non-vacuous; `a = 1` and `a ≥ 3` have strictly smaller
known unit-separated packings.) -/
theorem h_eq_top_of_minDiam_a2DiskCard_eq (a : ℕ) (ha : 1 ≤ a)
    (hopt : minDiam (a2DiskCard a) = 2 * Real.sqrt (3 * (a : ℝ) ^ 2 + 1)) :
    h (a2DiskCard a) = ⊤ := by
  have hn2 : 2 ≤ a2DiskCard a := by
    have hsq := sq_le_a2DiskCard a
    have : 4 ≤ (a + 1) ^ 2 := by nlinarith
    omega
  have hmin : IsMinimiser (a2DiskCard a) (a2Disk a) :=
    ⟨a2Disk_mem_separatedSets a, fun B hB =>
      ((diam_a2Disk a ha).trans hopt.symm).le.trans (minDiam_le_of_mem hB)⟩
  set pₐ : Plane := a2Vec ((a : ℤ), (a : ℤ))
  have hpₐ_coords : ((a : ℤ), (a : ℤ)) ∈ a2DiskCoords a := by
    rw [mem_a2DiskCoords]; ring_nf; omega
  have hpₐ_mem : pₐ ∈ a2Disk a := Finset.mem_image_of_mem a2Vec hpₐ_coords
  have hpₐ_ne : pₐ ≠ 0 := by
    intro h0
    have hsq := norm_sq_a2Vec_eq ((a : ℤ), (a : ℤ))
    rw [show a2Vec ((a : ℤ), (a : ℤ)) = 0 from h0, norm_zero, zero_pow (by decide)] at hsq
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    push_cast at hsq
    nlinarith
  have hnodiam : ∀ q ∈ a2Disk a, dist pₐ q < Metric.diam (a2Disk a : Set Plane) := by
    intro q hq
    rw [diam_a2Disk a ha]
    have hp_norm : ‖pₐ‖ = Real.sqrt (3 * (a : ℝ) ^ 2) := by
      have hsq : ‖pₐ‖ ^ 2 = Real.sqrt (3 * (a : ℝ) ^ 2) ^ 2 := by
        rw [norm_sq_a2Vec_eq, Real.sq_sqrt (by positivity)]
        push_cast; ring
      nlinarith only [hsq, norm_nonneg pₐ, Real.sqrt_nonneg (3 * (a : ℝ) ^ 2)]
    have hq_norm : ‖q‖ ≤ Real.sqrt (3 * (a : ℝ) ^ 2 + 1) := by
      rcases Finset.mem_image.1 hq with ⟨r, hr, rfl⟩
      have hle : r.1 * r.1 + r.1 * r.2 + r.2 * r.2 ≤ 3 * (a : ℤ) ^ 2 + 1 :=
        (mem_a2DiskCoords a r).1 hr
      have hleR : ((r.1 * r.1 + r.1 * r.2 + r.2 * r.2 : ℤ) : ℝ) ≤ 3 * (a : ℝ) ^ 2 + 1 := by
        exact_mod_cast hle
      have hsq : ‖a2Vec r‖ ^ 2 ≤ Real.sqrt (3 * (a : ℝ) ^ 2 + 1) ^ 2 := by
        rw [norm_sq_a2Vec_eq, Real.sq_sqrt (by positivity)]; exact hleR
      nlinarith only [hsq, norm_nonneg (a2Vec r), Real.sqrt_nonneg (3 * (a : ℝ) ^ 2 + 1)]
    have hlt : Real.sqrt (3 * (a : ℝ) ^ 2) < Real.sqrt (3 * (a : ℝ) ^ 2 + 1) :=
      Real.sqrt_lt_sqrt (by positivity) (by linarith)
    calc dist pₐ q = ‖pₐ - q‖ := dist_eq_norm pₐ q
      _ ≤ ‖pₐ‖ + ‖q‖ := norm_sub_le pₐ q
      _ < 2 * Real.sqrt (3 * (a : ℝ) ^ 2 + 1) := by linarith
  have hesc : ∀ q ∈ unitNeighbors (a2Disk a) pₐ, (0 : ℝ) ≤ inner ℝ (pₐ - q) pₐ := by
    intro q hq
    have hq_mem : q ∈ a2Disk a := (mem_unitNeighbors.1 hq).1
    rcases Finset.mem_image.1 hq_mem with ⟨r, hr, rfl⟩
    have hsum_le : r.1 + r.2 ≤ 2 * (a : ℤ) :=
      add_le_two_mul_of_norm_le ha ((mem_a2DiskCoords a r).1 hr)
    have hsum_R : (r.1 : ℝ) + (r.2 : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hsum_le
    rw [inner_a2Vec_diag_sub]
    have ha_nn : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    nlinarith only [hsum_R, ha_nn]
  exact h_eq_top_of_closed_halfplane_escape hn2 hmin hpₐ_mem hnodiam hpₐ_ne hesc

/-! ### Explicit `n = 55` (`a = 2`) Instantiation (`D = 2 √13`) -/

/-- Unconditional diameter upper bound `minDiam 55 ≤ 2 * √13` via the pure `A₂` disk `a2Disk 2`. -/
theorem minDiam_55_le : minDiam 55 ≤ 2 * Real.sqrt 13 := by
  have h := minDiam_a2DiskCard_le 2 (by decide)
  rw [a2DiskCard_two] at h
  have h13 : (3 * ((2 : ℕ) : ℝ) ^ 2 + 1 : ℝ) = 13 := by norm_num
  rwa [h13] at h

/-- Conditional continuum multiplicity at `n = 55`: if `minDiam 55 = 2 * √13` (attained by the
pure `A₂` disk `D_{√13} ∩ A₂`), then `Erdos103.h 55 = ⊤`. -/
theorem h_55_eq_top_of_minDiam_eq (hopt : minDiam 55 = 2 * Real.sqrt 13) : h 55 = ⊤ := by
  have h13 : (3 * ((2 : ℕ) : ℝ) ^ 2 + 1 : ℝ) = 13 := by norm_num
  have hopt' : minDiam (a2DiskCard 2) = 2 * Real.sqrt (3 * ((2 : ℕ) : ℝ) ^ 2 + 1) := by
    rw [a2DiskCard_two, h13]; exact hopt
  have hres := h_eq_top_of_minDiam_a2DiskCard_eq 2 (by decide) hopt'
  rwa [a2DiskCard_two] at hres

end Erdos103
