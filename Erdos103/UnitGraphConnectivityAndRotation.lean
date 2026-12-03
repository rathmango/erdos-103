module

public import Erdos103.Defs
public import Erdos103.SmallN
public import Erdos103.BezdekFodor8
public import Erdos103.Eleven
public import Erdos103.HullDefectScaling
public import Erdos103.Tensegrity
public import Erdos103.UnifiedCaging
public import Erdos103.UnitContactAndDegreeBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Erdős Problem 103 — Unit-Graph Connectivity, Cayley Rotation Release, & Continuous Chord Crossing

This module (Cycle 22 Track 1B) is strictly `sorry`-free and establishes four foundational tools
for rigid diameter minimisers under `h n < ⊤`:

1. **Single-Pair Distance Release (`h_eq_top_of_pair_dist_injOn`):**
   Any continuous/parametric family of `n`-minimisers `B t` (`t ∈ (0, δ)`) on which a tracked pair
   `(p t, q t)` takes injective distances forces `Erdos103.h n = ⊤` (bypassing `sqSum` when
   individual pairwise distances change with opposing signs).
2. **Algebraic Cayley `SO(2)` Rotation Release (`cayleyRot`, `h_eq_top_of_cayley_rotation_release`):**
   Rotating a subset `S ⊆ A` rigidly around any hinge center `c : Plane` via the rational
   Cayley rotation `R_t` (`‖R_t u‖ = ‖u‖`) satisfies the exact identity
   `‖R_t u - w‖² - ‖u - w‖² = (4 t / (1 + t²)) (det2 w u + t ⟪u, w⟫)`, releasing `h n = ⊤`
   whenever every cross strut has `det2 (q - c) (p - c) > 0` (or `= 0 ∧ ⟪p - c, q - c⟫ ≥ 0`),
   every cross cable has `det2 (q - c) (p - c) < 0` (or `= 0 ∧ ⟪p - c, q - c⟫ ≤ 0`), and
   `S` and `A \ S` each contain a point distinct from `c`.
3. **Zero-Topology Continuous Chord-Crossing Theorem
   (`not_disjoint_continuous_paths_alternating_on_cyclicPoly`; self-contained algebraic proof of
   the classical planar Jordan / alternating-chord crossing property):**
   Two `ContinuousOn` paths on `[0, 1]` joining alternating extreme vertices `(p₁, p₂)` and
   `(q₁, q₂)` of a `CyclicPoly` inside the convex hulls of `A \ {q₁, q₂}` and `A \ {p₁, p₂}`
   must intersect — proved completely algebraically by an `N × N` Heine–Cantor grid telescope
   of `arctan (det2 u v / ⟪u, v⟫)` with strict Hahn–Banach boundary normals.
4. **Universal Unit-Graph Connectivity Under `h n < ⊤`
   (`h_eq_top_of_not_isUnitGraphConnected`, `isConnected_unitGraph_of_h_lt_top`):**
   For every `n : ℕ` (including `n = 0, 1, 2`), every `n`-minimiser `A` with `h n < ⊤` has a
   connected unit-distance graph `UnitAdj A`.
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

open BezdekFodor8

/-! ### 0. Basic Definitions & Planar Helpers -/

/-- Unit-distance adjacency relation inside a finite planar point set `A`. -/
def UnitAdj (A : Finset Plane) (p q : Plane) : Prop :=
  p ∈ A ∧ q ∈ A ∧ dist p q = 1

/-- Connectedness of the unit-distance graph `(A, UnitAdj A)`. -/
def IsUnitGraphConnected (A : Finset Plane) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, Relation.ReflTransGen (UnitAdj A) p q

/-- Rational Cayley parameterization of `SO(2)` acting on `Plane = ℝ²`:
`cayleyRot t u` rotates `u` counterclockwise by `2 arctan t` with exact norm preservation. -/
noncomputable def cayleyRot (t : ℝ) (u : Plane) : Plane :=
  !₂[((1 - t ^ 2) * u 0 - 2 * t * u 1) / (1 + t ^ 2),
     (2 * t * u 0 + (1 - t ^ 2) * u 1) / (1 + t ^ 2)]

private def perp2UG (v : Plane) : Plane := !₂[-v 1, v 0]

private lemma plane_ext_ug {x y : Plane} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma dist_sq_plane_ug (x y : Plane) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private lemma norm_sq_plane_ug (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  have h := dist_sq_plane_ug x 0
  simpa [dist_zero_right] using h

private lemma inner_plane_ug (x y : Plane) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma inner_perp2UG_right (x d : Plane) :
    inner ℝ x (perp2UG d) = det2 d x := by
  rw [inner_plane_ug]
  simp only [perp2UG, det2, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma det2_perp_identity (n u v : Plane) :
    det2 n u * det2 n v + inner ℝ n u * inner ℝ n v = ‖n‖ ^ 2 * inner ℝ u v := by
  rw [inner_plane_ug, inner_plane_ug, inner_plane_ug, norm_sq_plane_ug]
  simp only [det2]
  ring

private lemma det2_cross_identity (n u v : Plane) :
    det2 n v * inner ℝ n u - det2 n u * inner ℝ n v = ‖n‖ ^ 2 * det2 u v := by
  rw [inner_plane_ug, inner_plane_ug, norm_sq_plane_ug]
  simp only [det2]
  ring

private lemma unitAdj_symm {A : Finset Plane} {p q : Plane}
    (h : UnitAdj A p q) : UnitAdj A q p :=
  ⟨h.2.1, h.1, by rw [dist_comm]; exact h.2.2⟩

private lemma reflTransGen_unitAdj_symm {A : Finset Plane} {p q : Plane}
    (h : Relation.ReflTransGen (UnitAdj A) p q) : Relation.ReflTransGen (UnitAdj A) q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih => exact Relation.ReflTransGen.head (unitAdj_symm hab) ih

/-! ### 1. Single-Pair Distance Release (`h_eq_top_of_pair_dist_injOn`) -/

private lemma congruent_refl_ug (A : Finset Plane) : Congruent A A :=
  ⟨IsometryEquiv.refl Plane, Set.image_id _⟩

/-- **Single-Pair Distance Release (`h_eq_top_of_pair_dist_injOn`):**
If a family `B t` (`t ∈ (0, δ)`) of `n`-minimisers tracks points `p t, q t ∈ B t` whose pairwise
distance `dist (p t) (q t)` is injective on `(0, δ)`, then `Erdos103.h n = ⊤`. -/
theorem h_eq_top_of_pair_dist_injOn {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (B : ℝ → Finset Plane)
    (hmin : ∀ t ∈ Set.Ioo (0 : ℝ) δ, IsMinimiser n (B t))
    (p q : ℝ → Plane)
    (hp : ∀ t ∈ Set.Ioo (0 : ℝ) δ, p t ∈ B t)
    (hq : ∀ t ∈ Set.Ioo (0 : ℝ) δ, q t ∈ B t)
    (hinj : Set.InjOn (fun t => dist (p t) (q t)) (Set.Ioo (0 : ℝ) δ)) :
    h n = ⊤ := by
  have hbuild : ∀ k : ℕ, ∃ S : Finset (Finset Plane),
      S.card = k ∧ (∀ A ∈ S, IsMinimiser n A) ∧
      (∀ A ∈ S, ∀ C ∈ S, A ≠ C → ¬ Congruent A C) := by
    intro k
    induction k with
    | zero => exact ⟨∅, rfl, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨S, hScard, hSmin, hSinc⟩ := ih
      let distPool : Finset ℝ :=
        S.biUnion (fun A => (A ×ˢ A).image (fun xy => dist xy.1 xy.2))
      have hinf_img : ((fun t => dist (p t) (q t)) '' Set.Ioo (0 : ℝ) δ).Infinite :=
        (Set.Ioo_infinite hδ).image hinj
      have hdiff_ne : (((fun t => dist (p t) (q t)) '' Set.Ioo (0 : ℝ) δ) \
          (distPool : Set ℝ)).Nonempty :=
        (hinf_img.sdiff distPool.finite_toSet).nonempty
      obtain ⟨d, ⟨t, ht, hdt⟩, hd_not⟩ := hdiff_ne
      have hnot_cong : ∀ A ∈ S, ¬ Congruent (B t) A := by
        intro A hA ⟨φ, hφ⟩
        have hpt_img : φ (p t) ∈ (A : Set Plane) := by
          rw [← hφ]; exact ⟨p t, hp t ht, rfl⟩
        have hqt_img : φ (q t) ∈ (A : Set Plane) := by
          rw [← hφ]; exact ⟨q t, hq t ht, rfl⟩
        have hd_mem : d ∈ distPool := by
          refine Finset.mem_biUnion.2 ⟨A, hA, Finset.mem_image.2
            ⟨(φ (p t), φ (q t)), Finset.mem_product.2 ⟨hpt_img, hqt_img⟩, ?_⟩⟩
          rw [φ.dist_eq]; exact hdt
        exact hd_not hd_mem
      have hBt_not : B t ∉ S := fun hmem => hnot_cong (B t) hmem (congruent_refl_ug (B t))
      refine ⟨insert (B t) S, by rw [Finset.card_insert_of_notMem hBt_not, hScard], ?_, ?_⟩
      · intro A hA
        rcases Finset.mem_insert.1 hA with rfl | hAS
        · exact hmin t ht
        · exact hSmin A hAS
      · intro A hA C hC hne
        rcases Finset.mem_insert.1 hA with rfl | hAS <;>
        rcases Finset.mem_insert.1 hC with rfl | hCS
        · exact absurd rfl hne
        · exact hnot_cong C hCS
        · intro hcong
          rcases hcong with ⟨φ, hφ⟩
          have hrev : Congruent (B t) A := ⟨φ.symm, by
            rw [← hφ, Set.image_image]; simp⟩
          exact hnot_cong A hAS hrev
        · exact hSinc A hAS C hCS hne
  by_contra hne_top
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 hne_top
  obtain ⟨S, hScard, hSmin, hSinc⟩ := hbuild (m + 1)
  have hle : ((m + 1 : ℕ) : ℕ∞) ≤ h n := by
    rw [← hScard]
    exact le_iSup₂_of_le S ⟨hSmin, hSinc⟩ le_rfl
  rw [← hm] at hle
  have hle_nat : m + 1 ≤ m := by exact_mod_cast hle
  omega

/-! ### 2. Algebraic Cayley `SO(2)` Rotation Release (`h_eq_top_of_cayley_rotation_release`) -/

private lemma cayleyRot_dist_eq (t : ℝ) (u v : Plane) :
    dist (cayleyRot t u) (cayleyRot t v) = dist u v := by
  have hden : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  have hsq : dist (cayleyRot t u) (cayleyRot t v) ^ 2 = dist u v ^ 2 := by
    rw [dist_sq_plane_ug, dist_sq_plane_ug]
    simp only [cayleyRot, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hden]
    ring
  nlinarith only [hsq, dist_nonneg (x := cayleyRot t u) (y := cayleyRot t v),
    dist_nonneg (x := u) (y := v)]

private lemma cayleyRot_dist_sq_sub (t : ℝ) (u w : Plane) :
    dist (cayleyRot t u) w ^ 2 - dist u w ^ 2 =
      (4 * t / (1 + t ^ 2)) * (det2 w u + t * inner ℝ u w) := by
  have hden : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  rw [dist_sq_plane_ug, dist_sq_plane_ug, inner_plane_ug]
  simp only [cayleyRot, det2, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hden]
  ring

private lemma cayleyRot_dist_sq_diff (s t : ℝ) (u w : Plane) :
    dist (cayleyRot t u) w ^ 2 - dist (cayleyRot s u) w ^ 2 =
      4 * (t - s) * (det2 w u * (1 - s * t) + inner ℝ u w * (s + t)) /
        ((1 + s ^ 2) * (1 + t ^ 2)) := by
  have hs : (1 : ℝ) + s ^ 2 ≠ 0 := by positivity
  have ht : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  have h1 := cayleyRot_dist_sq_sub t u w
  have h2 := cayleyRot_dist_sq_sub s u w
  have hdiff : dist (cayleyRot t u) w ^ 2 - dist (cayleyRot s u) w ^ 2 =
      (4 * t / (1 + t ^ 2)) * (det2 w u + t * inner ℝ u w) -
      (4 * s / (1 + s ^ 2)) * (det2 w u + s * inner ℝ u w) := by linarith
  rw [hdiff]
  field_simp [hs, ht]
  ring

private lemma det2_sq_add_inner_sq (u w : Plane) :
    det2 w u ^ 2 + inner ℝ u w ^ 2 = ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [inner_plane_ug, norm_sq_plane_ug, norm_sq_plane_ug]
  simp only [det2]
  ring

/-- **Cayley `SO(2)` Rotation Release (`h_eq_top_of_cayley_rotation_release`):**
Given an `n`-minimiser `A`, a subset `S ⊆ A`, and a hinge center `c : Plane`, if:
- `S` contains a point `p₀ ≠ c` and `A \ S` contains a point `q₀ ≠ c`;
- every cross unit strut `(p, q) ∈ S × (A \ S)` satisfies
  `0 < det2 (q - c) (p - c) ∨ (det2 (q - c) (p - c) = 0 ∧ 0 ≤ inner ℝ (p - c) (q - c))`;
- every cross diametral cable `(p, q) ∈ S × (A \ S)` satisfies
  `det2 (q - c) (p - c) < 0 ∨ (det2 (q - c) (p - c) = 0 ∧ inner ℝ (p - c) (q - c) ≤ 0)`,
then rigid Cayley rotation of `S` around `c` yields a continuous family of non-congruent
`n`-minimisers, forcing `Erdos103.h n = ⊤`. -/
theorem h_eq_top_of_cayley_rotation_release {n : ℕ} {A S : Finset Plane}
    (hA : IsMinimiser n A) (hSA : S ⊆ A) (c : Plane)
    (hp₀_ex : ∃ p₀ ∈ S, p₀ ≠ c)
    (hq₀_ex : ∃ q₀ ∈ A, q₀ ∉ S ∧ q₀ ≠ c)
    (hstrut : ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = 1 →
      0 < det2 (q - c) (p - c) ∨
        (det2 (q - c) (p - c) = 0 ∧ 0 ≤ inner ℝ (p - c) (q - c)))
    (hcable : ∀ p ∈ S, ∀ q ∈ A, q ∉ S → dist p q = Metric.diam (A : Set Plane) →
      det2 (q - c) (p - c) < 0 ∨
        (det2 (q - c) (p - c) = 0 ∧ inner ℝ (p - c) (q - c) ≤ 0)) :
    h n = ⊤ := by
  obtain ⟨p₀, hp₀S, hp₀c⟩ := hp₀_ex
  obtain ⟨q₀, hq₀A, hq₀S, hq₀c⟩ := hq₀_ex
  set D : ℝ := Metric.diam (A : Set Plane)
  have hD_eq : D = minDiam n := hA.diam_eq
  have hAsep := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
  have hD_nn : 0 ≤ D := Metric.diam_nonneg
  let φ : ℝ → Plane → Plane := fun t x => if x ∈ S then c + cayleyRot t (x - c) else x
  -- Step 1: injectivity interval `(0, δ_inj)` for `t ↦ dist (φ t p₀) (φ t q₀)`.
  set u₀ : Plane := p₀ - c
  set w₀ : Plane := q₀ - c
  set A₀ : ℝ := det2 w₀ u₀
  set B₀ : ℝ := inner ℝ u₀ w₀
  have hAB_pos : 0 < A₀ ^ 2 + B₀ ^ 2 := by
    rw [det2_sq_add_inner_sq]
    have hu : 0 < ‖u₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hp₀c)
    have hw : 0 < ‖w₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hq₀c)
    positivity
  have hδ_inj_ex : ∃ δ_inj : ℝ, 0 < δ_inj ∧
      Set.InjOn (fun t => dist (φ t p₀) (φ t q₀)) (Set.Ioo (0 : ℝ) δ_inj) := by
    by_cases hA0 : A₀ = 0
    · refine ⟨1, zero_lt_one, fun s hs t ht heq => ?_⟩
      dsimp only at heq
      have hB0 : B₀ ≠ 0 := fun hB => by rw [hA0, hB] at hAB_pos; norm_num at hAB_pos
      have hsq : dist (cayleyRot t u₀) w₀ ^ 2 - dist (cayleyRot s u₀) w₀ ^ 2 = 0 := by
        have hφs : dist (φ s p₀) (φ s q₀) = dist (cayleyRot s u₀) w₀ := by
          simp only [φ, hp₀S, hq₀S, ↓reduceIte]
          rw [show q₀ = c + w₀ by dsimp [w₀]; abel, dist_add_left]
        have hφt : dist (φ t p₀) (φ t q₀) = dist (cayleyRot t u₀) w₀ := by
          simp only [φ, hp₀S, hq₀S, ↓reduceIte]
          rw [show q₀ = c + w₀ by dsimp [w₀]; abel, dist_add_left]
        rw [← hφs, ← hφt, heq, sub_self]
      rw [cayleyRot_dist_sq_diff] at hsq
      change 4 * (t - s) * (A₀ * (1 - s * t) + B₀ * (s + t)) / ((1 + s ^ 2) * (1 + t ^ 2)) = 0 at hsq
      rw [hA0, zero_mul, zero_add] at hsq
      have hden_ne : (1 + s ^ 2) * (1 + t ^ 2) ≠ 0 := by positivity
      have hnum : 4 * (t - s) * (B₀ * (s + t)) = 0 := (div_eq_zero_iff.1 hsq).resolve_right hden_ne
      have hst_pos : 0 < s + t := add_pos hs.1 ht.1
      have hts : t - s = 0 := by
        rcases mul_eq_zero.1 hnum with h4 | hBst
        · exact (mul_eq_zero.1 h4).resolve_left (by norm_num)
        · exfalso; rcases mul_eq_zero.1 hBst with hB | hst
          · exact hB0 hB
          · linarith
      linarith
    · set δ_inj : ℝ := min (1 / 2) (|A₀| / (4 * (|B₀| + 1)))
      have hδ_pos : 0 < δ_inj := lt_min (by norm_num) (div_pos (abs_pos.2 hA0) (by positivity))
      refine ⟨δ_inj, hδ_pos, fun s hs t ht heq => ?_⟩
      dsimp only at heq
      have hsq : dist (cayleyRot t u₀) w₀ ^ 2 - dist (cayleyRot s u₀) w₀ ^ 2 = 0 := by
        have hφs : dist (φ s p₀) (φ s q₀) = dist (cayleyRot s u₀) w₀ := by
          simp only [φ, hp₀S, hq₀S, ↓reduceIte]
          rw [show q₀ = c + w₀ by dsimp [w₀]; abel, dist_add_left]
        have hφt : dist (φ t p₀) (φ t q₀) = dist (cayleyRot t u₀) w₀ := by
          simp only [φ, hp₀S, hq₀S, ↓reduceIte]
          rw [show q₀ = c + w₀ by dsimp [w₀]; abel, dist_add_left]
        rw [← hφs, ← hφt, heq, sub_self]
      rw [cayleyRot_dist_sq_diff] at hsq
      have hden_ne : (1 + s ^ 2) * (1 + t ^ 2) ≠ 0 := by positivity
      have hnum : 4 * (t - s) * (A₀ * (1 - s * t) + B₀ * (s + t)) = 0 :=
        (div_eq_zero_iff.1 hsq).resolve_right hden_ne
      have hs_half : s < 1 / 2 := hs.2.trans_le (min_le_left _ _)
      have ht_half : t < 1 / 2 := ht.2.trans_le (min_le_left _ _)
      have hst_lt : s * t < 1 / 4 := by nlinarith only [hs.1, ht.1, hs_half, ht_half]
      have h1st_gt : 3 / 4 < 1 - s * t := by linarith
      have hsum_le : s + t < |A₀| / (2 * (|B₀| + 1)) := by
        have hs' : s < |A₀| / (4 * (|B₀| + 1)) := hs.2.trans_le (min_le_right _ _)
        have ht' : t < |A₀| / (4 * (|B₀| + 1)) := ht.2.trans_le (min_le_right _ _)
        have hhalf : |A₀| / (4 * (|B₀| + 1)) + |A₀| / (4 * (|B₀| + 1)) = |A₀| / (2 * (|B₀| + 1)) := by
          have hB1 : (|B₀| + 1 : ℝ) ≠ 0 := by positivity
          field_simp [hB1]; ring
        linarith
      have hBterm : |B₀ * (s + t)| < |A₀| / 2 := by
        rw [abs_mul, abs_of_pos (add_pos hs.1 ht.1)]
        have h1 : |B₀| * (s + t) ≤ |B₀| * (|A₀| / (2 * (|B₀| + 1))) :=
          mul_le_mul_of_nonneg_left hsum_le.le (abs_nonneg _)
        have h2 : |B₀| * (|A₀| / (2 * (|B₀| + 1))) < |A₀| / 2 := by
          have hApos : 0 < |A₀| := abs_pos.2 hA0
          rw [show |B₀| * (|A₀| / (2 * (|B₀| + 1))) = |A₀| * |B₀| / (2 * (|B₀| + 1)) by ring]
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith only [hApos]
        exact h1.trans_lt h2
      have hAterm : (3 / 4) * |A₀| < |A₀ * (1 - s * t)| := by
        rw [abs_mul, abs_of_pos (show 0 < 1 - s * t by linarith)]
        nlinarith only [abs_pos.2 hA0, h1st_gt]
      have hfac_ne : A₀ * (1 - s * t) + B₀ * (s + t) ≠ 0 := by
        intro h0
        have heq' : A₀ * (1 - s * t) = -(B₀ * (s + t)) := eq_neg_of_add_eq_zero_left h0
        have habs : |A₀ * (1 - s * t)| = |B₀ * (s + t)| := by rw [heq', abs_neg]
        linarith [abs_pos.2 hA0]
      have hts : t - s = 0 := by
        rcases mul_eq_zero.1 hnum with h4 | hfac
        · exact (mul_eq_zero.1 h4).resolve_left (by norm_num)
        · exact absurd hfac hfac_ne
      linarith
  obtain ⟨δ_inj, hδ_inj_pos, hinj_p0q0⟩ := hδ_inj_ex
  -- Step 2: per-pair separation & diameter margin for every cross pair `(p, q) ∈ S × (A \ S)`.
  have hpair_margin : ∀ p ∈ S, ∀ q ∈ A, q ∉ S →
      ∃ δp : ℝ, 0 < δp ∧ ∀ t ∈ Set.Ioo (0 : ℝ) δp,
        (1 : ℝ) ≤ dist (cayleyRot t (p - c)) (q - c) ∧
        dist (cayleyRot t (p - c)) (q - c) ≤ D := by
    intro p hpS q hqA hqS
    set u : Plane := p - c
    set w : Plane := q - c
    have hpq : p ≠ q := fun h => hqS (h ▸ hpS)
    have hduw : dist u w = dist p q := by dsimp [u, w]; exact dist_sub_right p q c
    have hd_ge1 : 1 ≤ dist p q := hAsep (hSA hpS) hqA hpq
    have hd_leD : dist p q ≤ D := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (hSA hpS) hqA
    have hlow : ∃ δ1 : ℝ, 0 < δ1 ∧ ∀ t ∈ Set.Ioo (0 : ℝ) δ1, 1 ≤ dist (cayleyRot t u) w := by
      by_cases h1 : dist p q = 1
      · rcases hstrut p hpS q hqA hqS h1 with hpos | ⟨h0, hnn⟩
        · set δ1 : ℝ := det2 w u / (|inner ℝ u w| + 1)
          refine ⟨δ1, div_pos hpos (by positivity), fun t ht => ?_⟩
          have hlin : 0 < det2 w u + t * inner ℝ u w := by
            have h1' : t * |inner ℝ u w| < det2 w u := by
              have hlt : t * (|inner ℝ u w| + 1) < det2 w u := (lt_div_iff₀ (by positivity)).1 ht.2
              nlinarith only [ht.1, hlt]
            have h2' : -(t * |inner ℝ u w|) ≤ t * inner ℝ u w := by
              have := neg_abs_le (inner ℝ u w)
              nlinarith only [ht.1, this]
            linarith
          have hsq := cayleyRot_dist_sq_sub t u w
          have hinc : 0 ≤ (4 * t / (1 + t ^ 2)) * (det2 w u + t * inner ℝ u w) := by
            have : 0 < 4 * t / (1 + t ^ 2) := div_pos (by linarith [ht.1]) (by positivity)
            exact (mul_pos this hlin).le
          rw [hduw, h1, one_pow] at hsq
          nlinarith only [hsq, hinc, dist_nonneg (x := cayleyRot t u) (y := w)]
        · refine ⟨1, zero_lt_one, fun t ht => ?_⟩
          have hsq := cayleyRot_dist_sq_sub t u w
          rw [hduw, h1, one_pow, h0, zero_add] at hsq
          have hinc : 0 ≤ (4 * t / (1 + t ^ 2)) * (t * inner ℝ u w) := by
            have h1' : 0 ≤ 4 * t / (1 + t ^ 2) := div_nonneg (by linarith [ht.1]) (by positivity)
            exact mul_nonneg h1' (mul_nonneg ht.1.le hnn)
          nlinarith only [hsq, hinc, dist_nonneg (x := cayleyRot t u) (y := w)]
      · have hgt1 : 1 < dist p q := lt_of_le_of_ne hd_ge1 (Ne.symm h1)
        set gap : ℝ := dist p q ^ 2 - 1
        have hgap : 0 < gap := by dsimp [gap]; nlinarith only [hgt1]
        set M : ℝ := |det2 w u| + |inner ℝ u w| + 1
        refine ⟨min 1 (gap / (4 * M)), lt_min zero_lt_one (div_pos hgap (by positivity)), fun t ht => ?_⟩
        have ht1 : t < 1 := ht.2.trans_le (min_le_left _ _)
        have htg : t < gap / (4 * M) := ht.2.trans_le (min_le_right _ _)
        have hsq := cayleyRot_dist_sq_sub t u w
        rw [hduw] at hsq
        have hbound : |det2 w u + t * inner ℝ u w| ≤ M := by
          calc |det2 w u + t * inner ℝ u w|
              ≤ |det2 w u| + |t * inner ℝ u w| := abs_add_le _ _
            _ = |det2 w u| + t * |inner ℝ u w| := by rw [abs_mul, abs_of_pos ht.1]
            _ ≤ |det2 w u| + 1 * |inner ℝ u w| := by nlinarith only [ht1, abs_nonneg (inner ℝ u w)]
            _ ≤ M := by dsimp [M]; linarith
        have h4t_le : 4 * t / (1 + t ^ 2) ≤ 4 * t :=
          div_le_self (by linarith [ht.1]) (by nlinarith only [sq_nonneg t])
        have hdrop : -((4 * t / (1 + t ^ 2)) * (det2 w u + t * inner ℝ u w)) ≤ 4 * t * M := by
          have hneg : -(det2 w u + t * inner ℝ u w) ≤ M := (neg_le_abs _).trans hbound
          have hpos4 : 0 ≤ 4 * t / (1 + t ^ 2) := div_nonneg (by linarith [ht.1]) (by positivity)
          have hstep1 : (4 * t / (1 + t ^ 2)) * -(det2 w u + t * inner ℝ u w) ≤
              (4 * t / (1 + t ^ 2)) * M := mul_le_mul_of_nonneg_left hneg hpos4
          have hstep2 : (4 * t / (1 + t ^ 2)) * M ≤ (4 * t) * M :=
            mul_le_mul_of_nonneg_right h4t_le (by positivity)
          linarith
        have h4tM_lt : 4 * t * M < gap := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * M)).1 htg; linarith
        dsimp [gap] at h4tM_lt
        nlinarith only [hsq, hdrop, h4tM_lt, dist_nonneg (x := cayleyRot t u) (y := w)]
    have hhigh : ∃ δ2 : ℝ, 0 < δ2 ∧ ∀ t ∈ Set.Ioo (0 : ℝ) δ2, dist (cayleyRot t u) w ≤ D := by
      by_cases hD1 : dist p q = D
      · rcases hcable p hpS q hqA hqS hD1 with hneg | ⟨h0, hnp⟩
        · set δ2 : ℝ := (-det2 w u) / (|inner ℝ u w| + 1)
          refine ⟨δ2, div_pos (by linarith) (by positivity), fun t ht => ?_⟩
          have hlin : det2 w u + t * inner ℝ u w < 0 := by
            have h1' : t * |inner ℝ u w| < -det2 w u := by
              have hlt : t * (|inner ℝ u w| + 1) < -det2 w u := (lt_div_iff₀ (by positivity)).1 ht.2
              nlinarith only [ht.1, hlt]
            have h2' : t * inner ℝ u w ≤ t * |inner ℝ u w| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) ht.1.le
            linarith
          have hsq := cayleyRot_dist_sq_sub t u w
          have hdec : (4 * t / (1 + t ^ 2)) * (det2 w u + t * inner ℝ u w) ≤ 0 := by
            have : 0 < 4 * t / (1 + t ^ 2) := div_pos (by linarith [ht.1]) (by positivity)
            exact (mul_neg_of_pos_of_neg this hlin).le
          rw [hduw, hD1] at hsq
          nlinarith only [hsq, hdec, hD_nn, dist_nonneg (x := cayleyRot t u) (y := w)]
        · refine ⟨1, zero_lt_one, fun t ht => ?_⟩
          have hsq := cayleyRot_dist_sq_sub t u w
          rw [hduw, hD1, h0, zero_add] at hsq
          have hdec : (4 * t / (1 + t ^ 2)) * (t * inner ℝ u w) ≤ 0 := by
            have h1' : 0 ≤ 4 * t / (1 + t ^ 2) := div_nonneg (by linarith [ht.1]) (by positivity)
            exact mul_nonpos_of_nonneg_of_nonpos h1' (mul_nonpos_of_nonneg_of_nonpos ht.1.le hnp)
          nlinarith only [hsq, hdec, hD_nn, dist_nonneg (x := cayleyRot t u) (y := w)]
      · have hltD : dist p q < D := lt_of_le_of_ne hd_leD hD1
        set gap : ℝ := D ^ 2 - dist p q ^ 2
        have hgap : 0 < gap := by dsimp [gap]; nlinarith only [hltD, dist_nonneg (x := p) (y := q)]
        set M : ℝ := |det2 w u| + |inner ℝ u w| + 1
        refine ⟨min 1 (gap / (4 * M)), lt_min zero_lt_one (div_pos hgap (by positivity)), fun t ht => ?_⟩
        have ht1 : t < 1 := ht.2.trans_le (min_le_left _ _)
        have htg : t < gap / (4 * M) := ht.2.trans_le (min_le_right _ _)
        have hsq := cayleyRot_dist_sq_sub t u w
        rw [hduw] at hsq
        have hbound : |det2 w u + t * inner ℝ u w| ≤ M := by
          calc |det2 w u + t * inner ℝ u w|
              ≤ |det2 w u| + |t * inner ℝ u w| := abs_add_le _ _
            _ = |det2 w u| + t * |inner ℝ u w| := by rw [abs_mul, abs_of_pos ht.1]
            _ ≤ |det2 w u| + 1 * |inner ℝ u w| := by nlinarith only [ht1, abs_nonneg (inner ℝ u w)]
            _ ≤ M := by dsimp [M]; linarith
        have h4t_le : 4 * t / (1 + t ^ 2) ≤ 4 * t :=
          div_le_self (by linarith [ht.1]) (by nlinarith only [sq_nonneg t])
        have hrise : (4 * t / (1 + t ^ 2)) * (det2 w u + t * inner ℝ u w) ≤ 4 * t * M := by
          have hle : det2 w u + t * inner ℝ u w ≤ M := (le_abs_self _).trans hbound
          have hpos4 : 0 ≤ 4 * t / (1 + t ^ 2) := div_nonneg (by linarith [ht.1]) (by positivity)
          have hstep1 : (4 * t / (1 + t ^ 2)) * (det2 w u + t * inner ℝ u w) ≤
              (4 * t / (1 + t ^ 2)) * M := mul_le_mul_of_nonneg_left hle hpos4
          have hstep2 : (4 * t / (1 + t ^ 2)) * M ≤ (4 * t) * M :=
            mul_le_mul_of_nonneg_right h4t_le (by positivity)
          linarith
        have h4tM_lt : 4 * t * M < gap := by
          have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * M)).1 htg; linarith
        dsimp [gap] at h4tM_lt
        nlinarith only [hsq, hrise, h4tM_lt, hD_nn, dist_nonneg (x := cayleyRot t u) (y := w)]
    obtain ⟨δ1, hδ1, h1⟩ := hlow
    obtain ⟨δ2, hδ2, h2⟩ := hhigh
    exact ⟨min δ1 δ2, lt_min hδ1 hδ2, fun t ht =>
      ⟨h1 t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩,
       h2 t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩⟩⟩
  -- Step 3: take a single uniform `δ > 0` across all cross pairs and `δ_inj`.
  set crossPairs : Finset (Plane × Plane) := S ×ˢ (A \ S)
  have hall_cross : ∀ pq ∈ crossPairs, ∃ δp : ℝ, 0 < δp ∧ ∀ t ∈ Set.Ioo (0 : ℝ) δp,
      (1 : ℝ) ≤ dist (cayleyRot t (pq.1 - c)) (pq.2 - c) ∧
      dist (cayleyRot t (pq.1 - c)) (pq.2 - c) ≤ D := by
    intro pq hpq
    rcases Finset.mem_product.1 hpq with ⟨h1, h2⟩
    rcases Finset.mem_sdiff.1 h2 with ⟨h2A, h2S⟩
    exact hpair_margin pq.1 h1 pq.2 h2A h2S
  have hex_unif : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ_inj ∧
      ∀ pq ∈ crossPairs, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
        (1 : ℝ) ≤ dist (cayleyRot t (pq.1 - c)) (pq.2 - c) ∧
        dist (cayleyRot t (pq.1 - c)) (pq.2 - c) ≤ D := by
    have hsub_gen : ∀ F : Finset (Plane × Plane), F ⊆ crossPairs →
        ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ_inj ∧
          ∀ pq ∈ F, ∀ t ∈ Set.Ioo (0 : ℝ) δ,
            (1 : ℝ) ≤ dist (cayleyRot t (pq.1 - c)) (pq.2 - c) ∧
            dist (cayleyRot t (pq.1 - c)) (pq.2 - c) ≤ D := by
      intro F
      induction F using Finset.induction_on with
      | empty => intro _; exact ⟨δ_inj, hδ_inj_pos, le_rfl, by simp⟩
      | @insert a s ha ih =>
        intro hsub
        obtain ⟨δs, hδs_pos, hδs_le, hs⟩ := ih ((Finset.subset_insert a s).trans hsub)
        obtain ⟨δa, hδa_pos, ha_ok⟩ := hall_cross a (hsub (Finset.mem_insert_self a s))
        refine ⟨min δs δa, lt_min hδs_pos hδa_pos, (min_le_left _ _).trans hδs_le, fun pq hpq t ht => ?_⟩
        rcases Finset.mem_insert.1 hpq with rfl | hpqs
        · exact ha_ok t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
        · exact hs pq hpqs t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩
    exact hsub_gen crossPairs Finset.Subset.rfl
  obtain ⟨δ, hδ_pos, hδ_le_inj, hcross_ok⟩ := hex_unif
  -- Step 4: verify every `B t := A.image (φ t)` (`t ∈ (0, δ)`) is an `n`-minimiser.
  let B : ℝ → Finset Plane := fun t => A.image (φ t)
  have hB_min : ∀ t ∈ Set.Ioo (0 : ℝ) δ, IsMinimiser n (B t) := by
    intro t ht
    have hpair_ok : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
        1 ≤ dist (φ t x) (φ t y) ∧ dist (φ t x) (φ t y) ≤ D := by
      intro x hx y hy hxy
      by_cases hxS : x ∈ S <;> by_cases hyS : y ∈ S
      · simp only [φ, hxS, hyS, ↓reduceIte]
        rw [dist_add_left, cayleyRot_dist_eq, dist_sub_right]
        exact ⟨hAsep hx hy hxy, Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy⟩
      · simp only [φ, hxS, hyS, ↓reduceIte]
        rw [show y = c + (y - c) by abel, dist_add_left]
        exact hcross_ok (x, y) (Finset.mem_product.2 ⟨hxS, Finset.mem_sdiff.2 ⟨hy, hyS⟩⟩) t ht
      · simp only [φ, hxS, hyS, ↓reduceIte]
        rw [dist_comm, show x = c + (x - c) by abel, dist_add_left]
        exact hcross_ok (y, x) (Finset.mem_product.2 ⟨hyS, Finset.mem_sdiff.2 ⟨hx, hxS⟩⟩) t ht
      · simp only [φ, hxS, hyS, ↓reduceIte]
        exact ⟨hAsep hx hy hxy, Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy⟩
    have hφ_inj : Set.InjOn (φ t) (A : Set Plane) := by
      intro x hx y hy heq
      by_contra hne
      have hge1 := (hpair_ok x hx y hy hne).1
      rw [heq, dist_self] at hge1
      norm_num at hge1
    have hBt_mem : B t ∈ separatedSets n := by
      refine ⟨?_, ?_⟩
      · rw [Finset.card_image_of_injOn hφ_inj, hA.1.1]
      · rw [isSeparated'_one_iff_dist]
        intro u hu v hv huv
        rcases Finset.mem_image.1 (Finset.mem_coe.1 hu) with ⟨x, hxA, rfl⟩
        rcases Finset.mem_image.1 (Finset.mem_coe.1 hv) with ⟨y, hyA, rfl⟩
        have hxy : x ≠ y := fun h => huv (by rw [h])
        exact (hpair_ok x hxA y hyA hxy).1
    refine ⟨hBt_mem, fun C hC => ?_⟩
    have hdiam_le : Metric.diam (B t : Set Plane) ≤ D := by
      refine Metric.diam_le_of_forall_dist_le hD_nn fun u hu v hv => ?_
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hu) with ⟨x, hxA, rfl⟩
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hv) with ⟨y, hyA, rfl⟩
      by_cases hxy : x = y
      · rw [hxy, dist_self]; exact hD_nn
      · exact (hpair_ok x hxA y hyA hxy).2
    exact hdiam_le.trans (hA.2 hC)
  have hsub_ioo : Set.Ioo (0 : ℝ) δ ⊆ Set.Ioo (0 : ℝ) δ_inj :=
    fun _ ht => ⟨ht.1, ht.2.trans_le hδ_le_inj⟩
  exact h_eq_top_of_pair_dist_injOn hδ_pos B hB_min (fun t => φ t p₀) (fun t => φ t q₀)
    (fun t _ => Finset.mem_image.2 ⟨p₀, hSA hp₀S, rfl⟩)
    (fun t _ => Finset.mem_image.2 ⟨q₀, hq₀A, rfl⟩)
    (hinj_p0q0.mono hsub_ioo)

/-! ### 3. Zero-Topology Continuous Chord-Crossing Theorem (Grid `arctan` Telescope) -/

/-- Signed step angle `arctan (det2 u v / ⟪u, v⟫)` between two vectors with `0 < ⟪u, v⟫`. -/
private noncomputable def stepAngle (u v : Plane) : ℝ :=
  Real.arctan (det2 u v / inner ℝ u v)

private lemma stepAngle_antisymm {u v : Plane} : stepAngle v u = -stepAngle u v := by
  unfold stepAngle
  have hd : det2 v u = -det2 u v := by simp only [det2]; ring
  rw [hd, real_inner_comm, neg_div, Real.arctan_neg]

private lemma inner_pos_of_norm_sub_lt {η : ℝ} (hη : 0 < η) {u v : Plane}
    (hu : η ≤ ‖u‖) (hv : η ≤ ‖v‖) (huv : ‖u - v‖ < η) :
    0 < inner ℝ u v := by
  have hsq : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * inner ℝ u v + ‖v‖ ^ 2 := norm_sub_sq_real u v
  nlinarith only [hη, hu, hv, huv, hsq, norm_nonneg (u - v)]

private lemma mem_Ioo_neg_pi_div_two_of_cos_pos {x : ℝ}
    (hx_lo : -Real.pi < x) (hx_hi : x < Real.pi) (hcos : 0 < Real.cos x) :
    x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hnp : Real.cos (-x) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    rw [Real.cos_neg] at hnp; linarith
  · by_contra hle; push Not at hle
    have hnp : Real.cos x ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
    linarith

/-- Half-plane angle telescoping identity: whenever `u, v` lie strictly in the open half-plane
`{x | 0 < ⟪n, x⟫}` and satisfy `0 < ⟪u, v⟫`, their relative `stepAngle u v` equals the exact
difference of their `n`-frame polar angles `arctan (det2 n · / ⟪n, ·⟫)`. -/
private lemma stepAngle_eq_sub_of_pos_halfplane {n u v : Plane}
    (hnu : 0 < inner ℝ n u) (hnv : 0 < inner ℝ n v) (huv : 0 < inner ℝ u v) :
    stepAngle u v =
      Real.arctan (det2 n v / inner ℝ n v) - Real.arctan (det2 n u / inner ℝ n u) := by
  set tu : ℝ := det2 n u / inner ℝ n u
  set tv : ℝ := det2 n v / inner ℝ n v
  set θu : ℝ := Real.arctan tu
  set θv : ℝ := Real.arctan tv
  have hθu_lo : -(Real.pi / 2) < θu := Real.neg_pi_div_two_lt_arctan tu
  have hθu_hi : θu < Real.pi / 2 := Real.arctan_lt_pi_div_two tu
  have hθv_lo : -(Real.pi / 2) < θv := Real.neg_pi_div_two_lt_arctan tv
  have hθv_hi : θv < Real.pi / 2 := Real.arctan_lt_pi_div_two tv
  have hcu : 0 < Real.cos θu := Real.cos_pos_of_mem_Ioo ⟨hθu_lo, hθu_hi⟩
  have hcv : 0 < Real.cos θv := Real.cos_pos_of_mem_Ioo ⟨hθv_lo, hθv_hi⟩
  have htu : Real.tan θu = tu := Real.tan_arctan tu
  have htv : Real.tan θv = tv := Real.tan_arctan tv
  have hn_pos : 0 < ‖n‖ ^ 2 := by
    have hn_ne : n ≠ 0 := fun h => by rw [h, inner_zero_left] at hnu; linarith
    exact sq_pos_of_pos (norm_pos_iff.2 hn_ne)
  have h1_plus : 1 + tu * tv = ‖n‖ ^ 2 * inner ℝ u v / (inner ℝ n u * inner ℝ n v) := by
    dsimp only [tu, tv]
    have hid := det2_perp_identity n u v
    field_simp [hnu.ne', hnv.ne']
    linarith
  have h1_pos : 0 < 1 + tu * tv := by
    rw [h1_plus]; exact div_pos (mul_pos hn_pos huv) (mul_pos hnu hnv)
  have hcos_diff : Real.cos (θv - θu) = Real.cos θv * Real.cos θu * (1 + tu * tv) := by
    rw [Real.cos_sub, ← htu, ← htv, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp [hcu.ne', hcv.ne']
  have hcos_pos : 0 < Real.cos (θv - θu) := by
    rw [hcos_diff]; exact mul_pos (mul_pos hcv hcu) h1_pos
  have hmem := mem_Ioo_neg_pi_div_two_of_cos_pos (by linarith) (by linarith) hcos_pos
  have htan_diff : Real.tan (θv - θu) = det2 u v / inner ℝ u v := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_sub, hcos_diff]
    have hsu : Real.sin θu = tu * Real.cos θu := by
      rw [← htu, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcu.ne']
    have hsv : Real.sin θv = tv * Real.cos θv := by
      rw [← htv, Real.tan_eq_sin_div_cos, div_mul_cancel₀ _ hcv.ne']
    rw [hsu, hsv]
    have hfac : (tv * Real.cos θv * Real.cos θu - Real.cos θv * (tu * Real.cos θu)) /
        (Real.cos θv * Real.cos θu * (1 + tu * tv)) = (tv - tu) / (1 + tu * tv) := by
      field_simp [hcu.ne', hcv.ne', h1_pos.ne']
    rw [hfac, h1_plus]
    have hsub_t : tv - tu = ‖n‖ ^ 2 * det2 u v / (inner ℝ n u * inner ℝ n v) := by
      dsimp only [tu, tv]
      have hid := det2_cross_identity n u v
      field_simp [hnu.ne', hnv.ne']
      linarith
    rw [hsub_t]
    have hn_ne : ‖n‖ ≠ 0 := fun h => by rw [h] at hn_pos; norm_num at hn_pos
    field_simp [hnu.ne', hnv.ne', hn_ne, huv.ne']
  unfold stepAngle
  rw [← htan_diff, Real.arctan_tan hmem.1 hmem.2]

private lemma arctan_diff_neg_of_det2_neg {n u v : Plane}
    (hnu : 0 < inner ℝ n u) (hnv : 0 < inner ℝ n v) (hdet : det2 u v < 0) :
    Real.arctan (det2 n v / inner ℝ n v) - Real.arctan (det2 n u / inner ℝ n u) < 0 := by
  have hn_pos : 0 < ‖n‖ ^ 2 := by
    have hn_ne : n ≠ 0 := fun h => by rw [h, inner_zero_left] at hnu; linarith
    exact sq_pos_of_pos (norm_pos_iff.2 hn_ne)
  have hlt : det2 n v / inner ℝ n v < det2 n u / inner ℝ n u := by
    rw [div_lt_div_iff₀ hnv hnu]
    have hid := det2_cross_identity n u v
    nlinarith only [hid, hn_pos, hdet]
  linarith [Real.arctan_strictMono hlt]

private lemma exists_strict_support_normal_of_mem_extremePts {A : Finset Plane} {v : Plane}
    (hv : v ∈ BezdekFodor8.extremePts A) :
    ∃ n : Plane, ∀ x ∈ convexHull ℝ ((A.erase v : Finset Plane) : Set Plane),
      0 < inner ℝ n (x - v) := by
  have hv_not : v ∉ convexHull ℝ ((A.erase v : Finset Plane) : Set Plane) :=
    (Finset.mem_filter.1 hv).2
  have hK_closed : IsClosed (convexHull ℝ ((A.erase v : Finset Plane) : Set Plane)) :=
    ((A.erase v).finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  obtain ⟨f, c, hfv, hfK⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hK_closed hv_not
  let e0 : Plane := !₂[1, 0]
  let e1 : Plane := !₂[0, 1]
  let n : Plane := !₂[f e0, f e1]
  refine ⟨n, fun x hx => ?_⟩
  have hdecomp : x - v = ((x - v) 0) • e0 + ((x - v) 1) • e1 := by
    apply plane_ext_ug <;> simp [e0, e1]
  have hfn : inner ℝ n (x - v) = f (x - v) := by
    rw [inner_plane_ug]
    conv_rhs => rw [hdecomp, map_add, map_smul, map_smul]
    simp only [n, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]; ring
  rw [hfn, map_sub]
  linarith [hfK x hx]

/-- **Zero-Topology Continuous Chord-Crossing Theorem
(`not_disjoint_continuous_paths_alternating_on_cyclicPoly`):**
Let `P` be a `CyclicPoly` on `BezdekFodor8.extremePts A` with four cyclically alternating
extreme vertices `p₁ = P.v i₀`, `q₁ = P.v (i₀ + a)`, `p₂ = P.v (i₀ + b)`, `q₂ = P.v (i₀ + c)`
(`0 < a < b < c < m`). Any two `ContinuousOn` paths `γ₁, γ₂ : [0, 1] → Plane` with
`γ₁ 0 = p₁`, `γ₁ 1 = p₂`, `γ₂ 0 = q₁`, `γ₂ 1 = q₂` staying respectively inside
`convexHull ℝ (A \ {q₁, q₂})` and `convexHull ℝ (A \ {p₁, p₂})` MUST intersect. -/
theorem not_disjoint_continuous_paths_alternating_on_cyclicPoly
    {A : Finset Plane} {m : ℕ} (P : CyclicPoly (BezdekFodor8.extremePts A) m)
    (i₀ : Fin m) {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c < m)
    {γ₁ γ₂ : ℝ → Plane}
    (hγ₁_cont : ContinuousOn γ₁ (Set.Icc 0 1))
    (hγ₂_cont : ContinuousOn γ₂ (Set.Icc 0 1))
    (hγ₁_0 : γ₁ 0 = P.v i₀)
    (hγ₁_1 : γ₁ 1 = P.v ⟨(i₀.1 + b) % m, Nat.mod_lt _ (by have := P.hm; omega)⟩)
    (hγ₂_0 : γ₂ 0 = P.v ⟨(i₀.1 + a) % m, Nat.mod_lt _ (by have := P.hm; omega)⟩)
    (hγ₂_1 : γ₂ 1 = P.v ⟨(i₀.1 + c) % m, Nat.mod_lt _ (by have := P.hm; omega)⟩)
    (hγ₁_hull : Set.MapsTo γ₁ (Set.Icc 0 1)
      (convexHull ℝ (((A.erase (P.v ⟨(i₀.1 + a) % m, Nat.mod_lt _ (by have := P.hm; omega)⟩)).erase
        (P.v ⟨(i₀.1 + c) % m, Nat.mod_lt _ (by have := P.hm; omega)⟩) : Finset Plane) : Set Plane)))
    (hγ₂_hull : Set.MapsTo γ₂ (Set.Icc 0 1)
      (convexHull ℝ (((A.erase (P.v i₀)).erase
        (P.v ⟨(i₀.1 + b) % m, Nat.mod_lt _ (by have := P.hm; omega)⟩) : Finset Plane) : Set Plane))) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, γ₁ s = γ₂ t := by
  by_contra hdisj
  push Not at hdisj
  have hm0 : 0 < m := by have := P.hm; omega
  set j₁ : Fin m := ⟨(i₀.1 + a) % m, Nat.mod_lt _ hm0⟩
  set i₂ : Fin m := ⟨(i₀.1 + b) % m, Nat.mod_lt _ hm0⟩
  set j₂ : Fin m := ⟨(i₀.1 + c) % m, Nat.mod_lt _ hm0⟩
  set p₁ : Plane := P.v i₀
  set q₁ : Plane := P.v j₁
  set p₂ : Plane := P.v i₂
  set q₂ : Plane := P.v j₂
  -- Compact square `K = [0, 1] × [0, 1]` and nonvanishing difference map `F(s, t) = γ₁ s - γ₂ t`.
  set K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  let F : ℝ × ℝ → Plane := fun z => γ₁ z.1 - γ₂ z.2
  have hK_compact : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(0, 0), ⟨by simp, by simp⟩⟩
  have hF_cont : ContinuousOn F K :=
    (hγ₁_cont.comp continuous_fst.continuousOn (fun _ (hz : _ ∈ K) => hz.1)).sub
      (hγ₂_cont.comp continuous_snd.continuousOn (fun _ (hz : _ ∈ K) => hz.2))
  obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK_compact.exists_isMinOn hK_ne hF_cont.norm
  set η : ℝ := ‖F z₀‖
  have hη_pos : 0 < η := norm_pos_iff.2 (sub_ne_zero.2 (hdisj z₀.1 hz₀K.1 z₀.2 hz₀K.2))
  have hF_ge : ∀ z ∈ K, η ≤ ‖F z‖ := fun z hz => hz₀_min hz
  -- Heine–Cantor uniform continuity of `F` on `K`.
  have hF_uc : UniformContinuousOn F K := hK_compact.uniformContinuousOn_of_continuous hF_cont
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.1 hF_uc η hη_pos
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hδ_pos
  set N : ℕ := N₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos N₀
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hinvN_lt : (1 : ℝ) / (N : ℝ) < δ := by
    simpa [N, Nat.cast_add, Nat.cast_one] using hN₀
  -- Grid nodes `g i j := F (i / N, j / N)` for `0 ≤ i, j ≤ N`.
  let g : ℕ → ℕ → Plane := fun i j => F ((i : ℝ) / (N : ℝ), (j : ℝ) / (N : ℝ))
  have hmemK : ∀ i j : ℕ, i ≤ N → j ≤ N → ((i : ℝ) / (N : ℝ), (j : ℝ) / (N : ℝ)) ∈ K := by
    intro i j hi hj
    refine ⟨⟨div_nonneg (Nat.cast_nonneg i) hN_posR.le,
        (div_le_one hN_posR).2 (by exact_mod_cast hi)⟩,
      ⟨div_nonneg (Nat.cast_nonneg j) hN_posR.le,
        (div_le_one hN_posR).2 (by exact_mod_cast hj)⟩⟩
  have hcell_inner : ∀ i₁ j₁ i₂ j₂ : ℕ, i₁ ≤ N → j₁ ≤ N → i₂ ≤ N → j₂ ≤ N →
      (i₁ ≤ i₂ + 1 ∧ i₂ ≤ i₁ + 1) → (j₁ ≤ j₂ + 1 ∧ j₂ ≤ j₁ + 1) →
      0 < inner ℝ (g i₁ j₁) (g i₂ j₂) := by
    intro i₁ j₁ i₂ j₂ hi1 hj1 hi2 hj2 hdi hdj
    have hdist_pt : dist ((i₁ : ℝ) / N, (j₁ : ℝ) / N) ((i₂ : ℝ) / N, (j₂ : ℝ) / N) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      have h1 : dist ((i₁ : ℝ) / N) ((i₂ : ℝ) / N) ≤ 1 / (N : ℝ) := by
        rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hN_posR]
        refine div_le_div_of_nonneg_right ?_ hN_posR.le
        rw [abs_le]
        have h1a : (i₁ : ℝ) ≤ (i₂ : ℝ) + 1 := by exact_mod_cast hdi.1
        have h1b : (i₂ : ℝ) ≤ (i₁ : ℝ) + 1 := by exact_mod_cast hdi.2
        constructor <;> linarith
      have h2 : dist ((j₁ : ℝ) / N) ((j₂ : ℝ) / N) ≤ 1 / (N : ℝ) := by
        rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hN_posR]
        refine div_le_div_of_nonneg_right ?_ hN_posR.le
        rw [abs_le]
        have h2a : (j₁ : ℝ) ≤ (j₂ : ℝ) + 1 := by exact_mod_cast hdj.1
        have h2b : (j₂ : ℝ) ≤ (j₁ : ℝ) + 1 := by exact_mod_cast hdj.2
        constructor <;> linarith
      exact ⟨h1.trans_lt hinvN_lt, h2.trans_lt hinvN_lt⟩
    have hF_dist : ‖g i₁ j₁ - g i₂ j₂‖ < η := by
      rw [← dist_eq_norm]
      exact hδ_uc _ (hmemK i₁ j₁ hi1 hj1) _ (hmemK i₂ j₂ hi2 hj2) hdist_pt
    exact inner_pos_of_norm_sub_lt hη_pos
      (hF_ge _ (hmemK i₁ j₁ hi1 hj1)) (hF_ge _ (hmemK i₂ j₂ hi2 hj2)) hF_dist
  -- Every grid cell has zero total winding (using `n = g i j` as its open half-plane normal!).
  let H : ℕ → ℕ → ℝ := fun i j => stepAngle (g i j) (g (i + 1) j)
  let V : ℕ → ℕ → ℝ := fun i j => stepAngle (g i j) (g i (j + 1))
  have hcell_zero : ∀ i < N, ∀ j < N,
      (H i j - H i (j + 1)) + (V (i + 1) j - V i j) = 0 := by
    intro i hi j hj
    set a0 : Plane := g i j
    set b0 : Plane := g (i + 1) j
    set c0 : Plane := g (i + 1) (j + 1)
    set d0 : Plane := g i (j + 1)
    have haa : 0 < inner ℝ a0 a0 := hcell_inner i j i j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hab : 0 < inner ℝ a0 b0 := hcell_inner i j (i + 1) j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hac : 0 < inner ℝ a0 c0 := hcell_inner i j (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have had : 0 < inner ℝ a0 d0 := hcell_inner i j i (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hbc' : 0 < inner ℝ b0 c0 := hcell_inner (i + 1) j (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have hdc' : 0 < inner ℝ d0 c0 := hcell_inner i (j + 1) (i + 1) (j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have e1 := stepAngle_eq_sub_of_pos_halfplane haa hab hab
    have e2 := stepAngle_eq_sub_of_pos_halfplane hab hac hbc'
    have e3 := stepAngle_eq_sub_of_pos_halfplane had hac hdc'
    have e4 := stepAngle_eq_sub_of_pos_halfplane haa had had
    change (stepAngle a0 b0 - stepAngle d0 c0) + (stepAngle b0 c0 - stepAngle a0 d0) = 0
    rw [e1, e2, e3, e4]; ring
  -- Double-sum telescoping across the `N × N` grid reduces the total sum to the 4 boundary sides.
  have hgrid_sum :
      (∑ i ∈ Finset.range N, H i 0) + (∑ j ∈ Finset.range N, V N j) +
      (-(∑ i ∈ Finset.range N, H i N)) + (-(∑ j ∈ Finset.range N, V 0 j)) = 0 := by
    have h0 : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((H i j - H i (j + 1)) + (V (i + 1) j - V i j)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      exact hcell_zero i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj)
    have hsplit : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N,
        ((H i j - H i (j + 1)) + (V (i + 1) j - V i j)) =
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (H i j - H i (j + 1))) +
        (∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N, (V (i + 1) j - V i j)) := by
      simp_rw [Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_comm
    have hH_tel : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, (H i j - H i (j + 1)) =
        (∑ i ∈ Finset.range N, H i 0) - (∑ i ∈ Finset.range N, H i N) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simpa using Finset.sum_range_sub' (fun j => H i j) N
    have hV_tel : ∑ j ∈ Finset.range N, ∑ i ∈ Finset.range N, (V (i + 1) j - V i j) =
        (∑ j ∈ Finset.range N, V N j) - (∑ j ∈ Finset.range N, V 0 j) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simpa using Finset.sum_range_sub (fun i => V i j) N
    rw [hsplit, hH_tel, hV_tel] at h0
    linarith
  -- Strict Hahn–Banach half-plane normals for the four extreme vertices `p₁, q₁, p₂, q₂`.
  obtain ⟨np₁, hnp₁⟩ := exists_strict_support_normal_of_mem_extremePts (P.v_mem i₀)
  obtain ⟨nq₁, hnq₁⟩ := exists_strict_support_normal_of_mem_extremePts (P.v_mem j₁)
  obtain ⟨np₂, hnp₂⟩ := exists_strict_support_normal_of_mem_extremePts (P.v_mem i₂)
  obtain ⟨nq₂, hnq₂⟩ := exists_strict_support_normal_of_mem_extremePts (P.v_mem j₂)
  have hγ₁_er_q1 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      γ₁ s ∈ convexHull ℝ ((A.erase q₁ : Finset Plane) : Set Plane) := fun s hs =>
    convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset _ _)) (hγ₁_hull hs)
  have hγ₁_er_q2 : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      γ₁ s ∈ convexHull ℝ ((A.erase q₂ : Finset Plane) : Set Plane) := fun s hs =>
    convexHull_mono (Finset.coe_subset.2 (by
      rw [Finset.erase_right_comm]; exact Finset.erase_subset _ _)) (hγ₁_hull hs)
  have hγ₂_er_p1 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      γ₂ t ∈ convexHull ℝ ((A.erase p₁ : Finset Plane) : Set Plane) := fun t ht =>
    convexHull_mono (Finset.coe_subset.2 (Finset.erase_subset _ _)) (hγ₂_hull ht)
  have hγ₂_er_p2 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      γ₂ t ∈ convexHull ℝ ((A.erase p₂ : Finset Plane) : Set Plane) := fun t ht =>
    convexHull_mono (Finset.coe_subset.2 (by
      rw [Finset.erase_right_comm]; exact Finset.erase_subset _ _)) (hγ₂_hull ht)
  -- Corner evaluations of `g` at `(0,0), (N,0), (N,N), (0,N)`.
  have hg00 : g 0 0 = p₁ - q₁ := by simp [g, F, hγ₁_0, hγ₂_0, p₁, q₁]
  have hgN0 : g N 0 = p₂ - q₁ := by simp [g, F, hγ₁_1, hγ₂_0, p₂, q₁]
  have hgNN : g N N = p₂ - q₂ := by simp [g, F, hγ₁_1, hγ₂_1, p₂, q₂]
  have hg0N : g 0 N = p₁ - q₂ := by simp [g, F, hγ₁_0, hγ₂_1, p₁, q₂]
  -- Index modular arithmetic helpers for `Eleven.cyclicPoly_det_triple_pos`.
  have hmod_step : ∀ (r d : ℕ), ((i₀.1 + r) % m + d) % m = (i₀.1 + (r + d)) % m := fun r d => by
    rw [Nat.mod_add_mod, add_assoc]
  -- Side 1 (bottom, `j = 0`): strictly negative!
  have hside1 : ∑ i ∈ Finset.range N, H i 0 < 0 := by
    have hpos_i : ∀ i ≤ N, 0 < inner ℝ nq₁ (g i 0) := fun i hi => by
      have hs : (i : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := (hmemK i 0 hi (Nat.zero_le N)).1
      simpa [g, F, hγ₂_0, q₁] using hnq₁ (γ₁ ((i : ℝ) / N)) (hγ₁_er_q1 _ hs)
    have htel : ∑ i ∈ Finset.range N, H i 0 =
        Real.arctan (det2 nq₁ (g N 0) / inner ℝ nq₁ (g N 0)) -
        Real.arctan (det2 nq₁ (g 0 0) / inner ℝ nq₁ (g 0 0)) := by
      have hterm : ∀ i ∈ Finset.range N, H i 0 =
          Real.arctan (det2 nq₁ (g (i + 1) 0) / inner ℝ nq₁ (g (i + 1) 0)) -
          Real.arctan (det2 nq₁ (g i 0) / inner ℝ nq₁ (g i 0)) := fun i hi => by
        have hiN : i < N := Finset.mem_range.1 hi
        exact stepAngle_eq_sub_of_pos_halfplane (hpos_i i (by omega)) (hpos_i (i + 1) (by omega))
          (hcell_inner i 0 (i + 1) 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      rw [Finset.sum_congr rfl hterm]
      simpa using Finset.sum_range_sub (fun i => Real.arctan (det2 nq₁ (g i 0) / inner ℝ nq₁ (g i 0))) N
    rw [htel]
    have hdet1 : det2 (g 0 0) (g N 0) < 0 := by
      rw [hg00, hgN0]
      have hpos := Eleven.cyclicPoly_det_triple_pos P j₁ (a := b - a) (b := m - a)
        (by omega) (by omega) (by omega)
      have hj_b : (⟨(j₁.1 + (b - a)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = i₂ := Fin.ext (by
        dsimp [j₁, i₂]; rw [hmod_step, show a + (b - a) = b by omega])
      have hj_m : (⟨(j₁.1 + (m - a)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = i₀ := Fin.ext (by
        dsimp [j₁]; rw [hmod_step, show a + (m - a) = m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2])
      rw [hj_b, hj_m] at hpos
      have hanti : det2 (p₁ - q₁) (p₂ - q₁) = -det2 (p₂ - q₁) (p₁ - q₁) := by simp only [det2]; ring
      linarith
    exact arctan_diff_neg_of_det2_neg (hpos_i 0 (Nat.zero_le N)) (hpos_i N le_rfl) hdet1
  -- Side 2 (right, `i = N`): strictly negative!
  have hside2 : ∑ j ∈ Finset.range N, V N j < 0 := by
    have hpos_j : ∀ j ≤ N, 0 < inner ℝ (-np₂) (g N j) := fun j hj => by
      have ht : (j : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := (hmemK N j le_rfl hj).2
      have h1 := hnp₂ (γ₂ ((j : ℝ) / N)) (hγ₂_er_p2 _ ht)
      have heq : inner ℝ (-np₂) (g N j) = inner ℝ np₂ (γ₂ ((j : ℝ) / N) - p₂) := by
        have hgNj : g N j = -(γ₂ ((j : ℝ) / N) - p₂) := by
          simp [g, F, hγ₁_1, p₂]
        rw [hgNj, inner_neg_left, inner_neg_right, neg_neg]
      rwa [heq]
    have htel : ∑ j ∈ Finset.range N, V N j =
        Real.arctan (det2 (-np₂) (g N N) / inner ℝ (-np₂) (g N N)) -
        Real.arctan (det2 (-np₂) (g N 0) / inner ℝ (-np₂) (g N 0)) := by
      have hterm : ∀ j ∈ Finset.range N, V N j =
          Real.arctan (det2 (-np₂) (g N (j + 1)) / inner ℝ (-np₂) (g N (j + 1))) -
          Real.arctan (det2 (-np₂) (g N j) / inner ℝ (-np₂) (g N j)) := fun j hj => by
        have hjN : j < N := Finset.mem_range.1 hj
        exact stepAngle_eq_sub_of_pos_halfplane (hpos_j j (by omega)) (hpos_j (j + 1) (by omega))
          (hcell_inner N j N (j + 1) le_rfl (by omega) le_rfl (by omega) (by omega) (by omega))
      rw [Finset.sum_congr rfl hterm]
      simpa using Finset.sum_range_sub (fun j => Real.arctan (det2 (-np₂) (g N j) / inner ℝ (-np₂) (g N j))) N
    rw [htel]
    have hdet2 : det2 (g N 0) (g N N) < 0 := by
      rw [hgN0, hgNN]
      have hpos := Eleven.cyclicPoly_det_triple_pos P i₂ (a := c - b) (b := m - b + a)
        (by omega) (by omega) (by omega)
      have hi_c : (⟨(i₂.1 + (c - b)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j₂ := Fin.ext (by
        dsimp [i₂, j₂]; rw [hmod_step, show b + (c - b) = c by omega])
      have hi_a : (⟨(i₂.1 + (m - b + a)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j₁ := Fin.ext (by
        dsimp [i₂, j₁]; rw [hmod_step, show b + (m - b + a) = a + m by omega,
          ← add_assoc, Nat.add_mod_right])
      rw [hi_c, hi_a] at hpos
      have hre : det2 (p₂ - q₁) (p₂ - q₂) = -det2 (q₂ - p₂) (q₁ - p₂) := by
        simp only [det2, PiLp.sub_apply]; ring
      linarith
    exact arctan_diff_neg_of_det2_neg (hpos_j 0 (Nat.zero_le N)) (hpos_j N le_rfl) hdet2
  -- Side 3 (top, `j = N`, right-to-left): strictly negative!
  have hside3 : -(∑ i ∈ Finset.range N, H i N) < 0 := by
    have hpos_i : ∀ i ≤ N, 0 < inner ℝ nq₂ (g i N) := fun i hi => by
      have hs : (i : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := (hmemK i N hi le_rfl).1
      simpa [g, F, div_self hN_posR.ne', hγ₂_1, q₂] using hnq₂ (γ₁ ((i : ℝ) / N)) (hγ₁_er_q2 _ hs)
    have htel : -(∑ i ∈ Finset.range N, H i N) =
        Real.arctan (det2 nq₂ (g 0 N) / inner ℝ nq₂ (g 0 N)) -
        Real.arctan (det2 nq₂ (g N N) / inner ℝ nq₂ (g N N)) := by
      have hterm : ∀ i ∈ Finset.range N, H i N =
          Real.arctan (det2 nq₂ (g (i + 1) N) / inner ℝ nq₂ (g (i + 1) N)) -
          Real.arctan (det2 nq₂ (g i N) / inner ℝ nq₂ (g i N)) := fun i hi => by
        have hiN : i < N := Finset.mem_range.1 hi
        exact stepAngle_eq_sub_of_pos_halfplane (hpos_i i (by omega)) (hpos_i (i + 1) (by omega))
          (hcell_inner i N (i + 1) N (by omega) le_rfl (by omega) le_rfl (by omega) (by omega))
      rw [Finset.sum_congr rfl hterm]
      have hs := Finset.sum_range_sub (fun i => Real.arctan (det2 nq₂ (g i N) / inner ℝ nq₂ (g i N))) N
      linarith
    rw [htel]
    have hdet3 : det2 (g N N) (g 0 N) < 0 := by
      rw [hgNN, hg0N]
      have hpos := Eleven.cyclicPoly_det_triple_pos P j₂ (a := m - c) (b := m - c + b)
        (by omega) (by omega) (by omega)
      have hj_0 : (⟨(j₂.1 + (m - c)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = i₀ := Fin.ext (by
        dsimp [j₂]; rw [hmod_step, show c + (m - c) = m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2])
      have hj_b : (⟨(j₂.1 + (m - c + b)) % m, Nat.mod_lt _ hm0⟩ : Fin m) = i₂ := Fin.ext (by
        dsimp [j₂, i₂]; rw [hmod_step, show c + (m - c + b) = b + m by omega,
          ← add_assoc, Nat.add_mod_right])
      rw [hj_0, hj_b] at hpos
      have hre : det2 (p₂ - q₂) (p₁ - q₂) = -det2 (p₁ - q₂) (p₂ - q₂) := by
        simp only [det2, PiLp.sub_apply]; ring
      linarith
    exact arctan_diff_neg_of_det2_neg (hpos_i N le_rfl) (hpos_i 0 (Nat.zero_le N)) hdet3
  -- Side 4 (left, `i = 0`, top-to-bottom): strictly negative!
  have hside4 : -(∑ j ∈ Finset.range N, V 0 j) < 0 := by
    have hpos_j : ∀ j ≤ N, 0 < inner ℝ (-np₁) (g 0 j) := fun j hj => by
      have ht : (j : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := (hmemK 0 j (Nat.zero_le N) hj).2
      have h1 := hnp₁ (γ₂ ((j : ℝ) / N)) (hγ₂_er_p1 _ ht)
      have heq : inner ℝ (-np₁) (g 0 j) = inner ℝ np₁ (γ₂ ((j : ℝ) / N) - p₁) := by
        have hg0j : g 0 j = -(γ₂ ((j : ℝ) / N) - p₁) := by simp [g, F, hγ₁_0, p₁]
        rw [hg0j, inner_neg_left, inner_neg_right, neg_neg]
      rwa [heq]
    have htel : -(∑ j ∈ Finset.range N, V 0 j) =
        Real.arctan (det2 (-np₁) (g 0 0) / inner ℝ (-np₁) (g 0 0)) -
        Real.arctan (det2 (-np₁) (g 0 N) / inner ℝ (-np₁) (g 0 N)) := by
      have hterm : ∀ j ∈ Finset.range N, V 0 j =
          Real.arctan (det2 (-np₁) (g 0 (j + 1)) / inner ℝ (-np₁) (g 0 (j + 1))) -
          Real.arctan (det2 (-np₁) (g 0 j) / inner ℝ (-np₁) (g 0 j)) := fun j hj => by
        have hjN : j < N := Finset.mem_range.1 hj
        exact stepAngle_eq_sub_of_pos_halfplane (hpos_j j (by omega)) (hpos_j (j + 1) (by omega))
          (hcell_inner 0 j 0 (j + 1) (Nat.zero_le N) (by omega) (Nat.zero_le N) (by omega) (by omega) (by omega))
      rw [Finset.sum_congr rfl hterm]
      have hs := Finset.sum_range_sub (fun j => Real.arctan (det2 (-np₁) (g 0 j) / inner ℝ (-np₁) (g 0 j))) N
      linarith
    rw [htel]
    have hdet4 : det2 (g 0 N) (g 0 0) < 0 := by
      rw [hg0N, hg00]
      have hpos := Eleven.cyclicPoly_det_triple_pos P i₀ (a := a) (b := c) ha (by omega) hc
      have hre : det2 (p₁ - q₂) (p₁ - q₁) = -det2 (q₁ - p₁) (q₂ - p₁) := by
        simp only [det2, PiLp.sub_apply]; ring
      linarith
    exact arctan_diff_neg_of_det2_neg (hpos_j N le_rfl) (hpos_j 0 (Nat.zero_le N)) hdet4
  linarith

/-! ### 4. Universal Unit-Graph Connectivity Under `h n < ⊤` -/

/-- Gluing two `ContinuousOn` paths on `[0, 1]` that agree at the midpoint `γ₁ 1 = γ₂ 0`. -/
private lemma continuousOn_concat_paths {γ₁ γ₂ : ℝ → Plane}
    (h1 : ContinuousOn γ₁ (Set.Icc 0 1)) (h2 : ContinuousOn γ₂ (Set.Icc 0 1))
    (hmid : γ₁ 1 = γ₂ 0) :
    let γ : ℝ → Plane := fun t => if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1)
    ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = γ₁ 0 ∧ γ 1 = γ₂ 1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (∃ s ∈ Set.Icc (0 : ℝ) 1, γ t = γ₁ s) ∨ (∃ s ∈ Set.Icc (0 : ℝ) 1, γ t = γ₂ s) := by
  intro γ
  have hL : ContinuousOn (fun t : ℝ => γ₁ (2 * t)) (Set.Icc (0 : ℝ) (1 / 2)) :=
    h1.comp (continuous_const.mul continuous_id).continuousOn (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hR : ContinuousOn (fun t : ℝ => γ₂ (2 * t - 1)) (Set.Icc (1 / 2 : ℝ) 1) :=
    h2.comp ((continuous_const.mul continuous_id).sub continuous_const).continuousOn
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hcont : ContinuousOn γ (Set.Icc 0 1) := by
    have hcov : Set.Icc (0 : ℝ) 1 = Set.Icc 0 (1 / 2) ∪ Set.Icc (1 / 2) 1 := by
      ext t; simp only [Set.mem_Icc, Set.mem_union]
      constructor
      · intro ⟨h0, h1'⟩; by_cases h : t ≤ 1 / 2; exact Or.inl ⟨h0, h⟩; exact Or.inr ⟨by linarith, h1'⟩
      · rintro (⟨h0, h1'⟩ | ⟨h0, h1'⟩) <;> constructor <;> linarith
    have hγL : ContinuousOn γ (Set.Icc (0 : ℝ) (1 / 2)) :=
      hL.congr fun t ht => by dsimp only [γ]; simp only [ht.2, ↓reduceIte]
    have hγR : ContinuousOn γ (Set.Icc (1 / 2 : ℝ) 1) :=
      hR.congr fun t ht => by
        dsimp only [γ]
        by_cases hle : t ≤ 1 / 2
        · have ht_eq : t = 1 / 2 := le_antisymm hle ht.1
          rw [ht_eq]; norm_num; exact hmid
        · simp only [hle, ↓reduceIte]
    rw [hcov]
    exact ContinuousOn.union_of_isClosed hγL hγR isClosed_Icc isClosed_Icc
  refine ⟨hcont, by simp [γ], by norm_num [γ], fun t ht => ?_⟩
  by_cases hle : t ≤ 1 / 2
  · exact Or.inl ⟨2 * t, ⟨by linarith [ht.1], by linarith⟩, by dsimp only [γ]; simp only [hle, ↓reduceIte]⟩
  · exact Or.inr ⟨2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, by dsimp only [γ]; simp only [hle, ↓reduceIte]⟩

/-- Any `Relation.ReflTransGen (UnitAdj A)` walk from `u` to `v` lifts to a `ContinuousOn`
polygonal path `γ : [0, 1] → Plane` whose image is covered by unit-edge segments (or singletons)
within the walk's connected component. -/
private lemma exists_unitWalk_path {A : Finset Plane} {u v : Plane}
    (hu : u ∈ A) (hwalk : Relation.ReflTransGen (UnitAdj A) u v) :
    ∃ γ : ℝ → Plane, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = u ∧ γ 1 = v ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        ∃ x ∈ A, ∃ y ∈ A,
          Relation.ReflTransGen (UnitAdj A) u x ∧
          Relation.ReflTransGen (UnitAdj A) u y ∧
          (x = y ∨ dist x y = 1) ∧ γ s ∈ segment ℝ x y := by
  induction hwalk with
  | refl =>
    refine ⟨fun _ => u, continuousOn_const, rfl, rfl, fun s _ => ?_⟩
    exact ⟨u, hu, u, hu, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl,
      Or.inl rfl, left_mem_segment ℝ u u⟩
  | @tail w z hwz hadj ih =>
    obtain ⟨γ₁, h1cont, h10, h11, h1seg⟩ := ih
    let γ₂ : ℝ → Plane := fun t => (1 - t) • w + t • z
    have h2cont : ContinuousOn γ₂ (Set.Icc 0 1) :=
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)).continuousOn
    have h20 : γ₂ 0 = w := by simp [γ₂]
    have h21 : γ₂ 1 = z := by simp [γ₂]
    have hglue := continuousOn_concat_paths h1cont h2cont (h11.trans h20.symm)
    refine ⟨fun t => if t ≤ 1 / 2 then γ₁ (2 * t) else γ₂ (2 * t - 1),
      hglue.1, hglue.2.1.trans h10, hglue.2.2.1.trans h21, fun s hs => ?_⟩
    rcases hglue.2.2.2 s hs with ⟨r, hr, hEq⟩ | ⟨r, hr, hEq⟩
    · rw [hEq]; exact h1seg r hr
    · rw [hEq]
      refine ⟨w, hadj.1, z, hadj.2.1, hwz, Relation.ReflTransGen.tail hwz hadj,
        Or.inr hadj.2.2, ⟨1 - r, r, by linarith [hr.2], hr.1, by ring, rfl⟩⟩

private lemma not_mem_openSegment_of_unitEdge_ug {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {u v x : Plane}
    (hu : u ∈ A) (huv : dist u v = 1) (hx : x ∈ A) :
    x ∉ openSegment ℝ u v := by
  rintro ⟨a, b, ha, hb, hab, hxeq⟩
  have hsepD := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep
  have hxu : x ≠ u := by
    intro h; subst h
    have hdiff : b • (v - x) = 0 := by
      have h1 : a • x + b • v - (a + b) • x = b • (v - x) := by module
      rw [hab, one_smul] at h1
      rw [← h1, hxeq, sub_self]
    have hxv : x = v := (sub_eq_zero.1 ((smul_eq_zero.1 hdiff).resolve_left hb.ne')).symm
    rw [hxv, dist_self] at huv; norm_num at huv
  have hdist_xu : dist u x = b := by
    have hsub : u - x = (-b) • (v - u) := by
      rw [← hxeq]
      have h1 : (a + b) • u - (a • u + b • v) = (-b) • (v - u) := by module
      rwa [hab, one_smul] at h1
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hb,
      ← dist_eq_norm, dist_comm, huv, mul_one]
  have hge1 : (1 : ℝ) ≤ dist u x := hsepD hu hx hxu.symm
  linarith

private lemma mem_openSegment_or_eq_endpoints {u v z : Plane}
    (hz : z ∈ segment ℝ u v) : z = u ∨ z = v ∨ z ∈ openSegment ℝ u v := by
  rcases hz with ⟨a, b, ha, hb, hab, hzeq⟩
  by_cases ha0 : a = 0
  · right; left; rw [ha0, zero_smul, zero_add] at hzeq
    have hb1 : b = 1 := by linarith
    rw [hb1, one_smul] at hzeq; exact hzeq.symm
  · by_cases hb0 : b = 0
    · left; rw [hb0, zero_smul, add_zero] at hzeq
      have ha1 : a = 1 := by linarith
      rw [ha1, one_smul] at hzeq; exact hzeq.symm
    · right; right
      exact ⟨a, b, lt_of_le_of_ne ha (Ne.symm ha0), lt_of_le_of_ne hb (Ne.symm hb0), hab, hzeq⟩

/-- Cyclic arc of length `k + 1` on `Fin m` starting at `i₀`. -/
private def cyclicArc {m : ℕ} (hm0 : 0 < m) (i₀ : Fin m) (k : ℕ) : Finset (Fin m) :=
  (Finset.range (k + 1)).image (fun r => ⟨(i₀.1 + r) % m, Nat.mod_lt _ hm0⟩)

private lemma mem_cyclicArc_iff {m : ℕ} (hm0 : 0 < m) (i₀ : Fin m) (k : ℕ) (j : Fin m) :
    j ∈ cyclicArc hm0 i₀ k ↔ ∃ r ≤ k, j = ⟨(i₀.1 + r) % m, Nat.mod_lt _ hm0⟩ := by
  simp only [cyclicArc, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff, eq_comm]

private lemma cyclic_offset_unique {m : ℕ} (hm0 : 0 < m) (i₀ j : Fin m) :
    ∃ r < m, j = ⟨(i₀.1 + r) % m, Nat.mod_lt _ hm0⟩ := by
  refine ⟨(j.1 + m - i₀.1) % m, Nat.mod_lt _ hm0, Fin.ext ?_⟩
  have hi := i₀.2; have hj := j.2
  dsimp only
  rw [Nat.add_mod_mod]
  have hsum : i₀.1 + (j.1 + m - i₀.1) = j.1 + m := by omega
  rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- Zero-Hahn–Banach chord separator for any proper contiguous arc `cyclicArc hm0 i₀ k`
(`k < m - 1`) of a `CyclicPoly`: a single nonzero vector `u` satisfies `⟪P.v i - P.v j, u⟫ < 0`
for every `i` in the arc and every `j` outside the arc. -/
private lemma exists_cyclicArc_separator {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    (i₀ : Fin m) {k : ℕ} (hk : k < m - 1) :
    ∃ u : Plane, u ≠ 0 ∧
      ∀ i ∈ cyclicArc (by have := P.hm; omega : 0 < m) i₀ k,
      ∀ j : Fin m, j ∉ cyclicArc (by have := P.hm; omega : 0 < m) i₀ k →
        inner ℝ (P.v i - P.v j) u < 0 := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  have hpos_k : ∀ (j₀ : Fin m) (k' : ℕ), 1 ≤ k' → k' < m - 1 →
      ∃ u : Plane, u ≠ 0 ∧
        ∀ i ∈ cyclicArc hm0 j₀ k', ∀ j : Fin m, j ∉ cyclicArc hm0 j₀ k' →
          inner ℝ (P.v i - P.v j) u < 0 := by
    intro j₀ k' hk1 hk'
    set j_end : Fin m := ⟨(j₀.1 + k') % m, Nat.mod_lt _ hm0⟩
    set a : Plane := P.v j₀
    set b : Plane := P.v j_end
    set u : Plane := perp2UG (b - a)
    have hj_ne : j_end ≠ j₀ := by
      intro h; have hv := congrArg Fin.val h; dsimp [j_end] at hv
      have h1 : (j₀.1 + k') % m = j₀.1 % m := by rw [hv, Nat.mod_eq_of_lt j₀.2]
      have : k' % m = 0 := by
        have hlt : k' < m := by omega
        by_cases hsum : j₀.1 + k' < m
        · rw [Nat.mod_eq_of_lt hsum, Nat.mod_eq_of_lt j₀.2] at h1; omega
        · rw [Nat.mod_eq_sub_mod (by omega : m ≤ j₀.1 + k'),
            Nat.mod_eq_of_lt (by omega : j₀.1 + k' - m < m), Nat.mod_eq_of_lt j₀.2] at h1; omega
      rw [Nat.mod_eq_of_lt (by omega : k' < m)] at this; omega
    have hu_ne : u ≠ 0 := by
      intro h0
      have hba : b - a = 0 := by
        apply plane_ext_ug
        · have := congrArg (fun z : Plane => z 1) h0
          simp only [u, perp2UG, PiLp.sub_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
            PiLp.zero_apply] at this
          simpa [PiLp.sub_apply] using this
        · have := congrArg (fun z : Plane => z 0) h0
          simp only [u, perp2UG, PiLp.sub_apply, Matrix.cons_val_zero, PiLp.zero_apply] at this
          have h1 : b 1 - a 1 = 0 := by linarith
          simpa [PiLp.sub_apply] using h1
      exact hj_ne (P.v_inj (sub_eq_zero.1 hba))
    refine ⟨u, hu_ne, fun i hi j hj => ?_⟩
    rw [inner_perp2UG_right]
    have hpi : det2 (b - a) (P.v i - a) ≤ 0 := by
      rcases (mem_cyclicArc_iff hm0 j₀ k' i).1 hi with ⟨r, hr, rfl⟩
      by_cases hr0 : r = 0
      · subst hr0
        have : (⟨(j₀.1 + 0) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j₀ :=
          Fin.ext (by simp [Nat.mod_eq_of_lt j₀.2])
        rw [this]; simp [a, det2]
      · by_cases hrk : r = k'
        · subst hrk; change det2 (b - a) (b - a) ≤ 0; simp only [det2]; linarith
        · have hpos := Eleven.cyclicPoly_det_triple_pos P j₀ (a := r) (b := k')
            (by omega) (by omega) (by omega)
          have hanti : det2 (b - a) (P.v ⟨(j₀.1 + r) % m, Nat.mod_lt _ hm0⟩ - a) =
              -det2 (P.v ⟨(j₀.1 + r) % m, Nat.mod_lt _ hm0⟩ - a) (b - a) := by
            simp only [det2]; ring
          linarith
    have hqj : 0 < det2 (b - a) (P.v j - a) := by
      obtain ⟨s, hs_lt, rfl⟩ := cyclic_offset_unique hm0 j₀ j
      have hs_gt : k' < s := by
        by_contra hle; push Not at hle
        exact hj ((mem_cyclicArc_iff hm0 j₀ k' _).2 ⟨s, hle, rfl⟩)
      exact Eleven.cyclicPoly_det_triple_pos P j₀ (a := k') (b := s) (by omega) hs_gt hs_lt
    have hlin : det2 (b - a) (P.v i - P.v j) =
        det2 (b - a) (P.v i - a) - det2 (b - a) (P.v j - a) := by
      simp only [det2, PiLp.sub_apply]; ring
    linarith
  by_cases hk0 : k = 0
  · subst hk0
    set j₀' : Fin m := ⟨(i₀.1 + 1) % m, Nat.mod_lt _ hm0⟩
    obtain ⟨u', hu'_ne, hu'⟩ := hpos_k j₀' (m - 2) (by omega) (by omega)
    refine ⟨-u', neg_ne_zero.2 hu'_ne, fun i hi j hj => ?_⟩
    have hi_eq : i = i₀ := by
      rcases (mem_cyclicArc_iff hm0 i₀ 0 i).1 hi with ⟨r, hr, rfl⟩
      have hr0 : r = 0 := by omega
      subst hr0; exact Fin.ext (by simp [Nat.mod_eq_of_lt i₀.2])
    rw [hi_eq]
    have hi_not : i₀ ∉ cyclicArc hm0 j₀' (m - 2) := by
      intro hmem
      rcases (mem_cyclicArc_iff hm0 j₀' (m - 2) i₀).1 hmem with ⟨r, hr, hEq⟩
      have hv := congrArg Fin.val hEq
      dsimp [j₀'] at hv
      rw [Nat.mod_add_mod, add_assoc] at hv
      have hlt : 1 + r < m := by omega
      by_cases hsum : i₀.1 + (1 + r) < m
      · rw [Nat.mod_eq_of_lt hsum] at hv; omega
      · rw [Nat.mod_eq_sub_mod (by omega : m ≤ i₀.1 + (1 + r)),
          Nat.mod_eq_of_lt (by omega : i₀.1 + (1 + r) - m < m)] at hv; omega
    have hj_mem : j ∈ cyclicArc hm0 j₀' (m - 2) := by
      obtain ⟨s, hs_lt, rfl⟩ := cyclic_offset_unique hm0 i₀ j
      have hs0 : s ≠ 0 := fun h => hj ((mem_cyclicArc_iff hm0 i₀ 0 _).2
        ⟨0, le_rfl, Fin.ext (by simp [h])⟩)
      refine (mem_cyclicArc_iff hm0 j₀' (m - 2) _).2 ⟨s - 1, by omega, Fin.ext ?_⟩
      dsimp [j₀']
      rw [Nat.mod_add_mod, add_assoc, show 1 + (s - 1) = s by omega]
    have hlt := hu' j hj_mem i₀ hi_not
    rw [inner_neg_right, show P.v i₀ - P.v j = -(P.v j - P.v i₀) by abel, inner_neg_left, neg_neg]
    exact hlt
  · exact hpos_k i₀ k (by omega) hk

/-- **Disconnected Unit-Distance Graph Forces `h n = ⊤` (`h_eq_top_of_not_isUnitGraphConnected`):**
If an `n`-minimiser `A` has a disconnected unit-distance graph (`¬ IsUnitGraphConnected A`),
then `Erdos103.h n = ⊤`. Holds for all `n : ℕ`. -/
theorem h_eq_top_of_not_isUnitGraphConnected {n : ℕ} {A : Finset Plane}
    (hA : IsMinimiser n A) (hdisconn : ¬ IsUnitGraphConnected A) :
    h n = ⊤ := by
  -- Small `n ≤ 2` cases are automatically unit-graph connected, contradicting `hdisconn`.
  by_cases hn3 : n < 3
  · exfalso; apply hdisconn
    intro p hp q hq
    by_cases hpq : p = q
    · subst hpq; exact Relation.ReflTransGen.refl
    · have h2 : n = 2 := by
        have h2le : 2 ≤ A.card := Finset.one_lt_card.2 ⟨p, hp, q, hq, hpq⟩
        rw [hA.1.1] at h2le; omega
      have hdiam1 : Metric.diam (A : Set Plane) = 1 := by
        rw [hA.diam_eq, h2, minDiam_two]
      have hsepD := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
      have hge1 : 1 ≤ dist p q := hsepD hp hq hpq
      have hle1 : dist p q ≤ 1 := by
        rw [← hdiam1]; exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
      exact Relation.ReflTransGen.single ⟨hp, hq, le_antisymm hle1 hge1⟩
  push Not at hn3
  set E : Finset Plane := BezdekFodor8.extremePts A
  have hncol : ¬ Collinear ℝ (A : Set Plane) := not_collinear_of_isMinimiser_three hn3 hA
  have hm3 : 3 ≤ E.card := three_le_card_extremePts_of_not_collinear hncol
  set m : ℕ := E.card
  have hm0 : 0 < m := by omega
  obtain ⟨P⟩ := BezdekFodor8.exists_cyclicPoly hm3 rfl
    (fun v hv => BezdekFodor8.notMem_convexHull_erase_of_mem_extremePts hv)
  -- Unit-graph connected component of `x ∈ A`.
  let comp : Plane → Finset Plane := fun x =>
    A.filter (fun y => Relation.ReflTransGen (UnitAdj A) x y)
  have hcomp_self : ∀ x ∈ A, x ∈ comp x := fun x hx =>
    Finset.mem_filter.2 ⟨hx, Relation.ReflTransGen.refl⟩
  have hcomp_sub : ∀ x, comp x ⊆ A := fun _ => Finset.filter_subset _ _
  have hcomp_closed : ∀ x p q, p ∈ comp x → q ∈ A → dist p q = 1 → q ∈ comp x := fun x p q hp hq hd =>
    Finset.mem_filter.2 ⟨hq, Relation.ReflTransGen.tail (Finset.mem_filter.1 hp).2
      ⟨(Finset.mem_filter.1 hp).1, hq, hd⟩⟩
  have hcomp_disj : ∀ x y, y ∈ A → y ∉ comp x → ∀ z ∈ comp x, z ∉ comp y := fun x y hyA hnot z hzx hzy =>
    hnot (Finset.mem_filter.2 ⟨hyA,
      Relation.ReflTransGen.trans (Finset.mem_filter.1 hzx).2
        (reflTransGen_unitAdj_symm (Finset.mem_filter.1 hzy).2)⟩)
  -- Case 1: some component `C = comp x₀` is disjoint from `E` (purely interior component!).
  by_cases hex_int : ∃ x₀ ∈ A, comp x₀ ∩ E = ∅
  · obtain ⟨x₀, hx₀A, hdisjE⟩ := hex_int
    set C : Finset Plane := comp x₀
    let e0 : Plane := !₂[1, 0]
    have he0_ne : e0 ≠ 0 := by
      intro h; have := congrArg (fun z : Plane => z 0) h; simp [e0] at this
    let v : Plane → Plane := fun z => if z ∈ C then e0 else 0
    have hy₀ : ∃ y₀ ∈ A, y₀ ∉ C := by
      refine ⟨P.v ⟨0, hm0⟩, BezdekFodor8.extremePts_subset A (P.v_mem ⟨0, hm0⟩), fun hmem => ?_⟩
      have : P.v ⟨0, hm0⟩ ∈ C ∩ E := Finset.mem_inter.2 ⟨hmem, P.v_mem ⟨0, hm0⟩⟩
      rw [hdisjE] at this; exact Finset.notMem_empty _ this
    obtain ⟨y₀, hy₀A, hy₀C⟩ := hy₀
    refine collective_linear_release_h_eq_top hA v ?_ ?_ ?_
    · have hx₀C : x₀ ∈ C := hcomp_self x₀ hx₀A
      exact ⟨x₀, hx₀A, y₀, hy₀A, by simp [v, hx₀C, hy₀C, he0_ne]⟩
    · intro p hp q hq _ hd
      have hiff : p ∈ C ↔ q ∈ C :=
        ⟨fun hpC => hcomp_closed x₀ p q hpC hq hd,
         fun hqC => hcomp_closed x₀ q p hqC hp (by rw [dist_comm]; exact hd)⟩
      have hveq : v p = v q := by dsimp [v]; simp [hiff]
      rw [hveq, sub_self, inner_zero_right]
    · intro p hp q hq _ hd
      have hpE : p ∈ E := mem_extremePts_of_diamPartner_nonempty hp hq hd
      have hqE : q ∈ E := mem_extremePts_of_diamPartner_nonempty hq hp (by rw [dist_comm]; exact hd)
      have hpC : p ∉ C := fun h => by
        have : p ∈ C ∩ E := Finset.mem_inter.2 ⟨h, hpE⟩
        rw [hdisjE] at this; exact Finset.notMem_empty _ this
      have hqC : q ∉ C := fun h => by
        have : q ∈ C ∩ E := Finset.mem_inter.2 ⟨h, hqE⟩
        rw [hdisjE] at this; exact Finset.notMem_empty _ this
      right; simp [v, hpC, hqC]
  -- Case 2: every component `comp x` (`x ∈ A`) meets `E`!
  push Not at hex_int
  let idxSet : Plane → Finset (Fin m) := fun x =>
    Finset.univ.filter (fun i : Fin m => P.v i ∈ comp x)
  have hidx_ne : ∀ x ∈ A, (idxSet x).Nonempty := by
    intro x hx
    obtain ⟨e, he⟩ := hex_int x hx
    obtain ⟨i, hi⟩ := P.v_surj e (Finset.mem_inter.1 he).2
    exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi.symm ▸ (Finset.mem_inter.1 he).1⟩⟩
  have hidx_proper : ∀ x ∈ A, ∃ j : Fin m, j ∉ idxSet x := by
    intro x hx
    -- Because `¬ IsUnitGraphConnected A`, some `y ∈ A` is not in `comp x`, so `comp y` is disjoint from `comp x`.
    have hex_y : ∃ y ∈ A, y ∉ comp x := by
      by_contra hall; push Not at hall
      apply hdisconn
      intro p hp q hq
      exact Relation.ReflTransGen.trans
        (reflTransGen_unitAdj_symm (Finset.mem_filter.1 (hall p hp)).2)
        (Finset.mem_filter.1 (hall q hq)).2
    obtain ⟨y, hyA, hyNot⟩ := hex_y
    obtain ⟨j, hj⟩ := hidx_ne y hyA
    refine ⟨j, fun hmem => ?_⟩
    exact hcomp_disj x y hyA hyNot (P.v j) (Finset.mem_filter.1 hmem).2 (Finset.mem_filter.1 hj).2
  -- Key Non-Interleaving Lemma: two disjoint components CANNOT alternate on `P`.
  have hno_interleave : ∀ x₁ ∈ A, ∀ x₂ ∈ A, x₂ ∉ comp x₁ →
      ∀ (i₀ : Fin m) {a b c : ℕ}, 0 < a → a < b → b < c → c < m →
        i₀ ∈ idxSet x₁ →
        (⟨(i₀.1 + b) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ idxSet x₁ →
        (⟨(i₀.1 + a) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ idxSet x₂ →
        (⟨(i₀.1 + c) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ idxSet x₂ → False := by
    intro x₁ hx1 x₂ hx2 hnot i₀ a b c ha hab hbc hc hp1 hp2 hq1 hq2
    set p₁ := P.v i₀
    set p₂ := P.v ⟨(i₀.1 + b) % m, Nat.mod_lt _ hm0⟩
    set q₁ := P.v ⟨(i₀.1 + a) % m, Nat.mod_lt _ hm0⟩
    set q₂ := P.v ⟨(i₀.1 + c) % m, Nat.mod_lt _ hm0⟩
    have hp1C : p₁ ∈ comp x₁ := (Finset.mem_filter.1 hp1).2
    have hp2C : p₂ ∈ comp x₁ := (Finset.mem_filter.1 hp2).2
    have hq1C : q₁ ∈ comp x₂ := (Finset.mem_filter.1 hq1).2
    have hq2C : q₂ ∈ comp x₂ := (Finset.mem_filter.1 hq2).2
    have hwalk1 : Relation.ReflTransGen (UnitAdj A) p₁ p₂ :=
      Relation.ReflTransGen.trans (reflTransGen_unitAdj_symm (Finset.mem_filter.1 hp1C).2)
        (Finset.mem_filter.1 hp2C).2
    have hwalk2 : Relation.ReflTransGen (UnitAdj A) q₁ q₂ :=
      Relation.ReflTransGen.trans (reflTransGen_unitAdj_symm (Finset.mem_filter.1 hq1C).2)
        (Finset.mem_filter.1 hq2C).2
    obtain ⟨γ₁, hγ1c, hγ10, hγ11, hγ1s⟩ := exists_unitWalk_path (Finset.mem_filter.1 hp1C).1 hwalk1
    obtain ⟨γ₂, hγ2c, hγ20, hγ21, hγ2s⟩ := exists_unitWalk_path (Finset.mem_filter.1 hq1C).1 hwalk2
    have hC1_sub : ∀ z ∈ comp x₁, z ∈ (A.erase q₁).erase q₂ := fun z hz => by
      refine Finset.mem_erase.2 ⟨fun h => hcomp_disj x₁ x₂ hx2 hnot z hz (h ▸ hq2C),
        Finset.mem_erase.2 ⟨fun h => hcomp_disj x₁ x₂ hx2 hnot z hz (h ▸ hq1C),
          (Finset.mem_filter.1 hz).1⟩⟩
    have hC2_sub : ∀ z ∈ comp x₂, z ∈ (A.erase p₁).erase p₂ := fun z hz => by
      refine Finset.mem_erase.2 ⟨fun h => hcomp_disj x₁ x₂ hx2 hnot p₂ hp2C (h ▸ hz),
        Finset.mem_erase.2 ⟨fun h => hcomp_disj x₁ x₂ hx2 hnot p₁ hp1C (h ▸ hz),
          (Finset.mem_filter.1 hz).1⟩⟩
    have hγ1_hull : Set.MapsTo γ₁ (Set.Icc 0 1)
        (convexHull ℝ (((A.erase q₁).erase q₂ : Finset Plane) : Set Plane)) := by
      intro s hs
      obtain ⟨u, huA, v, hvA, hwu, hwv, _, hseg⟩ := hγ1s s hs
      have huC : u ∈ comp x₁ := Finset.mem_filter.2 ⟨huA, Relation.ReflTransGen.trans (Finset.mem_filter.1 hp1C).2 hwu⟩
      have hvC : v ∈ comp x₁ := Finset.mem_filter.2 ⟨hvA, Relation.ReflTransGen.trans (Finset.mem_filter.1 hp1C).2 hwv⟩
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (Finset.mem_coe.2 (hC1_sub u huC)))
        (subset_convexHull ℝ _ (Finset.mem_coe.2 (hC1_sub v hvC))) hseg
    have hγ2_hull : Set.MapsTo γ₂ (Set.Icc 0 1)
        (convexHull ℝ (((A.erase p₁).erase p₂ : Finset Plane) : Set Plane)) := by
      intro s hs
      obtain ⟨u, huA, v, hvA, hwu, hwv, _, hseg⟩ := hγ2s s hs
      have huC : u ∈ comp x₂ := Finset.mem_filter.2 ⟨huA, Relation.ReflTransGen.trans (Finset.mem_filter.1 hq1C).2 hwu⟩
      have hvC : v ∈ comp x₂ := Finset.mem_filter.2 ⟨hvA, Relation.ReflTransGen.trans (Finset.mem_filter.1 hq1C).2 hwv⟩
      exact (convex_convexHull ℝ _).segment_subset
        (subset_convexHull ℝ _ (Finset.mem_coe.2 (hC2_sub u huC)))
        (subset_convexHull ℝ _ (Finset.mem_coe.2 (hC2_sub v hvC))) hseg
    obtain ⟨s, hs, t, ht, hmeet⟩ :=
      not_disjoint_continuous_paths_alternating_on_cyclicPoly P i₀ ha hab hbc hc
        hγ1c hγ2c hγ10 hγ11 hγ20 hγ21 hγ1_hull hγ2_hull
    obtain ⟨u₁, hu1A, v₁, hv1A, hwu1, hwv1, hd1, hseg1⟩ := hγ1s s hs
    obtain ⟨u₂, hu2A, v₂, hv2A, hwu2, hwv2, hd2, hseg2⟩ := hγ2s t ht
    have hu1C : u₁ ∈ comp x₁ := Finset.mem_filter.2 ⟨hu1A, Relation.ReflTransGen.trans (Finset.mem_filter.1 hp1C).2 hwu1⟩
    have hv1C : v₁ ∈ comp x₁ := Finset.mem_filter.2 ⟨hv1A, Relation.ReflTransGen.trans (Finset.mem_filter.1 hp1C).2 hwv1⟩
    have hu2C : u₂ ∈ comp x₂ := Finset.mem_filter.2 ⟨hu2A, Relation.ReflTransGen.trans (Finset.mem_filter.1 hq1C).2 hwu2⟩
    have hv2C : v₂ ∈ comp x₂ := Finset.mem_filter.2 ⟨hv2A, Relation.ReflTransGen.trans (Finset.mem_filter.1 hq1C).2 hwv2⟩
    have hne12 : ∀ a1 ∈ comp x₁, ∀ a2 ∈ comp x₂, a1 ≠ a2 := fun a1 h1 a2 h2 heq =>
      hcomp_disj x₁ x₂ hx2 hnot a1 h1 (heq ▸ h2)
    rw [← hmeet] at hseg2
    rcases mem_openSegment_or_eq_endpoints hseg1 with h1 | h1 | h1 <;>
    rcases mem_openSegment_or_eq_endpoints hseg2 with h2 | h2 | h2
    · exact hne12 u₁ hu1C u₂ hu2C (h1.symm.trans h2)
    · exact hne12 u₁ hu1C v₂ hv2C (h1.symm.trans h2)
    · rcases hd2 with rfl | hd2'
      · rw [openSegment_same] at h2; exact hne12 u₁ hu1C u₂ hu2C (h1.symm.trans h2)
      · exact not_mem_openSegment_of_unitEdge_ug hA.1.2 hu2A hd2' hu1A (h1 ▸ h2)
    · exact hne12 v₁ hv1C u₂ hu2C (h1.symm.trans h2)
    · exact hne12 v₁ hv1C v₂ hv2C (h1.symm.trans h2)
    · rcases hd2 with rfl | hd2'
      · rw [openSegment_same] at h2; exact hne12 v₁ hv1C u₂ hu2C (h1.symm.trans h2)
      · exact not_mem_openSegment_of_unitEdge_ug hA.1.2 hu2A hd2' hv1A (h1 ▸ h2)
    · rcases hd1 with rfl | hd1'
      · rw [openSegment_same] at h1; exact hne12 u₁ hu1C u₂ hu2C (h1.symm.trans h2)
      · exact not_mem_openSegment_of_unitEdge_ug hA.1.2 hu1A hd1' hu2A (h2 ▸ h1)
    · rcases hd1 with rfl | hd1'
      · rw [openSegment_same] at h1; exact hne12 u₁ hu1C v₂ hv2C (h1.symm.trans h2)
      · exact not_mem_openSegment_of_unitEdge_ug hA.1.2 hu1A hd1' hv2A (h2 ▸ h1)
    · rcases hd1 with rfl | hd1'
      · rw [openSegment_same] at h1
        rcases hd2 with rfl | hd2'
        · rw [openSegment_same] at h2; exact hne12 u₁ hu1C u₂ hu2C (h1.symm.trans h2)
        · exact not_mem_openSegment_of_unitEdge_ug hA.1.2 hu2A hd2' hu1A (h1 ▸ h2)
      · rcases hd2 with rfl | hd2'
        · rw [openSegment_same] at h2
          exact not_mem_openSegment_of_unitEdge_ug hA.1.2 hu1A hd1' hu2A (h2 ▸ h1)
        · have huv1 : u₁ ≠ v₁ := fun h => by rw [h, dist_self] at hd1'; norm_num at hd1'
          have huv2 : u₂ ≠ v₂ := fun h => by rw [h, dist_self] at hd2'; norm_num at hd2'
          have he1 : s(u₁, v₁) ∈ incidentUnitEdges A A :=
            mem_incidentUnitEdges_iff.2 ⟨hu1A, hv1A, huv1, hd1', Or.inl hu1A⟩
          have he2 : s(u₂, v₂) ∈ incidentUnitEdges A A :=
            mem_incidentUnitEdges_iff.2 ⟨hu2A, hv2A, huv2, hd2', Or.inl hu2A⟩
          have he_ne : s(u₁, v₁) ≠ s(u₂, v₂) := fun hEq => by
            rcases Sym2.eq_iff.1 hEq with ⟨h, _⟩ | ⟨h, _⟩
            · exact hne12 u₁ hu1C u₂ hu2C h
            · exact hne12 u₁ hu1C v₂ hv2C h
          exact Set.disjoint_left.1
            (disjoint_openSegment_of_unitEdges hA.1.2 he1 he2 he_ne rfl rfl) h1 h2
  -- Minimal-span component extraction via `Nat.find` on arc span `k`.
  have hex_span : ∃ k : ℕ, ∃ x ∈ A, ∃ i₀ : Fin m, idxSet x ⊆ cyclicArc hm0 i₀ k := by
    obtain ⟨x₀, hx₀⟩ : A.Nonempty := Finset.card_pos.1 (by rw [hA.1.1]; omega)
    obtain ⟨j_out, hj_out⟩ := hidx_proper x₀ hx₀
    set i₀ : Fin m := ⟨(j_out.1 + 1) % m, Nat.mod_lt _ hm0⟩
    refine ⟨m - 2, x₀, hx₀, i₀, fun j hj => ?_⟩
    obtain ⟨s, hs_lt, rfl⟩ := cyclic_offset_unique hm0 j_out j
    have hs0 : s ≠ 0 := fun h => hj_out (by
      have : (⟨(j_out.1 + s) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j_out :=
        Fin.ext (by simp [h, Nat.mod_eq_of_lt j_out.2])
      rwa [← this])
    refine (mem_cyclicArc_iff hm0 i₀ (m - 2) _).2 ⟨s - 1, by omega, Fin.ext ?_⟩
    dsimp [i₀]; rw [Nat.mod_add_mod, add_assoc, show 1 + (s - 1) = s by omega]
  set k_min : ℕ := Nat.find hex_span
  have hk_min_spec : ∃ x ∈ A, ∃ i₀ : Fin m, idxSet x ⊆ cyclicArc hm0 i₀ k_min :=
    Nat.find_spec hex_span
  have hk_min_le : k_min ≤ m - 2 := by
    obtain ⟨x₀, hx₀⟩ : A.Nonempty := Finset.card_pos.1 (by rw [hA.1.1]; omega)
    obtain ⟨j_out, hj_out⟩ := hidx_proper x₀ hx₀
    set i₀ : Fin m := ⟨(j_out.1 + 1) % m, Nat.mod_lt _ hm0⟩
    refine Nat.find_min' hex_span ⟨x₀, hx₀, i₀, fun j hj => ?_⟩
    obtain ⟨s, hs_lt, rfl⟩ := cyclic_offset_unique hm0 j_out j
    have hs0 : s ≠ 0 := fun h => hj_out (by
      have : (⟨(j_out.1 + s) % m, Nat.mod_lt _ hm0⟩ : Fin m) = j_out :=
        Fin.ext (by simp [h, Nat.mod_eq_of_lt j_out.2])
      rwa [← this])
    refine (mem_cyclicArc_iff hm0 i₀ (m - 2) _).2 ⟨s - 1, by omega, Fin.ext ?_⟩
    dsimp [i₀]; rw [Nat.mod_add_mod, add_assoc, show 1 + (s - 1) = s by omega]
  obtain ⟨x_star, hx_starA, i₀, hsub_arc⟩ := hk_min_spec
  -- Show `idxSet x_star = cyclicArc hm0 i₀ k_min` (no internal gaps by minimality + non-interleaving!).
  have hidx_eq_arc : idxSet x_star = cyclicArc hm0 i₀ k_min := by
    apply Finset.Subset.antisymm hsub_arc
    -- First, both endpoints `i₀` and `i₀ + k_min` belong to `idxSet x_star`.
    have hi0_mem : i₀ ∈ idxSet x_star := by
      by_cases hk0 : k_min = 0
      · obtain ⟨j, hj⟩ := hidx_ne x_star hx_starA
        rcases (mem_cyclicArc_iff hm0 i₀ k_min j).1 (hsub_arc hj) with ⟨r, hr, rfl⟩
        have hr0 : r = 0 := by omega
        have heq : (⟨(i₀.1 + r) % m, Nat.mod_lt _ hm0⟩ : Fin m) = i₀ :=
          Fin.ext (by simp [hr0, Nat.mod_eq_of_lt i₀.2])
        rwa [← heq]
      · by_contra hnot0
        have hlt : k_min - 1 < k_min := by omega
        apply Nat.find_min hex_span hlt
        refine ⟨x_star, hx_starA, ⟨(i₀.1 + 1) % m, Nat.mod_lt _ hm0⟩, fun j hj => ?_⟩
        rcases (mem_cyclicArc_iff hm0 i₀ k_min j).1 (hsub_arc hj) with ⟨r, hr, rfl⟩
        have hr0 : r ≠ 0 := fun h => hnot0 (by
          have : (⟨(i₀.1 + r) % m, Nat.mod_lt _ hm0⟩ : Fin m) = i₀ :=
            Fin.ext (by simp [h, Nat.mod_eq_of_lt i₀.2])
          rwa [← this])
        refine (mem_cyclicArc_iff hm0 _ (k_min - 1) _).2 ⟨r - 1, by omega, Fin.ext ?_⟩
        dsimp only; rw [Nat.mod_add_mod, add_assoc, show 1 + (r - 1) = r by omega]
    have hik_mem : (⟨(i₀.1 + k_min) % m, Nat.mod_lt _ hm0⟩ : Fin m) ∈ idxSet x_star := by
      by_cases hk0 : k_min = 0
      · have heq : (⟨(i₀.1 + k_min) % m, Nat.mod_lt _ hm0⟩ : Fin m) = i₀ :=
          Fin.ext (by simp [hk0, Nat.mod_eq_of_lt i₀.2])
        rwa [heq]
      · by_contra hnotk
        have hlt : k_min - 1 < k_min := by omega
        apply Nat.find_min hex_span hlt
        refine ⟨x_star, hx_starA, i₀, fun j hj => ?_⟩
        rcases (mem_cyclicArc_iff hm0 i₀ k_min j).1 (hsub_arc hj) with ⟨r, hr, rfl⟩
        have hrk : r ≠ k_min := fun h => hnotk (h ▸ hj)
        exact (mem_cyclicArc_iff hm0 i₀ (k_min - 1) _).2 ⟨r, by omega, rfl⟩
    intro j hj
    rcases (mem_cyclicArc_iff hm0 i₀ k_min j).1 hj with ⟨r, hr, rfl⟩
    by_cases hr0 : r = 0
    · have : (⟨(i₀.1 + r) % m, Nat.mod_lt _ hm0⟩ : Fin m) = i₀ :=
        Fin.ext (by simp [hr0, Nat.mod_eq_of_lt i₀.2])
      rwa [this]
    · by_cases hrk : r = k_min
      · rwa [hrk]
      · by_contra hnotj
        -- Internal gap `0 < r < k_min`! Its component `comp y` must fit strictly inside `arc(i₀+1, k_min-2)`.
        set y : Plane := P.v ⟨(i₀.1 + r) % m, Nat.mod_lt _ hm0⟩
        have hyA : y ∈ A := BezdekFodor8.extremePts_subset A (P.v_mem _)
        have hy_notC : y ∉ comp x_star := fun h =>
          hnotj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        have hlt : k_min - 2 < k_min := by omega
        apply Nat.find_min hex_span hlt
        refine ⟨y, hyA, ⟨(i₀.1 + 1) % m, Nat.mod_lt _ hm0⟩, fun j' hj' => ?_⟩
        obtain ⟨c, hc_lt, rfl⟩ := cyclic_offset_unique hm0 i₀ j'
        have hc_not0 : c ≠ 0 := fun h => by
          have : (⟨(i₀.1 + c) % m, Nat.mod_lt _ hm0⟩ : Fin m) = i₀ :=
            Fin.ext (by simp [h, Nat.mod_eq_of_lt i₀.2])
          rw [this] at hj'
          exact hcomp_disj x_star y hyA hy_notC (P.v i₀)
            (Finset.mem_filter.1 hi0_mem).2 (Finset.mem_filter.1 hj').2
        have hc_notk : c ≠ k_min := fun h => by
          rw [h] at hj'
          exact hcomp_disj x_star y hyA hy_notC (P.v ⟨(i₀.1 + k_min) % m, Nat.mod_lt _ hm0⟩)
            (Finset.mem_filter.1 hik_mem).2 (Finset.mem_filter.1 hj').2
        have hc_le : c < k_min := by
          by_contra hge; push Not at hge
          have hgt : k_min < c := lt_of_le_of_ne hge (Ne.symm hc_notk)
          exact hno_interleave x_star hx_starA y hyA hy_notC i₀ (by omega) (by omega) hgt hc_lt
            hi0_mem hik_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hcomp_self y hyA⟩) hj'
        refine (mem_cyclicArc_iff hm0 _ (k_min - 2) _).2 ⟨c - 1, by omega, Fin.ext ?_⟩
        dsimp only; rw [Nat.mod_add_mod, add_assoc, show 1 + (c - 1) = c by omega]
  -- Translate `comp x_star` along the contiguous-arc chord separator `u`!
  obtain ⟨u, hu_ne, hu_sep⟩ := exists_cyclicArc_separator P i₀ (by omega : k_min < m - 1)
  set C : Finset Plane := comp x_star
  let v : Plane → Plane := fun z => if z ∈ C then u else 0
  obtain ⟨j_out, hj_out⟩ := hidx_proper x_star hx_starA
  have hy_out_A : P.v j_out ∈ A := BezdekFodor8.extremePts_subset A (P.v_mem j_out)
  have hy_out_notC : P.v j_out ∉ C := fun h =>
    hj_out (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  refine collective_linear_release_h_eq_top hA v ?_ ?_ ?_
  · exact ⟨x_star, hx_starA, P.v j_out, hy_out_A, by simp [v, C, hcomp_self x_star hx_starA, hy_out_notC, hu_ne]⟩
  · intro p hp q hq _ hd
    have hiff : p ∈ C ↔ q ∈ C :=
      ⟨fun hpC => hcomp_closed x_star p q hpC hq hd,
       fun hqC => hcomp_closed x_star q p hqC hp (by rw [dist_comm]; exact hd)⟩
    have hveq : v p = v q := by dsimp [v]; simp [hiff]
    rw [hveq, sub_self, inner_zero_right]
  · intro p hp q hq _ hd
    have hpE : p ∈ E := mem_extremePts_of_diamPartner_nonempty hp hq hd
    have hqE : q ∈ E := mem_extremePts_of_diamPartner_nonempty hq hp (by rw [dist_comm]; exact hd)
    by_cases hpC : p ∈ C <;> by_cases hqC : q ∈ C
    · right; simp [v, hpC, hqC]
    · left
      obtain ⟨ip, rfl⟩ := P.v_surj p hpE
      obtain ⟨iq, rfl⟩ := P.v_surj q hqE
      have hip : ip ∈ cyclicArc hm0 i₀ k_min := by
        rw [← hidx_eq_arc]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hpC⟩
      have hiq : iq ∉ cyclicArc hm0 i₀ k_min := by
        rw [← hidx_eq_arc]; intro h; exact hqC (Finset.mem_filter.1 h).2
      simpa [v, hpC, hqC] using hu_sep ip hip iq hiq
    · left
      obtain ⟨ip, rfl⟩ := P.v_surj p hpE
      obtain ⟨iq, rfl⟩ := P.v_surj q hqE
      have hiq : iq ∈ cyclicArc hm0 i₀ k_min := by
        rw [← hidx_eq_arc]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hqC⟩
      have hip : ip ∉ cyclicArc hm0 i₀ k_min := by
        rw [← hidx_eq_arc]; intro h; exact hpC (Finset.mem_filter.1 h).2
      have hlt := hu_sep iq hiq ip hip
      have hre : inner ℝ (P.v ip - P.v iq) (v (P.v ip) - v (P.v iq)) = inner ℝ (P.v iq - P.v ip) u := by
        simp only [v, hpC, hqC, ↓reduceIte, zero_sub, inner_neg_right]
        rw [show P.v ip - P.v iq = -(P.v iq - P.v ip) by abel, inner_neg_left, neg_neg]
      rwa [hre]
    · right; simp [v, hpC, hqC]

/-- **Universal Unit-Graph Connectivity Under `h n < ⊤` (`isConnected_unitGraph_of_h_lt_top`):**
For EVERY `n : ℕ` with `Erdos103.h n < ⊤`, every `n`-minimiser `A` has a connected
unit-distance graph (`IsUnitGraphConnected A`). -/
theorem isConnected_unitGraph_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    IsUnitGraphConnected A := by
  by_contra hdisconn
  have htop : h n = ⊤ := h_eq_top_of_not_isUnitGraphConnected hA hdisconn
  rw [htop] at hh
  exact lt_irrefl _ hh

end Erdos103
