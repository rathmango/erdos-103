/-
Copyright (c) 2026 Mingyu Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.BezdekFodor8
public import Erdos103.Caging
public import Erdos103.Release
public import Erdos103.Tensegrity
public import Erdos103.UnitContactAndDegreeBounds
public import Erdos103.ApproximateHexagonStability
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# Micro-Gap-Immune `(1 + η)`-Near-Contact Planarity, Frontier Bounds & Harborth Stability

This module establishes micro-gap-immune planar geometry and Harborth edge/defect bounds for
`(1 + η)`-near-contact graphs of unit-separated planar sets, eliminating exact-contact micro-slip
fragility across the sharp planarity range `(1 + η)² < 2` and the degree/Harborth ranges
`0 ≤ η ≤ 1 / 7` and `0 ≤ η ≤ 1 / 10`:

1. `nearNeighbors_zero_eq_unitNeighbors` & `nearUnitEdges_zero_eq_incidentUnitEdges`:
   exact verbatim reduction at `η = 0`.
2. `four_le_dist_sq_add_dist_sq_of_disjoint_segment_inter` &
   `four_le_dist_sq_add_dist_sq_of_openSegment_inter`: division-free bilinear crossing-chord
   inequality `4 ≤ dist p₁ q₁ ^ 2 + dist p₂ q₂ ^ 2` (sharp on the unit square; classical
   consequence of Ptolemy's inequality, cf. Pollack 1985 for `η = 0`, Theil 2006 and
   De Luca–Friesecke 2018 for cutoff `< √2`).
3. `disjoint_openSegment_of_nearUnitEdges` & `disjoint_segment_of_disjoint_nearUnitEdges`:
   crossing-free planarity of `nearUnitEdges A η` on the sharp range `0 ≤ η`, `(1 + η)² < 2`
   (Pollack 1985; Theil 2006; De Luca–Friesecke 2018).
4. `card_nearNeighbors_le_four_of_mem_frontier`: unconditional frontier-vertex degree cap `≤ 4`
   on `0 ≤ η ≤ 1 / 7` (dropping `¬ Collinear`, respecting the `3 → 4` extreme-point jump).
5. `dist_nearDegGeFive_le_sub_one_add` & `card_nearDegLeFour_ge_of_isMinimiser`:
   sharpened `dist p₁ p₂ ≤ D - 1 + 4 * η` and linear defect bound algebraically valid on
   `0 ≤ η ≤ 1 / 7` (with strictly positive `Ω(√n)` slope on `η < (1 - √3 / 2) / 4 ≈ 0.0335` at
   `c_n = 0`; Cycle 25's Chebyshev tightening in `BulkCrystallinityAndDefectScaling` subsequently
   establishes a strictly positive `Ω(√n)` defect slope across the full range `0 ≤ η ≤ 1 / 7`).
6. `card_nearUnitEdges_lt_three_mul_sub_diam_of_isMinimiser`: micro-gap-immune Harborth-type
   upper bound `|nearUnitEdges A η| < 3n - ((π/(2√3))(1 + 2 c_n) - (7π/√3)η) D + 1`, algebraically
   valid on `0 ≤ η ≤ 1 / 10` (strictly positive subtraction slope on `η < 1 / 14 ≈ 0.0714` at
   `c_n = 0`; sharpened to a positive slope at `η = 1 / 10` in `BulkCrystallinityAndDefectScaling`;
   at `η = 0`, Harborth 1974 gives the sharper universal `3n - √(12n - 3)` bound).
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

open BezdekFodor8

/-! ### 0. Public Definitions & Local Private Helpers -/

/-- Unordered `(1 + η)`-near-unit edges of `A`. -/
noncomputable def nearUnitEdges (A : Finset Plane) (η : ℝ) : Finset (Sym2 Plane) :=
  (((A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 ≤ 1 + η))).image (fun e => s(e.1, e.2))

/-- Subset `A_{≥5,η} ⊆ A` of vertices having at least `5` `(1 + η)`-near neighbors in `A`. -/
noncomputable def nearDegGeFive (A : Finset Plane) (η : ℝ) : Finset Plane :=
  A.filter (fun p => 5 ≤ (nearNeighbors A η p).card)

/-- Subset `A_{≤4,η} ⊆ A` of vertices having at most `4` `(1 + η)`-near neighbors in `A`. -/
noncomputable def nearDegLeFour (A : Finset Plane) (η : ℝ) : Finset Plane :=
  A.filter (fun p => (nearNeighbors A η p).card ≤ 4)

private lemma plane_ext_np {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma inner_plane_np (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

private lemma norm_sq_plane_np (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  have h := real_inner_self_eq_norm_sq u
  rw [inner_plane_np] at h
  linarith

private lemma dist_sq_plane_np (p q : Plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane_np]
  simp [PiLp.sub_apply]

private lemma mem_nearUnitEdges_iff {A : Finset Plane} {η : ℝ} {p q : Plane} :
    s(p, q) ∈ nearUnitEdges A η ↔ p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q ≤ 1 + η := by
  unfold nearUnitEdges
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists, Sym2.eq_iff]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab, hd⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨ha, hb, hab, hd⟩
    · exact ⟨hb, ha, hab.symm, by rwa [dist_comm]⟩
  · rintro ⟨hp, hq, hpq, hd⟩
    exact ⟨p, q, ⟨⟨hp, hq⟩, hpq, hd⟩, Or.inl ⟨rfl, rfl⟩⟩

private lemma two_mul_card_nearUnitEdges_eq_sum_deg (A : Finset Plane) (η : ℝ) :
    2 * (nearUnitEdges A η).card = ∑ p ∈ A, (nearNeighbors A η p).card := by
  set D_in : Finset (Plane × Plane) :=
    (A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 ≤ 1 + η)
  have hD_card : D_in.card = ∑ p ∈ A, (nearNeighbors A η p).card := by
    have hbij : D_in.card = ∑ p ∈ A, (D_in.filter (fun e => e.1 = p)).card := by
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
      exact Finset.mem_filter.2 ⟨(Finset.mem_product.1 hab).2, hne.symm, hd⟩
    · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ hbe
      have ha₁ := (Finset.mem_filter.1 h₁).2
      have ha₂ := (Finset.mem_filter.1 h₂).2
      exact Prod.ext (ha₁.trans ha₂.symm) hbe
    · intro q hq
      rcases Finset.mem_filter.1 hq with ⟨hqA, hqp, hd⟩
      refine ⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_product.2 ⟨hp, hqA⟩, hqp.symm, hd⟩, rfl⟩, rfl⟩
  have hfiber : D_in.card = 2 * (nearUnitEdges A η).card := by
    have hmap := Finset.card_eq_sum_card_fiberwise (s := D_in) (t := nearUnitEdges A η)
      (f := fun e : Plane × Plane => s(e.1, e.2)) (fun e he => Finset.mem_image_of_mem _ he)
    rw [hmap]
    have hconst : ∀ e ∈ nearUnitEdges A η,
        ({x ∈ D_in | s(x.1, x.2) = e} : Finset (Plane × Plane)).card = 2 := by
      intro e he
      induction e using Sym2.ind with
      | _ p q =>
        rcases mem_nearUnitEdges_iff.1 he with ⟨hpA, hqA, hpq, hd⟩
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
            · exact ⟨⟨⟨hpA, hqA⟩, hpq, hd⟩, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨⟨⟨hqA, hpA⟩, hpq.symm, by rwa [dist_comm]⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [heq_set, Finset.card_pair]
        intro hswap
        exact hpq (Prod.mk.inj hswap).1
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

private lemma dist_sq_polar_np {p₀ u v : Plane} {r₁ r₂ θ₁ θ₂ : ℝ}
    (hu : u - p₀ = r₁ • uVec θ₁) (hv : v - p₀ = r₂ • uVec θ₂) :
    dist u v ^ 2 = r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos (θ₂ - θ₁) := by
  have hsub : u - v = r₁ • uVec θ₁ - r₂ • uVec θ₂ := by
    calc u - v = (u - p₀) - (v - p₀) := by abel
      _ = r₁ • uVec θ₁ - r₂ • uVec θ₂ := by rw [hu, hv]
  rw [dist_eq_norm, hsub, norm_sq_plane_np]
  simp only [uVec, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 := Real.sin_sq_add_cos_sq θ₁
  have h2 := Real.sin_sq_add_cos_sq θ₂
  have hcos := Real.cos_sub θ₂ θ₁
  linear_combination r₁ ^ 2 * h1 + r₂ ^ 2 * h2 + 2 * r₁ * r₂ * hcos

private lemma inner_uVec_uVec_np (α β : ℝ) : inner ℝ (uVec α) (uVec β) = Real.cos (β - α) := by
  rw [inner_plane_np]
  simp only [uVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.cos_sub]
  ring

private lemma uVec_add_int_two_pi_np (θ : ℝ) (k : ℤ) :
    uVec (θ + k * (2 * Real.pi)) = uVec θ := by
  apply plane_ext_np <;>
    simp only [uVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact Real.cos_add_int_mul_two_pi θ k
  · exact Real.sin_add_int_mul_two_pi θ k

private lemma exists_radialOrder_np {E : Finset Plane} {m : ℕ} (hm : 2 ≤ m) (hcard : E.card = m)
    {p₀ : Plane} (hsep : IsSeparated' 1 (E : Set Plane))
    (hr_ge : ∀ v ∈ E, 1 ≤ dist p₀ v) (hr_lt : ∀ v ∈ E, dist p₀ v < 2) :
    ∃ (v : Fin m → Plane) (φ : Fin (m + 1) → ℝ),
      (∀ i, v i ∈ E) ∧ Function.Injective v ∧ (∀ x ∈ E, ∃ i, v i = x) ∧
      StrictMono φ ∧ φ (Fin.last m) = φ 0 + 2 * Real.pi ∧
      ∀ i : Fin m, v i - p₀ = dist p₀ (v i) • uVec (φ i.castSucc) := by
  have hm0 : 0 < m := by omega
  have hsep_d := (isSeparated'_one_iff_dist (E : Set Plane)).1 hsep
  let eE : Fin m ≃ E := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  let w0 : Fin m → Plane := fun i => (eE i).1
  let ang0 : Fin m → ℝ := fun i => angle2 (w0 i - p₀)
  have hang_inj : Function.Injective ang0 := by
    intro i j hij
    by_contra hne
    have hwne : w0 i ≠ w0 j := fun h => hne (eE.injective (Subtype.ext h))
    have hd1 : 1 ≤ dist (w0 i) (w0 j) := hsep_d (eE i).2 (eE j).2 hwne
    have hri : 1 ≤ dist p₀ (w0 i) ∧ dist p₀ (w0 i) < 2 := ⟨hr_ge _ (eE i).2, hr_lt _ (eE i).2⟩
    have hrj : 1 ≤ dist p₀ (w0 j) ∧ dist p₀ (w0 j) < 2 := ⟨hr_ge _ (eE j).2, hr_lt _ (eE j).2⟩
    have hwi : w0 i - p₀ = dist p₀ (w0 i) • uVec (ang0 i) := by
      have h := eq_norm_smul_uVec_angle2 (w0 i - p₀)
      rwa [← dist_eq_norm, dist_comm] at h
    have hwj : w0 j - p₀ = dist p₀ (w0 j) • uVec (ang0 j) := by
      have h := eq_norm_smul_uVec_angle2 (w0 j - p₀)
      rwa [← dist_eq_norm, dist_comm] at h
    have hdsq := dist_sq_polar_np hwi hwj
    rw [hij, sub_self, Real.cos_zero] at hdsq
    nlinarith only [hd1, hri.1, hri.2, hrj.1, hrj.2, hdsq]
  let σ : Equiv.Perm (Fin m) := Tuple.sort ang0
  let v : Fin m → Plane := fun i => w0 (σ i)
  have hv_mem : ∀ i, v i ∈ E := fun i => (eE (σ i)).2
  have hv_inj : Function.Injective v := fun i j hij =>
    σ.injective (eE.injective (Subtype.ext hij))
  have hv_surj : ∀ x ∈ E, ∃ i, v i = x := fun x hx =>
    ⟨σ.symm (eE.symm ⟨x, hx⟩), by simp [v, w0]⟩
  have hmono_ang : Monotone (ang0 ∘ σ) := Tuple.monotone_sort ang0
  have hstrict_ang : StrictMono (ang0 ∘ σ) :=
    hmono_ang.strictMono_of_injective (hang_inj.comp σ.injective)
  let φ : Fin (m + 1) → ℝ := fun k =>
    if hk : k.1 < m then ang0 (σ ⟨k.1, hk⟩) else ang0 (σ ⟨0, hm0⟩) + 2 * Real.pi
  have hφ_cast : ∀ i : Fin m, φ i.castSucc = ang0 (σ i) := fun i => by
    simp only [φ, Fin.val_castSucc, i.2, ↓reduceDIte]
  have hφ_last : φ (Fin.last m) = φ 0 + 2 * Real.pi := by
    have h0 : φ 0 = ang0 (σ ⟨0, hm0⟩) := by simpa using hφ_cast ⟨0, hm0⟩
    simp only [φ, Fin.val_last, lt_irrefl, ↓reduceDIte, h0]
  have hφ_strict : StrictMono φ := by
    intro a b hab
    by_cases hb : b.1 < m
    · have ha : a.1 < m := lt_trans hab hb
      simp only [φ, ha, hb, ↓reduceDIte]
      exact hstrict_ang (Fin.mk_lt_mk.2 hab)
    · have ha : a.1 < m := by omega
      simp only [φ, ha, hb, ↓reduceDIte]
      have h1 := angle2_mem_Ioc (w0 (σ ⟨a.1, ha⟩) - p₀)
      have h2 := angle2_mem_Ioc (w0 (σ ⟨0, hm0⟩) - p₀)
      dsimp [ang0]
      linarith
  refine ⟨v, φ, hv_mem, hv_inj, hv_surj, hφ_strict, hφ_last, fun i => ?_⟩
  rw [hφ_cast i]
  have h := eq_norm_smul_uVec_angle2 (v i - p₀)
  rwa [← dist_eq_norm, dist_comm] at h

private lemma cos_le_one_sub_inv_two_sq_np {r₁ r₂ M c : ℝ}
    (h1l : 1 ≤ r₁) (h1u : r₁ ≤ M) (h2l : 1 ≤ r₂) (h2u : r₂ ≤ M) (hMu : M ≤ 3 / 2)
    (hcos : 2 * r₁ * r₂ * c ≤ r₁ ^ 2 + r₂ ^ 2 - 1) :
    c ≤ 1 - 1 / (2 * M ^ 2) := by
  have hM1 : 1 ≤ M := le_trans h1l h1u
  have hMpos : 0 < M := by linarith
  have hP_nn : 0 ≤ (2 * M ^ 2 - 1) * r₁ * r₂ - M ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 1) := by
    rcases eq_or_lt_of_le hM1 with rfl | hMgt
    · have hr1 : r₁ = 1 := le_antisymm h1u h1l
      have hr2 : r₂ = 1 := le_antisymm h2u h2l
      rw [hr1, hr2]; norm_num
    · have hMsub : 0 < M - 1 := by linarith
      have hquad_pos : 0 < 1 + M - M ^ 2 := by nlinarith only [hM1, hMu]
      have hP1 : 0 ≤ (2 * M ^ 2 - 1) * 1 * r₂ - M ^ 2 * (1 ^ 2 + r₂ ^ 2 - 1) := by
        have h1 : (2 * M ^ 2 - 1) * 1 * r₂ - M ^ 2 * (1 ^ 2 + r₂ ^ 2 - 1) =
            r₂ * (2 * M ^ 2 - 1 - M ^ 2 * r₂) := by ring
        have h2 : (M - 1) * (1 + M - M ^ 2) ≤ 2 * M ^ 2 - 1 - M ^ 2 * r₂ := by
          nlinarith only [h2u, hMpos]
        rw [h1]
        exact mul_nonneg (by linarith) (le_trans (mul_nonneg hMsub.le hquad_pos.le) h2)
      have hPM : 0 ≤ (2 * M ^ 2 - 1) * M * r₂ - M ^ 2 * (M ^ 2 + r₂ ^ 2 - 1) := by
        have h1 : (2 * M ^ 2 - 1) * M * r₂ - M ^ 2 * (M ^ 2 + r₂ ^ 2 - 1) =
            M * (M - r₂) * (M * r₂ + 1 - M ^ 2) := by ring
        have h2 : 1 + M - M ^ 2 ≤ M * r₂ + 1 - M ^ 2 := by nlinarith only [h2l, hMpos]
        rw [h1]
        exact mul_nonneg (mul_nonneg hMpos.le (by linarith)) (le_trans hquad_pos.le h2)
      have hid : (M - 1) * ((2 * M ^ 2 - 1) * r₁ * r₂ - M ^ 2 * (r₁ ^ 2 + r₂ ^ 2 - 1)) =
          (M - r₁) * ((2 * M ^ 2 - 1) * 1 * r₂ - M ^ 2 * (1 ^ 2 + r₂ ^ 2 - 1)) +
          (r₁ - 1) * ((2 * M ^ 2 - 1) * M * r₂ - M ^ 2 * (M ^ 2 + r₂ ^ 2 - 1)) +
          M ^ 2 * (M - 1) * (r₁ - 1) * (M - r₁) := by ring
      have hrhs_nn : 0 ≤ (M - r₁) * ((2 * M ^ 2 - 1) * 1 * r₂ - M ^ 2 * (1 ^ 2 + r₂ ^ 2 - 1)) +
          (r₁ - 1) * ((2 * M ^ 2 - 1) * M * r₂ - M ^ 2 * (M ^ 2 + r₂ ^ 2 - 1)) +
          M ^ 2 * (M - 1) * (r₁ - 1) * (M - r₁) := by
        have ht1 : 0 ≤ (M - r₁) * ((2 * M ^ 2 - 1) * 1 * r₂ - M ^ 2 * (1 ^ 2 + r₂ ^ 2 - 1)) :=
          mul_nonneg (by linarith) hP1
        have ht2 : 0 ≤ (r₁ - 1) * ((2 * M ^ 2 - 1) * M * r₂ - M ^ 2 * (M ^ 2 + r₂ ^ 2 - 1)) :=
          mul_nonneg (by linarith) hPM
        have ht3 : 0 ≤ M ^ 2 * (M - 1) * (r₁ - 1) * (M - r₁) := by
          have h1 : 0 ≤ M ^ 2 * (M - 1) := by positivity
          have h2 : 0 ≤ (r₁ - 1) * (M - r₁) := mul_nonneg (by linarith) (by linarith)
          nlinarith only [h1, h2]
        linarith
      nlinarith only [hid, hrhs_nn, hMsub]
  have hden : 0 < 2 * M ^ 2 * r₁ * r₂ := by positivity
  have hmul : 2 * M ^ 2 * r₁ * r₂ * c ≤ (2 * M ^ 2 - 1) * r₁ * r₂ := by
    nlinarith only [hP_nn, hcos, hMpos]
  have h1 : c ≤ (2 * M ^ 2 - 1) / (2 * M ^ 2) := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * M ^ 2)]
    have hr12 : 0 < r₁ * r₂ := by positivity
    nlinarith only [hmul, hr12]
  have h2 : (2 * M ^ 2 - 1) / (2 * M ^ 2) = 1 - 1 / (2 * M ^ 2) := by
    field_simp [hMpos.ne']
  linarith

private lemma nat_eq_thue_expand_np (n : ℕ) :
    (n : ℝ) = (Real.pi / (2 * Real.sqrt 3)) * (minDiam n + secondOrderDefect n) ^ 2 := by
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsum : minDiam n + secondOrderDefect n = Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) := by
    unfold secondOrderDefect; ring
  rw [hsum, Real.sq_sqrt (by positivity)]
  field_simp [hpi.ne', hrt3.ne']

/-! ### 1. Exact `η = 0` Reduction Lemmas -/

/-- Exact reduction of `nearNeighbors A 0 p` to `unitNeighbors A p` for `p ∈ A`. -/
theorem nearNeighbors_zero_eq_unitNeighbors {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p : Plane} (hp : p ∈ A) :
    nearNeighbors A 0 p = unitNeighbors A p := by
  have hsepD := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep
  ext q
  simp only [nearNeighbors, unitNeighbors, Finset.mem_filter, add_zero]
  constructor
  · rintro ⟨hqA, hqp, hle⟩
    exact ⟨hqA, hqp, le_antisymm hle (hsepD hp hqA hqp.symm)⟩
  · rintro ⟨hqA, hqp, heq⟩
    exact ⟨hqA, hqp, le_of_eq heq⟩

/-- Exact reduction of `nearUnitEdges A 0` to `incidentUnitEdges A A`. -/
theorem nearUnitEdges_zero_eq_incidentUnitEdges {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) :
    nearUnitEdges A 0 = incidentUnitEdges A A := by
  have hsepD := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep
  ext e
  induction e using Sym2.ind with
  | _ p q =>
    rw [mem_nearUnitEdges_iff, mem_incidentUnitEdges_iff]
    constructor
    · rintro ⟨hp, hq, hpq, hle⟩
      exact ⟨hp, hq, hpq, le_antisymm (by linarith) (hsepD hp hq hpq), Or.inl hp⟩
    · rintro ⟨hp, hq, hpq, heq, _⟩
      exact ⟨hp, hq, hpq, by linarith⟩

/-! ### 2. Division-Free Bilinear Crossing-Chord Inequality & Sharp `(1 + η)² < 2` Planarity -/

/-- **Division-Free Bilinear Crossing-Chord Inequality (Closed Segments, 4 Disjoint Endpoints):**
If `{p₁, q₁}` and `{p₂, q₂}` are vertex-disjoint pairs in a `1`-separated set `A` whose closed
segments intersect, then `4 ≤ dist p₁ q₁ ^ 2 + dist p₂ q₂ ^ 2` (sharp on the unit square). -/
theorem four_le_dist_sq_add_dist_sq_of_disjoint_segment_inter {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p₁ q₁ p₂ q₂ : Plane}
    (hp₁ : p₁ ∈ A) (hq₁ : q₁ ∈ A) (hp₂ : p₂ ∈ A) (hq₂ : q₂ ∈ A)
    (hdisj : Disjoint ({p₁, q₁} : Finset Plane) {p₂, q₂})
    (hinter : (segment ℝ p₁ q₁ ∩ segment ℝ p₂ q₂).Nonempty) :
    4 ≤ dist p₁ q₁ ^ 2 + dist p₂ q₂ ^ 2 := by
  have hsepD := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep
  have hne : ∀ x ∈ ({p₁, q₁} : Finset Plane), ∀ y ∈ ({p₂, q₂} : Finset Plane), x ≠ y := by
    intro x hx y hy hxy
    subst hxy
    exact Finset.disjoint_left.1 hdisj hx hy
  have hd11 : 1 ≤ dist p₁ p₂ ^ 2 := by
    have h := hsepD hp₁ hp₂ (hne p₁ (by simp) p₂ (by simp)); nlinarith only [h]
  have hd22 : 1 ≤ dist q₁ q₂ ^ 2 := by
    have h := hsepD hq₁ hq₂ (hne q₁ (by simp) q₂ (by simp)); nlinarith only [h]
  have hd12 : 1 ≤ dist p₁ q₂ ^ 2 := by
    have h := hsepD hp₁ hq₂ (hne p₁ (by simp) q₂ (by simp)); nlinarith only [h]
  have hd21 : 1 ≤ dist q₁ p₂ ^ 2 := by
    have h := hsepD hq₁ hp₂ (hne q₁ (by simp) p₂ (by simp)); nlinarith only [h]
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
  -- Exact coordinatewise bilinear weight identity:
  -- `4 ((1-s)(1-t)‖p₁-p₂‖² + st‖q₁-q₂‖² + (1-s)t‖p₁-q₂‖² + s(1-t)‖q₁-p₂‖²) = 4s(1-s)‖p₁-q₁‖² + 4t(1-t)‖p₂-q₂‖²`.
  have hbilin :
      4 * ((1 - s) * (1 - t) * dist p₁ p₂ ^ 2 + s * t * dist q₁ q₂ ^ 2 +
           (1 - s) * t * dist p₁ q₂ ^ 2 + s * (1 - t) * dist q₁ p₂ ^ 2) =
      4 * s * (1 - s) * dist p₁ q₁ ^ 2 + 4 * t * (1 - t) * dist p₂ q₂ ^ 2 := by
    rw [dist_sq_plane_np p₁ p₂, dist_sq_plane_np q₁ q₂, dist_sq_plane_np p₁ q₂,
      dist_sq_plane_np q₁ p₂, dist_sq_plane_np p₁ q₁, dist_sq_plane_np p₂ q₂]
    have h0 : ((1 - s) * p₁ 0 + s * q₁ 0 - ((1 - t) * p₂ 0 + t * q₂ 0)) ^ 2 = 0 := by
      rw [hcomb0, sub_self, zero_pow (by norm_num)]
    have h1 : ((1 - s) * p₁ 1 + s * q₁ 1 - ((1 - t) * p₂ 1 + t * q₂ 1)) ^ 2 = 0 := by
      rw [hcomb1, sub_self, zero_pow (by norm_num)]
    linear_combination 4 * h0 + 4 * h1
  have hw1 : 0 ≤ (1 - s) * (1 - t) := mul_nonneg (by linarith) (by linarith)
  have hw2 : 0 ≤ s * t := mul_nonneg hs0 ht0
  have hw3 : 0 ≤ (1 - s) * t := mul_nonneg (by linarith) ht0
  have hw4 : 0 ≤ s * (1 - t) := mul_nonneg hs0 (by linarith)
  have hlhs_ge : 4 ≤ 4 * ((1 - s) * (1 - t) * dist p₁ p₂ ^ 2 + s * t * dist q₁ q₂ ^ 2 +
      (1 - s) * t * dist p₁ q₂ ^ 2 + s * (1 - t) * dist q₁ p₂ ^ 2) := by
    have ha := mul_le_mul_of_nonneg_left hd11 hw1
    have hb := mul_le_mul_of_nonneg_left hd22 hw2
    have hc := mul_le_mul_of_nonneg_left hd12 hw3
    have hd := mul_le_mul_of_nonneg_left hd21 hw4
    linarith
  have hs4 : 4 * s * (1 - s) ≤ 1 := by nlinarith only [sq_nonneg (2 * s - 1)]
  have ht4 : 4 * t * (1 - t) ≤ 1 := by nlinarith only [sq_nonneg (2 * t - 1)]
  have hrhs_le : 4 * s * (1 - s) * dist p₁ q₁ ^ 2 + 4 * t * (1 - t) * dist p₂ q₂ ^ 2 ≤
      dist p₁ q₁ ^ 2 + dist p₂ q₂ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hs4 (sq_nonneg (dist p₁ q₁))
    have h2 := mul_le_mul_of_nonneg_right ht4 (sq_nonneg (dist p₂ q₂))
    linarith
  linarith

private lemma four_le_dist_sq_add_dist_sq_of_shared_openSegment_np {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p q₁ q₂ : Plane}
    (hp : p ∈ A) (hq₁ : q₁ ∈ A) (hq₂ : q₂ ∈ A)
    (hne₁ : p ≠ q₁) (hne₂ : p ≠ q₂) (hne12 : q₁ ≠ q₂)
    (hinter : (openSegment ℝ p q₁ ∩ openSegment ℝ p q₂).Nonempty) :
    4 ≤ dist p q₁ ^ 2 + dist p q₂ ^ 2 := by
  have hsepD := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep
  rcases hinter with ⟨x, hx1, hx2⟩
  rw [openSegment_eq_image] at hx1 hx2
  rcases hx1 with ⟨s, ⟨hs0, hs1⟩, hxs⟩
  rcases hx2 with ⟨t, ⟨ht0, ht1⟩, hxt⟩
  have hst_eq : s • (q₁ - p) = t • (q₂ - p) := by
    dsimp only at hxs hxt
    have h : (1 - s) • p + s • q₁ = (1 - t) • p + t • q₂ := hxs.trans hxt.symm
    have h1 : (1 - s) • p + s • q₁ - p = s • (q₁ - p) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have h2 : (1 - t) • p + t • q₂ - p = t • (q₂ - p) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [← h1, ← h2, h]
  have hd1 : 1 ≤ dist p q₁ := hsepD hp hq₁ hne₁
  have hd2 : 1 ≤ dist p q₂ := hsepD hp hq₂ hne₂
  have hd12 : 1 ≤ dist q₁ q₂ := hsepD hq₁ hq₂ hne12
  have hst_ne : s ≠ t := by
    intro hst
    subst hst
    have hq_eq : q₁ - p = q₂ - p := smul_right_injective Plane hs0.ne' hst_eq
    exact hne12 (sub_left_inj.1 hq_eq)
  rcases lt_or_gt_of_ne hst_ne with hlt | hgt
  · have hq2_eq : q₂ - p = (s / t) • (q₁ - p) := by
      rw [div_eq_inv_mul, mul_smul, hst_eq, inv_smul_smul₀ ht0.ne']
    have hq12_eq : q₁ - q₂ = ((t - s) / t) • (q₁ - p) := by
      have hsub : q₁ - q₂ = (q₁ - p) - (q₂ - p) := by abel
      rw [hsub, hq2_eq]
      calc (q₁ - p) - (s / t) • (q₁ - p)
          = (1 : ℝ) • (q₁ - p) - (s / t) • (q₁ - p) := by rw [one_smul]
        _ = (1 - s / t) • (q₁ - p) := (sub_smul _ _ _).symm
        _ = ((t - s) / t) • (q₁ - p) := by congr 1; field_simp [ht0.ne']
    have hn2 : dist p q₂ = (s / t) * dist p q₁ := by
      rw [dist_comm p q₂, dist_comm p q₁, dist_eq_norm, dist_eq_norm, hq2_eq, norm_smul,
        Real.norm_eq_abs, abs_of_pos (div_pos hs0 ht0)]
    have hn12 : dist q₁ q₂ = ((t - s) / t) * dist p q₁ := by
      rw [dist_eq_norm, dist_comm p q₁, dist_eq_norm, hq12_eq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (sub_pos.2 hlt) ht0)]
    have hsum : dist p q₂ + dist q₁ q₂ = dist p q₁ := by
      rw [hn2, hn12, ← add_mul, show s / t + (t - s) / t = 1 by field_simp [ht0.ne']; ring, one_mul]
    nlinarith only [hd1, hd2, hd12, hsum]
  · have hq1_eq : q₁ - p = (t / s) • (q₂ - p) := by
      rw [div_eq_inv_mul, mul_smul, ← hst_eq, inv_smul_smul₀ hs0.ne']
    have hq21_eq : q₂ - q₁ = ((s - t) / s) • (q₂ - p) := by
      have hsub : q₂ - q₁ = (q₂ - p) - (q₁ - p) := by abel
      rw [hsub, hq1_eq]
      calc (q₂ - p) - (t / s) • (q₂ - p)
          = (1 : ℝ) • (q₂ - p) - (t / s) • (q₂ - p) := by rw [one_smul]
        _ = (1 - t / s) • (q₂ - p) := (sub_smul _ _ _).symm
        _ = ((s - t) / s) • (q₂ - p) := by congr 1; field_simp [hs0.ne']
    have hn1 : dist p q₁ = (t / s) * dist p q₂ := by
      rw [dist_comm p q₁, dist_comm p q₂, dist_eq_norm, dist_eq_norm, hq1_eq, norm_smul,
        Real.norm_eq_abs, abs_of_pos (div_pos ht0 hs0)]
    have hn21 : dist q₂ q₁ = ((s - t) / s) * dist p q₂ := by
      rw [dist_eq_norm, dist_comm p q₂, dist_eq_norm, hq21_eq, norm_smul, Real.norm_eq_abs,
        abs_of_pos (div_pos (sub_pos.2 hgt) hs0)]
    have hsum : dist p q₁ + dist q₂ q₁ = dist p q₂ := by
      rw [hn1, hn21, ← add_mul, show t / s + (s - t) / s = 1 by field_simp [hs0.ne']; ring, one_mul]
    rw [dist_comm] at hd12
    nlinarith only [hd1, hd2, hd12, hsum]

/-- **Crossing-Chord Inequality for Distinct Open Segments:**
Any two distinct non-degenerate pairs `s(p₁, q₁) ≠ s(p₂, q₂)` in a `1`-separated set `A` whose
open segments intersect satisfy `4 ≤ dist p₁ q₁ ^ 2 + dist p₂ q₂ ^ 2`. -/
theorem four_le_dist_sq_add_dist_sq_of_openSegment_inter {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p₁ q₁ p₂ q₂ : Plane}
    (hp₁ : p₁ ∈ A) (hq₁ : q₁ ∈ A) (hp₂ : p₂ ∈ A) (hq₂ : q₂ ∈ A)
    (hne₁ : p₁ ≠ q₁) (hne₂ : p₂ ≠ q₂) (hne_edge : s(p₁, q₁) ≠ s(p₂, q₂))
    (hinter : (openSegment ℝ p₁ q₁ ∩ openSegment ℝ p₂ q₂).Nonempty) :
    4 ≤ dist p₁ q₁ ^ 2 + dist p₂ q₂ ^ 2 := by
  by_cases hdisj : Disjoint ({p₁, q₁} : Finset Plane) {p₂, q₂}
  · exact four_le_dist_sq_add_dist_sq_of_disjoint_segment_inter hsep hp₁ hq₁ hp₂ hq₂ hdisj
      (hinter.mono (Set.inter_subset_inter (openSegment_subset_segment ℝ p₁ q₁)
        (openSegment_subset_segment ℝ p₂ q₂)))
  · rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨u, hu1, hu2⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu1 hu2
    rcases hu1 with h1 | h1 <;> rcases hu2 with h2 | h2
    · have hp_eq : p₂ = p₁ := h2.symm.trans h1
      subst hp_eq
      have hqne : q₁ ≠ q₂ := fun h => hne_edge (by rw [h])
      exact four_le_dist_sq_add_dist_sq_of_shared_openSegment_np hsep hp₁ hq₁ hq₂ hne₁ hne₂ hqne hinter
    · have hp_eq : q₂ = p₁ := h2.symm.trans h1
      subst hp_eq
      have hqne : q₁ ≠ p₂ := fun h => hne_edge (by rw [h, Sym2.eq_swap])
      rw [openSegment_symm ℝ p₂ q₂] at hinter
      rw [dist_comm p₂ q₂]
      exact four_le_dist_sq_add_dist_sq_of_shared_openSegment_np hsep hp₁ hq₁ hp₂ hne₁ hne₂.symm hqne hinter
    · have hp_eq : p₂ = q₁ := h2.symm.trans h1
      subst hp_eq
      have hqne : p₁ ≠ q₂ := fun h => hne_edge (by rw [h, Sym2.eq_swap])
      rw [openSegment_symm ℝ p₁ p₂] at hinter
      rw [dist_comm p₁ p₂]
      exact four_le_dist_sq_add_dist_sq_of_shared_openSegment_np hsep hq₁ hp₁ hq₂ hne₁.symm hne₂ hqne hinter
    · have hp_eq : q₂ = q₁ := h2.symm.trans h1
      subst hp_eq
      have hqne : p₁ ≠ p₂ := fun h => hne_edge (by rw [h])
      rw [openSegment_symm ℝ p₁ q₂, openSegment_symm ℝ p₂ q₂] at hinter
      rw [dist_comm p₁ q₂, dist_comm p₂ q₂]
      exact four_le_dist_sq_add_dist_sq_of_shared_openSegment_np hsep hq₁ hp₁ hp₂ hne₁.symm hne₂.symm hqne hinter

/-- **Sharp Micro-Gap-Immune Open-Segment Planarity (`0 ≤ η`, `(1 + η)² < 2`):**
Distinct `(1 + η)`-near-unit edges have disjoint open segments whenever `(1 + η)² < 2`. -/
theorem disjoint_openSegment_of_nearUnitEdges {A : Finset Plane} {η : ℝ}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hη0 : 0 ≤ η) (hη : (1 + η) ^ 2 < 2)
    {p₁ q₁ p₂ q₂ : Plane}
    (he₁ : s(p₁, q₁) ∈ nearUnitEdges A η) (he₂ : s(p₂, q₂) ∈ nearUnitEdges A η)
    (hne : s(p₁, q₁) ≠ s(p₂, q₂)) :
    Disjoint (openSegment ℝ p₁ q₁) (openSegment ℝ p₂ q₂) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne_int
  have hinter : (openSegment ℝ p₁ q₁ ∩ openSegment ℝ p₂ q₂).Nonempty :=
    Set.nonempty_iff_ne_empty.2 hne_int
  rcases mem_nearUnitEdges_iff.1 he₁ with ⟨hp₁, hq₁, hne₁, hd₁⟩
  rcases mem_nearUnitEdges_iff.1 he₂ with ⟨hp₂, hq₂, hne₂, hd₂⟩
  have hge4 := four_le_dist_sq_add_dist_sq_of_openSegment_inter hsep hp₁ hq₁ hp₂ hq₂ hne₁ hne₂ hne hinter
  have _ : 0 ≤ 1 + η := by linarith
  have hsq1 : dist p₁ q₁ ^ 2 ≤ (1 + η) ^ 2 := by nlinarith only [hd₁, dist_nonneg (x := p₁) (y := q₁), hη0]
  have hsq2 : dist p₂ q₂ ^ 2 ≤ (1 + η) ^ 2 := by nlinarith only [hd₂, dist_nonneg (x := p₂) (y := q₂), hη0]
  linarith

/-- **Sharp Micro-Gap-Immune Closed-Segment Planarity (`0 ≤ η`, `(1 + η)² < 2`):**
Vertex-disjoint `(1 + η)`-near-unit edges have disjoint closed segments whenever `(1 + η)² < 2`. -/
theorem disjoint_segment_of_disjoint_nearUnitEdges {A : Finset Plane} {η : ℝ}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hη0 : 0 ≤ η) (hη : (1 + η) ^ 2 < 2)
    {p₁ q₁ p₂ q₂ : Plane}
    (he₁ : s(p₁, q₁) ∈ nearUnitEdges A η) (he₂ : s(p₂, q₂) ∈ nearUnitEdges A η)
    (hdisj : Disjoint ({p₁, q₁} : Finset Plane) {p₂, q₂}) :
    Disjoint (segment ℝ p₁ q₁) (segment ℝ p₂ q₂) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne_int
  have hinter : (segment ℝ p₁ q₁ ∩ segment ℝ p₂ q₂).Nonempty :=
    Set.nonempty_iff_ne_empty.2 hne_int
  rcases mem_nearUnitEdges_iff.1 he₁ with ⟨hp₁, hq₁, _, hd₁⟩
  rcases mem_nearUnitEdges_iff.1 he₂ with ⟨hp₂, hq₂, _, hd₂⟩
  have hge4 := four_le_dist_sq_add_dist_sq_of_disjoint_segment_inter hsep hp₁ hq₁ hp₂ hq₂ hdisj hinter
  have _ : 0 ≤ 1 + η := by linarith
  have hsq1 : dist p₁ q₁ ^ 2 ≤ (1 + η) ^ 2 := by nlinarith only [hd₁, dist_nonneg (x := p₁) (y := q₁), hη0]
  have hsq2 : dist p₂ q₂ ^ 2 ≤ (1 + η) ^ 2 := by nlinarith only [hd₂, dist_nonneg (x := p₂) (y := q₂), hη0]
  linarith

/-! ### 3. Unconditional Frontier `(1 + η)`-Degree Cap (`≤ 4`, `0 ≤ η ≤ 1 / 7`) -/

private noncomputable def bucket4Upper (x : ℝ) : Fin 4 :=
  if Real.sqrt 2 / 2 ≤ x then 0
  else if 0 ≤ x then 1
  else if -(Real.sqrt 2 / 2) ≤ x then 2
  else 3

private lemma bucket4Upper_dot_ge_sqrt2_div_two {x₁ y₁ x₂ y₂ : ℝ}
    (hn1 : x₁ ^ 2 + y₁ ^ 2 = 1) (hn2 : x₂ ^ 2 + y₂ ^ 2 = 1)
    (hy1 : 0 ≤ y₁) (hy2 : 0 ≤ y₂) (hbeq : bucket4Upper x₁ = bucket4Upper x₂) :
    Real.sqrt 2 / 2 ≤ x₁ * x₂ + y₁ * y₂ := by
  have hrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hx1_le1 : x₁ ≤ 1 := by nlinarith only [hn1]
  have hx2_le1 : x₂ ≤ 1 := by nlinarith only [hn2]
  have hx1_ge : -1 ≤ x₁ := by nlinarith only [hn1]
  have hx2_ge : -1 ≤ x₂ := by nlinarith only [hn2]
  have hy1_le1 : y₁ ≤ 1 := by nlinarith only [hn1]
  have hy2_le1 : y₂ ≤ 1 := by nlinarith only [hn2]
  have hdist_dot : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = 2 - 2 * (x₁ * x₂ + y₁ * y₂) := by
    linear_combination hn1 + hn2
  have hb0 : ∀ {x : ℝ}, bucket4Upper x = 0 → Real.sqrt 2 / 2 ≤ x := by
    intro x hx; unfold bucket4Upper at hx; split_ifs at hx with h1 h2 h3
    · exact h1
    all_goals exact absurd (congrArg Fin.val hx) (by norm_num)
  have hb1 : ∀ {x : ℝ}, bucket4Upper x = 1 → 0 ≤ x ∧ x < Real.sqrt 2 / 2 := by
    intro x hx; unfold bucket4Upper at hx; split_ifs at hx with h1 h2 h3
    · exact absurd (congrArg Fin.val hx) (by norm_num)
    · exact ⟨h2, not_le.1 h1⟩
    all_goals exact absurd (congrArg Fin.val hx) (by norm_num)
  have hb2 : ∀ {x : ℝ}, bucket4Upper x = 2 → -(Real.sqrt 2 / 2) ≤ x ∧ x < 0 := by
    intro x hx; unfold bucket4Upper at hx; split_ifs at hx with h1 h2 h3
    · exact absurd (congrArg Fin.val hx) (by norm_num)
    · exact absurd (congrArg Fin.val hx) (by norm_num)
    · exact ⟨h3, not_le.1 h2⟩
    · exact absurd (congrArg Fin.val hx) (by norm_num)
  have hb3 : ∀ {x : ℝ}, bucket4Upper x = 3 → x < -(Real.sqrt 2 / 2) := by
    intro x hx; unfold bucket4Upper at hx; split_ifs at hx with h1 h2 h3
    · exact absurd (congrArg Fin.val hx) (by norm_num)
    · exact absurd (congrArg Fin.val hx) (by norm_num)
    · exact absurd (congrArg Fin.val hx) (by norm_num)
    · exact not_le.1 h3
  obtain ⟨b, h1b⟩ : ∃ b : Fin 4, bucket4Upper x₁ = b := ⟨_, rfl⟩
  have h2b : bucket4Upper x₂ = b := hbeq.symm.trans h1b
  fin_cases b
  · have hx1 := hb0 h1b; have hx2 := hb0 h2b
    have hy1_u : y₁ ≤ Real.sqrt 2 / 2 := by nlinarith only [hn1, hx1, hy1, hrt2_sq, hrt2]
    have hy2_u : y₂ ≤ Real.sqrt 2 / 2 := by nlinarith only [hn2, hx2, hy2, hrt2_sq, hrt2]
    have hdx : (x₁ - x₂) ^ 2 ≤ (1 - Real.sqrt 2 / 2) ^ 2 := by
      have h1 : x₁ - x₂ ≤ 1 - Real.sqrt 2 / 2 := by linarith
      have h2 : -(1 - Real.sqrt 2 / 2) ≤ x₁ - x₂ := by linarith
      nlinarith only [h1, h2]
    have hdy : (y₁ - y₂) ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by
      have h1 : y₁ - y₂ ≤ Real.sqrt 2 / 2 := by linarith
      have h2 : -(Real.sqrt 2 / 2) ≤ y₁ - y₂ := by linarith
      nlinarith only [h1, h2]
    nlinarith only [hdist_dot, hdx, hdy, hrt2_sq]
  · rcases hb1 h1b with ⟨hx1l, hx1u⟩; rcases hb1 h2b with ⟨hx2l, hx2u⟩
    have hy1_l : Real.sqrt 2 / 2 ≤ y₁ := by nlinarith only [hn1, hx1l, hx1u, hy1, hrt2_sq, hrt2]
    have hy2_l : Real.sqrt 2 / 2 ≤ y₂ := by nlinarith only [hn2, hx2l, hx2u, hy2, hrt2_sq, hrt2]
    have hdx : (x₁ - x₂) ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by
      have h1 : x₁ - x₂ ≤ Real.sqrt 2 / 2 := by linarith
      have h2 : -(Real.sqrt 2 / 2) ≤ x₁ - x₂ := by linarith
      nlinarith only [h1, h2]
    have hdy : (y₁ - y₂) ^ 2 ≤ (1 - Real.sqrt 2 / 2) ^ 2 := by
      have h1 : y₁ - y₂ ≤ 1 - Real.sqrt 2 / 2 := by linarith
      have h2 : -(1 - Real.sqrt 2 / 2) ≤ y₁ - y₂ := by linarith
      nlinarith only [h1, h2]
    nlinarith only [hdist_dot, hdx, hdy, hrt2_sq]
  · rcases hb2 h1b with ⟨hx1l, hx1u⟩; rcases hb2 h2b with ⟨hx2l, hx2u⟩
    have hy1_l : Real.sqrt 2 / 2 ≤ y₁ := by nlinarith only [hn1, hx1l, hx1u, hy1, hrt2_sq, hrt2]
    have hy2_l : Real.sqrt 2 / 2 ≤ y₂ := by nlinarith only [hn2, hx2l, hx2u, hy2, hrt2_sq, hrt2]
    have hdx : (x₁ - x₂) ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by
      have h1 : x₁ - x₂ ≤ Real.sqrt 2 / 2 := by linarith
      have h2 : -(Real.sqrt 2 / 2) ≤ x₁ - x₂ := by linarith
      nlinarith only [h1, h2]
    have hdy : (y₁ - y₂) ^ 2 ≤ (1 - Real.sqrt 2 / 2) ^ 2 := by
      have h1 : y₁ - y₂ ≤ 1 - Real.sqrt 2 / 2 := by linarith
      have h2 : -(1 - Real.sqrt 2 / 2) ≤ y₁ - y₂ := by linarith
      nlinarith only [h1, h2]
    nlinarith only [hdist_dot, hdx, hdy, hrt2_sq]
  · have hx1 := hb3 h1b; have hx2 := hb3 h2b
    have hy1_u : y₁ ≤ Real.sqrt 2 / 2 := by nlinarith only [hn1, hx1, hy1, hrt2_sq, hrt2]
    have hy2_u : y₂ ≤ Real.sqrt 2 / 2 := by nlinarith only [hn2, hx2, hy2, hrt2_sq, hrt2]
    have hdx : (x₁ - x₂) ^ 2 ≤ (1 - Real.sqrt 2 / 2) ^ 2 := by
      have h1 : x₁ - x₂ ≤ 1 - Real.sqrt 2 / 2 := by linarith
      have h2 : -(1 - Real.sqrt 2 / 2) ≤ x₁ - x₂ := by linarith
      nlinarith only [h1, h2]
    have hdy : (y₁ - y₂) ^ 2 ≤ (Real.sqrt 2 / 2) ^ 2 := by
      have h1 : y₁ - y₂ ≤ Real.sqrt 2 / 2 := by linarith
      have h2 : -(Real.sqrt 2 / 2) ≤ y₁ - y₂ := by linarith
      nlinarith only [h1, h2]
    nlinarith only [hdist_dot, hdx, hdy, hrt2_sq]

/-- **Unconditional Frontier-Vertex `(1 + η)`-Degree Cap (`≤ 4`, `0 ≤ η ≤ 1 / 7`):**
Every point `p ∈ A` on `frontier (convexHull ℝ A)` of a `1`-separated planar set `A`
(collinear or non-collinear) has at most `4` `(1 + η)`-near neighbors in `A`. -/
theorem card_nearNeighbors_le_four_of_mem_frontier {A : Finset Plane} {η : ℝ}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 7)
    {p : Plane} (hp : p ∈ A) (hfr : p ∈ frontier (convexHull ℝ (A : Set Plane))) :
    (nearNeighbors A η p).card ≤ 4 := by
  classical
  have hsepD := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep
  -- Obtain a unit vector `e₂` such that `∀ q ∈ A, 0 ≤ inner ℝ (q - p) e₂` (both collinear & non-collinear).
  have hex_e2 : ∃ e₂ : Plane, ‖e₂‖ = 1 ∧ ∀ q ∈ A, 0 ≤ inner ℝ (q - p) e₂ := by
    by_cases hcol : Collinear ℝ (A : Set Plane)
    · rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
      rcases hcol with ⟨p₀, v, hp₀⟩
      by_cases hv : v = 0
      · refine ⟨!₂[1, 0], ?_, fun q hq => ?_⟩
        · have hsq : ‖(!₂[1, 0] : Plane)‖ ^ 2 = 1 := by rw [norm_sq_plane_np]; simp
          nlinarith only [hsq, norm_nonneg (!₂[1, 0] : Plane)]
        · rcases hp₀ q hq with ⟨rq, hq_eq⟩
          rcases hp₀ p hp with ⟨rp, hp_eq⟩
          rw [hq_eq, hp_eq, hv, smul_zero, smul_zero, sub_self, inner_zero_left]
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
        set e₁ : Plane := (‖v‖⁻¹) • v
        have he₁ : ‖e₁‖ = 1 := by
          dsimp only [e₁]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hv_pos), inv_mul_cancel₀ hv_pos.ne']
        set e₂ : Plane := !₂[-e₁ 1, e₁ 0]
        have he₂ : ‖e₂‖ = 1 := by
          have h1 : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by rw [← norm_sq_plane_np, he₁]; norm_num
          have hsq : ‖e₂‖ ^ 2 = 1 := by rw [norm_sq_plane_np]; simp [e₂]; nlinarith only [h1]
          nlinarith only [hsq, norm_nonneg e₂]
        refine ⟨e₂, he₂, fun q hq => ?_⟩
        rcases hp₀ q hq with ⟨rq, hq_eq⟩
        rcases hp₀ p hp with ⟨rp, hp_eq⟩
        have hqp : q - p = ((rq - rp) * ‖v‖) • e₁ := by
          dsimp only [e₁]
          rw [hq_eq, hp_eq, vadd_eq_add, vadd_eq_add, add_sub_add_right_eq_sub, ← sub_smul,
            smul_smul, mul_assoc, mul_inv_cancel₀ hv_pos.ne', mul_one]
        rw [hqp, real_inner_smul_left, inner_plane_np]
        simp [e₂]
        ring_nf
        exact le_rfl
    · obtain ⟨ν, hν_ne, hν_supp⟩ := exists_support_vector hcol hfr
      have hν_pos : 0 < ‖ν‖ := norm_pos_iff.2 hν_ne
      set e₂ : Plane := (‖ν‖⁻¹) • (-ν)
      have he₂ : ‖e₂‖ = 1 := by
        dsimp only [e₂]
        rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hν_pos),
          inv_mul_cancel₀ hν_pos.ne']
      refine ⟨e₂, he₂, fun q hq => ?_⟩
      dsimp only [e₂]
      rw [real_inner_smul_right, inner_neg_right, inner_sub_left]
      have hle := hν_supp q hq
      rw [← real_inner_comm q ν, ← real_inner_comm p ν]
      exact mul_nonneg (inv_nonneg.2 hν_pos.le) (by linarith)
  obtain ⟨e₂, he₂, he₂_nn⟩ := hex_e2
  set e₁ : Plane := !₂[e₂ 1, -e₂ 0]
  have he₁ : ‖e₁‖ = 1 := by
    have h2 : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1 := by rw [← norm_sq_plane_np, he₂]; norm_num
    have hsq : ‖e₁‖ ^ 2 = 1 := by rw [norm_sq_plane_np]; simp [e₁]; nlinarith only [h2]
    nlinarith only [hsq, norm_nonneg e₁]
  have hframe : ∀ u v : Plane,
      inner ℝ u e₁ * inner ℝ v e₁ + inner ℝ u e₂ * inner ℝ v e₂ = inner ℝ u v := by
    intro u v
    have h2 : e₂ 0 ^ 2 + e₂ 1 ^ 2 = 1 := by rw [← norm_sq_plane_np, he₂]; norm_num
    rw [inner_plane_np u e₁, inner_plane_np v e₁, inner_plane_np u e₂, inner_plane_np v e₂,
      inner_plane_np u v]
    simp only [e₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (u 0 * v 0 + u 1 * v 1) * h2
  let buck : Plane → Fin 4 := fun q => bucket4Upper ((dist p q)⁻¹ * inner ℝ (q - p) e₁)
  have hinj : Set.InjOn buck (nearNeighbors A η p : Set Plane) := by
    intro q₁ hq₁ q₂ hq₂ hbeq
    by_contra hqne
    rcases Finset.mem_filter.1 hq₁ with ⟨hq₁A, hq₁p, hq₁u⟩
    rcases Finset.mem_filter.1 hq₂ with ⟨hq₂A, hq₂p, hq₂u⟩
    have hr₁_ge : 1 ≤ dist p q₁ := hsepD hp hq₁A hq₁p.symm
    have hr₂_ge : 1 ≤ dist p q₂ := hsepD hp hq₂A hq₂p.symm
    have hd12 : 1 ≤ dist q₁ q₂ := hsepD hq₁A hq₂A hqne
    set r₁ := dist p q₁
    set r₂ := dist p q₂
    have hr₁_pos : 0 < r₁ := by linarith
    have hr₂_pos : 0 < r₂ := by linarith
    set x₁ := r₁⁻¹ * inner ℝ (q₁ - p) e₁
    set y₁ := r₁⁻¹ * inner ℝ (q₁ - p) e₂
    set x₂ := r₂⁻¹ * inner ℝ (q₂ - p) e₁
    set y₂ := r₂⁻¹ * inner ℝ (q₂ - p) e₂
    have hn1 : x₁ ^ 2 + y₁ ^ 2 = 1 := by
      have hself := hframe (q₁ - p) (q₁ - p)
      rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm] at hself
      have hne1 : dist p q₁ ≠ 0 := hr₁_pos.ne'
      dsimp only [x₁, y₁, r₁]
      field_simp [hne1]
      nlinarith only [hself]
    have hn2 : x₂ ^ 2 + y₂ ^ 2 = 1 := by
      have hself := hframe (q₂ - p) (q₂ - p)
      rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm] at hself
      have hne2 : dist p q₂ ≠ 0 := hr₂_pos.ne'
      dsimp only [x₂, y₂, r₂]
      field_simp [hne2]
      nlinarith only [hself]
    have hy1 : 0 ≤ y₁ := mul_nonneg (inv_nonneg.2 hr₁_pos.le) (he₂_nn q₁ hq₁A)
    have hy2 : 0 ≤ y₂ := mul_nonneg (inv_nonneg.2 hr₂_pos.le) (he₂_nn q₂ hq₂A)
    have hdot_ge : Real.sqrt 2 / 2 ≤ x₁ * x₂ + y₁ * y₂ :=
      bucket4Upper_dot_ge_sqrt2_div_two hn1 hn2 hy1 hy2 hbeq
    have hdot_eq : x₁ * x₂ + y₁ * y₂ = (r₁ * r₂)⁻¹ * inner ℝ (q₁ - p) (q₂ - p) := by
      have hf := hframe (q₁ - p) (q₂ - p)
      dsimp only [x₁, y₁, x₂, y₂]
      field_simp [hr₁_pos.ne', hr₂_pos.ne']
      linarith
    have hcos_ineq : 2 * r₁ * r₂ * (x₁ * x₂ + y₁ * y₂) ≤ r₁ ^ 2 + r₂ ^ 2 - 1 := by
      have hsub : q₁ - q₂ = (q₁ - p) - (q₂ - p) := by abel
      have hsq : 1 ≤ ‖(q₁ - p) - (q₂ - p)‖ ^ 2 := by
        rw [← hsub, ← dist_eq_norm]; nlinarith only [hd12]
      rw [norm_sub_sq_real, ← dist_eq_norm, ← dist_eq_norm, dist_comm q₁ p, dist_comm q₂ p] at hsq
      have hmul : 2 * r₁ * r₂ * (x₁ * x₂ + y₁ * y₂) = 2 * inner ℝ (q₁ - p) (q₂ - p) := by
        rw [hdot_eq]; field_simp [hr₁_pos.ne', hr₂_pos.ne']
      dsimp only [r₁, r₂] at hmul ⊢
      linarith
    have hcos_le : x₁ * x₂ + y₁ * y₂ ≤ 1 - 1 / (2 * (1 + η) ^ 2) :=
      cos_le_one_sub_inv_two_sq_np hr₁_ge hq₁u hr₂_ge hq₂u (by linarith) hcos_ineq
    have h79 : 1 - 1 / (2 * (1 + η) ^ 2) ≤ (79 / 128 : ℝ) := by
      have h1 : (1 + η) ^ 2 ≤ (8 / 7 : ℝ) ^ 2 := by nlinarith only [hη0, hη]
      have h2 : 1 / (2 * (8 / 7 : ℝ) ^ 2) ≤ 1 / (2 * (1 + η) ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith only [h1]
      have h3 : (49 / 128 : ℝ) = 1 / (2 * (8 / 7 : ℝ) ^ 2) := by norm_num
      linarith
    have hrt2_gt : (79 / 128 : ℝ) < Real.sqrt 2 / 2 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
      nlinarith only [hsq2, hrt2_pos]
    linarith
  calc (nearNeighbors A η p).card
      ≤ (Finset.univ : Finset (Fin 4)).card :=
        Finset.card_le_card_of_injOn buck (fun _ _ => Finset.mem_univ _) hinj
    _ = 4 := by simp

/-! ### 4. Sharpened `nearDegGeFive` Diameter Bound (`D - 1 + 4η`, `0 ≤ η ≤ 1 / 7`) & Harborth Stability -/

private lemma sum_fin_succ_sub_castSucc_np {m : ℕ} (φ : Fin (m + 1) → ℝ) :
    ∑ i : Fin m, (φ i.succ - φ i.castSucc) = φ (Fin.last m) - φ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun k : Fin (m + 1) => φ k.castSucc)
    simp only [Fin.castSucc_zero] at hprev
    have hstep : ∑ i : Fin m, (φ i.castSucc.succ - φ i.castSucc.castSucc) =
        ∑ i : Fin m, (φ i.succ.castSucc - φ i.castSucc.castSucc) :=
      Finset.sum_congr rfl fun _ _ => rfl
    rw [hstep, hprev]
    have hlast : (Fin.last m).castSucc = (Fin.last m).castSucc := rfl
    have hsucc_last : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
    rw [hsucc_last]
    ring

private lemma exists_nearNeighbor_inner_ge_half_sub_two_mul {A : Finset Plane} {η : ℝ}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 7)
    {p u : Plane} (hp : p ∈ A) (hu : ‖u‖ = 1) (hdeg : 5 ≤ (nearNeighbors A η p).card) :
    ∃ q ∈ nearNeighbors A η p, 1 / 2 - 2 * η ≤ inner ℝ (q - p) u := by
  classical
  have hsepD := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep
  set E := nearNeighbors A η p
  set m := E.card
  have hm5 : 5 ≤ m := hdeg
  have hsepE : IsSeparated' 1 (E : Set Plane) :=
    hsep.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
  have hr_ge : ∀ q ∈ E, 1 ≤ dist p q := fun q hq =>
    hsepD hp (Finset.mem_filter.1 hq).1 (Finset.mem_filter.1 hq).2.1.symm
  have hr_lt : ∀ q ∈ E, dist p q < 2 := fun q hq => by
    have hle := (Finset.mem_filter.1 hq).2.2; linarith
  obtain ⟨v, φ, hv_mem, hv_inj, _, hφ_strict, hφ_last, hv_polar⟩ :=
    exists_radialOrder_np (by omega : 2 ≤ m) rfl hsepE hr_ge hr_lt
  set C : ℝ := 1 - 1 / (2 * (1 + η) ^ 2)
  have hC_ge : (1 / 2 : ℝ) ≤ C := by
    dsimp only [C]
    have h1 : 1 ≤ (1 + η) ^ 2 := by nlinarith only [hη0]
    have h2 : 1 / (2 * (1 + η) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hC_le : C ≤ 79 / 128 := by
    dsimp only [C]
    have h1 : (1 + η) ^ 2 ≤ (8 / 7 : ℝ) ^ 2 := by nlinarith only [hη0, hη]
    have h2 : 1 / (2 * (8 / 7 : ℝ) ^ 2) ≤ 1 / (2 * (1 + η) ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [h1]
    have h3 : (49 / 128 : ℝ) = 1 / (2 * (8 / 7 : ℝ) ^ 2) := by norm_num
    linarith
  set α : ℝ := Real.arccos C
  have hcos_α : Real.cos α = C := Real.cos_arccos (by linarith) (by linarith)
  have hα_pos : 0 < α := by
    have hlt : C < 1 := by linarith
    have hle : 0 ≤ α := Real.arccos_nonneg C
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso; rw [← h, Real.cos_zero] at hcos_α; linarith
  have hα_le_pi3 : α ≤ Real.pi / 3 := by
    have h1 : Real.arccos C ≤ Real.arccos (1 / 2) := Real.arccos_le_arccos hC_ge
    have h2 : Real.arccos (1 / 2) = Real.pi / 3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    linarith
  -- Every cyclic gap `φ i.succ - φ i.castSucc` is at least `α`.
  have hgap_ge : ∀ i : Fin m, α ≤ φ i.succ - φ i.castSucc := by
    intro i
    by_contra hlt
    push Not at hlt
    have hpos : 0 < φ i.succ - φ i.castSucc :=
      sub_pos.2 (hφ_strict (Fin.castSucc_lt_succ))
    have hlt_pi : φ i.succ - φ i.castSucc < Real.pi := by linarith [Real.pi_pos]
    have hcos_gt : C < Real.cos (φ i.succ - φ i.castSucc) := by
      rw [← hcos_α]
      exact Real.strictAntiOn_cos ⟨hpos.le, hlt_pi.le⟩ ⟨hα_pos.le, by linarith [Real.pi_pos]⟩ hlt
    let j : Fin m := if hj : i.1 + 1 < m then ⟨i.1 + 1, hj⟩ else ⟨0, by omega⟩
    have hij : i ≠ j := by
      intro h
      dsimp only [j] at h
      split_ifs at h with hj
      · have := congrArg Fin.val h; dsimp at this; omega
      · have := congrArg Fin.val h; dsimp at this; omega
    have hv_ne : v i ≠ v j := fun h => hij (hv_inj h)
    have hd1 : 1 ≤ dist (v i) (v j) :=
      hsepD (Finset.mem_filter.1 (hv_mem i)).1 (Finset.mem_filter.1 (hv_mem j)).1 hv_ne
    have hr1l : 1 ≤ dist p (v i) := hr_ge _ (hv_mem i)
    have hr1u : dist p (v i) ≤ 1 + η := (Finset.mem_filter.1 (hv_mem i)).2.2
    have hr2l : 1 ≤ dist p (v j) := hr_ge _ (hv_mem j)
    have hr2u : dist p (v j) ≤ 1 + η := (Finset.mem_filter.1 (hv_mem j)).2.2
    have hvj_pol : v j - p = dist p (v j) • uVec (φ i.succ) := by
      by_cases hj : i.1 + 1 < m
      · have hj_eq : j = ⟨i.1 + 1, hj⟩ := by dsimp only [j]; rw [dite_eq_left hj]
        rw [hj_eq]
        have hidx : (⟨i.1 + 1, hj⟩ : Fin m).castSucc = i.succ := by ext; simp
        rw [← hidx]
        exact hv_polar ⟨i.1 + 1, hj⟩
      · have hj_eq : j = ⟨0, by omega⟩ := by dsimp only [j]; rw [dite_eq_right hj]
        rw [hj_eq]
        have hlast : i.succ = Fin.last m := by ext; simp; omega
        rw [hlast, hφ_last]
        have hper := uVec_add_int_two_pi_np (φ 0) 1
        simp only [Int.cast_one, one_mul] at hper
        rw [hper]
        have h0 : (⟨0, by omega⟩ : Fin m).castSucc = 0 := by ext; simp
        rw [← h0]
        exact hv_polar ⟨0, by omega⟩
    have hdsq := dist_sq_polar_np (hv_polar i) hvj_pol
    have hcos_ineq : 2 * dist p (v i) * dist p (v j) * Real.cos (φ i.succ - φ i.castSucc) ≤
        dist p (v i) ^ 2 + dist p (v j) ^ 2 - 1 := by
      nlinarith only [hd1, hdsq]
    have hleC := cos_le_one_sub_inv_two_sq_np hr1l hr1u hr2l hr2u (by linarith) hcos_ineq
    linarith
  -- Represent `u = uVec θ` with `θ ∈ [φ 0, φ (Fin.last m))`.
  have hu_ang : u = uVec (angle2 u) := by
    have h := eq_norm_smul_uVec_angle2 u
    rw [hu, one_smul] at h
    exact h
  set k_sh : ℤ := ⌈(φ 0 - angle2 u) / (2 * Real.pi)⌉
  set θ : ℝ := angle2 u + (k_sh : ℝ) * (2 * Real.pi)
  have hu_θ : u = uVec θ := by
    rw [hu_ang]; exact (uVec_add_int_two_pi_np (angle2 u) k_sh).symm
  have h2pi_pos : 0 < 2 * Real.pi := by linarith [Real.pi_pos]
  have hθ_ge : φ 0 ≤ θ := by
    have hle := Int.le_ceil ((φ 0 - angle2 u) / (2 * Real.pi))
    have hmul : φ 0 - angle2 u ≤ (k_sh : ℝ) * (2 * Real.pi) := (div_le_iff₀ h2pi_pos).1 hle
    linarith
  have hθ_lt : θ < φ (Fin.last m) := by
    rw [hφ_last]
    have hlt := Int.ceil_lt_add_one ((φ 0 - angle2 u) / (2 * Real.pi))
    have hmul : (k_sh : ℝ) * (2 * Real.pi) < ((φ 0 - angle2 u) / (2 * Real.pi) + 1) * (2 * Real.pi) :=
      mul_lt_mul_of_pos_right hlt h2pi_pos
    have hsimp : ((φ 0 - angle2 u) / (2 * Real.pi) + 1) * (2 * Real.pi) = φ 0 - angle2 u + 2 * Real.pi := by
      field_simp [h2pi_pos.ne']
    linarith
  -- Find `i₀ : Fin m` such that `φ i₀.castSucc ≤ θ < φ i₀.succ`.
  have hex_i0 : ∃ i₀ : Fin m, φ i₀.castSucc ≤ θ ∧ θ < φ i₀.succ := by
    set S_le : Finset (Fin m) := Finset.univ.filter (fun i : Fin m => φ i.castSucc ≤ θ)
    have hS_ne : S_le.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
      have h0 : (⟨0, by omega⟩ : Fin m).castSucc = 0 := by ext; simp
      rwa [h0]⟩⟩
    set i₀ := S_le.max' hS_ne
    have hi₀_le : φ i₀.castSucc ≤ θ := (Finset.mem_filter.1 (S_le.max'_mem hS_ne)).2
    refine ⟨i₀, hi₀_le, ?_⟩
    by_cases hlt_m : i₀.1 + 1 < m
    · set i₁ : Fin m := ⟨i₀.1 + 1, hlt_m⟩
      have hi₁_eq : i₁.castSucc = i₀.succ := by ext; simp [i₁]
      rw [← hi₁_eq]
      by_contra hge
      push Not at hge
      have hi₁_mem : i₁ ∈ S_le := Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩
      have hle_max : i₁ ≤ i₀ := S_le.le_max' i₁ hi₁_mem
      have : i₁.1 ≤ i₀.1 := hle_max
      dsimp only [i₁] at this
      omega
    · have hlast : i₀.succ = Fin.last m := by ext; simp; omega
      rwa [hlast]
  obtain ⟨i₀, hi₀_le, hi₀_lt⟩ := hex_i0
  have hsum_gaps : ∑ i : Fin m, (φ i.succ - φ i.castSucc) = 2 * Real.pi := by
    have htele := sum_fin_succ_sub_castSucc_np φ
    linarith [htele, hφ_last]
  have hgap_i0_le : φ i₀.succ - φ i₀.castSucc ≤ 2 * Real.pi - 4 * α := by
    have hsplit : ∑ i : Fin m, (φ i.succ - φ i.castSucc) =
        (φ i₀.succ - φ i₀.castSucc) + ∑ i ∈ Finset.univ.erase i₀, (φ i.succ - φ i.castSucc) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    have her_card : (Finset.univ.erase i₀ : Finset (Fin m)).card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have her_ge : ((m - 1 : ℕ) : ℝ) * α ≤ ∑ i ∈ Finset.univ.erase i₀, (φ i.succ - φ i.castSucc) := by
      calc ((m - 1 : ℕ) : ℝ) * α
          = ∑ _i ∈ Finset.univ.erase i₀, α := by rw [Finset.sum_const, her_card, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Finset.univ.erase i₀, (φ i.succ - φ i.castSucc) :=
              Finset.sum_le_sum fun i _ => hgap_ge i
    have hm4 : (4 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ m - 1)
    nlinarith only [hsum_gaps, hsplit, her_ge, hm4, hα_pos]
  have hlower_cos : 1 / 2 - 2 * η ≤ Real.cos (Real.pi - 2 * α) := by
    have hcos_eq : Real.cos (Real.pi - 2 * α) = 1 - 2 * C ^ 2 := by
      rw [Real.cos_pi_sub, Real.cos_two_mul, hcos_α]; ring
    rw [hcos_eq]
    dsimp only [C]
    have hpos4 : 0 < 2 * (1 + η) ^ 4 := by positivity
    have hdiff : (1 - 2 * (1 - 1 / (2 * (1 + η) ^ 2)) ^ 2) - (1 / 2 - 2 * η) =
        (2 * η ^ 2 + 12 * η ^ 3 + 13 * η ^ 4 + 4 * η ^ 5) / (2 * (1 + η) ^ 4) := by
      field_simp [hpos4.ne']
      ring
    have hnum_nn : 0 ≤ 2 * η ^ 2 + 12 * η ^ 3 + 13 * η ^ 4 + 4 * η ^ 5 := by positivity
    have hdiv_nn : 0 ≤ (2 * η ^ 2 + 12 * η ^ 3 + 13 * η ^ 4 + 4 * η ^ 5) / (2 * (1 + η) ^ 4) :=
      div_nonneg hnum_nn hpos4.le
    linarith
  have hbound_pos : 0 < 1 / 2 - 2 * η := by linarith
  have hpi2_lt : Real.pi - 2 * α < Real.pi := by linarith [hα_pos]
  by_cases hleft : θ - φ i₀.castSucc ≤ Real.pi - 2 * α
  · refine ⟨v i₀, hv_mem i₀, ?_⟩
    rw [hv_polar i₀, hu_θ, real_inner_smul_left, inner_uVec_uVec_np]
    have hcos_ge : Real.cos (Real.pi - 2 * α) ≤ Real.cos (θ - φ i₀.castSucc) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.2 hi₀_le) hpi2_lt.le hleft
    have hr1 := hr_ge (v i₀) (hv_mem i₀)
    have hcos_ge2 : 1 / 2 - 2 * η ≤ Real.cos (θ - φ i₀.castSucc) := le_trans hlower_cos hcos_ge
    nlinarith only [hr1, hcos_ge2, hbound_pos]
  · have hright : φ i₀.succ - θ ≤ Real.pi - 2 * α := by linarith
    let j : Fin m := if hj : i₀.1 + 1 < m then ⟨i₀.1 + 1, hj⟩ else ⟨0, by omega⟩
    have hvj_pol : v j - p = dist p (v j) • uVec (φ i₀.succ) := by
      by_cases hj : i₀.1 + 1 < m
      · have hj_eq : j = ⟨i₀.1 + 1, hj⟩ := by dsimp only [j]; rw [dite_eq_left hj]
        rw [hj_eq]
        have hidx : (⟨i₀.1 + 1, hj⟩ : Fin m).castSucc = i₀.succ := by ext; simp
        rw [← hidx]
        exact hv_polar ⟨i₀.1 + 1, hj⟩
      · have hj_eq : j = ⟨0, by omega⟩ := by dsimp only [j]; rw [dite_eq_right hj]
        rw [hj_eq]
        have hlast : i₀.succ = Fin.last m := by ext; simp; omega
        rw [hlast, hφ_last]
        have hper := uVec_add_int_two_pi_np (φ 0) 1
        simp only [Int.cast_one, one_mul] at hper
        rw [hper]
        have h0 : (⟨0, by omega⟩ : Fin m).castSucc = 0 := by ext; simp
        rw [← h0]
        exact hv_polar ⟨0, by omega⟩
    refine ⟨v j, hv_mem j, ?_⟩
    rw [hvj_pol, hu_θ, real_inner_smul_left, inner_uVec_uVec_np]
    have hcos_even : Real.cos (θ - φ i₀.succ) = Real.cos (φ i₀.succ - θ) := by
      rw [← Real.cos_neg]; congr 1; ring
    rw [hcos_even]
    have hcos_ge : Real.cos (Real.pi - 2 * α) ≤ Real.cos (φ i₀.succ - θ) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (sub_nonneg.2 hi₀_lt.le) hpi2_lt.le hright
    have hr1 := hr_ge (v j) (hv_mem j)
    have hcos_ge2 : 1 / 2 - 2 * η ≤ Real.cos (φ i₀.succ - θ) := le_trans hlower_cos hcos_ge
    nlinarith only [hr1, hcos_ge2, hbound_pos]

/-- **Sharpened Diameter Bound for `nearDegGeFive` (`diam(A_{≥5,η}) ≤ D - 1 + 4η`, `0 ≤ η ≤ 1 / 7`):** -/
theorem dist_nearDegGeFive_le_sub_one_add {A : Finset Plane} {D η : ℝ}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 7)
    {p₁ p₂ : Plane} (hp₁ : p₁ ∈ nearDegGeFive A η) (hp₂ : p₂ ∈ nearDegGeFive A η) :
    dist p₁ p₂ ≤ D - 1 + 4 * η := by
  rcases Finset.mem_filter.1 hp₁ with ⟨hp₁A, hdeg₁⟩
  rcases Finset.mem_filter.1 hp₂ with ⟨hp₂A, hdeg₂⟩
  by_cases heq : p₁ = p₂
  · set u : Plane := !₂[1, 0]
    have hu : ‖u‖ = 1 := by
      have hsq : ‖u‖ ^ 2 = 1 := by rw [norm_sq_plane_np]; simp [u]
      nlinarith only [hsq, norm_nonneg u]
    have hnu : ‖-u‖ = 1 := by rwa [norm_neg]
    obtain ⟨q₂, hq₂, h2⟩ := exists_nearNeighbor_inner_ge_half_sub_two_mul hsep hη0 hη hp₂A hu hdeg₂
    obtain ⟨q₁, hq₁, h1⟩ := exists_nearNeighbor_inner_ge_half_sub_two_mul hsep hη0 hη hp₁A hnu hdeg₁
    have h1' : 1 / 2 - 2 * η ≤ inner ℝ (p₁ - q₁) u := by
      rw [inner_neg_right, ← inner_neg_left, neg_sub] at h1; exact h1
    have hproj : 1 - 4 * η ≤ inner ℝ (q₂ - q₁) u := by
      have hsub : q₂ - q₁ = (q₂ - p₂) + (p₁ - q₁) := by rw [heq]; abel
      rw [hsub, inner_add_left]; linarith
    have hcs : inner ℝ (q₂ - q₁) u ≤ dist q₂ q₁ := by
      calc inner ℝ (q₂ - q₁) u ≤ ‖q₂ - q₁‖ * ‖u‖ := real_inner_le_norm _ _
        _ = dist q₂ q₁ := by rw [hu, mul_one, ← dist_eq_norm]
    have hD : dist q₂ q₁ ≤ D :=
      hdiam q₂ (Finset.mem_filter.1 hq₂).1 q₁ (Finset.mem_filter.1 hq₁).1
    rw [heq, dist_self]; linarith
  · have hd_pos : 0 < dist p₁ p₂ := dist_pos.2 heq
    set u : Plane := (dist p₁ p₂)⁻¹ • (p₂ - p₁)
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hd_pos), ← dist_eq_norm,
        dist_comm p₂ p₁, inv_mul_cancel₀ hd_pos.ne']
    have hnu : ‖-u‖ = 1 := by rwa [norm_neg]
    obtain ⟨q₂, hq₂, h2⟩ := exists_nearNeighbor_inner_ge_half_sub_two_mul hsep hη0 hη hp₂A hu hdeg₂
    obtain ⟨q₁, hq₁, h1⟩ := exists_nearNeighbor_inner_ge_half_sub_two_mul hsep hη0 hη hp₁A hnu hdeg₁
    have h1' : 1 / 2 - 2 * η ≤ inner ℝ (p₁ - q₁) u := by
      rw [inner_neg_right, ← inner_neg_left, neg_sub] at h1; exact h1
    have hmid : inner ℝ (p₂ - p₁) u = dist p₁ p₂ := by
      dsimp only [u]
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm p₂ p₁, sq,
        ← mul_assoc, inv_mul_cancel₀ hd_pos.ne', one_mul]
    have hproj : dist p₁ p₂ + (1 - 4 * η) ≤ inner ℝ (q₂ - q₁) u := by
      have hsub : q₂ - q₁ = (q₂ - p₂) + (p₂ - p₁) + (p₁ - q₁) := by abel
      rw [hsub, inner_add_left, inner_add_left, hmid]; linarith
    have hcs : inner ℝ (q₂ - q₁) u ≤ dist q₂ q₁ := by
      calc inner ℝ (q₂ - q₁) u ≤ ‖q₂ - q₁‖ * ‖u‖ := real_inner_le_norm _ _
        _ = dist q₂ q₁ := by rw [hu, mul_one, ← dist_eq_norm]
    have hD : dist q₂ q₁ ≤ D :=
      hdiam q₂ (Finset.mem_filter.1 hq₂).1 q₁ (Finset.mem_filter.1 hq₁).1
    linarith

private lemma card_nearDegGeFive_lt_sharp {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 7) :
    ((nearDegGeFive A η).card : ℝ) <
      (n : ℝ) - Real.pi * (1 / Real.sqrt 3 - 1 / 2 + secondOrderDefect n / Real.sqrt 3 -
        (4 / Real.sqrt 3) * η) * minDiam n + 1 := by
  set D : ℝ := minDiam n
  set c : ℝ := secondOrderDefect n
  set s : ℝ := 1 - 4 * η
  set A5 : Finset Plane := nearDegGeFive A η
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hrt3_gt : (1 : ℝ) < Real.sqrt 3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hrt3]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hD_ge1 : 1 ≤ D := by
    have h2 : minDiam 2 ≤ minDiam n := minDiam_mono (by omega)
    rw [minDiam_two] at h2; exact h2
  have hs_pos : 0 < s := by dsimp only [s]; linarith
  have hs_le1 : s ≤ 1 := by dsimp only [s]; linarith
  have hn_eq : (n : ℝ) = (Real.pi / (2 * Real.sqrt 3)) * (D + c) ^ 2 := nat_eq_thue_expand_np n
  have hdiamA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D := fun x hx y hy => by
    dsimp only [D]; rw [← hA.diam_eq]
    exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy
  have hdiam5 : ∀ x ∈ A5, ∀ y ∈ A5, dist x y ≤ D - s := fun x hx y hy => by
    have h := dist_nearDegGeFive_le_sub_one_add hA.1.2 hdiamA hη0 hη hx hy
    dsimp only [s]; linarith
  have hsep5 : IsSeparated' 1 (A5 : Set Plane) :=
    hA.1.2.mono (Finset.coe_subset.2 (Finset.filter_subset _ _))
  have holer := card_le_sharp_oler_of_diam_le (by linarith : 0 ≤ D - s) hsep5 hdiam5
  -- Exact algebraic residual: RHS - Oler(D - s) = (π/(2√3)) * c² + s * (π/2 - (π/(2√3)) * s) > 0!
  have hres : ((n : ℝ) - Real.pi * (1 / Real.sqrt 3 - 1 / 2 + c / Real.sqrt 3 -
      (4 / Real.sqrt 3) * η) * D + 1) -
      ((Real.pi / (2 * Real.sqrt 3)) * (D - s) ^ 2 + (Real.pi / 2) * (D - s) + 1) =
      (Real.pi / (2 * Real.sqrt 3)) * c ^ 2 + s * (Real.pi / 2 - (Real.pi / (2 * Real.sqrt 3)) * s) := by
    rw [hn_eq]
    dsimp only [s]
    field_simp [hrt3.ne']
    ring
  have hc2 : 0 ≤ (Real.pi / (2 * Real.sqrt 3)) * c ^ 2 := by positivity
  have hgap_pos : 0 < Real.pi / 2 - (Real.pi / (2 * Real.sqrt 3)) * s := by
    have h1 : (Real.pi / (2 * Real.sqrt 3)) * s ≤ Real.pi / (2 * Real.sqrt 3) := by
      have : 0 ≤ Real.pi / (2 * Real.sqrt 3) := by positivity
      nlinarith only [hs_le1, this]
    have h2 : Real.pi / (2 * Real.sqrt 3) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hrt3_gt, hpi]
    linarith
  have hterm_pos : 0 < s * (Real.pi / 2 - (Real.pi / (2 * Real.sqrt 3)) * s) :=
    mul_pos hs_pos hgap_pos
  linarith

/-- **Unconditional Micro-Gap-Immune Low-Degree Defect Bound (`∀ n ≥ 3`, `0 ≤ η ≤ 1 / 7`):**
Every `n`-minimiser (`n ≥ 3`) has strictly more than
`π (1/√3 - 1/2 + c_n/√3 - (4/√3)η) minDiam n - 1` vertices of `(1 + η)`-near degree `≤ 4`. -/
theorem card_nearDegLeFour_ge_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 7) :
    Real.pi * (1 / Real.sqrt 3 - 1 / 2 + secondOrderDefect n / Real.sqrt 3 -
      (4 / Real.sqrt 3) * η) * minDiam n - 1 <
      ((nearDegLeFour A η).card : ℝ) := by
  classical
  have hpart : (nearDegLeFour A η).card + (nearDegGeFive A η).card = n := by
    have hdisj : Disjoint (nearDegLeFour A η) (nearDegGeFive A η) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have a1 := (Finset.mem_filter.1 h1).2
      have a2 := (Finset.mem_filter.1 h2).2
      omega
    have hunion : nearDegLeFour A η ∪ nearDegGeFive A η = A := by
      ext p; simp only [nearDegLeFour, nearDegGeFive, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; by_cases h4 : (nearNeighbors A η p).card ≤ 4
        · exact Or.inl ⟨h, h4⟩
        · exact Or.inr ⟨h, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hA.1.1]
  have hpartR : ((nearDegLeFour A η).card : ℝ) + ((nearDegGeFive A η).card : ℝ) = (n : ℝ) := by
    exact_mod_cast hpart
  have h5 := card_nearDegGeFive_lt_sharp hn hA hη0 hη
  linarith

/-- **Unconditional Micro-Gap-Immune Harborth-Type Edge Upper Bound (`∀ n ≥ 3`, `0 ≤ η ≤ 1 / 10`):**
Reduces verbatim at `η = 0` to `card_unitEdges_lt_three_mul_sub_diam_of_isMinimiser` (cf. Harborth
1974 at `η = 0`, which has a sharper `√n`-constant), with `(7 π / √3) η` stability constant
(strictly positive subtraction slope on `η < 1 / 14 ≈ 0.0714` at `c_n = 0`; improved to positive
slope at `η = 1 / 10` in `BulkCrystallinityAndDefectScaling`). -/
theorem card_nearUnitEdges_lt_three_mul_sub_diam_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10) :
    ((nearUnitEdges A η).card : ℝ) <
      3 * (n : ℝ) - ((Real.pi / (2 * Real.sqrt 3)) * (1 + 2 * secondOrderDefect n) -
        (7 * Real.pi / Real.sqrt 3) * η) * minDiam n + 1 := by
  classical
  have hη7 : η ≤ 1 / 7 := by linarith
  have hhand : 2 * (nearUnitEdges A η).card ≤
      4 * n + (nearDegGeFive A η).card + (nearDegSix A η).card := by
    rw [two_mul_card_nearUnitEdges_eq_sum_deg]
    have hstep : ∑ p ∈ A, (nearNeighbors A η p).card ≤
        ∑ p ∈ A, (4 + (if 5 ≤ (nearNeighbors A η p).card then 1 else 0) +
          (if (nearNeighbors A η p).card = 6 then 1 else 0)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hd6 : (nearNeighbors A η p).card ≤ 6 := card_nearNeighbors_le_six hA.1.2 hη0 hη7 hp
      split_ifs <;> omega
    calc ∑ p ∈ A, (nearNeighbors A η p).card
        ≤ ∑ p ∈ A, (4 + (if 5 ≤ (nearNeighbors A η p).card then 1 else 0) +
            (if (nearNeighbors A η p).card = 6 then 1 else 0)) := hstep
      _ = (∑ _p ∈ A, 4) +
            (∑ p ∈ A, if 5 ≤ (nearNeighbors A η p).card then 1 else 0) +
            (∑ p ∈ A, if (nearNeighbors A η p).card = 6 then 1 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      _ = 4 * n + (nearDegGeFive A η).card + (nearDegSix A η).card := by
          simp [nearDegGeFive, nearDegSix, Finset.sum_const, Finset.sum_boole, hA.1.1, mul_comm]
  have hhandR : 2 * ((nearUnitEdges A η).card : ℝ) ≤
      4 * (n : ℝ) + ((nearDegGeFive A η).card : ℝ) + ((nearDegSix A η).card : ℝ) := by
    exact_mod_cast hhand
  have h5 := card_nearDegGeFive_lt_sharp hn hA hη0 hη7
  have h6 := card_nearDegSix_le_of_isMinimiser hn hA hη0 hη
  have hrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hcancel :
      Real.pi * (1 / Real.sqrt 3 - 1 / 2 + secondOrderDefect n / Real.sqrt 3 -
        (4 / Real.sqrt 3) * η) * minDiam n +
      (Real.pi / 2 + (Real.pi / Real.sqrt 3) * secondOrderDefect n -
        (10 * Real.pi / Real.sqrt 3) * η) * minDiam n =
      2 * (((Real.pi / (2 * Real.sqrt 3)) * (1 + 2 * secondOrderDefect n) -
        (7 * Real.pi / Real.sqrt 3) * η) * minDiam n) := by
    field_simp [hrt3.ne']
    ring
  linarith

end Erdos103
