module

public import Erdos103

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103.Flagship

open Erdos103.BezdekFodor8 (extremePts cyclicNext)

local instance (priority := 10000) instAtLeastTwo2 : Nat.AtLeastTwo 2 := ⟨Nat.le_refl 2⟩
local instance (priority := 10000) instAtLeastTwo3 : Nat.AtLeastTwo 3 := ⟨Nat.le_succ 2⟩

def det2 (u v : Plane) : ℝ :=
  u ⟨0, Nat.zero_lt_two⟩ * v ⟨1, Nat.one_lt_two⟩ - u ⟨1, Nat.one_lt_two⟩ * v ⟨0, Nat.zero_lt_two⟩

def dot2 (u v : Plane) : ℝ :=
  u ⟨0, Nat.zero_lt_two⟩ * v ⟨0, Nat.zero_lt_two⟩ + u ⟨1, Nat.one_lt_two⟩ * v ⟨1, Nat.one_lt_two⟩

noncomputable def uVec (θ : ℝ) : Plane := !₂[Real.cos θ, Real.sin θ]

noncomputable def secondOrderDefect (n : ℕ) : ℝ :=
  Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - minDiam n

structure HullPoly (A : Finset Plane) (m : ℕ) where
  hm : 3 ≤ m
  v : Fin m → Plane
  v_mem : ∀ i, v i ∈ extremePts A
  v_inj : Function.Injective v
  v_surj : ∀ x ∈ extremePts A, ∃ i, v i = x
  det_edge_pos : ∀ i : Fin m,
    0 < det2 (v (cyclicNext (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm) i) - v i)
             (v (cyclicNext (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm)
                  (cyclicNext (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm) i)) -
              v (cyclicNext (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm) i))
  support_nonneg : ∀ i : Fin m,
    ∀ p ∈ convexHull ℝ ((extremePts A : Finset Plane) : Set Plane),
      0 ≤ det2 (v (cyclicNext (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm) i) - v i) (p - v i)

theorem HullPoly.hmPos {A : Finset Plane} {m : ℕ} (P : HullPoly A m) : 0 < m :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) P.hm

noncomputable def hullPerim {A : Finset Plane} {m : ℕ} (P : HullPoly A m) : ℝ :=
  ∑ i : Fin m, dist (P.v i) (P.v (cyclicNext P.hmPos i))

noncomputable def hullSupport {A : Finset Plane} {m : ℕ} (P : HullPoly A m) (θ : ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, P.hmPos⟩, Finset.mem_univ _⟩ (fun i : Fin m => dot2 (P.v i) (uVec θ))

noncomputable def hullOddSupport {A : Finset Plane} {m : ℕ} (P : HullPoly A m) (θ : ℝ) : ℝ :=
  (hullSupport P θ - hullSupport P (θ + Real.pi)) / 2

noncomputable def hullSteinerCentroid {A : Finset Plane} {m : ℕ} (P : HullPoly A m) : Plane :=
  !₂[(2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, hullOddSupport P θ * Real.cos θ,
     (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, hullOddSupport P θ * Real.sin θ]

theorem two_pi_pos : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos

noncomputable def hullSupportFourierCoeff {A : Finset Plane} {m : ℕ}
    (P : HullPoly A m) (k : ℤ) : ℂ :=
  fourierCoeffOn two_pi_pos (fun θ : ℝ => (hullSupport P θ : ℂ)) k

private def HullPoly.ofCyclicPoly {A : Finset Plane} {m : ℕ}
    (Q : Erdos103.BezdekFodor8.CyclicPoly (extremePts A) m) : HullPoly A m :=
  ⟨Q.hm, Q.v, Q.v_mem, Q.v_inj, Q.v_surj, Q.det_edge_pos, Q.support_nonneg⟩

private lemma secondOrderDefect_eq (n : ℕ) :
    secondOrderDefect n = Erdos103.secondOrderDefect n := rfl

private lemma hullPerim_ofCyclicPoly {A : Finset Plane} {m : ℕ}
    (Q : Erdos103.BezdekFodor8.CyclicPoly (extremePts A) m) :
    hullPerim (HullPoly.ofCyclicPoly Q) = Erdos103.VoronoiPacking.polyPerim Q := rfl

private lemma dot2_eq_inner (u v : Plane) : dot2 u v = inner ℝ u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [dot2, mul_comm]

private lemma hullSupport_ofCyclicPoly {A : Finset Plane} {m : ℕ}
    (Q : Erdos103.BezdekFodor8.CyclicPoly (extremePts A) m) (θ : ℝ) :
    hullSupport (HullPoly.ofCyclicPoly Q) θ = Erdos103.supportFun Q θ := by
  simp only [hullSupport, Erdos103.supportFun, dot2_eq_inner]
  rfl

private lemma hullOddSupport_ofCyclicPoly {A : Finset Plane} {m : ℕ}
    (Q : Erdos103.BezdekFodor8.CyclicPoly (extremePts A) m) (θ : ℝ) :
    hullOddSupport (HullPoly.ofCyclicPoly Q) θ = Erdos103.oddSupportFun Q θ := by
  simp only [hullOddSupport, Erdos103.oddSupportFun, hullSupport_ofCyclicPoly]

private lemma hullSteinerCentroid_ofCyclicPoly {A : Finset Plane} {m : ℕ}
    (Q : Erdos103.BezdekFodor8.CyclicPoly (extremePts A) m) :
    hullSteinerCentroid (HullPoly.ofCyclicPoly Q) = Erdos103.steinerCentroid Q := by
  simp only [hullSteinerCentroid, Erdos103.steinerCentroid, hullOddSupport_ofCyclicPoly]

private lemma hullSupportFourierCoeff_ofCyclicPoly {A : Finset Plane} {m : ℕ}
    (Q : Erdos103.BezdekFodor8.CyclicPoly (extremePts A) m) (k : ℤ) :
    hullSupportFourierCoeff (HullPoly.ofCyclicPoly Q) k = Erdos103.supportFourierCoeff Q k := by
  simp only [hullSupportFourierCoeff, Erdos103.supportFourierCoeff, hullSupport_ofCyclicPoly]

theorem eventually_secondOrderDefect_ge_inv_250 :
    ∀ᶠ n in Filter.atTop, (1 / 250 : ℝ) ≤ secondOrderDefect n := by
  simpa only [secondOrderDefect_eq] using Erdos103.eventually_secondOrderDefect_ge_inv_250

theorem defect_le_sub_barbier_and_tsum_supportFourier {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : A ∈ separatedSets n) (hncol : ¬ Collinear ℝ (A : Set Plane)) :
    ∃ P : HullPoly A (extremePts A).card,
      let D := Metric.diam (A : Set Plane); let ΔB := D - hullPerim P / Real.pi
      Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - D ≤
        Real.sqrt 3 / 2 - (1 - ΔB / (2 * D)) * ΔB -
          (4 / D) * (∑' j : ℕ, (((j + 2 : ℕ) : ℝ) ^ 2 - 1) *
            ‖hullSupportFourierCoeff P ((j + 2 : ℕ) : ℤ)‖ ^ 2) +
          Real.sqrt 3 / (Real.pi * D) := by
  have hm3 : 3 ≤ (extremePts A).card := Erdos103.three_le_card_extremePts_of_not_collinear hncol
  obtain ⟨Q⟩ := Erdos103.BezdekFodor8.exists_cyclicPoly hm3 rfl
    (fun v hv => Erdos103.BezdekFodor8.notMem_convexHull_erase_of_mem_extremePts hv)
  refine ⟨HullPoly.ofCyclicPoly Q, ?_⟩
  simpa only [hullPerim_ofCyclicPoly, hullSupportFourierCoeff_ofCyclicPoly] using
    Erdos103.defect_le_sub_barbier_and_tsum_supportFourier hn hA Q

theorem steiner_annular_circularity_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ∃ P : HullPoly A (extremePts A).card,
      let z₀ := hullSteinerCentroid P; let D := minDiam n; let c := secondOrderDefect n
      let E_out := (3 * Real.pi / 8) * Real.sqrt ((Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / Real.pi)
      let E_w := (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - c) * D + 2 * Real.sqrt 3)
      (∀ x ∈ A, dist x z₀ ≤ D / 2 + E_out) ∧
      (Metric.closedBall z₀ (D / 2 - E_w - E_out) ⊆ convexHull ℝ (A : Set Plane)) ∧
      (Metric.closedBall z₀ (D / 2 - 3 * Real.sqrt D) ⊆ convexHull ℝ (A : Set Plane)) := by
  have hncol : ¬ Collinear ℝ (A : Set Plane) := Erdos103.not_collinear_of_isMinimiser_three hn hA
  have hm3 : 3 ≤ (extremePts A).card := Erdos103.three_le_card_extremePts_of_not_collinear hncol
  obtain ⟨Q⟩ := Erdos103.BezdekFodor8.exists_cyclicPoly hm3 rfl
    (fun v hv => Erdos103.BezdekFodor8.notMem_convexHull_erase_of_mem_extremePts hv)
  refine ⟨HullPoly.ofCyclicPoly Q, ?_⟩
  simpa only [hullSteinerCentroid_ofCyclicPoly, secondOrderDefect_eq] using
    Erdos103.steiner_annular_circularity_of_isMinimiser hn hA Q

theorem card_sdiff_nearDegSix_sandwich_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((Real.pi / 5 + (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n - 1 ≤
      ((A \ nearDegSix A (1 / 10)).card : ℝ) ∧ ((A \ nearDegSix A (1 / 10)).card : ℝ) ≤ 475 * minDiam n) ∧
    ((Real.pi / 14 + (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n - 1 ≤
      ((A \ nearDegSix A (1 / 7)).card : ℝ) ∧ ((A \ nearDegSix A (1 / 7)).card : ℝ) ≤ 190 * minDiam n) := by
  simpa only [secondOrderDefect_eq] using
    Erdos103.card_sdiff_nearDegSix_sandwich_of_isMinimiser hn hA

theorem card_nearUnitEdges_one_tenth_sandwich_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    3 * (n : ℝ) - 1425 * minDiam n ≤ ((nearUnitEdges A (1 / 10)).card : ℝ) ∧
    ((nearUnitEdges A (1 / 10)).card : ℝ) <
      3 * (n : ℝ) - ((Real.pi * (2 * Real.sqrt 3 - 3)) / 20 +
        (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n + 1 := by
  simpa only [secondOrderDefect_eq] using
    Erdos103.card_nearUnitEdges_one_tenth_sandwich_of_isMinimiser hn hA

theorem exists_mem_dist_lt_sharp_of_mem_diamHull_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    (hfit :
      let D := minDiam n; let c := secondOrderDefect n
      let E_out := (3 * Real.pi / 8) * Real.sqrt ((Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / Real.pi)
      let E_w := (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - c) * D + 2 * Real.sqrt 3)
      let ρ := Real.sqrt ((1 / 2 : ℝ) * (Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / (2 * Real.pi))
      E_w + E_out + ρ ≤ D / 2) :
    let D := minDiam n; let c := secondOrderDefect n
    let E_out := (3 * Real.pi / 8) * Real.sqrt ((Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / Real.pi)
    let E_w := (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - c) * D + 2 * Real.sqrt 3)
    let ρ := Real.sqrt ((1 / 2 : ℝ) * (Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / (2 * Real.pi))
    ∀ z ∈ diamHull A, ∃ x ∈ A, dist z x < 1 + 2 * (E_w + E_out + ρ) := by
  simpa only [secondOrderDefect_eq] using
    Erdos103.exists_mem_dist_lt_sharp_of_mem_diamHull_of_isMinimiser hn hA (by simpa only [secondOrderDefect_eq] using hfit)

theorem card_unitEdges_sharp_sandwich_of_h_lt_top {n : ℕ} (hn : 3 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    2 * (n : ℝ) - 2 * Real.pi * minDiam n + 1 ≤ ((incidentUnitEdges A A).card : ℝ) ∧
      ((incidentUnitEdges A A).card : ℝ) <
        3 * (n : ℝ) - (Real.pi / (2 * Real.sqrt 3)) * (1 + 2 * secondOrderDefect n) * minDiam n + 1 := by
  simpa only [secondOrderDefect_eq] using
    Erdos103.card_unitEdges_sharp_sandwich_of_h_lt_top hn hh hA

end Erdos103.Flagship
