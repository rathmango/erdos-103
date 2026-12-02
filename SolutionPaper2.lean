module

public import Erdos103

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103.Paper2

open BezdekFodor8 (extremePts cyclicNext)

local instance (priority := 10000) instAtLeastTwo2 : Nat.AtLeastTwo 2 :=
  ⟨Nat.le_refl 2⟩

local instance (priority := 10000) instAtLeastTwo3 : Nat.AtLeastTwo 3 :=
  ⟨Nat.le_succ 2⟩

local instance (priority := 10000) instAtLeastTwo6 : Nat.AtLeastTwo 6 :=
  ⟨Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 2)))⟩

def det2 (u v : Plane) : ℝ :=
  u ⟨0, Nat.zero_lt_two⟩ * v ⟨1, Nat.one_lt_two⟩ - u ⟨1, Nat.one_lt_two⟩ * v ⟨0, Nat.zero_lt_two⟩

def dot2 (u v : Plane) : ℝ :=
  u ⟨0, Nat.zero_lt_two⟩ * v ⟨0, Nat.zero_lt_two⟩ + u ⟨1, Nat.one_lt_two⟩ * v ⟨1, Nat.one_lt_two⟩

noncomputable def uVec (θ : ℝ) : Plane :=
  !₂[Real.cos θ, Real.sin θ]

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
  perim_le : ∀ D : ℝ, 0 ≤ D →
    (∀ x ∈ extremePts A, ∀ y ∈ extremePts A, dist x y ≤ D) →
      ∑ i : Fin m, dist (v i) (v (cyclicNext (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm) i)) ≤
        2 * (m : ℝ) * D * Real.sin (Real.pi / (2 * (m : ℝ)))

theorem HullPoly.hmPos {A : Finset Plane} {m : ℕ} (P : HullPoly A m) : 0 < m :=
  Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) P.hm

noncomputable def hullPerim {A : Finset Plane} {m : ℕ} (P : HullPoly A m) : ℝ :=
  ∑ i : Fin m, dist (P.v i) (P.v (cyclicNext P.hmPos i))

noncomputable def hullArea {A : Finset Plane} {m : ℕ} (P : HullPoly A m) : ℝ :=
  ∑ k : Fin (m - 2),
    det2 (P.v ⟨k.1 + 1,
            Nat.lt_trans (Nat.lt_succ_self (k.1 + 1))
              (Nat.lt_of_lt_of_le (Nat.add_lt_add_right k.2 2)
                (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 2) P.hm)).le)⟩ -
          P.v ⟨0, P.hmPos⟩)
         (P.v ⟨k.1 + 2,
            Nat.lt_of_lt_of_le (Nat.add_lt_add_right k.2 2)
              (Nat.sub_add_cancel (Nat.le_trans (Nat.le_succ 2) P.hm)).le⟩ -
          P.v ⟨0, P.hmPos⟩) / 2

noncomputable def hullSupport {A : Finset Plane} {m : ℕ} (P : HullPoly A m) (θ : ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, P.hmPos⟩, Finset.mem_univ _⟩
    (fun i : Fin m => dot2 (P.v i) (uVec θ))

noncomputable def hullWidth {A : Finset Plane} {m : ℕ} (P : HullPoly A m) (θ : ℝ) : ℝ :=
  hullSupport P θ + hullSupport P (θ + Real.pi)

noncomputable def hullOddSupport {A : Finset Plane} {m : ℕ} (P : HullPoly A m) (θ : ℝ) : ℝ :=
  (hullSupport P θ - hullSupport P (θ + Real.pi)) / 2

noncomputable def hullSteinerCentroid {A : Finset Plane} {m : ℕ} (P : HullPoly A m) : Plane :=
  !₂[(2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, hullOddSupport P θ * Real.cos θ,
     (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, hullOddSupport P θ * Real.sin θ]

private def HullPoly.toCyclicPoly {A : Finset Plane} {m : ℕ} (P : HullPoly A m) :
    Erdos103.BezdekFodor8.CyclicPoly (extremePts A) m :=
  ⟨P.hm, P.v, P.v_mem, P.v_inj, P.v_surj, P.det_edge_pos, P.support_nonneg, P.perim_le⟩

private def HullPoly.ofCyclicPoly {A : Finset Plane} {m : ℕ}
    (P : Erdos103.BezdekFodor8.CyclicPoly (extremePts A) m) :
    HullPoly A m :=
  ⟨P.hm, P.v, P.v_mem, P.v_inj, P.v_surj, P.det_edge_pos, P.support_nonneg, P.perim_le⟩

private lemma dot2_eq_inner (u v : Plane) : dot2 u v = inner ℝ u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [dot2, mul_comm]

private lemma hullSupport_eq {A : Finset Plane} {m : ℕ} (P : HullPoly A m) (θ : ℝ) :
    hullSupport P θ = Erdos103.supportFun P.toCyclicPoly θ := by
  simp only [hullSupport, Erdos103.supportFun, dot2_eq_inner]
  rfl

private lemma hullWidth_eq {A : Finset Plane} {m : ℕ} (P : HullPoly A m) (θ : ℝ) :
    hullWidth P θ = Erdos103.widthFun P.toCyclicPoly θ := by
  simp only [hullWidth, Erdos103.widthFun, hullSupport_eq]

private lemma hullOddSupport_eq {A : Finset Plane} {m : ℕ} (P : HullPoly A m) (θ : ℝ) :
    hullOddSupport P θ = Erdos103.oddSupportFun P.toCyclicPoly θ := by
  simp only [hullOddSupport, Erdos103.oddSupportFun, hullSupport_eq]

private lemma hullSteinerCentroid_eq {A : Finset Plane} {m : ℕ} (P : HullPoly A m) :
    hullSteinerCentroid P = Erdos103.steinerCentroid P.toCyclicPoly := by
  simp only [hullSteinerCentroid, Erdos103.steinerCentroid, hullOddSupport_eq]

theorem exists_hullPoly_of_not_collinear {A : Finset Plane}
    (hncol : ¬ Collinear ℝ (A : Set Plane)) :
    Nonempty (HullPoly A (extremePts A).card) := by
  obtain ⟨P⟩ := Erdos103.BezdekFodor8.exists_cyclicPoly
    (Erdos103.three_le_card_extremePts_of_not_collinear hncol) rfl
    (fun v hv => Erdos103.BezdekFodor8.notMem_convexHull_erase_of_mem_extremePts hv)
  exact ⟨HullPoly.ofCyclicPoly P⟩

theorem exists_hullPoly_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    Nonempty (HullPoly A (extremePts A).card) :=
  exists_hullPoly_of_not_collinear (Erdos103.not_collinear_of_isMinimiser_three hn hA)

theorem card_le_sharp_oler {A : Finset Plane} {m : ℕ}
    (hsep : IsSeparated' 1 (A : Set Plane)) (P : HullPoly A m) :
    (A.card : ℝ) ≤ (2 / Real.sqrt 3) * hullArea P + (1 / 2) * hullPerim P + 1 :=
  Erdos103.SharpOler.card_le_sharp_oler hsep P.toCyclicPoly

theorem secondOrderDefect_le_sqrt3_div_two_add_inv {n : ℕ} (hn : 3 ≤ n) :
    secondOrderDefect n ≤ Real.sqrt 3 / 2 + 3 / (16 * minDiam n) :=
  Erdos103.SharpOler.secondOrderDefect_le_sqrt3_div_two_add_inv hn

theorem eventually_secondOrderDefect_lt_sqrt3_div_two_add {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ (n : ℕ) in Filter.atTop, secondOrderDefect n < Real.sqrt 3 / 2 + ε :=
  Erdos103.SharpOler.eventually_secondOrderDefect_lt_sqrt3_div_two_add hε

theorem zero_le_secondOrderDefect (n : ℕ) :
    0 ≤ secondOrderDefect n :=
  Erdos103.zero_le_secondOrderDefect n

theorem secondOrderDefect_le_eleven_tenths (n : ℕ) :
    secondOrderDefect n ≤ 11 / 10 :=
  Erdos103.secondOrderDefect_le_eleven_tenths n

theorem eventually_secondOrderDefect_ge_inv_250 :
    ∀ᶠ (n : ℕ) in Filter.atTop, (1 / 250 : ℝ) ≤ secondOrderDefect n :=
  Erdos103.eventually_secondOrderDefect_ge_inv_250

theorem eventually_uniform_lattice_configSecondOrderDefect_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (v₁ v₂ : Plane),
      (∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖) →
      ∀ S : Finset Plane, S.card = n → (S : Set Plane) ⊆ planarLattice v₁ v₂ →
        (Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (S.card : ℝ)) - Metric.diam (S : Set Plane)) < ε :=
  Erdos103.eventually_uniform_lattice_configSecondOrderDefect_lt hε

theorem eventually_uniform_offLattice_ge_sqrt_of_defect_ge {δ : ℝ} (hδ : 0 < δ)
    (hdef : ∀ᶠ n in Filter.atTop, δ ≤ secondOrderDefect n) :
    ∀ᶠ n in Filter.atTop, ∀ A : Finset Plane, IsMinimiser n A →
      ∀ v₁ v₂ : Plane, IsSeparated' 1 (planarLattice v₁ v₂) →
      ∀ f : Plane ≃ᵢ Plane,
        (3 / 2 : ℝ) * δ * Real.sqrt (n : ℝ) ≤
          (((A.image f).filter (· ∉ planarLattice v₁ v₂)).card : ℝ) :=
  Erdos103.eventually_uniform_offLattice_ge_sqrt_of_defect_ge hδ hdef

theorem sharpOler_master_deficit_le {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) (P : HullPoly A m) :
    (2 / Real.sqrt 3) * ((Real.pi / 4) * minDiam n ^ 2 - hullArea P) +
      (1 / 2 : ℝ) * (Real.pi * minDiam n - hullPerim P) ≤
      (Real.pi / Real.sqrt 3) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n -
        (Real.pi / (2 * Real.sqrt 3)) * secondOrderDefect n ^ 2 + 1 :=
  Erdos103.sharpOler_master_deficit_le hn hA P.toCyclicPoly

theorem linear_isodiametric_area_stability {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) (P : HullPoly A m) :
    (Real.pi / 4) * minDiam n ^ 2 - hullArea P ≤
      (Real.pi / 2) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n + Real.sqrt 3 / 2 ∧
    (Real.pi / 2) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n + Real.sqrt 3 / 2 ≤
      (Real.pi * Real.sqrt 3 / 4) * minDiam n + Real.sqrt 3 / 2 :=
  Erdos103.linear_isodiametric_area_stability hn hA P.toCyclicPoly

theorem hull_cubic_edge_sum_le {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) (P : HullPoly A m) :
    ∑ i : Fin m, dist (P.v i) (P.v (cyclicNext P.hmPos i)) ^ 3 ≤
      24 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n ^ 2 +
        24 * Real.sqrt 3 * minDiam n :=
  Erdos103.hull_cubic_edge_sum_le hn hA P.toCyclicPoly

theorem hull_max_edge_le_five_mul_diam_rpow {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) (P : HullPoly A m) (i : Fin m) :
    dist (P.v i) (P.v (cyclicNext P.hmPos i)) ≤ 5 * minDiam n ^ (2 / 3 : ℝ) :=
  Erdos103.hull_max_edge_le_five_mul_diam_rpow hn hA P.toCyclicPoly i

theorem four_mul_hullArea_le_diam_mul_hullPerim {A : Finset Plane} {m : ℕ} (P : HullPoly A m)
    {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ x ∈ extremePts A, ∀ y ∈ extremePts A, dist x y ≤ D) :
    4 * hullArea P ≤ D * hullPerim P :=
  Erdos103.four_mul_polyArea_le_diam_mul_polyPerim P.toCyclicPoly hD hdiam

theorem barbier_perim_deficit_le_const {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) (P : HullPoly A m) :
    0 ≤ Real.pi * minDiam n - hullPerim P ∧
    Real.pi * minDiam n - hullPerim P ≤
      2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) + 2 * Real.sqrt 3 / minDiam n :=
  Erdos103.barbier_perim_deficit_le_const hn hA P.toCyclicPoly

theorem directional_width_ge_of_isMinimiser {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) (P : HullPoly A m) (θ : ℝ) :
    minDiam n - Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n +
      2 * Real.sqrt 3) ≤ hullWidth P θ := by
  rw [hullWidth_eq]
  exact Erdos103.directional_width_ge_of_isMinimiser hn hA P.toCyclicPoly θ

theorem steiner_annular_circularity_of_isMinimiser {n m : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) (P : HullPoly A m) :
    let z₀ := hullSteinerCentroid P
    let D := minDiam n
    let c := secondOrderDefect n
    let E_out := (3 * Real.pi / 8) * Real.sqrt ((Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / Real.pi)
    let E_w := (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - c) * D + 2 * Real.sqrt 3)
    (∀ x ∈ A, dist x z₀ ≤ D / 2 + E_out) ∧
    (Metric.closedBall z₀ (D / 2 - E_w - E_out) ⊆ convexHull ℝ (A : Set Plane)) ∧
    (Metric.closedBall z₀ (D / 2 - 3 * Real.sqrt D) ⊆ convexHull ℝ (A : Set Plane)) := by
  dsimp only
  rw [hullSteinerCentroid_eq]
  exact Erdos103.steiner_annular_circularity_of_isMinimiser hn hA P.toCyclicPoly

noncomputable def curvedHexStep (k : ℕ) : ℝ := Real.pi / (3 * (k : ℝ))

noncomputable def curvedHexUVec (k : ℕ) (m : ℤ) : Plane :=
  uVec ((m : ℝ) * curvedHexStep k)

noncomputable def curvedHexWinPt {k : ℕ} (perm : Fin k ≃ ZMod k) (r : ℕ) (m : ℤ) : Plane :=
  ∑ j ∈ (Finset.range k).filter (fun (j : ℕ) => (perm.symm ((m + (j : ℤ) : ℤ) : ZMod k)).1 < r),
    curvedHexUVec k (m + (j : ℤ))

noncomputable def curvedHexLayer {k : ℕ} (perm : Fin k ≃ ZMod k) (r : ℕ) : Finset Plane :=
  (Finset.range (6 * k)).image (fun (m : ℕ) => curvedHexWinPt perm r (m : ℤ))

noncomputable def curvedHex {k : ℕ} (perm : Fin k ≃ ZMod k) : Finset Plane :=
  (Finset.range (k + 1)).biUnion (fun r => curvedHexLayer perm r)

theorem not_isMinimiser_curvedHex_of_six_le {k : ℕ} (hk : 6 ≤ k) (perm : Fin k ≃ ZMod k) :
    ¬ IsMinimiser (1 + 3 * k * (k + 1)) (curvedHex perm) :=
  Erdos103.not_isMinimiser_curvedHex_of_six_le hk perm

theorem hull_max_edge_lt_two_mul_sqrt_two_diam_sub_one_of_h_lt_top {n m : ℕ}
    (hn : 3 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    (P : HullPoly A m) (i : Fin m) :
    dist (P.v i) (P.v (cyclicNext P.hmPos i)) < 2 * Real.sqrt (2 * minDiam n - 1) :=
  Erdos103.hull_max_edge_lt_two_mul_sqrt_two_diam_sub_one_of_h_lt_top hn hh hA P.toCyclicPoly i

noncomputable def bilateralFlexSubspace (A : Finset Plane) : Submodule ℝ (A → Plane) where
  carrier := {v |
    (∀ p : A, ∀ q : A, p ≠ q → dist p.1 q.1 = 1 → dot2 (p.1 - q.1) (v p - v q) = 0) ∧
    (∀ p : A, ∀ q : A, p ≠ q → dist p.1 q.1 = Metric.diam (A : Set Plane) →
      dot2 (p.1 - q.1) (v p - v q) = 0)}
  add_mem' := fun {u w} hu hw =>
    ⟨fun p q hpq hd =>
      (congrArg (dot2 (p.1 - q.1)) (add_sub_add_comm (u p) (w p) (u q) (w q))).trans
        ((add_add_add_comm
            ((p.1 - q.1) ⟨0, Nat.zero_lt_two⟩ * (u p - u q) ⟨0, Nat.zero_lt_two⟩)
            ((p.1 - q.1) ⟨0, Nat.zero_lt_two⟩ * (w p - w q) ⟨0, Nat.zero_lt_two⟩)
            ((p.1 - q.1) ⟨1, Nat.one_lt_two⟩ * (u p - u q) ⟨1, Nat.one_lt_two⟩)
            ((p.1 - q.1) ⟨1, Nat.one_lt_two⟩ * (w p - w q) ⟨1, Nat.one_lt_two⟩) ▸
          congrArg₂ (· + ·)
            (mul_add ((p.1 - q.1) ⟨0, Nat.zero_lt_two⟩)
              ((u p - u q) ⟨0, Nat.zero_lt_two⟩) ((w p - w q) ⟨0, Nat.zero_lt_two⟩))
            (mul_add ((p.1 - q.1) ⟨1, Nat.one_lt_two⟩)
              ((u p - u q) ⟨1, Nat.one_lt_two⟩) ((w p - w q) ⟨1, Nat.one_lt_two⟩))).trans
          ((congrArg₂ (· + ·) (hu.1 p q hpq hd) (hw.1 p q hpq hd)).trans (add_zero 0))),
     fun p q hpq hd =>
      (congrArg (dot2 (p.1 - q.1)) (add_sub_add_comm (u p) (w p) (u q) (w q))).trans
        ((add_add_add_comm
            ((p.1 - q.1) ⟨0, Nat.zero_lt_two⟩ * (u p - u q) ⟨0, Nat.zero_lt_two⟩)
            ((p.1 - q.1) ⟨0, Nat.zero_lt_two⟩ * (w p - w q) ⟨0, Nat.zero_lt_two⟩)
            ((p.1 - q.1) ⟨1, Nat.one_lt_two⟩ * (u p - u q) ⟨1, Nat.one_lt_two⟩)
            ((p.1 - q.1) ⟨1, Nat.one_lt_two⟩ * (w p - w q) ⟨1, Nat.one_lt_two⟩) ▸
          congrArg₂ (· + ·)
            (mul_add ((p.1 - q.1) ⟨0, Nat.zero_lt_two⟩)
              ((u p - u q) ⟨0, Nat.zero_lt_two⟩) ((w p - w q) ⟨0, Nat.zero_lt_two⟩))
            (mul_add ((p.1 - q.1) ⟨1, Nat.one_lt_two⟩)
              ((u p - u q) ⟨1, Nat.one_lt_two⟩) ((w p - w q) ⟨1, Nat.one_lt_two⟩))).trans
          ((congrArg₂ (· + ·) (hu.2 p q hpq hd) (hw.2 p q hpq hd)).trans (add_zero 0)))⟩
  zero_mem' :=
    ⟨fun p q _ _ =>
      (congrArg (dot2 (p.1 - q.1)) (sub_zero 0)).trans
        ((congrArg₂ (· + ·) (mul_zero _) (mul_zero _)).trans (add_zero 0)),
     fun p q _ _ =>
      (congrArg (dot2 (p.1 - q.1)) (sub_zero 0)).trans
        ((congrArg₂ (· + ·) (mul_zero _) (mul_zero _)).trans (add_zero 0))⟩
  smul_mem' := fun r {u} hu =>
    ⟨fun p q hpq hd =>
      (congrArg (dot2 (p.1 - q.1)) (smul_sub r (u p) (u q)).symm).trans
        (((congrArg₂ (· + ·)
            (mul_left_comm ((p.1 - q.1) ⟨0, Nat.zero_lt_two⟩) r ((u p - u q) ⟨0, Nat.zero_lt_two⟩))
            (mul_left_comm ((p.1 - q.1) ⟨1, Nat.one_lt_two⟩) r ((u p - u q) ⟨1, Nat.one_lt_two⟩))).trans
          (mul_add r _ _).symm).trans
          ((congrArg (r * ·) (hu.1 p q hpq hd)).trans (mul_zero r))),
     fun p q hpq hd =>
      (congrArg (dot2 (p.1 - q.1)) (smul_sub r (u p) (u q)).symm).trans
        (((congrArg₂ (· + ·)
            (mul_left_comm ((p.1 - q.1) ⟨0, Nat.zero_lt_two⟩) r ((u p - u q) ⟨0, Nat.zero_lt_two⟩))
            (mul_left_comm ((p.1 - q.1) ⟨1, Nat.one_lt_two⟩) r ((u p - u q) ⟨1, Nat.one_lt_two⟩))).trans
          (mul_add r _ _).symm).trans
          ((congrArg (r * ·) (hu.2 p q hpq hd)).trans (mul_zero r)))⟩

private lemma bilateralFlexSubspace_eq (A : Finset Plane) :
    bilateralFlexSubspace A = Erdos103.bilateralFlexSubspace A := by
  ext v
  simp only [bilateralFlexSubspace, Erdos103.bilateralFlexSubspace, Submodule.mem_mk,
    AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, dot2_eq_inner]

theorem finrank_bilateralFlex_le_card_diamEdges_add_two_of_h_lt_top {n : ℕ}
    (hn : 1 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    Module.finrank ℝ (bilateralFlexSubspace A) ≤ (diamEdges A).card + 2 := by
  rw [bilateralFlexSubspace_eq]
  exact Erdos103.finrank_bilateralFlex_le_card_diamEdges_add_two_of_h_lt_top hn hh hA

end Erdos103.Paper2
