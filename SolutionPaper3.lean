module

public import Erdos103

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103.Paper3

open BezdekFodor8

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

/-- Second-order diameter defect `c_n = √((2√3 / π) * n) - minDiam n`. -/
noncomputable def secondOrderDefect (n : ℕ) : ℝ :=
  Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (n : ℝ)) - minDiam n

/-- Counterclockwise `60°` rotation `(u₀ / 2 - (√3 / 2) u₁, (√3 / 2) u₀ + u₁ / 2)`. -/
noncomputable def rot60Vec (u : Plane) : Plane :=
  !₂[(1 / 2 : ℝ) * u ⟨0, Nat.zero_lt_two⟩ - (Real.sqrt 3 / 2) * u ⟨1, Nat.one_lt_two⟩,
     (Real.sqrt 3 / 2) * u ⟨0, Nat.zero_lt_two⟩ + (1 / 2 : ℝ) * u ⟨1, Nat.one_lt_two⟩]

/-- Truncated open Voronoi cell `{x | dist x p < 1 / √3 ∧ ∀ q ∈ A.erase p, dist x p < dist x q}`. -/
noncomputable def truncatedVoronoiCell (A : Finset Plane) (p : Plane) : Set Plane :=
  {x : Plane | dist x p < 1 / Real.sqrt 3 ∧ ∀ q ∈ A.erase p, dist x p < dist x q}

/-- Point-inversion central symmetry around `c₀` (`∀ x ∈ A, 2 • c₀ - x ∈ A`). -/
def IsCentrallySymmetric (c₀ : Plane) (A : Finset Plane) : Prop :=
  ∀ x ∈ A, (2 : ℝ) • c₀ - x ∈ A

/-- `$C_6$` (`60°` rotational) symmetry around the origin (`∀ x ∈ A, rot60Vec x ∈ A`). -/
def IsC6Symmetric (A : Finset Plane) : Prop :=
  ∀ x ∈ A, rot60Vec x ∈ A

/-- Full dihedral `$D_6$` symmetry around the origin (`rot60Vec` and `x`-axis reflection). -/
def IsD6Symmetric (A : Finset Plane) : Prop :=
  (∀ x ∈ A, rot60Vec x ∈ A) ∧
    (∀ x ∈ A, (!₂[x ⟨0, Nat.zero_lt_two⟩, -x ⟨1, Nat.one_lt_two⟩] : Plane) ∈ A)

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

noncomputable def hullOddSupport {A : Finset Plane} {m : ℕ} (P : HullPoly A m) (θ : ℝ) : ℝ :=
  (hullSupport P θ - hullSupport P (θ + Real.pi)) / 2

noncomputable def hullSteinerCentroid {A : Finset Plane} {m : ℕ} (P : HullPoly A m) : Plane :=
  !₂[(2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, hullOddSupport P θ * Real.cos θ,
     (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, hullOddSupport P θ * Real.sin θ]

noncomputable def hullCenteredOdd {A : Finset Plane} {m : ℕ} (P : HullPoly A m) (θ : ℝ) : ℝ :=
  hullOddSupport P θ - dot2 (hullSteinerCentroid P) (uVec θ)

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

private def HullPoly.toCyclicPoly {A : Finset Plane} {m : ℕ} (P : HullPoly A m) :
    Erdos103.BezdekFodor8.CyclicPoly (extremePts A) m :=
  ⟨P.hm, P.v, P.v_mem, P.v_inj, P.v_surj, P.det_edge_pos, P.support_nonneg, P.perim_le⟩

private def HullPoly.ofCyclicPoly {A : Finset Plane} {m : ℕ}
    (P : Erdos103.BezdekFodor8.CyclicPoly (extremePts A) m) :
    HullPoly A m :=
  ⟨P.hm, P.v, P.v_mem, P.v_inj, P.v_surj, P.det_edge_pos, P.support_nonneg, P.perim_le⟩

private lemma exists_hullPoly {A : Finset Plane} (hncol : ¬ Collinear ℝ (A : Set Plane)) :
    Nonempty (HullPoly A (extremePts A).card) := by
  obtain ⟨P⟩ := Erdos103.BezdekFodor8.exists_cyclicPoly
    (Erdos103.three_le_card_extremePts_of_not_collinear hncol) rfl
    (fun v hv => Erdos103.BezdekFodor8.notMem_convexHull_erase_of_mem_extremePts hv)
  exact ⟨HullPoly.ofCyclicPoly P⟩

private lemma dot2_eq_inner (u v : Plane) : dot2 u v = inner ℝ u v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [dot2, mul_comm]

private lemma hullSupport_eq {A : Finset Plane} {m : ℕ} (P : HullPoly A m) (θ : ℝ) :
    hullSupport P θ = Erdos103.supportFun P.toCyclicPoly θ := by
  simp only [hullSupport, Erdos103.supportFun, dot2_eq_inner]
  rfl

private lemma hullOddSupport_eq {A : Finset Plane} {m : ℕ} (P : HullPoly A m) (θ : ℝ) :
    hullOddSupport P θ = Erdos103.oddSupportFun P.toCyclicPoly θ := by
  simp only [hullOddSupport, Erdos103.oddSupportFun, hullSupport_eq]

private lemma hullSteinerCentroid_eq {A : Finset Plane} {m : ℕ} (P : HullPoly A m) :
    hullSteinerCentroid P = Erdos103.steinerCentroid P.toCyclicPoly := by
  simp only [hullSteinerCentroid, Erdos103.steinerCentroid, hullOddSupport_eq]

private lemma hullCenteredOdd_eq {A : Finset Plane} {m : ℕ} (P : HullPoly A m) (θ : ℝ) :
    hullCenteredOdd P θ = Erdos103.centeredOdd P.toCyclicPoly θ := by
  simp only [hullCenteredOdd, Erdos103.centeredOdd, hullOddSupport_eq, dot2_eq_inner,
    hullSteinerCentroid_eq]
  rfl

private lemma bilateralFlexSubspace_eq (A : Finset Plane) :
    bilateralFlexSubspace A = Erdos103.bilateralFlexSubspace A := by
  ext v
  simp only [bilateralFlexSubspace, Erdos103.bilateralFlexSubspace, Submodule.mem_mk,
    AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq, dot2_eq_inner]

theorem nearNeighbors_degSix_approx_rot60_orbit {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10)
    {p : Plane} (hpA : p ∈ A) (hdeg6 : 6 ≤ (nearNeighbors A η p).card) :
    (nearNeighbors A η p).card = 6 ∧
    ∃ v : Fin 6 → Plane,
      Function.Injective v ∧
      Finset.univ.image v = nearNeighbors A η p ∧
      (∀ j : Fin 6, ‖(v j - p) - (rot60Vec^[j.1]) (v ⟨0, Nat.zero_lt_succ 5⟩ - p)‖ ≤ 12 * η) ∧
      (∀ j : Fin 6,
        1 ≤ dist (v j) (v ⟨(j.1 + 1) % 6, Nat.mod_lt _ (Nat.zero_lt_succ 5)⟩) ∧
        dist (v j) (v ⟨(j.1 + 1) % 6, Nat.mod_lt _ (Nat.zero_lt_succ 5)⟩) ≤ 1 + 13 * η) :=
  Erdos103.nearNeighbors_degSix_approx_rot60_orbit hsep hη0 hη hpA hdeg6

theorem sqrt_three_div_four_mul_card_unitTriangles_le_hullArea {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hncol : ¬ Collinear ℝ (A : Set Plane)) :
    (∃ P : HullPoly A (extremePts A).card,
      (Real.sqrt 3 / 4) * ((unitTriangles A).card : ℝ) ≤ hullArea P) ∧
    (∀ m : ℕ, ∀ P : HullPoly A m,
      (Real.sqrt 3 / 4) * ((unitTriangles A).card : ℝ) ≤ hullArea P) := by
  have hsub : (A : Set Plane) ⊆ convexHull ℝ ((extremePts A : Finset Plane) : Set Plane) := by
    rw [← Erdos103.BezdekFodor8.convexHull_extremePts A]
    exact subset_convexHull ℝ (A : Set Plane)
  have hall : ∀ m : ℕ, ∀ P : HullPoly A m,
      (Real.sqrt 3 / 4) * ((unitTriangles A).card : ℝ) ≤ hullArea P := fun _ P =>
    Erdos103.sqrt_three_div_four_mul_card_unitTriangles_le_polyArea hsep hsub P.toCyclicPoly
  obtain ⟨P₀⟩ := exists_hullPoly hncol
  exact ⟨⟨P₀, hall _ P₀⟩, hall⟩

theorem isMinimiser_curvedHex_one (perm : Fin 1 ≃ ZMod 1) :
    IsMinimiser 7 (curvedHex perm) :=
  Erdos103.isMinimiser_curvedHex_one perm

theorem steinerCentroid_eq_and_centeredOdd_eq_zero_of_isCentrallySymmetric {n : ℕ} (hn : 3 ≤ n)
    {c₀ : Plane} {A : Finset Plane} (hA : IsMinimiser n A)
    (hsym : IsCentrallySymmetric c₀ A) :
    (∃ P : HullPoly A (extremePts A).card,
      hullSteinerCentroid P = c₀ ∧
      (∀ θ : ℝ, hullCenteredOdd P θ = 0) ∧
      (∀ i : Fin (extremePts A).card,
        minDiam n / 2 - (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) *
          minDiam n + 2 * Real.sqrt 3) ≤ dist (P.v i) c₀ ∧
        dist (P.v i) c₀ ≤ minDiam n / 2)) ∧
    (∀ m : ℕ, ∀ P : HullPoly A m,
      hullSteinerCentroid P = c₀ ∧
      (∀ θ : ℝ, hullCenteredOdd P θ = 0) ∧
      (∀ i : Fin m,
        minDiam n / 2 - (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) *
          minDiam n + 2 * Real.sqrt 3) ≤ dist (P.v i) c₀ ∧
        dist (P.v i) c₀ ≤ minDiam n / 2)) := by
  have hall : ∀ m : ℕ, ∀ P : HullPoly A m,
      hullSteinerCentroid P = c₀ ∧
      (∀ θ : ℝ, hullCenteredOdd P θ = 0) ∧
      (∀ i : Fin m,
        minDiam n / 2 - (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) *
          minDiam n + 2 * Real.sqrt 3) ≤ dist (P.v i) c₀ ∧
        dist (P.v i) c₀ ≤ minDiam n / 2) := by
    intro m P
    have h := Erdos103.steinerCentroid_eq_and_centeredOdd_eq_zero_of_isCentrallySymmetric hn hA hsym
      P.toCyclicPoly
    refine ⟨?_, ?_, h.2.2⟩
    · rw [hullSteinerCentroid_eq]; exact h.1
    · intro θ; rw [hullCenteredOdd_eq]; exact h.2.1 θ
  obtain ⟨P₀⟩ := exists_hullPoly (Erdos103.not_collinear_of_isMinimiser_three hn hA)
  exact ⟨⟨P₀, hall _ P₀⟩, hall⟩

theorem not_disjoint_continuous_paths_alternating_on_hullPoly
    {A : Finset Plane} {m : ℕ} (P : HullPoly A m)
    (i₀ : Fin m) {a b c : ℕ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hc : c < m)
    {γ₁ γ₂ : ℝ → Plane}
    (hγ₁_cont : ContinuousOn γ₁ (Set.Icc 0 1))
    (hγ₂_cont : ContinuousOn γ₂ (Set.Icc 0 1))
    (hγ₁_0 : γ₁ 0 = P.v i₀)
    (hγ₁_1 : γ₁ 1 = P.v ⟨(i₀.1 + b) % m, Nat.mod_lt _ P.hmPos⟩)
    (hγ₂_0 : γ₂ 0 = P.v ⟨(i₀.1 + a) % m, Nat.mod_lt _ P.hmPos⟩)
    (hγ₂_1 : γ₂ 1 = P.v ⟨(i₀.1 + c) % m, Nat.mod_lt _ P.hmPos⟩)
    (hγ₁_hull : Set.MapsTo γ₁ (Set.Icc 0 1)
      (convexHull ℝ (((A.erase (P.v ⟨(i₀.1 + a) % m, Nat.mod_lt _ P.hmPos⟩)).erase
        (P.v ⟨(i₀.1 + c) % m, Nat.mod_lt _ P.hmPos⟩) : Finset Plane) : Set Plane)))
    (hγ₂_hull : Set.MapsTo γ₂ (Set.Icc 0 1)
      (convexHull ℝ (((A.erase (P.v i₀)).erase
        (P.v ⟨(i₀.1 + b) % m, Nat.mod_lt _ P.hmPos⟩) : Finset Plane) : Set Plane))) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, γ₁ s = γ₂ t :=
  Erdos103.not_disjoint_continuous_paths_alternating_on_cyclicPoly P.toCyclicPoly i₀ ha hab hbc hc
    hγ₁_cont hγ₂_cont hγ₁_0 hγ₁_1 hγ₂_0 hγ₂_1 hγ₁_hull hγ₂_hull

theorem three_le_finrank_bilateralFlex {A : Finset Plane} (hA2 : 2 ≤ A.card) :
    3 ≤ Module.finrank ℝ (bilateralFlexSubspace A) := by
  rw [bilateralFlexSubspace_eq]
  exact Erdos103.three_le_finrank_bilateralFlex hA2

theorem two_mul_card_sub_three_le_activeEdges_of_finrank_bilateralFlex_le_three
    {A : Finset Plane} (hrig : Module.finrank ℝ (bilateralFlexSubspace A) ≤ 3) :
    2 * A.card - 3 ≤ (incidentUnitEdges A A).card + (diamEdges A).card := by
  rw [bilateralFlexSubspace_eq] at hrig
  exact Erdos103.two_mul_card_sub_three_le_activeEdges_of_finrank_bilateralFlex_le_three hrig

theorem no_injective_unitCycle_in_interiorDegThree {n m : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    (hm : 3 ≤ m) {A : Finset Plane} (hA : IsMinimiser n A)
    (γ : Fin m → Plane) (hinj : Function.Injective γ)
    (hstep : ∀ i : Fin m,
      dist (γ i) (γ ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hm)⟩) = 1) :
    ∃ i : Fin m, γ i ∉ interiorDegThree A :=
  Erdos103.no_injective_unitCycle_in_interiorDegThree hn hh hm hA γ hinj hstep


theorem sqrt_three_div_two_le_volume_truncatedVoronoiCell {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p : Plane} (hp : p ∈ A) :
    ENNReal.ofReal (Real.sqrt 3 / 2) ≤ MeasureTheory.volume (truncatedVoronoiCell A p) := 
  Erdos103.sqrt_three_div_two_le_volume_truncatedVoronoiCell (A := A) hsep (p := p) hp

theorem volume_truncatedVoronoiCell_ge_of_notMem_nearDegSix_one_tenth {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p : Plane}
    (hp : p ∈ A \ nearDegSix A (1 / 10)) :
    ENNReal.ofReal (Real.sqrt 3 / 2 + 1 / 92) ≤ MeasureTheory.volume (truncatedVoronoiCell A p) := 
  Erdos103.volume_truncatedVoronoiCell_ge_of_notMem_nearDegSix_one_tenth (A := A) hsep (p := p) hp

theorem volume_truncatedVoronoiCell_ge_of_notMem_nearDegSix_one_seventh {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p : Plane}
    (hp : p ∈ A \ nearDegSix A (1 / 7)) :
    ENNReal.ofReal (Real.sqrt 3 / 2 + 1 / 36) ≤ MeasureTheory.volume (truncatedVoronoiCell A p) := 
  Erdos103.volume_truncatedVoronoiCell_ge_of_notMem_nearDegSix_one_seventh (A := A) hsep (p := p) hp

theorem card_sdiff_nearDegSix_one_tenth_le_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((A \ nearDegSix A (1 / 10)).card : ℝ) ≤
      92 * (Real.pi / Real.sqrt 3 + Real.pi ^ 2 / 3 - (Real.pi / 2) * secondOrderDefect n) *
        minDiam n ∧
    ((A \ nearDegSix A (1 / 10)).card : ℝ) ≤ 475 * minDiam n := 
  Erdos103.card_sdiff_nearDegSix_one_tenth_le_of_isMinimiser (n := n) hn (A := A) hA

theorem card_sdiff_nearDegSix_one_seventh_le_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((A \ nearDegSix A (1 / 7)).card : ℝ) ≤
      36 * (Real.pi / Real.sqrt 3 + Real.pi ^ 2 / 3 - (Real.pi / 2) * secondOrderDefect n) *
        minDiam n ∧
    ((A \ nearDegSix A (1 / 7)).card : ℝ) ≤ 190 * minDiam n := 
  Erdos103.card_sdiff_nearDegSix_one_seventh_le_of_isMinimiser (n := n) hn (A := A) hA

theorem card_sdiff_nearDegSix_ge_sharp_of_isMinimiser {n : ℕ} (_hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 7) :
    (Real.pi / 2 - 3 * Real.pi * η + (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n - 1 ≤
      ((A \ nearDegSix A η).card : ℝ) := 
  Erdos103.card_sdiff_nearDegSix_ge_sharp_of_isMinimiser (n := n) _hn (A := A) hA (η := η) hη0 hη

theorem card_sdiff_nearDegSix_sandwich_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((Real.pi / 5 + (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n - 1 ≤
      ((A \ nearDegSix A (1 / 10)).card : ℝ) ∧
      ((A \ nearDegSix A (1 / 10)).card : ℝ) ≤ 475 * minDiam n) ∧
    ((Real.pi / 14 + (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n - 1 ≤
      ((A \ nearDegSix A (1 / 7)).card : ℝ) ∧
      ((A \ nearDegSix A (1 / 7)).card : ℝ) ≤ 190 * minDiam n) := 
  Erdos103.card_sdiff_nearDegSix_sandwich_of_isMinimiser (n := n) hn (A := A) hA

theorem card_nearUnitEdges_one_tenth_sandwich_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    3 * (n : ℝ) - 1425 * minDiam n ≤ ((nearUnitEdges A (1 / 10)).card : ℝ) ∧
    ((nearUnitEdges A (1 / 10)).card : ℝ) <
      3 * (n : ℝ) - ((Real.pi * (2 * Real.sqrt 3 - 3)) / 20 +
        (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n + 1 := 
  Erdos103.card_nearUnitEdges_one_tenth_sandwich_of_isMinimiser (n := n) hn (A := A) hA

theorem card_nearDegSix_le_of_isMinimiser {n : ℕ} (_hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10) :
    ((nearDegSix A η).card : ℝ) ≤
      (n : ℝ) - (Real.pi / 2 + (Real.pi / Real.sqrt 3) * secondOrderDefect n -
        (10 * Real.pi / Real.sqrt 3) * η) * minDiam n + 1 := 
  Erdos103.card_nearDegSix_le_of_isMinimiser (n := n) _hn (A := A) hA (η := η) hη0 hη

theorem card_nearDegLeFour_ge_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 7) :
    Real.pi * (1 / Real.sqrt 3 - 1 / 2 + secondOrderDefect n / Real.sqrt 3 -
      (4 / Real.sqrt 3) * η) * minDiam n - 1 <
      ((nearDegLeFour A η).card : ℝ) := 
  Erdos103.card_nearDegLeFour_ge_of_isMinimiser (n := n) hn (A := A) hA (η := η) hη0 hη

theorem card_nearUnitEdges_lt_three_mul_sub_diam_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10) :
    ((nearUnitEdges A η).card : ℝ) <
      3 * (n : ℝ) - ((Real.pi / (2 * Real.sqrt 3)) * (1 + 2 * secondOrderDefect n) -
        (7 * Real.pi / Real.sqrt 3) * η) * minDiam n + 1 := 
  Erdos103.card_nearUnitEdges_lt_three_mul_sub_diam_of_isMinimiser (n := n) hn (A := A) hA (η := η) hη0 hη

theorem card_degSix_le_of_isMinimiser {n : ℕ} (_hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((A.filter (fun p => (unitNeighbors A p).card = 6)).card : ℝ) ≤
      (n : ℝ) - (Real.pi / 2 + (Real.pi / Real.sqrt 3) * secondOrderDefect n) * minDiam n + 1 := 
  Erdos103.card_degSix_le_of_isMinimiser (n := n) _hn (A := A) hA

theorem card_degLeFour_ge_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    Real.pi * (1 / Real.sqrt 3 - 1 / 2 + secondOrderDefect n / Real.sqrt 3) * minDiam n - 1 <
      ((A.filter (fun p => (unitNeighbors A p).card ≤ 4)).card : ℝ) := 
  Erdos103.card_degLeFour_ge_of_isMinimiser (n := n) hn (A := A) hA

theorem card_unitEdges_lt_three_mul_sub_diam_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((incidentUnitEdges A A).card : ℝ) <
      3 * (n : ℝ) - (Real.pi / (2 * Real.sqrt 3)) * (1 + 2 * secondOrderDefect n) * minDiam n + 1 := 
  Erdos103.card_unitEdges_lt_three_mul_sub_diam_of_isMinimiser (n := n) hn (A := A) hA

theorem unitNeighbors_degSix_eq_rot60_orbit {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p q₀ : Plane}
    (hdeg6 : 6 ≤ (unitNeighbors A p).card) (hq₀ : q₀ ∈ unitNeighbors A p) :
    (unitNeighbors A p).card = 6 ∧
    unitNeighbors A p = (Finset.univ : Finset (Fin 6)).image (fun j => p + (rot60Vec^[j.1]) (q₀ - p)) ∧
    ∀ j : Fin 6, dist (p + (rot60Vec^[j.1]) (q₀ - p)) (p + (rot60Vec^[j.1 + 1]) (q₀ - p)) = 1 := 
  Erdos103.unitNeighbors_degSix_eq_rot60_orbit (A := A) hsep (p := p) (q₀ := q₀) hdeg6 hq₀

theorem card_inter_ball_gt_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    (z : Plane) {r : ℝ} (hr : 1 ≤ r)
    (hsub : Metric.closedBall z (r - 1) ⊆ diamHull A) :
    (2 * Real.pi / Real.sqrt 3) * (r - 1) ^ 2 -
        (Real.pi / Real.sqrt 3) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n - 1 <
      ((A.filter (· ∈ Metric.ball z r)).card : ℝ) := 
  Erdos103.card_inter_ball_gt_of_isMinimiser (n := n) hn (A := A) hA z (r := r) hr hsub

theorem exists_mem_dist_lt_of_closedBall_subset_diamHull {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) (z : Plane)
    (hsub : Metric.closedBall z
      (Real.sqrt ((1 / 2 : ℝ) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n +
        Real.sqrt 3 / (2 * Real.pi))) ⊆ diamHull A) :
    ∃ x ∈ A, dist z x < 1 +
      Real.sqrt ((1 / 2 : ℝ) * (Real.sqrt 3 / 2 - secondOrderDefect n) * minDiam n +
        Real.sqrt 3 / (2 * Real.pi)) := 
  Erdos103.exists_mem_dist_lt_of_closedBall_subset_diamHull (n := n) hn (A := A) hA z hsub

theorem exists_mem_dist_lt_sharp_of_mem_diamHull_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    (hfit :
      let D := minDiam n
      let c := secondOrderDefect n
      let E_out := (3 * Real.pi / 8) * Real.sqrt ((Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / Real.pi)
      let E_w := (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - c) * D + 2 * Real.sqrt 3)
      let ρ := Real.sqrt ((1 / 2 : ℝ) * (Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / (2 * Real.pi))
      E_w + E_out + ρ ≤ D / 2) :
    let D := minDiam n
    let c := secondOrderDefect n
    let E_out := (3 * Real.pi / 8) * Real.sqrt ((Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / Real.pi)
    let E_w := (1 / 2 : ℝ) * Real.sqrt (2 * Real.pi * (Real.sqrt 3 / 2 - c) * D + 2 * Real.sqrt 3)
    let ρ := Real.sqrt ((1 / 2 : ℝ) * (Real.sqrt 3 / 2 - c) * D + Real.sqrt 3 / (2 * Real.pi))
    ∀ z ∈ diamHull A, ∃ x ∈ A, dist z x < 1 + 2 * (E_w + E_out + ρ) := 
  Erdos103.exists_mem_dist_lt_sharp_of_mem_diamHull_of_isMinimiser (n := n) hn (A := A) hA hfit

theorem not_parallel_of_ne_diamEdges {A : Finset Plane} {p₁ q₁ p₂ q₂ : Plane}
    (h₁ : s(p₁, q₁) ∈ diamEdges A) (h₂ : s(p₂, q₂) ∈ diamEdges A)
    (hne : s(p₁, q₁) ≠ s(p₂, q₂)) :
    det2 (q₁ - p₁) (q₂ - p₂) ≠ 0 := 
  Erdos103.not_parallel_of_ne_diamEdges (A := A) (p₁ := p₁) (q₁ := q₁) (p₂ := p₂) (q₂ := q₂) h₁ h₂ hne

theorem card_extremePts_gt_of_h_lt_top {n : ℕ} (hn : 3 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    (Real.pi * minDiam n - 2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) -
        2 * Real.sqrt 3 / minDiam n) / (2 * Real.sqrt (2 * minDiam n - 1)) <
      ((BezdekFodor8.extremePts A).card : ℝ) := 
  Erdos103.card_extremePts_gt_of_h_lt_top (n := n) hn hh (A := A) hA

theorem card_diamEdges_gt_of_h_lt_top {n : ℕ} (hn : 4 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    (Real.pi * minDiam n - 2 * Real.pi * (Real.sqrt 3 / 2 - secondOrderDefect n) -
        2 * Real.sqrt 3 / minDiam n) / (4 * Real.sqrt (2 * minDiam n - 1)) <
      ((diamEdges A).card : ℝ) := 
  Erdos103.card_diamEdges_gt_of_h_lt_top (n := n) hn hh (A := A) hA

theorem subset_closedBall_diam_div_two_of_isCentrallySymmetric {c₀ : Plane} {A : Finset Plane}
    (hsym : IsCentrallySymmetric c₀ A) :
    (A : Set Plane) ⊆ Metric.closedBall c₀ (Metric.diam (A : Set Plane) / 2) := 
  Erdos103.subset_closedBall_diam_div_two_of_isCentrallySymmetric (c₀ := c₀) (A := A) hsym

theorem dist_ge_half_of_isCentrallySymmetric_of_even_card {c₀ : Plane} {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hsym : IsCentrallySymmetric c₀ A)
    (heven : Even A.card) :
    c₀ ∉ A ∧ ∀ x ∈ A, (1 / 2 : ℝ) ≤ dist x c₀ := 
  Erdos103.dist_ge_half_of_isCentrallySymmetric_of_even_card (c₀ := c₀) (A := A) hsep hsym heven

theorem isCentrallySymmetric_zero_and_mod_six_and_unitCavity_of_isC6Symmetric {A : Finset Plane}
    (hc6 : IsC6Symmetric A) :
    IsCentrallySymmetric 0 A ∧
    ((0 : Plane) ∈ A ↔ A.card % 6 = 1) ∧
    (A.card % 6 = 0 ∨ A.card % 6 = 1) ∧
    (IsSeparated' 1 (A : Set Plane) → ∀ x ∈ A, x ≠ 0 → (1 : ℝ) ≤ ‖x‖) := 
  Erdos103.isCentrallySymmetric_zero_and_mod_six_and_unitCavity_of_isC6Symmetric (A := A) hc6

theorem not_exists_isD6Symmetric_of_mod_six_notMem {n : ℕ}
    (hmod : n % 6 ≠ 0 ∧ n % 6 ≠ 1) :
    ¬ ∃ A : Finset Plane, A.card = n ∧ IsD6Symmetric A := 
  Erdos103.not_exists_isD6Symmetric_of_mod_six_notMem (n := n) hmod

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
    h n = ⊤ := 
  Erdos103.h_eq_top_of_cayley_rotation_release (n := n) (A := A) (S := S) hA hSA c hp₀_ex hq₀_ex hstrut hcable

theorem card_unitEdges_sharp_sandwich_of_h_lt_top {n : ℕ} (hn : 3 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    2 * (n : ℝ) - 2 * Real.pi * minDiam n + 1 ≤ ((incidentUnitEdges A A).card : ℝ) ∧
      ((incidentUnitEdges A A).card : ℝ) <
        3 * (n : ℝ) - (Real.pi / (2 * Real.sqrt 3)) * (1 + 2 * secondOrderDefect n) * minDiam n + 1 := 
  Erdos103.card_unitEdges_sharp_sandwich_of_h_lt_top (n := n) hn hh (A := A) hA

theorem h_eq_top_of_unitCut_without_pos_diamTorque {n : ℕ} {A S : Finset Plane} {c : Plane}
    (hA : IsMinimiser n A) (hcA : c ∈ A) (hS_sub : S ⊆ A.erase c)
    (hS_ne : S.Nonempty) (hR_ne : ((A.erase c) \ S).Nonempty)
    (hno_strut : ∀ p ∈ S, ∀ q ∈ (A.erase c) \ S, dist p q ≠ 1)
    (hno_pos_torque : ∀ p ∈ S, ∀ q ∈ (A.erase c) \ S,
      dist p q = Metric.diam (A : Set Plane) → det2 (q - c) (p - c) ≤ 0) :
    h n = ⊤ := 
  Erdos103.h_eq_top_of_unitCut_without_pos_diamTorque (n := n) (A := A) (S := S) (c := c) hA hcA hS_sub hS_ne hR_ne hno_strut hno_pos_torque

theorem exists_opposite_diamTorques_of_unitCut_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A S : Finset Plane} {c : Plane}
    (hA : IsMinimiser n A) (hcA : c ∈ A) (hS_sub : S ⊆ A.erase c)
    (hS_ne : S.Nonempty) (hR_ne : ((A.erase c) \ S).Nonempty)
    (hno_strut : ∀ p ∈ S, ∀ q ∈ (A.erase c) \ S, dist p q ≠ 1) :
    (∃ p₁ ∈ S, ∃ q₁ ∈ (A.erase c) \ S,
      dist p₁ q₁ = Metric.diam (A : Set Plane) ∧ 0 < det2 (q₁ - c) (p₁ - c)) ∧
    (∃ p₂ ∈ S, ∃ q₂ ∈ (A.erase c) \ S,
      dist p₂ q₂ = Metric.diam (A : Set Plane) ∧ det2 (q₂ - c) (p₂ - c) < 0) ∧
    2 ≤ (crossDiamEdges A S ((A.erase c) \ S)).card := 
  Erdos103.exists_opposite_diamTorques_of_unitCut_of_h_lt_top (n := n) hh (A := A) (S := S) (c := c) hA hcA hS_sub hS_ne hR_ne hno_strut

theorem ray_torque_obstruction_of_unitBridge_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A A₁ A₂ : Finset Plane} {c₁ c₂ : Plane} {lam : ℝ}
    (hA : IsMinimiser n A) (hpart : A₁ ∪ A₂ = A) (hdisj : Disjoint A₁ A₂)
    (hc₁ : c₁ ∈ A₁) (hc₂ : c₂ ∈ A₂) (hbridge_d : dist c₁ c₂ = 1)
    (hbridge_uniq : ∀ p ∈ A₁, ∀ q ∈ A₂, dist p q = 1 → p = c₁ ∧ q = c₂)
    (hlam_nn : 0 ≤ lam) (hnondeg : 0 < lam ∨ 2 ≤ A₂.card) :
    let c := c₂ + lam • (c₂ - c₁)
    (∃ p₁ ∈ A₁, ∃ q₁ ∈ A₂, dist p₁ q₁ = Metric.diam (A : Set Plane) ∧
      (0 < det2 (q₁ - c) (p₁ - c) ∨
        (det2 (q₁ - c) (p₁ - c) = 0 ∧ 0 < inner ℝ (p₁ - c) (q₁ - c)))) ∧
    (∃ p₂ ∈ A₁, ∃ q₂ ∈ A₂, dist p₂ q₂ = Metric.diam (A : Set Plane) ∧
      (det2 (q₂ - c) (p₂ - c) < 0 ∨
        (det2 (q₂ - c) (p₂ - c) = 0 ∧ 0 < inner ℝ (p₂ - c) (q₂ - c)))) := 
  Erdos103.ray_torque_obstruction_of_unitBridge_of_h_lt_top (n := n) hh (A := A) (A₁ := A₁) (A₂ := A₂) (c₁ := c₁) (c₂ := c₂) (lam := lam) hA hpart hdisj hc₁ hc₂ hbridge_d hbridge_uniq hlam_nn hnondeg

theorem exists_opposite_diamTorques_of_unitBridge_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A A₁ A₂ : Finset Plane} {c₁ c₂ : Plane}
    (hA : IsMinimiser n A) (hpart : A₁ ∪ A₂ = A) (hdisj : Disjoint A₁ A₂)
    (hc₁ : c₁ ∈ A₁) (hc₂ : c₂ ∈ A₂) (hA₂_two : 2 ≤ A₂.card) (hbridge_d : dist c₁ c₂ = 1)
    (hbridge_uniq : ∀ p ∈ A₁, ∀ q ∈ A₂, dist p q = 1 → p = c₁ ∧ q = c₂) :
    (∃ p₁ ∈ A₁, ∃ q₁ ∈ A₂,
      dist p₁ q₁ = Metric.diam (A : Set Plane) ∧ 0 < det2 (q₁ - c₂) (p₁ - c₂)) ∧
    (∃ p₂ ∈ A₁, ∃ q₂ ∈ A₂,
      dist p₂ q₂ = Metric.diam (A : Set Plane) ∧ det2 (q₂ - c₂) (p₂ - c₂) < 0) := 
  Erdos103.exists_opposite_diamTorques_of_unitBridge_of_h_lt_top (n := n) hh (A := A) (A₁ := A₁) (A₂ := A₂) (c₁ := c₁) (c₂ := c₂) hA hpart hdisj hc₁ hc₂ hA₂_two hbridge_d hbridge_uniq

theorem two_le_diamPartners_opposite_sides_of_degOne_of_h_lt_top {n : ℕ}
    (hn : 3 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p q : Plane} (hpA : p ∈ A) (hdeg1 : unitNeighbors A p = {q}) :
    p ∈ BezdekFodor8.extremePts A ∧
    (∃ r₁ ∈ diamPartners A p, ∃ r₂ ∈ diamPartners A p,
      det2 (r₂ - q) (p - q) < 0 ∧ 0 < det2 (r₁ - q) (p - q)) ∧
    2 ≤ (diamPartners A p).card := 
  Erdos103.two_le_diamPartners_opposite_sides_of_degOne_of_h_lt_top (n := n) hn hh (A := A) hA (p := p) (q := q) hpA hdeg1

theorem card_unitTriangles_lt_two_mul_sub_diam_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((unitTriangles A).card : ℝ) <
      2 * (n : ℝ) - (Real.pi / (3 * Real.sqrt 3)) * (1 + 2 * secondOrderDefect n) * minDiam n + 2 / 3 := 
  Erdos103.card_unitTriangles_lt_two_mul_sub_diam_of_isMinimiser (n := n) hn (A := A) hA

theorem no_collinear_unitNeighbors_of_mem_interiorDegThree_of_h_lt_top {n : ℕ}
    (hn : 4 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ : Plane} (hp : p ∈ interiorDegThree A)
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p) (hne : q₁ ≠ q₂) :
    det2 (q₁ - p) (q₂ - p) ≠ 0 := 
  Erdos103.no_collinear_unitNeighbors_of_mem_interiorDegThree_of_h_lt_top (n := n) hn hh (A := A) hA (p := p) (q₁ := q₁) (q₂ := q₂) hp hq₁ hq₂ hne

theorem h_eq_top_of_interiorDegThree_collinear_pair {n : ℕ} (hn : 4 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ : Plane} (hp : p ∈ interiorDegThree A)
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p) (hne : q₁ ≠ q₂)
    (hdet : det2 (q₁ - p) (q₂ - p) = 0) :
    h n = ⊤ := 
  Erdos103.h_eq_top_of_interiorDegThree_collinear_pair (n := n) hn (A := A) hA (p := p) (q₁ := q₁) (q₂ := q₂) hp hq₁ hq₂ hne hdet

theorem opposite_sides_of_mem_interiorDegFour_antipodal_of_h_lt_top {n : ℕ}
    (hn : 4 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ q₃ q₄ : Plane} (hp : p ∈ interiorDegFour A)
    (hN : unitNeighbors A p = {q₁, q₂, q₃, q₄})
    (hdet : det2 (q₁ - p) (q₂ - p) = 0) :
    det2 (q₁ - p) (q₃ - p) * det2 (q₁ - p) (q₄ - p) < 0 := 
  Erdos103.opposite_sides_of_mem_interiorDegFour_antipodal_of_h_lt_top (n := n) hn hh (A := A) hA (p := p) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) (q₄ := q₄) hp hN hdet

theorem exists_strict_both_sides_of_antipodal_unitNeighbors_of_h_lt_top {n : ℕ} (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ : Plane} (hp : p ∈ A)
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p)
    (hant : q₁ + q₂ = (2 : ℝ) • p) :
    (∃ r_pos ∈ unitNeighbors A p, 0 < det2 (q₁ - p) (r_pos - p)) ∧
    (∃ r_neg ∈ unitNeighbors A p, det2 (q₁ - p) (r_neg - p) < 0) := 
  Erdos103.exists_strict_both_sides_of_antipodal_unitNeighbors_of_h_lt_top (n := n) hh (A := A) hA (p := p) (q₁ := q₁) (q₂ := q₂) hp hq₁ hq₂ hant

end Erdos103.Paper3
