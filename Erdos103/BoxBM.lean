module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Tactic

/-!
# Erdős Problem 103 — 2D Hadwiger–Ohmann Box Brunn–Minkowski Inequality

Self-contained `sorry`-free formalization of the 2D Brunn–Minkowski inequality for finite
unions of pairwise-disjoint open axis-aligned rectangles (`OpenBox`), proved via the
Hadwiger–Ohmann slicing induction with strict box-count descent (avoiding polygon
triangulation, Knothe maps, and `C¹` inverse function theorems).

Main results:
1. `box_brunn_minkowski`: for pairwise-disjoint nonempty `A B : Finset OpenBox`,
   `ENNReal.ofReal ((√(totalArea A) + √(totalArea B)) ^ 2) ≤ volume (unionSet A + unionSet B)`.
2. `unitSquareUnion_symm_volume_le`: for any `S : Finset (ℤ × ℤ)`, letting
   `U = unitSquareUnion S = ⋃ (a, b) ∈ S, (a - 1/2, a + 1/2) × (b - 1/2, b + 1/2)`,
   `ENNReal.ofReal (S.card : ℝ) ≤ volume ((2⁻¹ : ℝ) • (U - U))`.
-/

open MeasureTheory Set
open scoped Pointwise BigOperators ENNReal Classical

@[expose] public section

namespace Erdos103
namespace BoxBM

/-- A nonempty open axis-aligned rectangle `(x0, x1) × (y0, y1)` in `ℝ × ℝ`. -/
@[ext]
structure OpenBox where
  x0 : ℝ
  x1 : ℝ
  y0 : ℝ
  y1 : ℝ
  hx : x0 < x1
  hy : y0 < y1

namespace OpenBox

/-- Underlying open subset of `ℝ × ℝ`. -/
def toSet (Q : OpenBox) : Set (ℝ × ℝ) :=
  Ioo Q.x0 Q.x1 ×ˢ Ioo Q.y0 Q.y1

/-- Area `(x1 - x0) * (y1 - y0)` of an open box. -/
def area (Q : OpenBox) : ℝ :=
  (Q.x1 - Q.x0) * (Q.y1 - Q.y0)

lemma area_pos (Q : OpenBox) : 0 < Q.area :=
  mul_pos (sub_pos.2 Q.hx) (sub_pos.2 Q.hy)

lemma area_nonneg (Q : OpenBox) : 0 ≤ Q.area :=
  Q.area_pos.le

lemma isOpen_toSet (Q : OpenBox) : IsOpen Q.toSet :=
  isOpen_Ioo.prod isOpen_Ioo

lemma measurableSet_toSet (Q : OpenBox) : MeasurableSet Q.toSet :=
  Q.isOpen_toSet.measurableSet

lemma nonempty_toSet (Q : OpenBox) : Q.toSet.Nonempty :=
  ⟨((Q.x0 + Q.x1) / 2, (Q.y0 + Q.y1) / 2),
    ⟨⟨by linarith [Q.hx], by linarith [Q.hx]⟩, ⟨by linarith [Q.hy], by linarith [Q.hy]⟩⟩⟩

lemma volume_toSet (Q : OpenBox) : volume Q.toSet = ENNReal.ofReal Q.area := by
  rw [toSet, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (sub_nonneg.2 Q.hx.le), area]

/-- Swap the `x` and `y` coordinates of an open box. -/
def swap (Q : OpenBox) : OpenBox :=
  ⟨Q.y0, Q.y1, Q.x0, Q.x1, Q.hy, Q.hx⟩

@[simp] lemma swap_swap (Q : OpenBox) : Q.swap.swap = Q := rfl

lemma swap_injective : Function.Injective swap :=
  Function.LeftInverse.injective swap_swap

lemma area_swap (Q : OpenBox) : Q.swap.area = Q.area := by
  simp [swap, area, mul_comm]

lemma toSet_swap (Q : OpenBox) : Q.swap.toSet = Prod.swap '' Q.toSet := by
  ext ⟨a, b⟩
  constructor
  · intro ⟨ha, hb⟩
    exact ⟨(b, a), ⟨hb, ha⟩, rfl⟩
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩
    cases h
    exact ⟨hy, hx⟩

/-- Minkowski sum of two open boxes. -/
def addBox (Q R : OpenBox) : OpenBox :=
  ⟨Q.x0 + R.x0, Q.x1 + R.x1, Q.y0 + R.y0, Q.y1 + R.y1,
    add_lt_add Q.hx R.hx, add_lt_add Q.hy R.hy⟩

private lemma Ioo_add_Ioo {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    Ioo a b + Ioo c d = Ioo (a + c) (b + d) := by
  ext z
  constructor
  · rintro ⟨u, ⟨ha, hb⟩, v, ⟨hc, hd⟩, rfl⟩
    exact ⟨by linarith, by linarith⟩
  · intro ⟨hz1, hz2⟩
    have hden : 0 < (b - a) + (d - c) := by linarith
    set t := (z - (a + c)) / ((b - a) + (d - c))
    have ht0 : 0 < t := div_pos (by linarith) hden
    have ht1 : t < 1 := (div_lt_one hden).2 (by linarith)
    refine ⟨a + t * (b - a), ⟨by nlinarith, by nlinarith⟩,
      c + t * (d - c), ⟨by nlinarith, by nlinarith⟩, ?_⟩
    have hmul : t * ((b - a) + (d - c)) = z - (a + c) := div_mul_cancel₀ _ (ne_of_gt hden)
    linarith

lemma toSet_addBox (Q R : OpenBox) : Q.toSet + R.toSet = (Q.addBox R).toSet := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨x1, y1⟩, ⟨hx1, hy1⟩, ⟨x2, y2⟩, ⟨hx2, hy2⟩, h⟩
    have hx : x1 + x2 = x := congrArg Prod.fst h
    have hy : y1 + y2 = y := congrArg Prod.snd h
    dsimp [toSet, addBox] at hx1 hy1 hx2 hy2 ⊢
    exact ⟨⟨by linarith [hx1.1, hx2.1], by linarith [hx1.2, hx2.2]⟩,
      ⟨by linarith [hy1.1, hy2.1], by linarith [hy1.2, hy2.2]⟩⟩
  · intro ⟨hx, hy⟩
    dsimp [toSet, addBox] at hx hy
    have hx' : x ∈ Ioo Q.x0 Q.x1 + Ioo R.x0 R.x1 := by
      rw [Ioo_add_Ioo Q.hx R.hx]; exact hx
    have hy' : y ∈ Ioo Q.y0 Q.y1 + Ioo R.y0 R.y1 := by
      rw [Ioo_add_Ioo Q.hy R.hy]; exact hy
    rcases hx' with ⟨x1, hx1, x2, hx2, hx_eq⟩
    rcases hy' with ⟨y1, hy1, y2, hy2, hy_eq⟩
    exact ⟨(x1, y1), ⟨hx1, hy1⟩, (x2, y2), ⟨hx2, hy2⟩, Prod.ext hx_eq hy_eq⟩

lemma area_addBox_ge (Q R : OpenBox) :
    (Real.sqrt Q.area + Real.sqrt R.area) ^ 2 ≤ (Q.addBox R).area := by
  set w1 := Q.x1 - Q.x0
  set h1 := Q.y1 - Q.y0
  set w2 := R.x1 - R.x0
  set h2 := R.y1 - R.y0
  have hw1 : 0 < w1 := sub_pos.2 Q.hx
  have hh1 : 0 < h1 := sub_pos.2 Q.hy
  have hw2 : 0 < w2 := sub_pos.2 R.hx
  have hh2 : 0 < h2 := sub_pos.2 R.hy
  have hQ : Q.area = w1 * h1 := rfl
  have hR : R.area = w2 * h2 := rfl
  have hQR : (Q.addBox R).area = (w1 + w2) * (h1 + h2) := by
    simp [addBox, area, w1, h1, w2, h2]; ring
  rw [hQ, hR, hQR, add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hcs : 2 * (Real.sqrt (w1 * h1) * Real.sqrt (w2 * h2)) ≤ w1 * h2 + w2 * h1 := by
    have h12 : Real.sqrt (w1 * h1) * Real.sqrt (w2 * h2) =
        Real.sqrt (w1 * h2) * Real.sqrt (w2 * h1) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    rw [h12]
    have hsq := sq_nonneg (Real.sqrt (w1 * h2) - Real.sqrt (w2 * h1))
    rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
    linarith
  nlinarith

/-- Left-clipped area of box `Q` in `{p | p.1 < c}`. -/
def areaLeft (Q : OpenBox) (c : ℝ) : ℝ :=
  max 0 (min Q.x1 c - Q.x0) * (Q.y1 - Q.y0)

/-- Right-clipped area of box `Q` in `{p | c < p.1}`. -/
def areaRight (Q : OpenBox) (c : ℝ) : ℝ :=
  max 0 (Q.x1 - max Q.x0 c) * (Q.y1 - Q.y0)

lemma areaLeft_add_areaRight (Q : OpenBox) (c : ℝ) :
    Q.areaLeft c + Q.areaRight c = Q.area := by
  unfold areaLeft areaRight area
  have hlen : max 0 (min Q.x1 c - Q.x0) + max 0 (Q.x1 - max Q.x0 c) = Q.x1 - Q.x0 := by
    have hx := Q.hx
    rcases le_total c Q.x0 with hc0 | hc0
    · rw [min_eq_right (le_trans hc0 hx.le), max_eq_left hc0,
        max_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rcases le_total c Q.x1 with hc1 | hc1
      · rw [min_eq_right hc1, max_eq_right hc0,
          max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      · rw [min_eq_left hc1, max_eq_right hc0,
          max_eq_right (by linarith), max_eq_left (by linarith)]
        ring
  calc
    max 0 (min Q.x1 c - Q.x0) * (Q.y1 - Q.y0) + max 0 (Q.x1 - max Q.x0 c) * (Q.y1 - Q.y0)
      = (max 0 (min Q.x1 c - Q.x0) + max 0 (Q.x1 - max Q.x0 c)) * (Q.y1 - Q.y0) := by ring
    _ = (Q.x1 - Q.x0) * (Q.y1 - Q.y0) := by rw [hlen]

lemma continuous_areaLeft (Q : OpenBox) : Continuous (Q.areaLeft) := by
  unfold areaLeft
  fun_prop

lemma areaLeft_eq_zero_of_le (Q : OpenBox) {c : ℝ} (hc : c ≤ Q.x0) : Q.areaLeft c = 0 := by
  unfold areaLeft
  have h1 : min Q.x1 c - Q.x0 ≤ 0 := by linarith [min_le_right Q.x1 c]
  rw [max_eq_left h1, zero_mul]

lemma areaLeft_eq_area_of_ge (Q : OpenBox) {c : ℝ} (hc : Q.x1 ≤ c) : Q.areaLeft c = Q.area := by
  unfold areaLeft area
  rw [min_eq_left hc, max_eq_right (sub_nonneg.2 Q.hx.le)]

end OpenBox

/-! ### Disjoint Finite Unions of Open Boxes -/

/-- Union of a finite set of open boxes in `ℝ × ℝ`. -/
def unionSet (A : Finset OpenBox) : Set (ℝ × ℝ) :=
  ⋃ Q ∈ A, Q.toSet

/-- Sum of areas of boxes in `A`. -/
def totalArea (A : Finset OpenBox) : ℝ :=
  ∑ Q ∈ A, Q.area

lemma totalArea_nonneg (A : Finset OpenBox) : 0 ≤ totalArea A :=
  Finset.sum_nonneg fun Q _ => Q.area_nonneg

lemma totalArea_pos {A : Finset OpenBox} (hA : A.Nonempty) : 0 < totalArea A :=
  Finset.sum_pos (fun Q _ => Q.area_pos) hA

lemma isOpen_unionSet (A : Finset OpenBox) : IsOpen (unionSet A) :=
  isOpen_biUnion fun Q _ => Q.isOpen_toSet

lemma measurableSet_unionSet (A : Finset OpenBox) : MeasurableSet (unionSet A) :=
  (isOpen_unionSet A).measurableSet

lemma unionSet_add_eq (A B : Finset OpenBox) :
    unionSet A + unionSet B = ⋃ Q ∈ A, ⋃ R ∈ B, (Q.addBox R).toSet := by
  ext z
  simp only [unionSet, mem_add, mem_iUnion]
  constructor
  · rintro ⟨p, ⟨Q, hQ, hp⟩, q, ⟨R, hR, hq⟩, rfl⟩
    refine ⟨Q, hQ, R, hR, ?_⟩
    rw [← OpenBox.toSet_addBox]
    exact ⟨p, hp, q, hq, rfl⟩
  · rintro ⟨Q, hQ, R, hR, hz⟩
    rw [← OpenBox.toSet_addBox] at hz
    rcases hz with ⟨p, hp, q, hq, rfl⟩
    exact ⟨p, ⟨Q, hQ, hp⟩, q, ⟨R, hR, hq⟩, rfl⟩

lemma isOpen_unionSet_add (A B : Finset OpenBox) : IsOpen (unionSet A + unionSet B) := by
  rw [unionSet_add_eq]
  exact isOpen_biUnion fun Q _ => isOpen_biUnion fun R _ => (Q.addBox R).isOpen_toSet

lemma measurableSet_unionSet_add (A B : Finset OpenBox) :
    MeasurableSet (unionSet A + unionSet B) :=
  (isOpen_unionSet_add A B).measurableSet

lemma totalArea_swap (A : Finset OpenBox) :
    totalArea (A.image OpenBox.swap) = totalArea A := by
  unfold totalArea
  rw [Finset.sum_image (fun _ _ _ _ h => OpenBox.swap_injective h)]
  exact Finset.sum_congr rfl fun Q _ => Q.area_swap

lemma pairwiseDisjoint_swap {A : Finset OpenBox}
    (hA : (A : Set OpenBox).PairwiseDisjoint OpenBox.toSet) :
    ((A.image OpenBox.swap : Finset OpenBox) : Set OpenBox).PairwiseDisjoint OpenBox.toSet := by
  intro Q1 hQ1 Q2 hQ2 hne
  simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hQ1 hQ2
  rcases hQ1 with ⟨R1, hR1, rfl⟩
  rcases hQ2 with ⟨R2, hR2, rfl⟩
  have hRne : R1 ≠ R2 := fun h => hne (congrArg OpenBox.swap h)
  dsimp only [Function.onFun]
  rw [OpenBox.toSet_swap, OpenBox.toSet_swap]
  exact Set.disjoint_image_of_injective Prod.swap_injective (hA hR1 hR2 hRne)

lemma unionSet_swap (A : Finset OpenBox) :
    unionSet (A.image OpenBox.swap) = Prod.swap '' unionSet A := by
  ext p
  simp only [unionSet, mem_iUnion, Finset.mem_image, mem_image]
  constructor
  · rintro ⟨_, ⟨Q, hQ, rfl⟩, hp⟩
    rw [OpenBox.toSet_swap] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact ⟨q, ⟨Q, hQ, hq⟩, rfl⟩
  · rintro ⟨q, ⟨Q, hQ, hq⟩, rfl⟩
    refine ⟨Q.swap, ⟨Q, hQ, rfl⟩, ?_⟩
    rw [OpenBox.toSet_swap]
    exact ⟨q, hq, rfl⟩

/-! ### Vertical Slicing (`clipLeft` / `clipRight`) -/

/-- Clip all boxes in `A` to the open left half-plane `{p | p.1 < c}`. -/
noncomputable def clipLeft (A : Finset OpenBox) (c : ℝ) : Finset OpenBox := by
  classical
  exact A.biUnion fun Q =>
    if h : Q.x0 < c then {⟨Q.x0, min Q.x1 c, Q.y0, Q.y1, lt_min Q.hx h, Q.hy⟩} else ∅

/-- Clip all boxes in `A` to the open right half-plane `{p | c < p.1}`. -/
noncomputable def clipRight (A : Finset OpenBox) (c : ℝ) : Finset OpenBox := by
  classical
  exact A.biUnion fun Q =>
    if h : c < Q.x1 then {⟨max Q.x0 c, Q.x1, Q.y0, Q.y1, max_lt Q.hx h, Q.hy⟩} else ∅

lemma unionSet_clipLeft (A : Finset OpenBox) (c : ℝ) :
    unionSet (clipLeft A c) = unionSet A ∩ {p : ℝ × ℝ | p.1 < c} := by
  classical
  ext ⟨x, y⟩
  simp only [unionSet, clipLeft, mem_iUnion, Finset.mem_biUnion, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨R, ⟨Q, hQ, hR⟩, hxy⟩
    split_ifs at hR with hlt
    · rw [Finset.mem_singleton] at hR
      subst hR
      rcases hxy with ⟨⟨hx0, hx1⟩, hy⟩
      exact ⟨⟨Q, hQ, ⟨⟨hx0, lt_of_lt_of_le hx1 (min_le_left _ _)⟩, hy⟩⟩,
        lt_of_lt_of_le hx1 (min_le_right _ _)⟩
    · simp at hR
  · rintro ⟨⟨Q, hQ, ⟨⟨hx0, hx1⟩, hy⟩⟩, hxc⟩
    have hlt : Q.x0 < c := lt_trans hx0 hxc
    refine ⟨⟨Q.x0, min Q.x1 c, Q.y0, Q.y1, lt_min Q.hx hlt, Q.hy⟩, ?_,
      ⟨⟨hx0, lt_min hx1 hxc⟩, hy⟩⟩
    exact ⟨Q, hQ, by simp [hlt]⟩

lemma unionSet_clipRight (A : Finset OpenBox) (c : ℝ) :
    unionSet (clipRight A c) = unionSet A ∩ {p : ℝ × ℝ | c < p.1} := by
  classical
  ext ⟨x, y⟩
  simp only [unionSet, clipRight, mem_iUnion, Finset.mem_biUnion, mem_inter_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨R, ⟨Q, hQ, hR⟩, hxy⟩
    split_ifs at hR with hlt
    · rw [Finset.mem_singleton] at hR
      subst hR
      rcases hxy with ⟨⟨hx0, hx1⟩, hy⟩
      exact ⟨⟨Q, hQ, ⟨⟨lt_of_le_of_lt (le_max_left _ _) hx0, hx1⟩, hy⟩⟩,
        lt_of_le_of_lt (le_max_right _ _) hx0⟩
    · simp at hR
  · rintro ⟨⟨Q, hQ, ⟨⟨hx0, hx1⟩, hy⟩⟩, hcx⟩
    have hlt : c < Q.x1 := lt_trans hcx hx1
    refine ⟨⟨max Q.x0 c, Q.x1, Q.y0, Q.y1, max_lt Q.hx hlt, Q.hy⟩, ?_,
      ⟨⟨max_lt hx0 hcx, hx1⟩, hy⟩⟩
    exact ⟨Q, hQ, by simp [hlt]⟩

lemma pairwiseDisjoint_clipLeft {A : Finset OpenBox}
    (hA : (A : Set OpenBox).PairwiseDisjoint OpenBox.toSet) (c : ℝ) :
    (clipLeft A c : Set OpenBox).PairwiseDisjoint OpenBox.toSet := by
  classical
  intro R1 hR1 R2 hR2 hne
  simp only [Finset.mem_coe, clipLeft, Finset.mem_biUnion] at hR1 hR2
  rcases hR1 with ⟨Q1, hQ1, h1⟩
  rcases hR2 with ⟨Q2, hQ2, h2⟩
  split_ifs at h1 with hlt1
  · split_ifs at h2 with hlt2
    · rw [Finset.mem_singleton] at h1 h2
      subst h1; subst h2
      have hQne : Q1 ≠ Q2 := by
        intro heq; subst heq; exact hne rfl
      refine (hA hQ1 hQ2 hQne).mono ?_ ?_
      · intro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, hy⟩
        exact ⟨⟨hx0, lt_of_lt_of_le hx1 (min_le_left _ _)⟩, hy⟩
      · intro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, hy⟩
        exact ⟨⟨hx0, lt_of_lt_of_le hx1 (min_le_left _ _)⟩, hy⟩
    · simp at h2
  · simp at h1

lemma pairwiseDisjoint_clipRight {A : Finset OpenBox}
    (hA : (A : Set OpenBox).PairwiseDisjoint OpenBox.toSet) (c : ℝ) :
    (clipRight A c : Set OpenBox).PairwiseDisjoint OpenBox.toSet := by
  classical
  intro R1 hR1 R2 hR2 hne
  simp only [Finset.mem_coe, clipRight, Finset.mem_biUnion] at hR1 hR2
  rcases hR1 with ⟨Q1, hQ1, h1⟩
  rcases hR2 with ⟨Q2, hQ2, h2⟩
  split_ifs at h1 with hlt1
  · split_ifs at h2 with hlt2
    · rw [Finset.mem_singleton] at h1 h2
      subst h1; subst h2
      have hQne : Q1 ≠ Q2 := by
        intro heq; subst heq; exact hne rfl
      refine (hA hQ1 hQ2 hQne).mono ?_ ?_
      · intro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, hy⟩
        exact ⟨⟨lt_of_le_of_lt (le_max_left _ _) hx0, hx1⟩, hy⟩
      · intro ⟨x, y⟩ ⟨⟨hx0, hx1⟩, hy⟩
        exact ⟨⟨lt_of_le_of_lt (le_max_left _ _) hx0, hx1⟩, hy⟩
    · simp at h2
  · simp at h1

lemma totalArea_clipLeft {A : Finset OpenBox}
    (hA : (A : Set OpenBox).PairwiseDisjoint OpenBox.toSet) (c : ℝ) :
    totalArea (clipLeft A c) = ∑ Q ∈ A, Q.areaLeft c := by
  classical
  unfold totalArea clipLeft
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun Q _ => ?_
    split_ifs with hlt
    · simp only [Finset.sum_singleton, OpenBox.area, OpenBox.areaLeft]
      have hpos : 0 ≤ min Q.x1 c - Q.x0 := sub_nonneg.2 (le_min Q.hx.le hlt.le)
      rw [max_eq_right hpos]
    · simp only [Finset.sum_empty, OpenBox.areaLeft]
      have hle : min Q.x1 c - Q.x0 ≤ 0 := by linarith [min_le_right Q.x1 c]
      rw [max_eq_left hle, zero_mul]
  · intro Q1 hQ1 Q2 hQ2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_iff_ne]
    intro R1 hR1 R2 hR2 hReq
    split_ifs at hR1 with hlt1
    · split_ifs at hR2 with hlt2
      · rw [Finset.mem_singleton] at hR1 hR2
        subst hR1; subst hR2
        obtain ⟨p, hp⟩ := (⟨Q1.x0, min Q1.x1 c, Q1.y0, Q1.y1, lt_min Q1.hx hlt1, Q1.hy⟩ :
          OpenBox).nonempty_toSet
        have hp1 : p ∈ Q1.toSet := ⟨⟨hp.1.1, lt_of_lt_of_le hp.1.2 (min_le_left _ _)⟩, hp.2⟩
        rw [hReq] at hp
        have hp2 : p ∈ Q2.toSet := ⟨⟨hp.1.1, lt_of_lt_of_le hp.1.2 (min_le_left _ _)⟩, hp.2⟩
        exact Set.disjoint_left.1 (hA hQ1 hQ2 hne) hp1 hp2
      · simp at hR2
    · simp at hR1

lemma totalArea_clipRight {A : Finset OpenBox}
    (hA : (A : Set OpenBox).PairwiseDisjoint OpenBox.toSet) (c : ℝ) :
    totalArea (clipRight A c) = ∑ Q ∈ A, Q.areaRight c := by
  classical
  unfold totalArea clipRight
  rw [Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun Q _ => ?_
    split_ifs with hlt
    · simp only [Finset.sum_singleton, OpenBox.area, OpenBox.areaRight]
      have hpos : 0 ≤ Q.x1 - max Q.x0 c := sub_nonneg.2 (max_le Q.hx.le hlt.le)
      rw [max_eq_right hpos]
    · simp only [Finset.sum_empty, OpenBox.areaRight]
      have hle : Q.x1 - max Q.x0 c ≤ 0 := by linarith [le_max_right Q.x0 c]
      rw [max_eq_left hle, zero_mul]
  · intro Q1 hQ1 Q2 hQ2 hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_iff_ne]
    intro R1 hR1 R2 hR2 hReq
    split_ifs at hR1 with hlt1
    · split_ifs at hR2 with hlt2
      · rw [Finset.mem_singleton] at hR1 hR2
        subst hR1; subst hR2
        obtain ⟨p, hp⟩ := (⟨max Q1.x0 c, Q1.x1, Q1.y0, Q1.y1, max_lt Q1.hx hlt1, Q1.hy⟩ :
          OpenBox).nonempty_toSet
        have hp1 : p ∈ Q1.toSet := ⟨⟨lt_of_le_of_lt (le_max_left _ _) hp.1.1, hp.1.2⟩, hp.2⟩
        rw [hReq] at hp
        have hp2 : p ∈ Q2.toSet := ⟨⟨lt_of_le_of_lt (le_max_left _ _) hp.1.1, hp.1.2⟩, hp.2⟩
        exact Set.disjoint_left.1 (hA hQ1 hQ2 hne) hp1 hp2
      · simp at hR2
    · simp at hR1

lemma totalArea_clipLeft_add_clipRight {A : Finset OpenBox}
    (hA : (A : Set OpenBox).PairwiseDisjoint OpenBox.toSet) (c : ℝ) :
    totalArea (clipLeft A c) + totalArea (clipRight A c) = totalArea A := by
  rw [totalArea_clipLeft hA, totalArea_clipRight hA, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun Q _ => Q.areaLeft_add_areaRight c

lemma card_clipLeft_le (A : Finset OpenBox) (c : ℝ) : (clipLeft A c).card ≤ A.card := by
  classical
  unfold clipLeft
  calc
    (A.biUnion _).card ≤ ∑ Q ∈ A, (if h : Q.x0 < c then
        ({⟨Q.x0, min Q.x1 c, Q.y0, Q.y1, lt_min Q.hx h, Q.hy⟩} : Finset OpenBox) else ∅).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _Q ∈ A, 1 := Finset.sum_le_sum fun Q _ => by split_ifs <;> simp
    _ = A.card := by simp

lemma card_clipRight_le (A : Finset OpenBox) (c : ℝ) : (clipRight A c).card ≤ A.card := by
  classical
  unfold clipRight
  calc
    (A.biUnion _).card ≤ ∑ Q ∈ A, (if h : c < Q.x1 then
        ({⟨max Q.x0 c, Q.x1, Q.y0, Q.y1, max_lt Q.hx h, Q.hy⟩} : Finset OpenBox) else ∅).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _Q ∈ A, 1 := Finset.sum_le_sum fun Q _ => by split_ifs <;> simp
    _ = A.card := by simp

lemma card_clipLeft_lt_of_exists_ge {A : Finset OpenBox} {c : ℝ} {Q₀ : OpenBox}
    (hQ₀ : Q₀ ∈ A) (hc : c ≤ Q₀.x0) : (clipLeft A c).card < A.card := by
  classical
  unfold clipLeft
  have hnot : ¬ Q₀.x0 < c := not_lt.2 hc
  have hsum : ∑ Q ∈ A, (if h : Q.x0 < c then
        ({⟨Q.x0, min Q.x1 c, Q.y0, Q.y1, lt_min Q.hx h, Q.hy⟩} : Finset OpenBox) else ∅).card <
      ∑ _Q ∈ A, 1 := by
    refine Finset.sum_lt_sum (fun Q _ => by split_ifs <;> simp) ⟨Q₀, hQ₀, by simp [hnot]⟩
  calc
    (A.biUnion _).card ≤ _ := Finset.card_biUnion_le
    _ < ∑ _Q ∈ A, 1 := hsum
    _ = A.card := by simp

lemma card_clipRight_lt_of_exists_le {A : Finset OpenBox} {c : ℝ} {Q₀ : OpenBox}
    (hQ₀ : Q₀ ∈ A) (hc : Q₀.x1 ≤ c) : (clipRight A c).card < A.card := by
  classical
  unfold clipRight
  have hnot : ¬ c < Q₀.x1 := not_lt.2 hc
  have hsum : ∑ Q ∈ A, (if h : c < Q.x1 then
        ({⟨max Q.x0 c, Q.x1, Q.y0, Q.y1, max_lt Q.hx h, Q.hy⟩} : Finset OpenBox) else ∅).card <
      ∑ _Q ∈ A, 1 := by
    refine Finset.sum_lt_sum (fun Q _ => by split_ifs <;> simp) ⟨Q₀, hQ₀, by simp [hnot]⟩
  calc
    (A.biUnion _).card ≤ _ := Finset.card_biUnion_le
    _ < ∑ _Q ∈ A, 1 := hsum
    _ = A.card := by simp

lemma nonempty_clipLeft_of_exists_lt {A : Finset OpenBox} {c : ℝ} {Q₀ : OpenBox}
    (hQ₀ : Q₀ ∈ A) (hc : Q₀.x0 < c) : (clipLeft A c).Nonempty := by
  classical
  refine ⟨⟨Q₀.x0, min Q₀.x1 c, Q₀.y0, Q₀.y1, lt_min Q₀.hx hc, Q₀.hy⟩, ?_⟩
  exact Finset.mem_biUnion.2 ⟨Q₀, hQ₀, by simp [hc]⟩

lemma nonempty_clipRight_of_exists_gt {A : Finset OpenBox} {c : ℝ} {Q₀ : OpenBox}
    (hQ₀ : Q₀ ∈ A) (hc : c < Q₀.x1) : (clipRight A c).Nonempty := by
  classical
  refine ⟨⟨max Q₀.x0 c, Q₀.x1, Q₀.y0, Q₀.y1, max_lt Q₀.hx hc, Q₀.hy⟩, ?_⟩
  exact Finset.mem_biUnion.2 ⟨Q₀, hQ₀, by simp [hc]⟩

/-! ### Intermediate Value Slicing and Axis Separation -/

private lemma exists_cut_area_ratio {B : Finset OpenBox}
    (hB_ne : B.Nonempty) (hB : (B : Set OpenBox).PairwiseDisjoint OpenBox.toSet)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ d : ℝ, totalArea (clipLeft B d) = t * totalArea B ∧
      totalArea (clipRight B d) = (1 - t) * totalArea B ∧
      (clipLeft B d).Nonempty ∧ (clipRight B d).Nonempty := by
  let f : ℝ → ℝ := fun d => ∑ Q ∈ B, Q.areaLeft d
  have hf_cont : Continuous f := continuous_finsetSum B fun Q _ => Q.continuous_areaLeft
  let a : ℝ := B.inf' hB_ne OpenBox.x0
  let b : ℝ := B.sup' hB_ne OpenBox.x1
  have hab : a ≤ b := by
    obtain ⟨Q, hQ⟩ := hB_ne
    exact (Finset.inf'_le OpenBox.x0 hQ).trans (Q.hx.le.trans (Finset.le_sup' OpenBox.x1 hQ))
  have hfa : f a = 0 := by
    refine Finset.sum_eq_zero fun Q hQ => ?_
    exact Q.areaLeft_eq_zero_of_le (Finset.inf'_le OpenBox.x0 hQ)
  have hfb : f b = totalArea B := by
    refine Finset.sum_congr rfl fun Q hQ => ?_
    exact Q.areaLeft_eq_area_of_ge (Finset.le_sup' OpenBox.x1 hQ)
  have hBpos : 0 < totalArea B := totalArea_pos hB_ne
  have hmem : t * totalArea B ∈ Icc (f a) (f b) := by
    rw [hfa, hfb]
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨d, _, hfd⟩ := intermediate_value_Icc hab hf_cont.continuousOn hmem
  have hleft : totalArea (clipLeft B d) = t * totalArea B := by
    rw [totalArea_clipLeft hB]; exact hfd
  have hright : totalArea (clipRight B d) = (1 - t) * totalArea B := by
    have hsum := totalArea_clipLeft_add_clipRight hB d
    linarith
  have hneL : (clipLeft B d).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : totalArea (clipLeft B d) = 0 := by rw [hempty]; simp [totalArea]
    nlinarith
  have hneR : (clipRight B d).Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have h0 : totalArea (clipRight B d) = 0 := by rw [hempty]; simp [totalArea]
    nlinarith
  exact ⟨d, hleft, hright, hneL, hneR⟩

private lemma disjoint_boxes_axis_sep {Q1 Q2 : OpenBox} (hd : Disjoint Q1.toSet Q2.toSet) :
    Q1.x1 ≤ Q2.x0 ∨ Q2.x1 ≤ Q1.x0 ∨ Q1.y1 ≤ Q2.y0 ∨ Q2.y1 ≤ Q1.y0 := by
  by_contra h
  push Not at h
  rcases h with ⟨hx1, hx2, hy1, hy2⟩
  set x := (max Q1.x0 Q2.x0 + min Q1.x1 Q2.x1) / 2
  set y := (max Q1.y0 Q2.y0 + min Q1.y1 Q2.y1) / 2
  have hxmax : max Q1.x0 Q2.x0 < min Q1.x1 Q2.x1 :=
    max_lt (lt_min Q1.hx hx2) (lt_min hx1 Q2.hx)
  have hymax : max Q1.y0 Q2.y0 < min Q1.y1 Q2.y1 :=
    max_lt (lt_min Q1.hy hy2) (lt_min hy1 Q2.hy)
  have hp1 : (x, y) ∈ Q1.toSet := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · dsimp [x]; linarith [le_max_left Q1.x0 Q2.x0]
    · dsimp [x]; linarith [min_le_left Q1.x1 Q2.x1]
    · dsimp [y]; linarith [le_max_left Q1.y0 Q2.y0]
    · dsimp [y]; linarith [min_le_left Q1.y1 Q2.y1]
  have hp2 : (x, y) ∈ Q2.toSet := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · dsimp [x]; linarith [le_max_right Q1.x0 Q2.x0]
    · dsimp [x]; linarith [min_le_right Q1.x1 Q2.x1]
    · dsimp [y]; linarith [le_max_right Q1.y0 Q2.y0]
    · dsimp [y]; linarith [min_le_right Q1.y1 Q2.y1]
  exact Set.disjoint_left.1 hd hp1 hp2

/-! ### Main 2D Box Brunn–Minkowski Theorem -/

private lemma volume_unionSet_add_swap (A B : Finset OpenBox) :
    volume (unionSet (A.image OpenBox.swap) + unionSet (B.image OpenBox.swap)) =
      volume (unionSet A + unionSet B) := by
  have heq : unionSet (A.image OpenBox.swap) + unionSet (B.image OpenBox.swap) =
      Prod.swap ⁻¹' (unionSet A + unionSet B) := by
    rw [unionSet_swap, unionSet_swap]
    ext ⟨x, y⟩
    simp only [mem_add, mem_image, mem_preimage, Prod.swap_prod_mk]
    constructor
    · rintro ⟨_, ⟨⟨a1, b1⟩, h1, rfl⟩, _, ⟨⟨a2, b2⟩, h2, rfl⟩, h⟩
      cases h
      exact ⟨(a1, b1), h1, (a2, b2), h2, rfl⟩
    · rintro ⟨⟨a1, b1⟩, h1, ⟨a2, b2⟩, h2, h⟩
      cases h
      exact ⟨(b1, a1), ⟨(a1, b1), h1, rfl⟩, (b2, a2), ⟨(a2, b2), h2, rfl⟩, rfl⟩
  rw [heq, Measure.volume_eq_prod]
  exact Measure.measurePreserving_swap.measure_preimage
    (measurableSet_unionSet_add A B).nullMeasurableSet

/-- **2D Hadwiger–Ohmann Box Brunn–Minkowski Inequality:**
For any two finite families of pairwise-disjoint nonempty open axis-aligned boxes `A, B`,
the Lebesgue measure of the Minkowski sum `unionSet A + unionSet B` is at least
`(√(totalArea A) + √(totalArea B))²`. -/
theorem box_brunn_minkowski :
    ∀ n : ℕ, ∀ A B : Finset OpenBox,
      A.card + B.card = n →
      A.Nonempty → B.Nonempty →
      (A : Set OpenBox).PairwiseDisjoint OpenBox.toSet →
      (B : Set OpenBox).PairwiseDisjoint OpenBox.toSet →
      ENNReal.ofReal ((Real.sqrt (totalArea A) + Real.sqrt (totalArea B)) ^ 2) ≤
        volume (unionSet A + unionSet B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B hcard hAne hBne hAdisj hBdisj
    -- Helper performing the horizontal cut step once `Q1, Q2 ∈ A` satisfy `Q1.x1 ≤ Q2.x0`
    have cutX_step : ∀ (X Y : Finset OpenBox),
        X.card + Y.card = n →
        X.Nonempty → Y.Nonempty →
        (X : Set OpenBox).PairwiseDisjoint OpenBox.toSet →
        (Y : Set OpenBox).PairwiseDisjoint OpenBox.toSet →
        (∃ Q1 ∈ X, ∃ Q2 ∈ X, Q1.x1 ≤ Q2.x0) →
        ENNReal.ofReal ((Real.sqrt (totalArea X) + Real.sqrt (totalArea Y)) ^ 2) ≤
          volume (unionSet X + unionSet Y) := by
      intro X Y hXYcard hXne hYne hXdisj hYdisj ⟨Q1, hQ1, Q2, hQ2, hsep⟩
      set c := Q1.x1
      set Xl := clipLeft X c
      set Xr := clipRight X c
      have hXl_ne : Xl.Nonempty := nonempty_clipLeft_of_exists_lt hQ1 Q1.hx
      have hXr_ne : Xr.Nonempty := nonempty_clipRight_of_exists_gt hQ2 (lt_of_le_of_lt hsep Q2.hx)
      have hXl_lt : Xl.card < X.card := card_clipLeft_lt_of_exists_ge hQ2 hsep
      have hXr_lt : Xr.card < X.card := card_clipRight_lt_of_exists_le hQ1 le_rfl
      have hX_pos : 0 < totalArea X := totalArea_pos hXne
      have hXl_pos : 0 < totalArea Xl := totalArea_pos hXl_ne
      have hXr_pos : 0 < totalArea Xr := totalArea_pos hXr_ne
      have hX_sum : totalArea Xl + totalArea Xr = totalArea X :=
        totalArea_clipLeft_add_clipRight hXdisj c
      set t := totalArea Xl / totalArea X
      have ht0 : 0 < t := div_pos hXl_pos hX_pos
      have ht1 : t < 1 := (div_lt_one hX_pos).2 (by linarith)
      obtain ⟨d, hYl_area, hYr_area, hYl_ne, hYr_ne⟩ := exists_cut_area_ratio hYne hYdisj ht0 ht1
      set Yl := clipLeft Y d
      set Yr := clipRight Y d
      have hXl_area : totalArea Xl = t * totalArea X := (div_mul_cancel₀ _ (ne_of_gt hX_pos)).symm
      have hXr_area : totalArea Xr = (1 - t) * totalArea X := by linarith
      have hcard_l : Xl.card + Yl.card < n := by
        have hY : Yl.card ≤ Y.card := card_clipLeft_le Y d
        omega
      have hcard_r : Xr.card + Yr.card < n := by
        have hY : Yr.card ≤ Y.card := card_clipRight_le Y d
        omega
      have hIH_l := ih (Xl.card + Yl.card) hcard_l Xl Yl rfl hXl_ne hYl_ne
        (pairwiseDisjoint_clipLeft hXdisj c) (pairwiseDisjoint_clipLeft hYdisj d)
      have hIH_r := ih (Xr.card + Yr.card) hcard_r Xr Yr rfl hXr_ne hYr_ne
        (pairwiseDisjoint_clipRight hXdisj c) (pairwiseDisjoint_clipRight hYdisj d)
      have hsub_l : unionSet Xl + unionSet Yl ⊆ unionSet X + unionSet Y := by
        rw [unionSet_clipLeft, unionSet_clipLeft]
        exact Set.add_subset_add Set.inter_subset_left Set.inter_subset_left
      have hsub_r : unionSet Xr + unionSet Yr ⊆ unionSet X + unionSet Y := by
        rw [unionSet_clipRight, unionSet_clipRight]
        exact Set.add_subset_add Set.inter_subset_left Set.inter_subset_left
      have hdisj_lr : Disjoint (unionSet Xl + unionSet Yl) (unionSet Xr + unionSet Yr) := by
        rw [Set.disjoint_left]
        intro z hzL hzR
        rw [unionSet_clipLeft, unionSet_clipLeft] at hzL
        rw [unionSet_clipRight, unionSet_clipRight] at hzR
        rcases hzL with ⟨p1, hp1, q1, hq1, hpq1⟩
        rcases hzR with ⟨p2, hp2, q2, hq2, hpq2⟩
        have hp1' : p1.1 < c := hp1.2
        have hq1' : q1.1 < d := hq1.2
        have hp2' : c < p2.1 := hp2.2
        have hq2' : d < q2.1 := hq2.2
        have h1 : z.1 < c + d := by
          have := congrArg Prod.fst hpq1; dsimp at this
          linarith
        have h2 : c + d < z.1 := by
          have := congrArg Prod.fst hpq2; dsimp at this
          linarith
        linarith
      have hvol_union :
          volume (unionSet Xl + unionSet Yl) + volume (unionSet Xr + unionSet Yr) ≤
            volume (unionSet X + unionSet Y) := by
        rw [← measure_union hdisj_lr (measurableSet_unionSet_add Xr Yr)]
        exact measure_mono (Set.union_subset hsub_l hsub_r)
      have hsum_alg :
          (Real.sqrt (totalArea Xl) + Real.sqrt (totalArea Yl)) ^ 2 +
          (Real.sqrt (totalArea Xr) + Real.sqrt (totalArea Yr)) ^ 2 =
          (Real.sqrt (totalArea X) + Real.sqrt (totalArea Y)) ^ 2 := by
        rw [hXl_area, hYl_area, hXr_area, hYr_area,
          Real.sqrt_mul ht0.le, Real.sqrt_mul ht0.le,
          Real.sqrt_mul (by linarith : 0 ≤ 1 - t), Real.sqrt_mul (by linarith : 0 ≤ 1 - t)]
        have hsq1 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
        have hsq2 : Real.sqrt (1 - t) ^ 2 = 1 - t := Real.sq_sqrt (by linarith)
        calc
          (Real.sqrt t * Real.sqrt (totalArea X) + Real.sqrt t * Real.sqrt (totalArea Y)) ^ 2 +
          (Real.sqrt (1 - t) * Real.sqrt (totalArea X) +
            Real.sqrt (1 - t) * Real.sqrt (totalArea Y)) ^ 2
            = Real.sqrt t ^ 2 * (Real.sqrt (totalArea X) + Real.sqrt (totalArea Y)) ^ 2 +
              Real.sqrt (1 - t) ^ 2 * (Real.sqrt (totalArea X) + Real.sqrt (totalArea Y)) ^ 2 := by
              ring
          _ = t * (Real.sqrt (totalArea X) + Real.sqrt (totalArea Y)) ^ 2 +
              (1 - t) * (Real.sqrt (totalArea X) + Real.sqrt (totalArea Y)) ^ 2 := by
              rw [hsq1, hsq2]
          _ = (Real.sqrt (totalArea X) + Real.sqrt (totalArea Y)) ^ 2 := by ring
      calc
        ENNReal.ofReal ((Real.sqrt (totalArea X) + Real.sqrt (totalArea Y)) ^ 2)
          = ENNReal.ofReal ((Real.sqrt (totalArea Xl) + Real.sqrt (totalArea Yl)) ^ 2 +
              (Real.sqrt (totalArea Xr) + Real.sqrt (totalArea Yr)) ^ 2) := by rw [hsum_alg]
        _ = ENNReal.ofReal ((Real.sqrt (totalArea Xl) + Real.sqrt (totalArea Yl)) ^ 2) +
            ENNReal.ofReal ((Real.sqrt (totalArea Xr) + Real.sqrt (totalArea Yr)) ^ 2) :=
              ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)
        _ ≤ volume (unionSet Xl + unionSet Yl) + volume (unionSet Xr + unionSet Yr) :=
              add_le_add hIH_l hIH_r
        _ ≤ volume (unionSet X + unionSet Y) := hvol_union
    -- Case split on whether `A` or `B` has at least 2 boxes
    by_cases hA2 : 2 ≤ A.card
    · obtain ⟨Q1, hQ1, Q2, hQ2, hQne⟩ := Finset.one_lt_card.1 (by omega : 1 < A.card)
      rcases disjoint_boxes_axis_sep (hAdisj hQ1 hQ2 hQne) with hsep | hsep | hsep | hsep
      · exact cutX_step A B hcard hAne hBne hAdisj hBdisj ⟨Q1, hQ1, Q2, hQ2, hsep⟩
      · exact cutX_step A B hcard hAne hBne hAdisj hBdisj ⟨Q2, hQ2, Q1, hQ1, hsep⟩
      · rw [← volume_unionSet_add_swap A B, ← totalArea_swap A, ← totalArea_swap B]
        refine cutX_step (A.image OpenBox.swap) (B.image OpenBox.swap) ?_
          (hAne.image _) (hBne.image _) (pairwiseDisjoint_swap hAdisj)
          (pairwiseDisjoint_swap hBdisj)
          ⟨Q1.swap, Finset.mem_image_of_mem _ hQ1, Q2.swap, Finset.mem_image_of_mem _ hQ2, hsep⟩
        rw [Finset.card_image_of_injective _ OpenBox.swap_injective,
          Finset.card_image_of_injective _ OpenBox.swap_injective]
        exact hcard
      · rw [← volume_unionSet_add_swap A B, ← totalArea_swap A, ← totalArea_swap B]
        refine cutX_step (A.image OpenBox.swap) (B.image OpenBox.swap) ?_
          (hAne.image _) (hBne.image _) (pairwiseDisjoint_swap hAdisj)
          (pairwiseDisjoint_swap hBdisj)
          ⟨Q2.swap, Finset.mem_image_of_mem _ hQ2, Q1.swap, Finset.mem_image_of_mem _ hQ1, hsep⟩
        rw [Finset.card_image_of_injective _ OpenBox.swap_injective,
          Finset.card_image_of_injective _ OpenBox.swap_injective]
        exact hcard
    · by_cases hB2 : 2 ≤ B.card
      · -- Symmetrically split `B` by commuting `A + B = B + A`
        rw [add_comm (Real.sqrt (totalArea A)), add_comm (unionSet A)]
        obtain ⟨Q1, hQ1, Q2, hQ2, hQne⟩ := Finset.one_lt_card.1 (by omega : 1 < B.card)
        have hcardBA : B.card + A.card = n := by omega
        rcases disjoint_boxes_axis_sep (hBdisj hQ1 hQ2 hQne) with hsep | hsep | hsep | hsep
        · exact cutX_step B A hcardBA hBne hAne hBdisj hAdisj ⟨Q1, hQ1, Q2, hQ2, hsep⟩
        · exact cutX_step B A hcardBA hBne hAne hBdisj hAdisj ⟨Q2, hQ2, Q1, hQ1, hsep⟩
        · rw [← volume_unionSet_add_swap B A, ← totalArea_swap B, ← totalArea_swap A]
          refine cutX_step (B.image OpenBox.swap) (A.image OpenBox.swap) ?_
            (hBne.image _) (hAne.image _) (pairwiseDisjoint_swap hBdisj)
            (pairwiseDisjoint_swap hAdisj)
            ⟨Q1.swap, Finset.mem_image_of_mem _ hQ1, Q2.swap, Finset.mem_image_of_mem _ hQ2, hsep⟩
          rw [Finset.card_image_of_injective _ OpenBox.swap_injective,
            Finset.card_image_of_injective _ OpenBox.swap_injective]
          exact hcardBA
        · rw [← volume_unionSet_add_swap B A, ← totalArea_swap B, ← totalArea_swap A]
          refine cutX_step (B.image OpenBox.swap) (A.image OpenBox.swap) ?_
            (hBne.image _) (hAne.image _) (pairwiseDisjoint_swap hBdisj)
            (pairwiseDisjoint_swap hAdisj)
            ⟨Q2.swap, Finset.mem_image_of_mem _ hQ2, Q1.swap, Finset.mem_image_of_mem _ hQ1, hsep⟩
          rw [Finset.card_image_of_injective _ OpenBox.swap_injective,
            Finset.card_image_of_injective _ OpenBox.swap_injective]
          exact hcardBA
      · -- Base case: `A.card = 1` and `B.card = 1`
        have hA1 : A.card = 1 := by have := Finset.card_pos.2 hAne; omega
        have hB1 : B.card = 1 := by have := Finset.card_pos.2 hBne; omega
        obtain ⟨Q, rfl⟩ := Finset.card_eq_one.1 hA1
        obtain ⟨R, rfl⟩ := Finset.card_eq_one.1 hB1
        have huQ : unionSet {Q} = Q.toSet := by simp [unionSet]
        have huR : unionSet {R} = R.toSet := by simp [unionSet]
        rw [huQ, huR, OpenBox.toSet_addBox, OpenBox.volume_toSet]
        simp only [totalArea, Finset.sum_singleton]
        exact ENNReal.ofReal_le_ofReal (OpenBox.area_addBox_ge Q R)

/-! ### Application to Disjoint Integer-Centered Unit Squares -/

/-- The open unit square centered at integer point `(a, b) ∈ ℤ × ℤ`. -/
noncomputable def unitBox (p : ℤ × ℤ) : OpenBox :=
  ⟨(p.1 : ℝ) - 1 / 2, (p.1 : ℝ) + 1 / 2, (p.2 : ℝ) - 1 / 2, (p.2 : ℝ) + 1 / 2,
    by linarith, by linarith⟩

lemma unitBox_area (p : ℤ × ℤ) : (unitBox p).area = 1 := by
  simp [unitBox, OpenBox.area]; ring

lemma unitBox_injective : Function.Injective unitBox := by
  intro ⟨a1, b1⟩ ⟨a2, b2⟩ h
  have h1 : (a1 : ℝ) - 1 / 2 = (a2 : ℝ) - 1 / 2 := congrArg OpenBox.x0 h
  have h2 : (b1 : ℝ) - 1 / 2 = (b2 : ℝ) - 1 / 2 := congrArg OpenBox.y0 h
  have ha : a1 = a2 := by exact_mod_cast (by linarith : (a1 : ℝ) = (a2 : ℝ))
  have hb : b1 = b2 := by exact_mod_cast (by linarith : (b1 : ℝ) = (b2 : ℝ))
  exact Prod.ext ha hb

lemma unitBox_disjoint {p q : ℤ × ℤ} (hpq : p ≠ q) :
    Disjoint (unitBox p).toSet (unitBox q).toSet := by
  rw [Set.disjoint_left]
  rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ ⟨⟨hx3, hx4⟩, ⟨hy3, hy4⟩⟩
  dsimp [unitBox] at hx1 hx2 hy1 hy2 hx3 hx4 hy3 hy4
  have hdx : |(p.1 : ℝ) - (q.1 : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  have hdy : |(p.2 : ℝ) - (q.2 : ℝ)| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  have h1 : p.1 = q.1 := by
    by_contra hne
    have hge : (1 : ℤ) ≤ |p.1 - q.1| := Int.one_le_abs (sub_ne_zero.2 hne)
    have hgeR : (1 : ℝ) ≤ |(p.1 : ℝ) - (q.1 : ℝ)| := by exact_mod_cast hge
    linarith
  have h2 : p.2 = q.2 := by
    by_contra hne
    have hge : (1 : ℤ) ≤ |p.2 - q.2| := Int.one_le_abs (sub_ne_zero.2 hne)
    have hgeR : (1 : ℝ) ≤ |(p.2 : ℝ) - (q.2 : ℝ)| := by exact_mod_cast hge
    linarith
  exact hpq (Prod.ext h1 h2)

/-- Union of open unit squares centered at each integer point in `S : Finset (ℤ × ℤ)`. -/
noncomputable def unitSquareUnion (S : Finset (ℤ × ℤ)) : Set (ℝ × ℝ) :=
  ⋃ p ∈ S, (unitBox p).toSet

/-- **Central Symmetrization Area Lower Bound for Unit-Square Unions:**
For every finite integer point set `S : Finset (ℤ × ℤ)`, the central symmetral
`½ (U - U)` of `U = unitSquareUnion S` has Lebesgue measure at least `|S|`. -/
theorem unitSquareUnion_symm_volume_le (S : Finset (ℤ × ℤ)) :
    ENNReal.ofReal (S.card : ℝ) ≤ volume ((2⁻¹ : ℝ) • (unitSquareUnion S - unitSquareUnion S)) := by
  classical
  by_cases hSne : S.Nonempty
  · set A : Finset OpenBox := S.image unitBox
    let negZ : ℤ × ℤ → ℤ × ℤ := fun p => (-p.1, -p.2)
    have hneg_inj : Function.Injective negZ := fun ⟨a1, b1⟩ ⟨a2, b2⟩ h => by
      simp [negZ] at h; exact Prod.ext h.1 h.2
    set B : Finset OpenBox := (S.image negZ).image unitBox
    have hA_ne : A.Nonempty := hSne.image _
    have hB_ne : B.Nonempty := (hSne.image _).image _
    have hA_disj : (A : Set OpenBox).PairwiseDisjoint OpenBox.toSet := by
      intro Q1 hQ1 Q2 hQ2 hne
      simp only [A, Finset.coe_image, mem_image, Finset.mem_coe] at hQ1 hQ2
      rcases hQ1 with ⟨p1, _, rfl⟩
      rcases hQ2 with ⟨p2, _, rfl⟩
      exact unitBox_disjoint fun h => hne (congrArg unitBox h)
    have hB_disj : (B : Set OpenBox).PairwiseDisjoint OpenBox.toSet := by
      intro Q1 hQ1 Q2 hQ2 hne
      simp only [B, Finset.coe_image, mem_image, Finset.mem_coe] at hQ1 hQ2
      rcases hQ1 with ⟨p1, _, rfl⟩
      rcases hQ2 with ⟨p2, _, rfl⟩
      exact unitBox_disjoint fun h => hne (congrArg unitBox h)
    have hA_area : totalArea A = (S.card : ℝ) := by
      unfold totalArea
      rw [Finset.sum_image (fun _ _ _ _ h => unitBox_injective h)]
      simp [unitBox_area]
    have hB_area : totalArea B = (S.card : ℝ) := by
      unfold totalArea
      rw [Finset.sum_image (fun _ _ _ _ h => unitBox_injective h),
        Finset.sum_image (fun _ _ _ _ h => hneg_inj h)]
      simp [unitBox_area]
    have hA_union : unionSet A = unitSquareUnion S := by
      ext z; simp [A, unionSet, unitSquareUnion]
    have hB_union : unionSet B = -unitSquareUnion S := by
      ext ⟨x, y⟩
      simp only [B, unionSet, unitSquareUnion, mem_iUnion, Finset.mem_image, mem_neg,
        OpenBox.toSet, unitBox, mem_prod, mem_Ioo, Prod.neg_mk, negZ]
      constructor
      · rintro ⟨_, ⟨_, ⟨⟨a, b⟩, hab, rfl⟩, rfl⟩, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
        dsimp at hx1 hx2 hy1 hy2
        refine ⟨(a, b), hab, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;> dsimp <;> push_cast at * <;> linarith
      · rintro ⟨⟨a, b⟩, hab, ⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
        dsimp at hx1 hx2 hy1 hy2
        refine ⟨unitBox (-a, -b), ⟨(-a, -b), ⟨(a, b), hab, rfl⟩, rfl⟩,
          ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;> dsimp [unitBox] <;> push_cast <;> linarith
    have hBM := box_brunn_minkowski (A.card + B.card) A B rfl hA_ne hB_ne hA_disj hB_disj
    rw [hA_area, hB_area, hA_union, hB_union, ← sub_eq_add_neg] at hBM
    have h4 : (Real.sqrt (S.card : ℝ) + Real.sqrt (S.card : ℝ)) ^ 2 = 4 * (S.card : ℝ) := by
      have hsq : Real.sqrt (S.card : ℝ) ^ 2 = (S.card : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
      calc
        (Real.sqrt (S.card : ℝ) + Real.sqrt (S.card : ℝ)) ^ 2
          = 4 * Real.sqrt (S.card : ℝ) ^ 2 := by ring
        _ = 4 * (S.card : ℝ) := by rw [hsq]
    rw [h4] at hBM
    have hsmul : volume ((2⁻¹ : ℝ) • (unitSquareUnion S - unitSquareUnion S)) =
        ENNReal.ofReal ((2⁻¹ : ℝ) ^ 2) * volume (unitSquareUnion S - unitSquareUnion S) := by
      have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
        Measure.prod.instIsAddHaarMeasure _ _
      have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by
        rw [Module.finrank_prod, Module.finrank_self]
      rw [Measure.addHaar_smul_of_nonneg _ (by positivity : (0 : ℝ) ≤ 2⁻¹), hfin]
    rw [hsmul]
    calc
      ENNReal.ofReal (S.card : ℝ)
        = ENNReal.ofReal ((2⁻¹ : ℝ) ^ 2 * (4 * (S.card : ℝ))) := by congr 1; ring
      _ = ENNReal.ofReal ((2⁻¹ : ℝ) ^ 2) * ENNReal.ofReal (4 * (S.card : ℝ)) :=
          ENNReal.ofReal_mul (by positivity)
      _ ≤ ENNReal.ofReal ((2⁻¹ : ℝ) ^ 2) * volume (unitSquareUnion S - unitSquareUnion S) := by
          gcongr
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    subst hSne
    simp

end BoxBM
end Erdos103
