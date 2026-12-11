module

public import Erdos103.Minimiser
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# `n = 10, 12, 13` core (M2): configurations, integer boxes, admissibility

Size-generic real-side vocabulary shared by every file of `N101213Core`
(paper `paper_n10_12_13/main.tex`, Section "Lock 1"):

* `distSq` — squared Euclidean distance on `ℝ × ℝ`;
* `IntBox`, `InBox`, `InBoxes` — closed axis-aligned boxes with **signed** integer endpoints;
* `Admissible U s X` — the normalized pair bounds `s ≤ ‖X_i - X_j‖² ≤ U²` of eq. (box-bounds)
  with anchors `X 0 = (0, 0)` and `X 1 = (U, 0)`;
* `toPlane` — the bridge to `Erdos103.Plane`.

Configurations of `n = k + 2` points are functions `Fin (k + 2) → ℝ × ℝ`; the two anchors are
the indices `0` and `1`, the `k` free points are the indices `2 + s`.
-/

@[expose] public section

namespace N101213Core

open Erdos103

/-- Squared Euclidean distance on `ℝ × ℝ`. -/
def distSq (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

theorem distSq_comm (p q : ℝ × ℝ) : distSq p q = distSq q p := by
  unfold distSq; ring

theorem distSq_nonneg (p q : ℝ × ℝ) : 0 ≤ distSq p q := by
  unfold distSq; positivity

theorem distSq_self (p : ℝ × ℝ) : distSq p p = 0 := by
  unfold distSq; ring

theorem eq_of_distSq_eq_zero {p q : ℝ × ℝ} (h : distSq p q = 0) : p = q := by
  unfold distSq at h
  have h1 : (p.1 - q.1) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  have h2 : (p.2 - q.2) ^ 2 = 0 := by nlinarith [sq_nonneg (p.1 - q.1), sq_nonneg (p.2 - q.2)]
  have h1' : p.1 - q.1 = 0 := by simpa using h1
  have h2' : p.2 - q.2 = 0 := by simpa using h2
  exact Prod.ext (by linarith) (by linarith)

/-- Scalar multiple of a point of `ℝ × ℝ`. -/
def smulPt (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (c * p.1, c * p.2)

theorem distSq_smulPt (c : ℝ) (p q : ℝ × ℝ) :
    distSq (smulPt c p) (smulPt c q) = c ^ 2 * distSq p q := by
  unfold distSq smulPt; ring

/-! ### Integer boxes with signed endpoints -/

/-- A closed axis-aligned box `[xLo, xHi] × [yLo, yHi]` with signed integer endpoints. -/
structure IntBox where
  xLo : Int
  xHi : Int
  yLo : Int
  yHi : Int
  deriving DecidableEq, Repr

/-- The real point `p` lies in the closed integer box `b`. -/
def InBox (b : IntBox) (p : ℝ × ℝ) : Prop :=
  (b.xLo : ℝ) ≤ p.1 ∧ p.1 ≤ (b.xHi : ℝ) ∧ (b.yLo : ℝ) ≤ p.2 ∧ p.2 ≤ (b.yHi : ℝ)

/-- The configuration `X` lies in the product box `B`. -/
def InBoxes {n : ℕ} (B : Fin n → IntBox) (X : Fin n → ℝ × ℝ) : Prop :=
  ∀ i, InBox (B i) (X i)

/-- The degenerate box `{(x, y)}`. -/
def IntBox.point (x y : Int) : IntBox := ⟨x, x, y, y⟩

theorem inBox_point_iff (x y : Int) (p : ℝ × ℝ) :
    InBox (IntBox.point x y) p ↔ p = ((x : ℝ), (y : ℝ)) := by
  unfold InBox IntBox.point
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact Prod.ext (le_antisymm h2 h1) (le_antisymm h4 h3)
  · rintro rfl
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

/-! ### Admissible normalized configurations (eq. (box-bounds)) -/

/-- `Admissible U s X`: the configuration `X` of `k + 2` points is anchored at
`X 0 = (0, 0)`, `X 1 = (U, 0)`, and all pairs satisfy `s ≤ ‖X_i - X_j‖² ≤ U²`
(paper eq. (box-bounds), with `s = s* = U² / D(n)²` for a normalized optimal configuration;
any integer cutoff `L ≤ s` then gives the `[L, U²]` pair bounds used by the box leaves). -/
structure Admissible {k : ℕ} (U : Int) (s : ℝ) (X : Fin (k + 2) → ℝ × ℝ) : Prop where
  anchor0 : X 0 = (0, 0)
  anchor1 : X 1 = ((U : ℝ), 0)
  lower : ∀ i j, i ≠ j → s ≤ distSq (X i) (X j)
  upper : ∀ i j, distSq (X i) (X j) ≤ (U : ℝ) ^ 2

theorem Admissible.mono {k : ℕ} {U : Int} {s t : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    (h : Admissible U s X) (hts : t ≤ s) : Admissible U t X :=
  ⟨h.anchor0, h.anchor1, fun i j hij => hts.trans (h.lower i j hij), h.upper⟩

theorem zero_ne_one_fin (k : ℕ) : (0 : Fin (k + 2)) ≠ 1 := by
  intro h
  have := congrArg Fin.val h
  simp at this

/-- For an admissible configuration the anchor distance is exactly `U²`. -/
theorem Admissible.distSq_anchors {k : ℕ} {U : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    (h : Admissible U s X) : distSq (X 0) (X 1) = (U : ℝ) ^ 2 := by
  rw [h.anchor0, h.anchor1]; unfold distSq; ring

/-- The lower bound of an admissible configuration never exceeds `U²`. -/
theorem Admissible.le_sq {k : ℕ} {U : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    (h : Admissible U s X) : s ≤ (U : ℝ) ^ 2 :=
  (h.lower 0 1 (zero_ne_one_fin k)).trans (h.upper 0 1)

/-! ### Bridge to `Erdos103.Plane` -/

/-- The point of `Erdos103.Plane` with Cartesian coordinates `p`. -/
noncomputable def toPlane (p : ℝ × ℝ) : Plane :=
  WithLp.toLp 2 ![p.1, p.2]

/-- Cartesian coordinates of a point of `Erdos103.Plane`. -/
def ofPlane (P : Plane) : ℝ × ℝ := (P 0, P 1)

theorem ofPlane_toPlane (p : ℝ × ℝ) : ofPlane (toPlane p) = p := by
  simp [ofPlane, toPlane]

theorem toPlane_ofPlane (P : Plane) : toPlane (ofPlane P) = P := by
  ext i
  fin_cases i <;> simp [ofPlane, toPlane]

theorem dist_toPlane (p q : ℝ × ℝ) :
    dist (toPlane p) (toPlane q) = Real.sqrt (distSq p q) := by
  rw [EuclideanSpace.dist_eq]
  simp only [toPlane, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sq_abs, distSq]

theorem dist_toPlane_sq (p q : ℝ × ℝ) :
    dist (toPlane p) (toPlane q) ^ 2 = distSq p q := by
  rw [dist_toPlane, Real.sq_sqrt (distSq_nonneg p q)]

theorem dist_sq_eq_distSq_ofPlane (P Q : Plane) :
    dist P Q ^ 2 = distSq (ofPlane P) (ofPlane Q) := by
  rw [← dist_toPlane_sq, toPlane_ofPlane, toPlane_ofPlane]

end N101213Core
