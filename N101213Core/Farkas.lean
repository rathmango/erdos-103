module

public import N101213Core.Interval
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# `n = 10, 12, 13` core (M2): integer Farkas leaves

Soundness of the `"F"` leaf (paper Proposition `interval-farkas`(b); reference
`verify_farkas_flat` in `gpu_certified/phase1/verify_exact_cert.py`).

For a pair `(i, j)` and a box `B`, put `α_d = B_i.d.lo - B_j.d.hi`, `β_d = B_i.d.hi - B_j.d.lo`,
`s_d = α_d + β_d` (`d ∈ {x, y}`), `δ_d = X_i.d - X_j.d ∈ [α_d, β_d]`. Then

* lower secant:  `-(s_x δ_x + s_y δ_y) ≤ -L - (α_x β_x + α_y β_y)`   (`farkas_secant`);
* upper tangent: `4 (s_x δ_x + s_y δ_y) ≤ 4 U² + s_x² + s_y²`        (`farkas_tangent`).

`farkasCheck L U2 B es` aggregates a list `es` of such inequalities with natural-number
multipliers into `∑_i (c_{i,x} X_{i,x} + c_{i,y} X_{i,y}) ≤ rhs` and tests that the exact box
minimum of the left-hand side exceeds `rhs`; `farkas_sound` shows that then `B` contains no
configuration with `L ≤ ‖X_i - X_j‖² ≤ U2` on all pairs. Generic in the number of points `n`.
-/

@[expose] public section

namespace N101213Core

open Finset

/-! ### The two linearizations -/

/-- Lower secant inequality (paper eq. (farkas-lo)), real form. -/
theorem farkas_secant {δx δy αx βx αy βy L : ℝ}
    (hx : αx ≤ δx ∧ δx ≤ βx) (hy : αy ≤ δy ∧ δy ≤ βy) (hL : L ≤ δx ^ 2 + δy ^ 2) :
    -((αx + βx) * δx + (αy + βy) * δy) ≤ -L - (αx * βx + αy * βy) := by
  have h1 : (δx - αx) * (δx - βx) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) (by linarith [hx.2])
  have h2 : (δy - αy) * (δy - βy) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [hy.1]) (by linarith [hy.2])
  nlinarith

/-- Upper tangent inequality (paper eq. (farkas-hi)), real form. -/
theorem farkas_tangent {δx δy sx sy U2 : ℝ} (hU : δx ^ 2 + δy ^ 2 ≤ U2) :
    4 * (sx * δx + sy * δy) ≤ 4 * U2 + (sx ^ 2 + sy ^ 2) := by
  nlinarith [sq_nonneg (2 * δx - sx), sq_nonneg (2 * δy - sy)]

/-! ### Certificate entries -/

/-- One Farkas term: the pair `(i, j)`, the kind (`upper = false`: lower secant, even code;
`upper = true`: upper tangent, odd code) and the multiplier `w`. -/
structure FarkasEntry (n : ℕ) where
  i : Fin n
  j : Fin n
  upper : Bool
  w : ℕ
  deriving DecidableEq, Repr

variable {n : ℕ}

/-- `α_x = B_i.xLo - B_j.xHi`. -/
def FarkasEntry.ax (B : Fin n → IntBox) (e : FarkasEntry n) : Int := (B e.i).xLo - (B e.j).xHi
/-- `β_x = B_i.xHi - B_j.xLo`. -/
def FarkasEntry.bx (B : Fin n → IntBox) (e : FarkasEntry n) : Int := (B e.i).xHi - (B e.j).xLo
/-- `α_y = B_i.yLo - B_j.yHi`. -/
def FarkasEntry.ay (B : Fin n → IntBox) (e : FarkasEntry n) : Int := (B e.i).yLo - (B e.j).yHi
/-- `β_y = B_i.yHi - B_j.yLo`. -/
def FarkasEntry.by (B : Fin n → IntBox) (e : FarkasEntry n) : Int := (B e.i).yHi - (B e.j).yLo

/-- Coefficient of `X_{i,x} - X_{j,x}` contributed by the entry:
`-w s_x` (secant) or `4 w s_x` (tangent). -/
def FarkasEntry.fx (B : Fin n → IntBox) (e : FarkasEntry n) : Int :=
  if e.upper then 4 * (e.w : Int) * (e.ax B + e.bx B) else -(e.w : Int) * (e.ax B + e.bx B)

/-- Coefficient of `X_{i,y} - X_{j,y}` contributed by the entry. -/
def FarkasEntry.fy (B : Fin n → IntBox) (e : FarkasEntry n) : Int :=
  if e.upper then 4 * (e.w : Int) * (e.ay B + e.by B) else -(e.w : Int) * (e.ay B + e.by B)

/-- Right-hand side contributed by the entry:
`-w L - w (α_x β_x + α_y β_y)` (secant) or `4 w U2 + w (s_x² + s_y²)` (tangent). -/
def FarkasEntry.rhs (L U2 : Int) (B : Fin n → IntBox) (e : FarkasEntry n) : Int :=
  if e.upper then
    4 * (e.w : Int) * U2 + (e.w : Int) * ((e.ax B + e.bx B) ^ 2 + (e.ay B + e.by B) ^ 2)
  else
    -(e.w : Int) * L - (e.w : Int) * (e.ax B * e.bx B + e.ay B * e.by B)

/-- Each weighted entry is a valid inequality on the box (`i ≠ j` is only needed for the
lower pair bound). -/
theorem FarkasEntry.valid {L U2 : Int} {B : Fin n → IntBox} {X : Fin n → ℝ × ℝ}
    (hB : InBoxes B X) (e : FarkasEntry n)
    (hlo : (L : ℝ) ≤ distSq (X e.i) (X e.j)) (hhi : distSq (X e.i) (X e.j) ≤ (U2 : ℝ)) :
    ((e.fx B : Int) : ℝ) * ((X e.i).1 - (X e.j).1) + ((e.fy B : Int) : ℝ) * ((X e.i).2 - (X e.j).2)
      ≤ ((e.rhs L U2 B : Int) : ℝ) := by
  have hi := hB e.i
  have hj := hB e.j
  have hx : ((e.ax B : Int) : ℝ) ≤ (X e.i).1 - (X e.j).1 ∧
      (X e.i).1 - (X e.j).1 ≤ ((e.bx B : Int) : ℝ) := by
    unfold FarkasEntry.ax FarkasEntry.bx
    push_cast
    exact ⟨by linarith [hi.1, hj.2.1], by linarith [hi.2.1, hj.1]⟩
  have hy : ((e.ay B : Int) : ℝ) ≤ (X e.i).2 - (X e.j).2 ∧
      (X e.i).2 - (X e.j).2 ≤ ((e.by B : Int) : ℝ) := by
    unfold FarkasEntry.ay FarkasEntry.by
    push_cast
    exact ⟨by linarith [hi.2.2.1, hj.2.2.2], by linarith [hi.2.2.2, hj.2.2.1]⟩
  have hw : (0 : ℝ) ≤ (e.w : ℝ) := Nat.cast_nonneg _
  unfold distSq at hlo hhi
  unfold FarkasEntry.fx FarkasEntry.fy FarkasEntry.rhs
  cases e.upper with
  | true =>
    have h := farkas_tangent (sx := ((e.ax B : Int) : ℝ) + ((e.bx B : Int) : ℝ))
      (sy := ((e.ay B : Int) : ℝ) + ((e.by B : Int) : ℝ)) hhi
    simp only [ite_true]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h hw]
  | false =>
    have h := farkas_secant hx hy hlo
    simp only [Bool.false_eq_true, ite_false]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h hw]

/-! ### Aggregation -/

/-- Aggregated coefficient at vertex `m`: every entry contributes `+f` at `i` and `-f` at `j`
(reference: `coef[i] += f; coef[j] -= f`). -/
def farkasCoef (f : FarkasEntry n → Int) (es : List (FarkasEntry n)) (m : Fin n) : Int :=
  (es.map fun e => (if m = e.i then f e else 0) - (if m = e.j then f e else 0)).sum

/-- Aggregated right-hand side. -/
def farkasRhs (L U2 : Int) (B : Fin n → IntBox) (es : List (FarkasEntry n)) : Int :=
  (es.map fun e => e.rhs L U2 B).sum

/-- Exact minimum over the box `B` of the linear form `∑_m (cx_m X_{m,x} + cy_m X_{m,y})`:
a coefficient `c ≥ 0` takes the lower endpoint, `c < 0` the upper endpoint. -/
def boxMin (B : Fin n → IntBox) (cx cy : Fin n → Int) : Int :=
  ∑ m : Fin n, (cx m * (if 0 ≤ cx m then (B m).xLo else (B m).xHi) +
    cy m * (if 0 ≤ cy m then (B m).yLo else (B m).yHi))

theorem boxMin_le {B : Fin n → IntBox} {X : Fin n → ℝ × ℝ} (hB : InBoxes B X)
    (cx cy : Fin n → Int) :
    ((boxMin B cx cy : Int) : ℝ) ≤ ∑ m : Fin n, ((cx m : ℝ) * (X m).1 + (cy m : ℝ) * (X m).2) := by
  unfold boxMin
  push_cast
  refine Finset.sum_le_sum fun m _ => add_le_add ?_ ?_
  · split_ifs with h
    · exact mul_le_mul_of_nonneg_left (hB m).1 (by exact_mod_cast h)
    · exact mul_le_mul_of_nonpos_left (hB m).2.1 (by exact_mod_cast (le_of_not_ge h))
  · split_ifs with h
    · exact mul_le_mul_of_nonneg_left (hB m).2.2.1 (by exact_mod_cast h)
    · exact mul_le_mul_of_nonpos_left (hB m).2.2.2 (by exact_mod_cast (le_of_not_ge h))

theorem sum_farkasCoef_mul (f : FarkasEntry n → Int) (es : List (FarkasEntry n)) (x : Fin n → ℝ) :
    ∑ m : Fin n, ((farkasCoef f es m : Int) : ℝ) * x m =
      (es.map fun e => ((f e : Int) : ℝ) * (x e.i - x e.j)).sum := by
  induction es with
  | nil => simp [farkasCoef]
  | cons e es ih =>
    have hstep : ∀ m : Fin n, ((farkasCoef f (e :: es) m : Int) : ℝ) * x m =
        ((if m = e.i then ((f e : Int) : ℝ) * x m else 0) -
          (if m = e.j then ((f e : Int) : ℝ) * x m else 0)) +
          ((farkasCoef f es m : Int) : ℝ) * x m := by
      intro m
      unfold farkasCoef
      rw [List.map_cons, List.sum_cons]
      push_cast
      split_ifs <;> ring
    simp only [hstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, ih, List.map_cons, List.sum_cons]
    ring

theorem cast_list_sum_map {α : Type*} (f : α → Int) (l : List α) :
    (((l.map f).sum : Int) : ℝ) = (l.map fun a => ((f a : Int) : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Int.cast_add, ih]

/-- The exact integer Farkas test of the reference verifier: every entry has `i ≠ j`, and the
box minimum of the aggregated linear form strictly exceeds the aggregated right-hand side. -/
def farkasCheck (L U2 : Int) (B : Fin n → IntBox) (es : List (FarkasEntry n)) : Bool :=
  (es.all fun e => decide (e.i ≠ e.j)) &&
    decide (farkasRhs L U2 B es <
      boxMin B (farkasCoef (fun e => e.fx B) es) (farkasCoef (fun e => e.fy B) es))

/-- **Farkas leaf soundness** (Proposition `interval-farkas`(b)), generic in `n`: if
`farkasCheck` passes, no configuration in `B` satisfies `L ≤ ‖X_i - X_j‖² ≤ U2` on all pairs
`i ≠ j`. -/
theorem farkas_sound {L U2 : Int} {B : Fin n → IntBox} {X : Fin n → ℝ × ℝ}
    {es : List (FarkasEntry n)} (hB : InBoxes B X)
    (hlo : ∀ i j, i ≠ j → (L : ℝ) ≤ distSq (X i) (X j))
    (hhi : ∀ i j, distSq (X i) (X j) ≤ (U2 : ℝ))
    (hchk : farkasCheck L U2 B es = true) : False := by
  unfold farkasCheck at hchk
  rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hne, hlt⟩ := hchk
  have hmin := boxMin_le hB (farkasCoef (fun e => e.fx B) es) (farkasCoef (fun e => e.fy B) es)
  have hsum : ∑ m : Fin n, (((farkasCoef (fun e => e.fx B) es m : Int) : ℝ) * (X m).1 +
      ((farkasCoef (fun e => e.fy B) es m : Int) : ℝ) * (X m).2) =
      (es.map fun e => ((e.fx B : Int) : ℝ) * ((X e.i).1 - (X e.j).1) +
        ((e.fy B : Int) : ℝ) * ((X e.i).2 - (X e.j).2)).sum := by
    rw [Finset.sum_add_distrib, sum_farkasCoef_mul (fun e => e.fx B) es (fun m => (X m).1),
      sum_farkasCoef_mul (fun e => e.fy B) es (fun m => (X m).2), ← List.sum_map_add]
  have hle : (es.map fun e => ((e.fx B : Int) : ℝ) * ((X e.i).1 - (X e.j).1) +
        ((e.fy B : Int) : ℝ) * ((X e.i).2 - (X e.j).2)).sum ≤
      (es.map fun e => ((e.rhs L U2 B : Int) : ℝ)).sum := by
    refine List.sum_le_sum fun e he => ?_
    have hij : e.i ≠ e.j := by simpa using hne e he
    exact e.valid hB (hlo e.i e.j hij) (hhi e.i e.j)
  have hrhs : (es.map fun e => ((e.rhs L U2 B : Int) : ℝ)).sum =
      ((farkasRhs L U2 B es : Int) : ℝ) := (cast_list_sum_map _ es).symm
  have hltR : ((farkasRhs L U2 B es : Int) : ℝ) <
      ((boxMin B (farkasCoef (fun e => e.fx B) es) (farkasCoef (fun e => e.fy B) es) : Int) : ℝ) := by
    exact_mod_cast hlt
  linarith

/-- Farkas leaf for an admissible normalized configuration (cutoff `L ≤ s`, `U2 = U²`). -/
theorem farkas_leaf {k : ℕ} {U L : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    {B : Fin (k + 2) → IntBox} {es : List (FarkasEntry (k + 2))}
    (hX : Admissible U s X) (hL : (L : ℝ) ≤ s) (hB : InBoxes B X)
    (hchk : farkasCheck L (U ^ 2) B es = true) : False :=
  farkas_sound hB (fun i j hij => hL.trans (hX.lower i j hij))
    (fun i j => by push_cast; exact hX.upper i j) hchk

end N101213Core
