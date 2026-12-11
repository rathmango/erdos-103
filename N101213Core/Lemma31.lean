module

public import N101213Core.Farkas
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.Field.Basic

/-!
# `n = 10, 12, 13` core (M2): Lemma 3.1, equality-forcing form

Generic formalization of paper Lemma `lemma31`(a) ("unit-scale interval-tolerant local
rigidity", Lock 4) together with the exact rational check of the reference verifier
(`gpu_certified/phase1/verify_exact_cert.py`, "Lock 4" block of `verify_header_and_frames`).

Parameters (all generic):

* `n` points, anchors `a b : Fin n`; the moving vertices are all `m ≠ a, b` (so `k = n - 2`);
* an active edge list `edges : List (Edge n)`; each edge has a kind (`diam = false`: unit edge,
  `diam = true`: non-anchor diameter edge);
* the curvature multiplier `Edge.qe a b e ∈ {8, 2, 0}`: `8` for a unit edge without anchor
  endpoint, `2` for a unit edge with an anchor endpoint, `0` for a diameter edge;
* for each of the `4k` signed coordinate directions `(m, ax, sg)` (moving vertex, axis, sign)
  a list of natural-number weights `w_{v,e}` aligned with `edges`, and a scale `W > 0`;
* rational interval enclosures `Q : Fin n → QIv × QIv` and a radius `R`.

Main results:

* `lemma31_real` — the real-number core: if for every direction the `ℓ¹` residual
  `‖v - W⁻¹ ∑ w_{v,e} A_e(q*)‖₁` plus `(R / W) ∑ q_e w_{v,e}` is `< 1`, then `q = q*`;
* `Frame31.check` — the decidable rational test `E_v + R · (∑ q_e w_{v,e}) / W < 1` for all `4k`
  directions, with `E_v` computed from the interval residual exactly as in the reference;
* `Frame31.check_sound` — **Lemma 3.1(a)**: if the check passes, any `q` with `q = q*` on the
  anchors, `‖q_i - q*_i‖∞ ≤ R` on the moving vertices, unit edges `≥ u ≥ u_n`, diameter edges
  `≤ 1`, and `q* ∈ Q`, satisfies `q = q*` **and** `u = u_n` (scale recovery).
-/

@[expose] public section

namespace N101213Core

open Finset

variable {n : ℕ}

/-! ### Edges, multipliers, coordinates -/

/-- Coordinate selector: `false ↦ x`, `true ↦ y`. -/
def coord (p : ℝ × ℝ) (ax : Bool) : ℝ := if ax then p.2 else p.1

/-- An active edge `(i, j)`; `diam = false` is a unit edge, `diam = true` a diameter edge. -/
structure Edge (n : ℕ) where
  i : Fin n
  j : Fin n
  diam : Bool
  deriving DecidableEq, Repr

/-- Sign factor of `A_e`: `A_e · δ = -2 (q*_i - q*_j) · (δ_i - δ_j)` on unit edges and
`+2 (q*_i - q*_j) · (δ_i - δ_j)` on diameter edges. -/
def Edge.sgn (e : Edge n) : ℝ := if e.diam then 2 else -2

/-- Curvature multiplier `q_e ∈ {8, 2, 0}` of the paper. -/
def Edge.qe (a b : Fin n) (e : Edge n) : ℕ :=
  if e.diam then 0 else if e.i = a ∨ e.i = b ∨ e.j = a ∨ e.j = b then 2 else 8

/-- Coefficient `±2 (q*_i - q*_j)_{ax}` of the edge functional `A_e(q*)`. -/
def Edge.acoef (qs : Fin n → ℝ × ℝ) (e : Edge n) (ax : Bool) : ℝ :=
  e.sgn * (coord (qs e.i) ax - coord (qs e.j) ax)

/-- `A_e(q*) · δ` for a perturbation `δ` given by its coordinates `d m ax`. -/
def Edge.dot (qs : Fin n → ℝ × ℝ) (d : Fin n → Bool → ℝ) (e : Edge n) : ℝ :=
  e.acoef qs false * (d e.i false - d e.j false) + e.acoef qs true * (d e.i true - d e.j true)

/-- The edge constraint used by Lemma 3.1: a unit edge of `q` is at least as long as in `q*`,
a diameter edge of `q` is at most as long as in `q*`. -/
def Edge.Ok (qs q : Fin n → ℝ × ℝ) (e : Edge n) : Prop :=
  if e.diam then distSq (q e.i) (q e.j) ≤ distSq (qs e.i) (qs e.j)
  else distSq (qs e.i) (qs e.j) ≤ distSq (q e.i) (q e.j)

theorem sq_le_sq_of_abs_le {x r : ℝ} (h : |x| ≤ r) : x ^ 2 ≤ r ^ 2 :=
  sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2

theorem sq_sub_le_of_abs_le {x y r : ℝ} (hx : |x| ≤ r) (hy : |y| ≤ r) :
    (x - y) ^ 2 ≤ 4 * r ^ 2 := by
  have h1 := abs_le.mp hx
  have h2 := abs_le.mp hy
  have h := sq_le_sq' (a := x - y) (b := 2 * r) (by linarith) (by linarith)
  nlinarith

/-- Per-edge second-order bound `A_e(q*) · δ ≤ q_e r²` (paper, proof of Lemma 3.1(a)). -/
theorem Edge.dot_le (a b : Fin n) {qs q : Fin n → ℝ × ℝ} {r : ℝ} (e : Edge n)
    (hda : q a = qs a) (hdb : q b = qs b)
    (hd : ∀ m ax, |coord (q m) ax - coord (qs m) ax| ≤ r) (hok : e.Ok qs q) :
    e.dot qs (fun m ax => coord (q m) ax - coord (qs m) ax) ≤ (e.qe a b : ℝ) * r ^ 2 := by
  have hix := hd e.i false
  have hiy := hd e.i true
  have hjx := hd e.j false
  have hjy := hd e.j true
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  simp only [coord, Bool.false_eq_true, ite_false, ite_true] at hix hiy hjx hjy
  have key : distSq (q e.i) (q e.j) = distSq (qs e.i) (qs e.j) +
      2 * (((qs e.i).1 - (qs e.j).1) * (((q e.i).1 - (qs e.i).1) - ((q e.j).1 - (qs e.j).1)) +
        ((qs e.i).2 - (qs e.j).2) * (((q e.i).2 - (qs e.i).2) - ((q e.j).2 - (qs e.j).2))) +
      ((((q e.i).1 - (qs e.i).1) - ((q e.j).1 - (qs e.j).1)) ^ 2 +
        (((q e.i).2 - (qs e.i).2) - ((q e.j).2 - (qs e.j).2)) ^ 2) := by
    unfold distSq; ring
  unfold Edge.Ok at hok
  unfold Edge.dot Edge.acoef Edge.sgn Edge.qe
  simp only [coord, Bool.false_eq_true, ite_false, ite_true]
  rcases Bool.eq_false_or_eq_true e.diam with hdm | hdm
  · rw [hdm] at hok ⊢
    simp only [ite_true] at hok ⊢
    push_cast
    nlinarith [sq_nonneg (((q e.i).1 - (qs e.i).1) - ((q e.j).1 - (qs e.j).1)),
      sq_nonneg (((q e.i).2 - (qs e.i).2) - ((q e.j).2 - (qs e.j).2))]
  · rw [hdm] at hok ⊢
    simp only [Bool.false_eq_true, ite_false] at hok ⊢
    have hsec : (-2 : ℝ) * ((qs e.i).1 - (qs e.j).1) *
          (((q e.i).1 - (qs e.i).1) - ((q e.j).1 - (qs e.j).1)) +
        (-2 : ℝ) * ((qs e.i).2 - (qs e.j).2) *
          (((q e.i).2 - (qs e.i).2) - ((q e.j).2 - (qs e.j).2)) ≤
        (((q e.i).1 - (qs e.i).1) - ((q e.j).1 - (qs e.j).1)) ^ 2 +
          (((q e.i).2 - (qs e.i).2) - ((q e.j).2 - (qs e.j).2)) ^ 2 := by
      linarith
    refine hsec.trans ?_
    by_cases hanc : e.i = a ∨ e.i = b ∨ e.j = a ∨ e.j = b
    · simp only [hanc, ↓reduceIte]
      push_cast
      have hzero : ∀ c : Fin n, c = a ∨ c = b → (q c).1 - (qs c).1 = 0 ∧ (q c).2 - (qs c).2 = 0 := by
        rintro c (rfl | rfl)
        · rw [hda]; exact ⟨sub_self _, sub_self _⟩
        · rw [hdb]; exact ⟨sub_self _, sub_self _⟩
      have hi2x := sq_le_sq_of_abs_le hix
      have hi2y := sq_le_sq_of_abs_le hiy
      have hj2x := sq_le_sq_of_abs_le hjx
      have hj2y := sq_le_sq_of_abs_le hjy
      rcases hanc with h | h | h | h
      · obtain ⟨h1, h2⟩ := hzero e.i (Or.inl h)
        rw [h1, h2]; nlinarith
      · obtain ⟨h1, h2⟩ := hzero e.i (Or.inr h)
        rw [h1, h2]; nlinarith
      · obtain ⟨h1, h2⟩ := hzero e.j (Or.inl h)
        rw [h1, h2]; nlinarith
      · obtain ⟨h1, h2⟩ := hzero e.j (Or.inr h)
        rw [h1, h2]; nlinarith
    · simp only [hanc, ↓reduceIte]
      push_cast
      have h1 := sq_sub_le_of_abs_le hix hjx
      have h2 := sq_sub_le_of_abs_le hiy hjy
      linarith

/-! ### The `ℓ¹` residual of a direction -/

/-- Column `(m, ax)` of `∑_e w_e A_e(q*)`: every weighted edge contributes `+w · acoef` at its
first endpoint and `-w · acoef` at its second endpoint. -/
def colSum (qs : Fin n → ℝ × ℝ) (ews : List (Edge n × ℕ)) (m : Fin n) (ax : Bool) : ℝ :=
  (ews.map fun ew => (if m = ew.1.i then (ew.2 : ℝ) * ew.1.acoef qs ax else 0) -
    (if m = ew.1.j then (ew.2 : ℝ) * ew.1.acoef qs ax else 0)).sum

/-- `∑_e q_e w_e`. -/
def qwSum (a b : Fin n) (ews : List (Edge n × ℕ)) : ℕ :=
  (ews.map fun ew => ew.2 * ew.1.qe a b).sum

/-- Component `(m', ax')` of the signed basis vector `v = ± e_{(m, ax)}`
(`sg = false ↦ +`, `sg = true ↦ -`). -/
def tgt (m : Fin n) (ax sg : Bool) (m' : Fin n) (ax' : Bool) : ℝ :=
  if m' = m then (if ax' = ax then (if sg then -1 else 1) else 0) else 0

/-- `ℓ¹` norm over the moving coordinates of the residual `v - W⁻¹ ∑_e w_e A_e(q*)`. -/
noncomputable def resL1 (a b : Fin n) (qs : Fin n → ℝ × ℝ) (ews : List (Edge n × ℕ)) (W : ℕ)
    (m : Fin n) (ax sg : Bool) : ℝ :=
  ∑ m' : Fin n, if m' = a ∨ m' = b then 0 else
    |tgt m ax sg m' false - colSum qs ews m' false / W| +
      |tgt m ax sg m' true - colSum qs ews m' true / W|

theorem sum_incidence_mul {α : Type*} (l : List α) (i j : α → Fin n) (f : α → ℝ)
    (x : Fin n → ℝ) :
    ∑ m : Fin n, (l.map fun e => (if m = i e then f e else 0) - (if m = j e then f e else 0)).sum
        * x m = (l.map fun e => f e * (x (i e) - x (j e))).sum := by
  induction l with
  | nil => simp
  | cons e l ih =>
    have hstep : ∀ m : Fin n,
        ((e :: l).map fun e => (if m = i e then f e else 0) - (if m = j e then f e else 0)).sum
          * x m =
        ((if m = i e then f e * x m else 0) - (if m = j e then f e * x m else 0)) +
          (l.map fun e => (if m = i e then f e else 0) - (if m = j e then f e else 0)).sum
            * x m := by
      intro m
      rw [List.map_cons, List.sum_cons]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl fun m _ => hstep m]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, ih, List.map_cons, List.sum_cons]
    ring

theorem cast_nat_list_sum_map {α : Type*} (f : α → ℕ) (l : List α) :
    (((l.map f).sum : ℕ) : ℝ) = (l.map fun x => ((f x : ℕ) : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, ih]

/-- Hölder step of Lemma 3.1(a) for one signed direction `v = ± e_{(m, ax)}`:
`v · δ ≤ r (‖v - W⁻¹ ∑ w_e A_e‖₁ + R W⁻¹ ∑ q_e w_e)`. -/
theorem dir_bound (a b : Fin n) {qs : Fin n → ℝ × ℝ} {d : Fin n → Bool → ℝ} {r R : ℝ} {W : ℕ}
    (hW : 0 < W) (hr : 0 ≤ r) (hrR : r ≤ R)
    (hda : ∀ ax, d a ax = 0) (hdb : ∀ ax, d b ax = 0) (hd : ∀ m ax, |d m ax| ≤ r)
    (ews : List (Edge n × ℕ))
    (hedge : ∀ ew ∈ ews, ew.1.dot qs d ≤ (ew.1.qe a b : ℝ) * r ^ 2)
    (m : Fin n) (ax sg : Bool) :
    (if sg then -1 else 1) * d m ax ≤
      r * (resL1 a b qs ews W m ax sg + R * (qwSum a b ews : ℝ) / W) := by
  have hWR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  -- Step 1: weighted second-order bound.
  have h1 : (ews.map fun ew => (ew.2 : ℝ) * ew.1.dot qs d).sum ≤ (qwSum a b ews : ℝ) * r ^ 2 := by
    have hle : (ews.map fun ew => (ew.2 : ℝ) * ew.1.dot qs d).sum ≤
        (ews.map fun ew => ((ew.2 * ew.1.qe a b : ℕ) : ℝ) * r ^ 2).sum := by
      refine List.sum_le_sum fun ew hew => ?_
      have h := mul_le_mul_of_nonneg_left (hedge ew hew) (Nat.cast_nonneg (α := ℝ) ew.2)
      push_cast
      linarith
    rw [List.sum_map_mul_right] at hle
    unfold qwSum
    rw [cast_nat_list_sum_map]
    exact hle
  -- Step 2: column form of the weighted sum.
  have h2 : (ews.map fun ew => (ew.2 : ℝ) * ew.1.dot qs d).sum =
      ∑ m' : Fin n, (colSum qs ews m' false * d m' false + colSum qs ews m' true * d m' true) := by
    rw [Finset.sum_add_distrib]
    unfold colSum
    rw [sum_incidence_mul ews (fun ew => ew.1.i) (fun ew => ew.1.j)
        (fun ew => (ew.2 : ℝ) * ew.1.acoef qs false) (fun m' => d m' false),
      sum_incidence_mul ews (fun ew => ew.1.i) (fun ew => ew.1.j)
        (fun ew => (ew.2 : ℝ) * ew.1.acoef qs true) (fun m' => d m' true), ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun ew _ => ?_)
    unfold Edge.dot
    ring
  -- Step 3: the direction itself.
  have hT : ∀ ax', ∑ m' : Fin n, tgt m ax sg m' ax' * d m' ax' =
      (if ax' = ax then (if sg then -1 else 1) else 0) * d m ax' := by
    intro ax'
    simp only [tgt, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h3 : (if sg then (-1 : ℝ) else 1) * d m ax =
      ∑ m' : Fin n, (tgt m ax sg m' false * d m' false + tgt m ax sg m' true * d m' true) := by
    rw [Finset.sum_add_distrib, hT false, hT true]
    cases ax <;> simp
  -- Step 4: Hölder on the residual.
  have h4 : (W : ℝ) * ((if sg then (-1 : ℝ) else 1) * d m ax) -
      (ews.map fun ew => (ew.2 : ℝ) * ew.1.dot qs d).sum ≤
      resL1 a b qs ews W m ax sg * ((W : ℝ) * r) := by
    rw [h2, h3, Finset.mul_sum, ← Finset.sum_sub_distrib]
    unfold resL1
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun m' _ => ?_
    by_cases hanc : m' = a ∨ m' = b
    · simp only [hanc, ↓reduceIte]
      have hz : ∀ ax', d m' ax' = 0 := by
        rcases hanc with rfl | rfl
        · exact hda
        · exact hdb
      rw [hz false, hz true]
      simp
    · simp only [hanc, ↓reduceIte]
      have hterm : ∀ (t c x : ℝ), |x| ≤ r → ((W : ℝ) * t - c) * x ≤ |t - c / W| * ((W : ℝ) * r) := by
        intro t c x hx
        have e1 : ((W : ℝ) * t - c) * x = (W : ℝ) * ((t - c / W) * x) := by
          field_simp
        rw [e1]
        have e2 : (t - c / W) * x ≤ |t - c / W| * r :=
          (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _))
        nlinarith
      have hA := hterm (tgt m ax sg m' false) (colSum qs ews m' false) (d m' false) (hd m' false)
      have hB := hterm (tgt m ax sg m' true) (colSum qs ews m' true) (d m' true) (hd m' true)
      linarith
  -- Step 5: combine and divide by `W`.
  have hqw : (0 : ℝ) ≤ (qwSum a b ews : ℝ) := Nat.cast_nonneg _
  have hr2 : r ^ 2 ≤ r * R := by nlinarith
  have hmul : (W : ℝ) * ((if sg then (-1 : ℝ) else 1) * d m ax) ≤
      (W : ℝ) * (r * (resL1 a b qs ews W m ax sg + R * (qwSum a b ews : ℝ) / W)) := by
    have e : (W : ℝ) * (r * (resL1 a b qs ews W m ax sg + R * (qwSum a b ews : ℝ) / W)) =
        resL1 a b qs ews W m ax sg * ((W : ℝ) * r) + (qwSum a b ews : ℝ) * (r * R) := by
      field_simp
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hr2 hqw]
  exact le_of_mul_le_mul_left hmul hWR

/-! ### Lemma 3.1, real-number core -/

/-- **Lemma 3.1(a), real core.** Let `q*` and `q` agree on the anchors, differ by at most `R`
in every coordinate of every moving vertex, and satisfy the edge constraints `Edge.Ok` on all
listed edges. If for every signed moving direction `(m, ax, sg)` the weights
`wt m ax sg` (aligned with `edges`, scale `W > 0`) satisfy
`‖v - W⁻¹ ∑ w_e A_e(q*)‖₁ + R W⁻¹ ∑ q_e w_e < 1`, then `q = q*`. -/
theorem lemma31_real (a b : Fin n) (edges : List (Edge n)) (wt : Fin n → Bool → Bool → List ℕ)
    {W : ℕ} (hW : 0 < W) {R : ℝ} (hR : 0 ≤ R) {qs q : Fin n → ℝ × ℝ}
    (ha : q a = qs a) (hb : q b = qs b)
    (hclose : ∀ m, m ≠ a → m ≠ b → |(q m).1 - (qs m).1| ≤ R ∧ |(q m).2 - (qs m).2| ≤ R)
    (hedge : ∀ e ∈ edges, e.Ok qs q)
    (hdir : ∀ m, m ≠ a → m ≠ b → ∀ ax sg,
      resL1 a b qs (edges.zip (wt m ax sg)) W m ax sg +
        R * (qwSum a b (edges.zip (wt m ax sg)) : ℝ) / W < 1) :
    q = qs := by
  classical
  set d : Fin n → Bool → ℝ := fun m ax => coord (q m) ax - coord (qs m) ax with hd_def
  have hda : ∀ ax, d a ax = 0 := fun ax => by simp [hd_def, ha]
  have hdb : ∀ ax, d b ax = 0 := fun ax => by simp [hd_def, hb]
  have hdR : ∀ m ax, |d m ax| ≤ R := by
    intro m ax
    by_cases hma : m = a
    · rw [hma, hda]; simpa using hR
    · by_cases hmb : m = b
      · rw [hmb, hdb]; simpa using hR
      · have h := hclose m hma hmb
        cases ax
        · simpa [hd_def, coord] using h.1
        · simpa [hd_def, coord] using h.2
  have hne : (Finset.univ : Finset (Fin n × Bool)).Nonempty := ⟨(a, false), Finset.mem_univ _⟩
  obtain ⟨⟨m0, ax0⟩, -, hmax⟩ := Finset.exists_mem_eq_sup' hne (fun p : Fin n × Bool => |d p.1 p.2|)
  set r : ℝ := Finset.univ.sup' hne (fun p : Fin n × Bool => |d p.1 p.2|) with hr_def
  have hdr : ∀ m ax, |d m ax| ≤ r := fun m ax =>
    Finset.le_sup' (fun p : Fin n × Bool => |d p.1 p.2|) (Finset.mem_univ (m, ax))
  have hr0 : 0 ≤ r := (abs_nonneg _).trans (hdr a false)
  have hrR : r ≤ R := by rw [hmax]; exact hdR m0 ax0
  have hr_zero : r = 0 := by
    by_cases hma : m0 = a
    · rw [hmax, hma, hda]; simp
    · by_cases hmb : m0 = b
      · rw [hmax, hmb, hdb]; simp
      · -- choose the sign realizing the absolute value
        obtain ⟨sg, hsg⟩ : ∃ sg : Bool, (if sg then (-1 : ℝ) else 1) * d m0 ax0 = r := by
          rcases abs_choice (d m0 ax0) with h | h
          · exact ⟨false, by rw [hmax, h]; simp⟩
          · exact ⟨true, by rw [hmax, h]; simp⟩
        have hbound := dir_bound a b hW hr0 hrR hda hdb hdr (edges.zip (wt m0 ax0 sg))
          (fun ew hew => (ew.1.dot_le a b ha hb hdr (hedge ew.1 (List.of_mem_zip hew).1)))
          m0 ax0 sg
        rw [hsg] at hbound
        have hc := hdir m0 hma hmb ax0 sg
        nlinarith
  funext m
  have hx := hdr m false
  have hy := hdr m true
  rw [hr_zero] at hx hy
  have hx0 : d m false = 0 := abs_eq_zero.mp (le_antisymm hx (abs_nonneg _))
  have hy0 : d m true = 0 := abs_eq_zero.mp (le_antisymm hy (abs_nonneg _))
  simp only [hd_def, coord, Bool.false_eq_true, ite_false, ite_true] at hx0 hy0
  exact Prod.ext (by linarith) (by linarith)

/-! ### Rational interval enclosures and the exact check -/

/-- A closed rational interval `[lo, hi]`. -/
structure QIv where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

/-- The real number `x` lies in the rational interval `I`. -/
def QIv.Mem (I : QIv) (x : ℝ) : Prop := (I.lo : ℝ) ≤ x ∧ x ≤ (I.hi : ℝ)

/-- The real point `p` lies in the rational box `Q`. -/
def InQBox (Q : QIv × QIv) (p : ℝ × ℝ) : Prop := Q.1.Mem p.1 ∧ Q.2.Mem p.2

/-- Coordinate selector on rational boxes. -/
def qcoord (Q : QIv × QIv) (ax : Bool) : QIv := if ax then Q.2 else Q.1

theorem qcoord_mem {Q : QIv × QIv} {p : ℝ × ℝ} (h : InQBox Q p) (ax : Bool) :
    (qcoord Q ax).Mem (coord p ax) := by
  cases ax
  · simpa [qcoord, coord] using h.1
  · simpa [qcoord, coord] using h.2

/-- Interval enclosure of `Edge.acoef`: `RatBox(∓2) * (Q_i - Q_j)` in the reference. -/
def Edge.acoefIv (Q : Fin n → QIv × QIv) (e : Edge n) (ax : Bool) : QIv :=
  if e.diam then
    ⟨2 * ((qcoord (Q e.i) ax).lo - (qcoord (Q e.j) ax).hi),
      2 * ((qcoord (Q e.i) ax).hi - (qcoord (Q e.j) ax).lo)⟩
  else
    ⟨-2 * ((qcoord (Q e.i) ax).hi - (qcoord (Q e.j) ax).lo),
      -2 * ((qcoord (Q e.i) ax).lo - (qcoord (Q e.j) ax).hi)⟩

theorem Edge.acoef_mem {Q : Fin n → QIv × QIv} {qs : Fin n → ℝ × ℝ} (hQ : ∀ m, InQBox (Q m) (qs m))
    (e : Edge n) (ax : Bool) : (e.acoefIv Q ax).Mem (e.acoef qs ax) := by
  have hi := qcoord_mem (hQ e.i) ax
  have hj := qcoord_mem (hQ e.j) ax
  unfold QIv.Mem at hi hj ⊢
  unfold Edge.acoefIv Edge.acoef Edge.sgn
  by_cases hdm : e.diam = true
  · simp only [hdm, ite_true]
    push_cast
    constructor <;> linarith [hi.1, hi.2, hj.1, hj.2]
  · simp only [hdm]
    push_cast
    constructor <;> linarith [hi.1, hi.2, hj.1, hj.2]

/-- Interval enclosure of the column sum `colSum` (reference: `lo_acc`, `hi_acc`). -/
def colIv (Q : Fin n → QIv × QIv) (ews : List (Edge n × ℕ)) (m : Fin n) (ax : Bool) : QIv :=
  ⟨(ews.map fun ew => (if m = ew.1.i then (ew.2 : ℚ) * (ew.1.acoefIv Q ax).lo else 0) -
      (if m = ew.1.j then (ew.2 : ℚ) * (ew.1.acoefIv Q ax).hi else 0)).sum,
    (ews.map fun ew => (if m = ew.1.i then (ew.2 : ℚ) * (ew.1.acoefIv Q ax).hi else 0) -
      (if m = ew.1.j then (ew.2 : ℚ) * (ew.1.acoefIv Q ax).lo else 0)).sum⟩

theorem cast_rat_list_sum_map {α : Type*} (f : α → ℚ) (l : List α) :
    (((l.map f).sum : ℚ) : ℝ) = (l.map fun x => ((f x : ℚ) : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Rat.cast_add, ih]

theorem colSum_mem {Q : Fin n → QIv × QIv} {qs : Fin n → ℝ × ℝ} (hQ : ∀ m, InQBox (Q m) (qs m))
    (ews : List (Edge n × ℕ)) (m : Fin n) (ax : Bool) :
    (colIv Q ews m ax).Mem (colSum qs ews m ax) := by
  unfold QIv.Mem colIv colSum
  simp only [cast_rat_list_sum_map]
  constructor
  · refine List.sum_le_sum fun ew _ => ?_
    have hA := ew.1.acoef_mem hQ ax
    have hw : (0 : ℝ) ≤ (ew.2 : ℝ) := Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hA.1 hw
    have h2 := mul_le_mul_of_nonneg_left hA.2 hw
    split_ifs <;> push_cast <;> linarith
  · refine List.sum_le_sum fun ew _ => ?_
    have hA := ew.1.acoef_mem hQ ax
    have hw : (0 : ℝ) ≤ (ew.2 : ℝ) := Nat.cast_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hA.1 hw
    have h2 := mul_le_mul_of_nonneg_left hA.2 hw
    split_ifs <;> push_cast <;> linarith

/-- `max(|lo|, |hi|)`, computed as `RatBox.max_abs` in the reference. -/
def maxAbsQ (lo hi : ℚ) : ℚ :=
  if (if lo < 0 then -lo else lo) < (if hi < 0 then -hi else hi) then (if hi < 0 then -hi else hi)
  else (if lo < 0 then -lo else lo)

theorem maxAbsQ_eq (lo hi : ℚ) : maxAbsQ lo hi = max |lo| |hi| := by
  have e : ∀ x : ℚ, (if x < 0 then -x else x) = |x| := by
    intro x
    split_ifs with h
    · exact (abs_of_neg h).symm
    · exact (abs_of_nonneg (not_lt.mp h)).symm
  unfold maxAbsQ
  rw [e lo, e hi]
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · exact (max_eq_left (not_lt.mp h)).symm

theorem abs_le_maxAbsQ {lo hi : ℚ} {x : ℝ} (h1 : (lo : ℝ) ≤ x) (h2 : x ≤ (hi : ℝ)) :
    |x| ≤ ((maxAbsQ lo hi : ℚ) : ℝ) := by
  rw [maxAbsQ_eq]
  push_cast
  exact abs_le_max_abs_abs h1 h2

/-- Rational version of `tgt`. -/
def tgtQ (m : Fin n) (ax sg : Bool) (m' : Fin n) (ax' : Bool) : ℚ :=
  if m' = m then (if ax' = ax then (if sg then -1 else 1) else 0) else 0

theorem tgtQ_cast (m : Fin n) (ax sg : Bool) (m' : Fin n) (ax' : Bool) :
    ((tgtQ m ax sg m' ax' : ℚ) : ℝ) = tgt m ax sg m' ax' := by
  unfold tgtQ tgt
  split_ifs <;> simp

/-- Outward bound `max(|r_lo|, |r_hi|)` of the residual component `(m', ax')`, where
`r = t - [c_lo, c_hi] / W`. -/
def resBound (Q : Fin n → QIv × QIv) (ews : List (Edge n × ℕ)) (W : ℕ) (m : Fin n)
    (ax sg : Bool) (m' : Fin n) (ax' : Bool) : ℚ :=
  maxAbsQ (tgtQ m ax sg m' ax' - (colIv Q ews m' ax').hi / W)
    (tgtQ m ax sg m' ax' - (colIv Q ews m' ax').lo / W)

/-- The rational bound `E_v` of the reference verifier: the sum over all moving coordinates of
`max(|r_{v,m,lo}|, |r_{v,m,hi}|)`. -/
def EvQ (a b : Fin n) (Q : Fin n → QIv × QIv) (ews : List (Edge n × ℕ)) (W : ℕ) (m : Fin n)
    (ax sg : Bool) : ℚ :=
  ((List.finRange n).map fun m' => if m' = a ∨ m' = b then 0 else
    resBound Q ews W m ax sg m' false + resBound Q ews W m ax sg m' true).sum

theorem resL1_le_EvQ (a b : Fin n) {Q : Fin n → QIv × QIv} {qs : Fin n → ℝ × ℝ}
    (hQ : ∀ m, InQBox (Q m) (qs m)) (ews : List (Edge n × ℕ)) {W : ℕ} (hW : 0 < W)
    (m : Fin n) (ax sg : Bool) :
    resL1 a b qs ews W m ax sg ≤ ((EvQ a b Q ews W m ax sg : ℚ) : ℝ) := by
  have hWR : (0 : ℝ) < (W : ℝ) := by exact_mod_cast hW
  unfold resL1 EvQ
  rw [cast_rat_list_sum_map, ← Fin.sum_univ_def]
  refine Finset.sum_le_sum fun m' _ => ?_
  have hcomp : ∀ ax', |tgt m ax sg m' ax' - colSum qs ews m' ax' / W| ≤
      ((resBound Q ews W m ax sg m' ax' : ℚ) : ℝ) := by
    intro ax'
    have hc := colSum_mem hQ ews m' ax'
    unfold resBound
    refine abs_le_maxAbsQ ?_ ?_
    · push_cast
      rw [tgtQ_cast]
      have := div_le_div_of_nonneg_right hc.2 hWR.le
      linarith
    · push_cast
      rw [tgtQ_cast]
      have := div_le_div_of_nonneg_right hc.1 hWR.le
      linarith
  split_ifs with hanc
  · simp
  · push_cast
    exact add_le_add (hcomp false) (hcomp true)

/-- The data of one Lemma 3.1 frame certificate. -/
structure Frame31 (n : ℕ) where
  /-- First anchor `a_f` (normalized to `(0, 0)`). -/
  a : Fin n
  /-- Second anchor `b_f` (normalized to `(1, 0)`). -/
  b : Fin n
  /-- Active edges `E_f` with their kinds. -/
  edges : List (Edge n)
  /-- Rational interval enclosures `Q_f*`. -/
  Q : Fin n → QIv × QIv
  /-- Radius `R_f`. -/
  R : ℚ
  /-- Weight scale `W_scale`. -/
  W : ℕ
  /-- Weights `w_{v,e}` of the signed direction `(m, ax, sg)`, aligned with `edges`. -/
  wt : Fin n → Bool → Bool → List ℕ

/-- The rational inequality `E_v + R_f · (∑ q_e w_{v,e}) / W_scale < 1` for one direction
(paper eq. (lock4-ineq)). -/
def Frame31.dirCheck (F : Frame31 n) (m : Fin n) (ax sg : Bool) : Bool :=
  decide (EvQ F.a F.b F.Q (F.edges.zip (F.wt m ax sg)) F.W m ax sg +
    F.R * (((qwSum F.a F.b (F.edges.zip (F.wt m ax sg)) : ℕ) : ℚ) / (F.W : ℚ)) < 1)

/-- The full Lemma 3.1 check: `W > 0`, `0 < R < 1`, at least one unit edge, and the rational
inequality for all four signed directions of every moving vertex (`4k` directions). -/
def Frame31.check (F : Frame31 n) : Bool :=
  decide (0 < F.W) && decide (0 < F.R) && decide (F.R < 1) && (F.edges.any fun e => !e.diam) &&
    (List.finRange n).all fun m => decide (m = F.a) || decide (m = F.b) ||
      (F.dirCheck m false false && F.dirCheck m false true &&
        F.dirCheck m true false && F.dirCheck m true true)

theorem Frame31.check_spec {F : Frame31 n} (h : F.check = true) :
    0 < F.W ∧ 0 < F.R ∧ F.R < 1 ∧ (∃ e ∈ F.edges, e.diam = false) ∧
      ∀ m, m ≠ F.a → m ≠ F.b → ∀ ax sg, F.dirCheck m ax sg = true := by
  unfold Frame31.check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.mem_finRange, Bool.or_eq_true, true_implies] at h
  obtain ⟨⟨⟨⟨hW, hR0⟩, hR1⟩, hex⟩, hall⟩ := h
  refine ⟨hW, hR0, hR1, hex, ?_⟩
  intro m hma hmb ax sg
  rcases hall m with (h | h) | h
  · exact absurd h hma
  · exact absurd h hmb
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    cases ax <;> cases sg <;> assumption

/-- **Lemma 3.1(a), equality-forcing form with scale recovery** (paper Lemma `lemma31`(a)).

Let the frame certificate `F` pass `Frame31.check`. Let `q* ∈ Q_f*` realize every listed unit
edge at squared length `u_n` and every listed diameter edge at squared length `1`. Then any
configuration `q` with `q = q*` on the two anchors, `‖q_i - q*_i‖∞ ≤ R_f` on every moving
vertex, `‖q_i - q_j‖² ≥ u ≥ u_n` on the unit edges and `‖q_i - q_j‖² ≤ 1` on the diameter
edges satisfies `q = q*` identically and `u = u_n`. -/
theorem Frame31.check_sound (F : Frame31 n) (hchk : F.check = true)
    {qs q : Fin n → ℝ × ℝ} {u un : ℝ}
    (hQ : ∀ m, InQBox (F.Q m) (qs m))
    (ha : q F.a = qs F.a) (hb : q F.b = qs F.b)
    (hclose : ∀ m, m ≠ F.a → m ≠ F.b →
      |(q m).1 - (qs m).1| ≤ (F.R : ℝ) ∧ |(q m).2 - (qs m).2| ≤ (F.R : ℝ))
    (hunit : ∀ e ∈ F.edges, e.diam = false →
      distSq (qs e.i) (qs e.j) = un ∧ u ≤ distSq (q e.i) (q e.j))
    (hdiam : ∀ e ∈ F.edges, e.diam = true →
      distSq (qs e.i) (qs e.j) = 1 ∧ distSq (q e.i) (q e.j) ≤ 1)
    (hu : un ≤ u) :
    q = qs ∧ u = un := by
  obtain ⟨hW, hR0, -, ⟨e0, he0, he0u⟩, hdirs⟩ := F.check_spec hchk
  have hR0R : (0 : ℝ) ≤ (F.R : ℝ) := by exact_mod_cast hR0.le
  have hedge : ∀ e ∈ F.edges, e.Ok qs q := by
    intro e he
    unfold Edge.Ok
    by_cases hdm : e.diam = true
    · simp only [hdm, ↓reduceIte]
      obtain ⟨h1, h2⟩ := hdiam e he hdm
      rw [h1]; exact h2
    · simp only [hdm]
      obtain ⟨h1, h2⟩ := hunit e he (by simpa using hdm)
      rw [h1]; exact hu.trans h2
  have hdir : ∀ m, m ≠ F.a → m ≠ F.b → ∀ ax sg,
      resL1 F.a F.b qs (F.edges.zip (F.wt m ax sg)) F.W m ax sg +
        (F.R : ℝ) * (qwSum F.a F.b (F.edges.zip (F.wt m ax sg)) : ℝ) / F.W < 1 := by
    intro m hma hmb ax sg
    have h := hdirs m hma hmb ax sg
    unfold Frame31.dirCheck at h
    rw [decide_eq_true_eq] at h
    have hcast : ((EvQ F.a F.b F.Q (F.edges.zip (F.wt m ax sg)) F.W m ax sg +
        F.R * (((qwSum F.a F.b (F.edges.zip (F.wt m ax sg)) : ℕ) : ℚ) / (F.W : ℚ)) : ℚ) : ℝ) <
        ((1 : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at hcast
    have hle := resL1_le_EvQ F.a F.b hQ (F.edges.zip (F.wt m ax sg)) hW m ax sg
    have hEq : (F.R : ℝ) * (qwSum F.a F.b (F.edges.zip (F.wt m ax sg)) : ℝ) / F.W =
        (F.R : ℝ) * ((qwSum F.a F.b (F.edges.zip (F.wt m ax sg)) : ℝ) / F.W) := by ring
    rw [hEq]
    linarith
  have hq : q = qs := lemma31_real F.a F.b F.edges F.wt hW hR0R ha hb hclose hedge hdir
  refine ⟨hq, ?_⟩
  obtain ⟨h1, h2⟩ := hunit e0 he0 he0u
  rw [hq, h1] at h2
  exact le_antisymm h2 hu

end N101213Core
