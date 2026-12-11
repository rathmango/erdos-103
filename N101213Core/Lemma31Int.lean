module

public import N101213Core.Lemma31Fast

/-!
# `n = 10, 12, 13` core (M3a): the Lemma 3.1 check in pure integer arithmetic (ADV-4)

Kernel evaluation of `Frame31.check` is dominated by `ℚ` arithmetic (every operation
normalizes with a gcd). When all enclosure endpoints share a common denominator `D` and
`R_f = Rn / Rd`, the whole test can be carried out on integer numerators:

* `Frame31Z` — frame certificate with integer enclosure numerators `Qz`, denominator `D`,
  radius `Rn / Rd`, and a weight table (`row 4 * m + 2 * ax + sg`);
* `Frame31Z.toFrame31` — the rational frame certificate it denotes;
* `colZ`, `colBoundZ`, `EZ` — integer column sums, `D · W`-scaled residual bounds and their sum:
  `EZ = D · W · E_v`;
* `Frame31Z.check` — the direction test `Rd · EZ + Rn · (∑ q_e w_e) · D < W · D · Rd`;
* `Frame31Z.check_eq` — for `0 < D`, `0 < Rd`: `Z.check = Z.toFrame31.checkFast` (an equality
  of Booleans, so nothing is gained or lost by the integer form);
* `Frame31Z.check_sound` — Lemma 3.1(a) for `Z.toFrame31` from `Z.check = true`;
* `Frame31Z.check_toFrame31` — `Z.toFrame31.check = true`, the hypothesis of
  `local_leaf_sound` / `boxClosed_local`.
-/

@[expose] public section

namespace N101213Core

variable {n : ℕ}

/-! ### Integer boxes with a common denominator -/

/-- The rational box with numerators `q = ((x_lo, x_hi), (y_lo, y_hi))` and denominator `D`. -/
def castBox (D : ℕ) (q : (Int × Int) × (Int × Int)) : QIv × QIv :=
  (⟨(q.1.1 : ℚ) / D, (q.1.2 : ℚ) / D⟩, ⟨(q.2.1 : ℚ) / D, (q.2.2 : ℚ) / D⟩)

/-- Coordinate selector on integer boxes. -/
def zcoord (q : (Int × Int) × (Int × Int)) (ax : Bool) : Int × Int := if ax then q.2 else q.1

theorem qcoord_castBox (D : ℕ) (q : (Int × Int) × (Int × Int)) (ax : Bool) :
    qcoord (castBox D q) ax = ⟨((zcoord q ax).1 : ℚ) / D, ((zcoord q ax).2 : ℚ) / D⟩ := by
  cases ax <;> rfl

/-- Integer numerators of `Edge.acoefIv`. -/
def Edge.acoefZ (qz : Fin n → (Int × Int) × (Int × Int)) (e : Edge n) (ax : Bool) : Int × Int :=
  if e.diam then
    (2 * ((zcoord (qz e.i) ax).1 - (zcoord (qz e.j) ax).2),
      2 * ((zcoord (qz e.i) ax).2 - (zcoord (qz e.j) ax).1))
  else
    (-2 * ((zcoord (qz e.i) ax).2 - (zcoord (qz e.j) ax).1),
      -2 * ((zcoord (qz e.i) ax).1 - (zcoord (qz e.j) ax).2))

theorem Edge.acoefIv_castBox (D : ℕ) (qz : Fin n → (Int × Int) × (Int × Int)) (e : Edge n)
    (ax : Bool) :
    e.acoefIv (fun m => castBox D (qz m)) ax =
      ⟨((e.acoefZ qz ax).1 : ℚ) / D, ((e.acoefZ qz ax).2 : ℚ) / D⟩ := by
  unfold Edge.acoefIv Edge.acoefZ
  simp only [qcoord_castBox]
  rcases Bool.eq_false_or_eq_true e.diam with h | h
  · rw [h]
    simp only [ite_true, QIv.mk.injEq]
    constructor <;> (push_cast; ring)
  · rw [h]
    simp only [Bool.false_eq_true, ite_false, QIv.mk.injEq]
    constructor <;> (push_cast; ring)

theorem cast_int_list_sum_map {α : Type*} (f : α → Int) (l : List α) :
    (((l.map f).sum : Int) : ℚ) = (l.map fun x => ((f x : Int) : ℚ)).sum := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Int.cast_add, ih]

/-- Integer numerators of the column interval `colIv`. -/
def colZ (qz : Fin n → (Int × Int) × (Int × Int)) (ews : List (Edge n × ℕ)) (m : Fin n)
    (ax : Bool) : Int × Int :=
  ((ews.map fun ew => (if m = ew.1.i then (ew.2 : Int) * (ew.1.acoefZ qz ax).1 else 0) -
      (if m = ew.1.j then (ew.2 : Int) * (ew.1.acoefZ qz ax).2 else 0)).sum,
    (ews.map fun ew => (if m = ew.1.i then (ew.2 : Int) * (ew.1.acoefZ qz ax).2 else 0) -
      (if m = ew.1.j then (ew.2 : Int) * (ew.1.acoefZ qz ax).1 else 0)).sum)

theorem colIv_castBox (D : ℕ) (qz : Fin n → (Int × Int) × (Int × Int))
    (ews : List (Edge n × ℕ)) (m : Fin n) (ax : Bool) :
    colIv (fun m => castBox D (qz m)) ews m ax =
      ⟨((colZ qz ews m ax).1 : ℚ) / D, ((colZ qz ews m ax).2 : ℚ) / D⟩ := by
  unfold colIv colZ
  rw [QIv.mk.injEq]
  constructor
  · rw [cast_int_list_sum_map, div_eq_mul_inv, ← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun ew _ => ?_
    rw [Edge.acoefIv_castBox]
    split_ifs <;> push_cast <;> ring
  · rw [cast_int_list_sum_map, div_eq_mul_inv, ← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun ew _ => ?_
    rw [Edge.acoefIv_castBox]
    split_ifs <;> push_cast <;> ring

/-! ### Scaled residual bounds on integers -/

/-- `max a b` by a single comparison. -/
def maxZ (a b : Int) : Int := if a ≤ b then b else a

theorem maxZ_eq (a b : Int) : maxZ a b = max a b := by
  unfold maxZ
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (not_le.mp h).le).symm

/-- Integer form of `colBoundW`: `max(hi - T, T - lo)` on numerators. -/
def colBoundZ (c : Int × Int) (T : Int) : Int := maxZ (c.2 - T) (T - c.1)

theorem colBoundW_cast (c : Int × Int) (T : Int) {D : ℕ} (hD : 0 < D) :
    colBoundW ⟨(c.1 : ℚ) / D, (c.2 : ℚ) / D⟩ ((T : ℚ) / D) = ((colBoundZ c T : Int) : ℚ) / D := by
  have hDQ : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hD
  unfold colBoundW colBoundZ
  rw [maxQ2_eq, maxZ_eq, Int.cast_max, ← max_div_div_right hDQ.le]
  push_cast
  rw [sub_div, sub_div]

/-- Integer version of `tgtQ`. -/
def tgtZ (m : Fin n) (ax sg : Bool) (m' : Fin n) (ax' : Bool) : Int :=
  if m' = m then (if ax' = ax then (if sg then -1 else 1) else 0) else 0

theorem tgtQ_eq_cast (m : Fin n) (ax sg : Bool) (m' : Fin n) (ax' : Bool) :
    tgtQ m ax sg m' ax' = ((tgtZ m ax sg m' ax' : Int) : ℚ) := by
  unfold tgtQ tgtZ
  split_ifs <;> simp

/-- `D · W · E_v` on integers; `WD` is the product `W · D`. -/
def EZ (a b : Fin n) (qz : Fin n → (Int × Int) × (Int × Int)) (ews : List (Edge n × ℕ))
    (WD : ℕ) (m : Fin n) (ax sg : Bool) : Int :=
  ((List.finRange n).map fun m' => if m' = a ∨ m' = b then 0 else
    colBoundZ (colZ qz ews m' false) (tgtZ m ax sg m' false * WD) +
      colBoundZ (colZ qz ews m' true) (tgtZ m ax sg m' true * WD)).sum

theorem EWQ_castBox (a b : Fin n) {D : ℕ} (hD : 0 < D) (qz : Fin n → (Int × Int) × (Int × Int))
    (ews : List (Edge n × ℕ)) (W : ℕ) (m : Fin n) (ax sg : Bool) :
    EWQ a b (fun m => castBox D (qz m)) ews W m ax sg =
      ((EZ a b qz ews (W * D) m ax sg : Int) : ℚ) / D := by
  have hDQ : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hT : ∀ m' ax', tgtQ m ax sg m' ax' * (W : ℚ) =
      (((tgtZ m ax sg m' ax' * ((W * D : ℕ) : Int) : Int) : ℚ)) / D := by
    intro m' ax'
    rw [tgtQ_eq_cast]
    push_cast
    field_simp
  unfold EWQ EZ
  rw [cast_int_list_sum_map, div_eq_mul_inv, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun m' _ => ?_
  split_ifs
  · simp
  · rw [colIv_castBox, colIv_castBox, hT, hT, colBoundW_cast _ _ hD, colBoundW_cast _ _ hD]
    push_cast
    ring

/-! ### Integer frame certificates -/

/-- A Lemma 3.1 frame certificate with integer enclosure numerators over a common denominator. -/
structure Frame31Z (n : ℕ) where
  /-- First anchor `a_f`. -/
  a : Fin n
  /-- Second anchor `b_f`. -/
  b : Fin n
  /-- Active edges `E_f` with their kinds. -/
  edges : List (Edge n)
  /-- Common denominator of all enclosure endpoints. -/
  D : ℕ
  /-- Enclosure numerators by vertex index: `((x_lo, x_hi), (y_lo, y_hi))`. -/
  Qz : List ((Int × Int) × (Int × Int))
  /-- Numerator of `R_f`. -/
  Rn : ℕ
  /-- Denominator of `R_f`. -/
  Rd : ℕ
  /-- Weight scale `W_scale`. -/
  W : ℕ
  /-- Weight table: row `4 * m + 2 * ax + sg` (`ax, sg ∈ {0, 1}`; `sg = 0` is the direction
  `+e`) holds the weights of the signed direction `(m, ax, sg)`, aligned with `edges`. -/
  wts : List (List ℕ)

/-- Enclosure numerators of vertex `m` (the point box at the origin if the table is short). -/
def Frame31Z.qz (Z : Frame31Z n) (m : Fin n) : (Int × Int) × (Int × Int) :=
  Z.Qz.getD m.val ((0, 0), (0, 0))

/-- Weight row of the signed direction `(m, ax, sg)` (empty if the table is short). -/
def Frame31Z.wt (Z : Frame31Z n) (m : Fin n) (ax sg : Bool) : List ℕ :=
  Z.wts.getD (4 * m.val + (if ax then 2 else 0) + (if sg then 1 else 0)) []

/-- The rational frame certificate denoted by `Z`. -/
def Frame31Z.toFrame31 (Z : Frame31Z n) : Frame31 n where
  a := Z.a
  b := Z.b
  edges := Z.edges
  Q := fun m => castBox Z.D (Z.qz m)
  R := (Z.Rn : ℚ) / Z.Rd
  W := Z.W
  wt := Z.wt

/-- The direction inequality on integers:
`Rd · EZ + Rn · (∑ q_e w_{v,e}) · D < W · D · Rd`. -/
def Frame31Z.dirCheck (Z : Frame31Z n) (m : Fin n) (ax sg : Bool) : Bool :=
  decide ((Z.Rd : Int) * EZ Z.a Z.b Z.qz (Z.edges.zip (Z.wt m ax sg)) (Z.W * Z.D) m ax sg +
    ((Z.Rn * qwSum Z.a Z.b (Z.edges.zip (Z.wt m ax sg)) * Z.D : ℕ) : Int) <
      ((Z.W * Z.D * Z.Rd : ℕ) : Int))

/-- The full Lemma 3.1 check on integers: `D > 0`, `Rd > 0`, `W > 0`, `0 < Rn < Rd`, at least
one unit edge, and the integer inequality for all `4k` signed directions. -/
def Frame31Z.check (Z : Frame31Z n) : Bool :=
  decide (0 < Z.D) && decide (0 < Z.Rd) &&
    (decide (0 < Z.W) && decide (0 < Z.Rn) && decide (Z.Rn < Z.Rd) &&
      (Z.edges.any fun e => !e.diam) &&
      (List.finRange n).all fun m => decide (m = Z.a) || decide (m = Z.b) ||
        (Z.dirCheck m false false && Z.dirCheck m false true &&
          Z.dirCheck m true false && Z.dirCheck m true true))

theorem Frame31Z.dirCheck_eq (Z : Frame31Z n) (hD : 0 < Z.D) (hRd : 0 < Z.Rd) (m : Fin n)
    (ax sg : Bool) : Z.toFrame31.dirCheckFast m ax sg = Z.dirCheck m ax sg := by
  have hDQ : (0 : ℚ) < (Z.D : ℚ) := by exact_mod_cast hD
  have hRQ : (0 : ℚ) < (Z.Rd : ℚ) := by exact_mod_cast hRd
  unfold Frame31.dirCheckFast Frame31Z.dirCheck
  refine decide_eq_decide.mpr ?_
  show EWQ Z.a Z.b (fun m => castBox Z.D (Z.qz m)) (Z.edges.zip (Z.wt m ax sg)) Z.W m ax sg +
      (Z.Rn : ℚ) / Z.Rd * ((qwSum Z.a Z.b (Z.edges.zip (Z.wt m ax sg)) : ℕ) : ℚ) < (Z.W : ℚ) ↔ _
  rw [EWQ_castBox Z.a Z.b hD, ← Int.cast_lt (R := ℚ)]
  generalize EZ Z.a Z.b Z.qz (Z.edges.zip (Z.wt m ax sg)) (Z.W * Z.D) m ax sg = E
  generalize qwSum Z.a Z.b (Z.edges.zip (Z.wt m ax sg)) = q
  push_cast
  rw [show (E : ℚ) / Z.D + (Z.Rn : ℚ) / Z.Rd * q =
      ((Z.Rd : ℚ) * E + Z.Rn * q * Z.D) / (Z.D * Z.Rd) by field_simp,
    div_lt_iff₀ (mul_pos hDQ hRQ)]
  constructor <;> intro h <;> linarith

/-- For positive denominators the integer check is the fast rational check of the denoted
frame certificate. -/
theorem Frame31Z.check_eq (Z : Frame31Z n) (hD : 0 < Z.D) (hRd : 0 < Z.Rd) :
    Z.check = Z.toFrame31.checkFast := by
  have hRQ : (0 : ℚ) < (Z.Rd : ℚ) := by exact_mod_cast hRd
  have hR0 : decide (0 < Z.toFrame31.R) = decide (0 < Z.Rn) := by
    refine decide_eq_decide.mpr ?_
    show 0 < (Z.Rn : ℚ) / Z.Rd ↔ _
    rw [div_pos_iff_of_pos_right hRQ, Nat.cast_pos]
  have hR1 : decide (Z.toFrame31.R < 1) = decide (Z.Rn < Z.Rd) := by
    refine decide_eq_decide.mpr ?_
    show (Z.Rn : ℚ) / Z.Rd < 1 ↔ _
    rw [div_lt_one hRQ, Nat.cast_lt]
  have hdir : ∀ m ax sg, Z.toFrame31.dirCheckFast m ax sg = Z.dirCheck m ax sg :=
    fun m ax sg => Z.dirCheck_eq hD hRd m ax sg
  unfold Frame31Z.check Frame31.checkFast
  simp only [hD, hRd, decide_true, Bool.true_and, hR0, hR1, hdir]
  rfl

theorem Frame31Z.pos_of_check {Z : Frame31Z n} (h : Z.check = true) : 0 < Z.D ∧ 0 < Z.Rd := by
  unfold Frame31Z.check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2⟩

theorem Frame31Z.checkFast_of_check {Z : Frame31Z n} (h : Z.check = true) :
    Z.toFrame31.checkFast = true := by
  obtain ⟨hD, hRd⟩ := Z.pos_of_check h
  rw [← Z.check_eq hD hRd]; exact h

/-- `Frame31.check` of the denoted frame certificate, given a real configuration inside the
enclosure (the form needed by `local_leaf_sound` and `boxClosed_local`). -/
theorem Frame31Z.check_toFrame31 {Z : Frame31Z n} (h : Z.check = true) {qs : Fin n → ℝ × ℝ}
    (hQ : ∀ m, InQBox (Z.toFrame31.Q m) (qs m)) : Z.toFrame31.check = true :=
  Z.toFrame31.check_of_checkFast (Z.checkFast_of_check h) hQ

/-- **Lemma 3.1(a)** from the integer check. -/
theorem Frame31Z.check_sound (Z : Frame31Z n) (hchk : Z.check = true)
    {qs q : Fin n → ℝ × ℝ} {u un : ℝ}
    (hQ : ∀ m, InQBox (Z.toFrame31.Q m) (qs m))
    (ha : q Z.a = qs Z.a) (hb : q Z.b = qs Z.b)
    (hclose : ∀ m, m ≠ Z.a → m ≠ Z.b →
      |(q m).1 - (qs m).1| ≤ (Z.toFrame31.R : ℝ) ∧ |(q m).2 - (qs m).2| ≤ (Z.toFrame31.R : ℝ))
    (hunit : ∀ e ∈ Z.edges, e.diam = false →
      distSq (qs e.i) (qs e.j) = un ∧ u ≤ distSq (q e.i) (q e.j))
    (hdiam : ∀ e ∈ Z.edges, e.diam = true →
      distSq (qs e.i) (qs e.j) = 1 ∧ distSq (q e.i) (q e.j) ≤ 1)
    (hu : un ≤ u) :
    q = qs ∧ u = un :=
  Z.toFrame31.checkFast_sound (Z.checkFast_of_check hchk) hQ ha hb hclose hunit hdiam hu

/-- Replace the weight at position `idx` of table row `row` by `v` (tamper tests). -/
def Frame31Z.setWeight (Z : Frame31Z n) (row idx v : ℕ) : Frame31Z n :=
  { Z with wts := Z.wts.set row ((Z.wts.getD row []).set idx v) }

end N101213Core
