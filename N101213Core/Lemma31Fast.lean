module

public import N101213Core.Lemma31

/-!
# `n = 10, 12, 13` core (M3a): a division-free form of the Lemma 3.1 check (audit 024, ADV-4)

Measured (audit 025, ADV-1): in the kernel `checkFast` costs the same as `check` (16.8 s vs
17.2 s on frame 0 of `n = 12`), because both are dominated by `ℚ` normalization. The form that
is cheaper is the integer one, `Frame31Z.check` of `Lemma31Int.lean` (about 3x); `checkFast` is
the bridge between `Frame31.check` and that integer form.

`Frame31.check` evaluates, per residual coordinate, `max(|t - hi / W|, |t - lo / W|)` where
`[lo, hi]` is the column interval; `maxAbsQ` mentions each of its two arguments up to three
times, and each argument contains a rational division by `W`.

`Frame31.checkFast` evaluates the same quantity scaled by `W`:

* `colBoundW c T = max(c.hi - T, T - c.lo)` with `T = t · W` — one comparison, no division, no
  absolute value; the column interval `c` is an argument that is computed once;
* `EWQ = ∑ colBoundW` over the moving coordinates, so `EWQ = W · E_v`;
* the direction test is `EWQ + R · (∑ q_e w_e) < W`.

Results:

* `Frame31.checkFast_eq_check` — on enclosures with `lo ≤ hi` the two checks are *equal* as
  Booleans (so `checkFast` accepts exactly the frames `check` accepts);
* `Frame31.checkFast_sound` — Lemma 3.1(a) with `checkFast` in place of `check` (the validity
  of the enclosure follows from `q* ∈ Q`).

The pure-integer form built on top of this is in `Lemma31Int.lean`.
-/

@[expose] public section

namespace N101213Core

variable {n : ℕ}

/-! ### Elementary facts -/

/-- `max a b` by a single comparison. -/
def maxQ2 (a b : ℚ) : ℚ := if a ≤ b then b else a

theorem maxQ2_eq (a b : ℚ) : maxQ2 a b = max a b := by
  unfold maxQ2
  split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (not_le.mp h).le).symm

theorem max_abs_abs_of_le {a b : ℚ} (h : a ≤ b) : max |a| |b| = max (-a) b := by
  apply le_antisymm
  · refine max_le (abs_le.mpr ⟨?_, ?_⟩) (abs_le.mpr ⟨?_, ?_⟩)
    · linarith [le_max_left (-a) b]
    · exact h.trans (le_max_right _ _)
    · linarith [le_max_left (-a) b]
    · exact le_max_right _ _
  · exact max_le ((neg_le_abs a).trans (le_max_left _ _)) ((le_abs_self b).trans (le_max_right _ _))

/-! ### Valid (nonempty) enclosures -/

/-- Both coordinate intervals of a rational box are nonempty (`lo ≤ hi`). -/
def QBoxValid (Q : QIv × QIv) : Prop := Q.1.lo ≤ Q.1.hi ∧ Q.2.lo ≤ Q.2.hi

instance (Q : QIv × QIv) : Decidable (QBoxValid Q) := by unfold QBoxValid; infer_instance

theorem QIv.Mem.lo_le_hi {I : QIv} {x : ℝ} (h : I.Mem x) : I.lo ≤ I.hi := by
  have h' : (I.lo : ℝ) ≤ (I.hi : ℝ) := h.1.trans h.2
  exact_mod_cast h'

theorem qBoxValid_of_inQBox {Q : QIv × QIv} {p : ℝ × ℝ} (h : InQBox Q p) : QBoxValid Q :=
  ⟨h.1.lo_le_hi, h.2.lo_le_hi⟩

theorem qcoord_valid {Q : QIv × QIv} (h : QBoxValid Q) (ax : Bool) :
    (qcoord Q ax).lo ≤ (qcoord Q ax).hi := by
  cases ax
  · simpa [qcoord] using h.1
  · simpa [qcoord] using h.2

theorem Edge.acoefIv_valid {Q : Fin n → QIv × QIv} (hQ : ∀ m, QBoxValid (Q m)) (e : Edge n)
    (ax : Bool) : (e.acoefIv Q ax).lo ≤ (e.acoefIv Q ax).hi := by
  have hi := qcoord_valid (hQ e.i) ax
  have hj := qcoord_valid (hQ e.j) ax
  unfold Edge.acoefIv
  rcases Bool.eq_false_or_eq_true e.diam with hdm | hdm
  · rw [hdm]
    simp only [ite_true]
    linarith
  · rw [hdm]
    simp only [Bool.false_eq_true, ite_false]
    linarith

theorem colIv_valid {Q : Fin n → QIv × QIv} (hQ : ∀ m, QBoxValid (Q m))
    (ews : List (Edge n × ℕ)) (m : Fin n) (ax : Bool) :
    (colIv Q ews m ax).lo ≤ (colIv Q ews m ax).hi := by
  unfold colIv
  refine List.sum_le_sum fun ew _ => ?_
  have hA := ew.1.acoefIv_valid hQ ax
  have hw : (0 : ℚ) ≤ (ew.2 : ℚ) := Nat.cast_nonneg _
  have h1 := mul_le_mul_of_nonneg_left hA hw
  split_ifs <;> linarith

/-! ### The scaled residual bound -/

/-- `W`-scaled outward bound of one residual coordinate: for the column interval `c = [lo, hi]`
and the scaled target `T = t · W`, `max(hi - T, T - lo) = W · max(|t - hi / W|, |t - lo / W|)`. -/
def colBoundW (c : QIv) (T : ℚ) : ℚ := maxQ2 (c.hi - T) (T - c.lo)

theorem resBound_eq_colBoundW {Q : Fin n → QIv × QIv} (hQ : ∀ m, QBoxValid (Q m))
    (ews : List (Edge n × ℕ)) {W : ℕ} (hW : 0 < W) (m : Fin n) (ax sg : Bool) (m' : Fin n)
    (ax' : Bool) :
    resBound Q ews W m ax sg m' ax' =
      colBoundW (colIv Q ews m' ax') (tgtQ m ax sg m' ax' * W) / W := by
  have hc := colIv_valid hQ ews m' ax'
  have hWQ : (0 : ℚ) < (W : ℚ) := by exact_mod_cast hW
  have hle : tgtQ m ax sg m' ax' - (colIv Q ews m' ax').hi / W ≤
      tgtQ m ax sg m' ax' - (colIv Q ews m' ax').lo / W :=
    sub_le_sub_left (div_le_div_of_nonneg_right hc hWQ.le) _
  have e1 : -(tgtQ m ax sg m' ax' - (colIv Q ews m' ax').hi / W) =
      ((colIv Q ews m' ax').hi - tgtQ m ax sg m' ax' * W) / W := by
    rw [sub_div, mul_div_assoc, div_self hWQ.ne', mul_one]; ring
  have e2 : tgtQ m ax sg m' ax' - (colIv Q ews m' ax').lo / W =
      (tgtQ m ax sg m' ax' * W - (colIv Q ews m' ax').lo) / W := by
    rw [sub_div, mul_div_assoc, div_self hWQ.ne', mul_one]
  unfold resBound colBoundW
  rw [maxAbsQ_eq, maxQ2_eq, max_abs_abs_of_le hle, e1, e2, max_div_div_right hWQ.le]

/-- `W · E_v`: the sum over all moving coordinates of `colBoundW`. -/
def EWQ (a b : Fin n) (Q : Fin n → QIv × QIv) (ews : List (Edge n × ℕ)) (W : ℕ) (m : Fin n)
    (ax sg : Bool) : ℚ :=
  ((List.finRange n).map fun m' => if m' = a ∨ m' = b then 0 else
    colBoundW (colIv Q ews m' false) (tgtQ m ax sg m' false * W) +
      colBoundW (colIv Q ews m' true) (tgtQ m ax sg m' true * W)).sum

theorem EvQ_eq_EWQ_div (a b : Fin n) {Q : Fin n → QIv × QIv} (hQ : ∀ m, QBoxValid (Q m))
    (ews : List (Edge n × ℕ)) {W : ℕ} (hW : 0 < W) (m : Fin n) (ax sg : Bool) :
    EvQ a b Q ews W m ax sg = EWQ a b Q ews W m ax sg / W := by
  unfold EvQ EWQ
  rw [div_eq_mul_inv, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun m' _ => ?_
  split_ifs
  · simp
  · rw [resBound_eq_colBoundW hQ ews hW, resBound_eq_colBoundW hQ ews hW]; ring

/-! ### The fast check -/

/-- The direction inequality in `W`-scaled form: `W · E_v + R_f · (∑ q_e w_{v,e}) < W`. -/
def Frame31.dirCheckFast (F : Frame31 n) (m : Fin n) (ax sg : Bool) : Bool :=
  decide (EWQ F.a F.b F.Q (F.edges.zip (F.wt m ax sg)) F.W m ax sg +
    F.R * ((qwSum F.a F.b (F.edges.zip (F.wt m ax sg)) : ℕ) : ℚ) < (F.W : ℚ))

/-- `Frame31.check` with every direction test in `W`-scaled form. -/
def Frame31.checkFast (F : Frame31 n) : Bool :=
  decide (0 < F.W) && decide (0 < F.R) && decide (F.R < 1) && (F.edges.any fun e => !e.diam) &&
    (List.finRange n).all fun m => decide (m = F.a) || decide (m = F.b) ||
      (F.dirCheckFast m false false && F.dirCheckFast m false true &&
        F.dirCheckFast m true false && F.dirCheckFast m true true)

theorem Frame31.dirCheckFast_eq (F : Frame31 n) (hQ : ∀ m, QBoxValid (F.Q m)) (hW : 0 < F.W)
    (m : Fin n) (ax sg : Bool) : F.dirCheckFast m ax sg = F.dirCheck m ax sg := by
  have hWQ : (0 : ℚ) < (F.W : ℚ) := by exact_mod_cast hW
  unfold Frame31.dirCheckFast Frame31.dirCheck
  rw [EvQ_eq_EWQ_div F.a F.b hQ _ hW]
  refine decide_eq_decide.mpr ?_
  generalize EWQ F.a F.b F.Q (F.edges.zip (F.wt m ax sg)) F.W m ax sg = E
  generalize ((qwSum F.a F.b (F.edges.zip (F.wt m ax sg)) : ℕ) : ℚ) = q
  rw [show E / (F.W : ℚ) + F.R * (q / (F.W : ℚ)) = (E + F.R * q) / (F.W : ℚ) by ring,
    div_lt_one hWQ]

/-- On valid enclosures (`lo ≤ hi`), `checkFast` and `check` are the same Boolean. -/
theorem Frame31.checkFast_eq_check (F : Frame31 n) (hQ : ∀ m, QBoxValid (F.Q m)) :
    F.checkFast = F.check := by
  unfold Frame31.checkFast Frame31.check
  by_cases hW : 0 < F.W
  · have h : ∀ m ax sg, F.dirCheckFast m ax sg = F.dirCheck m ax sg :=
      fun m ax sg => F.dirCheckFast_eq hQ hW m ax sg
    simp only [h]
  · simp [hW]

/-- **Lemma 3.1(a)** with the fast check: the statement of `Frame31.check_sound` with
`F.checkFast = true` as the certificate hypothesis. -/
theorem Frame31.checkFast_sound (F : Frame31 n) (hchk : F.checkFast = true)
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
    q = qs ∧ u = un :=
  F.check_sound
    ((F.checkFast_eq_check fun m => qBoxValid_of_inQBox (hQ m)).symm.trans hchk)
    hQ ha hb hclose hunit hdiam hu

/-- `check` from `checkFast` when the enclosure contains a real configuration. -/
theorem Frame31.check_of_checkFast (F : Frame31 n) (hchk : F.checkFast = true)
    {qs : Fin n → ℝ × ℝ} (hQ : ∀ m, InQBox (F.Q m) (qs m)) : F.check = true :=
  (F.checkFast_eq_check fun m => qBoxValid_of_inQBox (hQ m)).symm.trans hchk

end N101213Core
