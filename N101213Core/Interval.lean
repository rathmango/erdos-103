module

public import N101213Core.Basic

/-!
# `n = 10, 12, 13` core (M2): interval leaves and FBBT narrowing

Real-number soundness of the exact integer interval machinery of the reference verifier
(`gpu_certified/phase1/verify_exact_cert.py`, `propagate_5sweep_flat` and
`sweep_row_2sweep_flat`; paper Lemma `v4-roots` (proof, second paragraph) and
Proposition `interval-farkas`(a)):

* `gap1`, `reach1`, `gapSq`, `reachSq` — the integer `gap`/`reach` of two boxes, with
  `gapSq_le_distSq` and `distSq_le_reachSq`;
* `interval_leaf_gap`, `interval_leaf_reach`, `interval_leaf_empty_x/y`,
  `interval_leaf_reach1_x/y` — the interval leaf `0`;
* `narrow_upper_1d`, `narrow_lower_hi_1d`, `narrow_lower_lo_1d` — the two narrowing rules in
  *witness form*: the certificate (or the VM) supplies an integer `up` with `rem ≤ up * up`
  (so `|Δ| ≤ up`) or an integer `lk` with `lk * lk ≤ z` (so `|Δ| ≥ lk`); only integer products
  and comparisons are checked, no square root is computed;
* `narrow1`, `narrow1_sound` — the composite witnessed one-axis narrowing;
* `fbbt_*` — the box-level corollaries for both axes;
* `inBox_split_x`, `inBox_split_y` — closed binary splits.

Everything is generic in the number of points and uses signed integer endpoints.
-/

@[expose] public section

namespace N101213Core

/-! ### One-dimensional gap and reach -/

/-- Gap between the integer intervals `[a0, a1]` and `[b0, b1]`:
`max(0, a0 - b1, b0 - a1)`. -/
def gap1 (a0 a1 b0 b1 : Int) : Int := max 0 (max (a0 - b1) (b0 - a1))

/-- Reach between the integer intervals `[a0, a1]` and `[b0, b1]`:
`max(a1 - b0, b1 - a0)`. -/
def reach1 (a0 a1 b0 b1 : Int) : Int := max (a1 - b0) (b1 - a0)

theorem gap1_nonneg (a0 a1 b0 b1 : Int) : 0 ≤ gap1 a0 a1 b0 b1 := le_max_left _ _

theorem gap1_le_abs_sub {a0 a1 b0 b1 : Int} {x y : ℝ}
    (hx : (a0 : ℝ) ≤ x ∧ x ≤ (a1 : ℝ)) (hy : (b0 : ℝ) ≤ y ∧ y ≤ (b1 : ℝ)) :
    ((gap1 a0 a1 b0 b1 : Int) : ℝ) ≤ |x - y| := by
  unfold gap1
  push_cast
  refine max_le (abs_nonneg _) (max_le ?_ ?_)
  · exact le_trans (by linarith [hx.1, hy.2]) (le_abs_self _)
  · exact le_trans (by linarith [hx.2, hy.1]) (neg_le_abs _)

theorem abs_sub_le_reach1 {a0 a1 b0 b1 : Int} {x y : ℝ}
    (hx : (a0 : ℝ) ≤ x ∧ x ≤ (a1 : ℝ)) (hy : (b0 : ℝ) ≤ y ∧ y ≤ (b1 : ℝ)) :
    |x - y| ≤ ((reach1 a0 a1 b0 b1 : Int) : ℝ) := by
  unfold reach1
  push_cast
  rw [abs_le]
  constructor
  · have h : y - x ≤ max ((a1 : ℝ) - b0) ((b1 : ℝ) - a0) :=
      le_trans (by linarith [hx.1, hy.2]) (le_max_right _ _)
    linarith
  · exact le_trans (by linarith [hx.2, hy.1]) (le_max_left _ _)

theorem gap1_sq_le {a0 a1 b0 b1 : Int} {x y : ℝ}
    (hx : (a0 : ℝ) ≤ x ∧ x ≤ (a1 : ℝ)) (hy : (b0 : ℝ) ≤ y ∧ y ≤ (b1 : ℝ)) :
    ((gap1 a0 a1 b0 b1 : Int) : ℝ) ^ 2 ≤ (x - y) ^ 2 := by
  have h := gap1_le_abs_sub hx hy
  have h0 : (0 : ℝ) ≤ ((gap1 a0 a1 b0 b1 : Int) : ℝ) := by exact_mod_cast gap1_nonneg a0 a1 b0 b1
  calc ((gap1 a0 a1 b0 b1 : Int) : ℝ) ^ 2 ≤ |x - y| ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = (x - y) ^ 2 := sq_abs _

theorem sq_le_reach1_sq {a0 a1 b0 b1 : Int} {x y : ℝ}
    (hx : (a0 : ℝ) ≤ x ∧ x ≤ (a1 : ℝ)) (hy : (b0 : ℝ) ≤ y ∧ y ≤ (b1 : ℝ)) :
    (x - y) ^ 2 ≤ ((reach1 a0 a1 b0 b1 : Int) : ℝ) ^ 2 := by
  have h := abs_sub_le_reach1 hx hy
  calc (x - y) ^ 2 = |x - y| ^ 2 := (sq_abs _).symm
    _ ≤ ((reach1 a0 a1 b0 b1 : Int) : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2

/-- If both intervals contain a real point then the reach is nonnegative. -/
theorem reach1_nonneg_of_mem {a0 a1 b0 b1 : Int} {x y : ℝ}
    (hx : (a0 : ℝ) ≤ x ∧ x ≤ (a1 : ℝ)) (hy : (b0 : ℝ) ≤ y ∧ y ≤ (b1 : ℝ)) :
    0 ≤ reach1 a0 a1 b0 b1 := by
  have h := (abs_nonneg (x - y)).trans (abs_sub_le_reach1 hx hy)
  exact_mod_cast h

/-! ### Box gap and reach -/

/-- Squared gap `gap(P, Q)²` of two integer boxes. -/
def gapSq (P Q : IntBox) : Int :=
  gap1 P.xLo P.xHi Q.xLo Q.xHi ^ 2 + gap1 P.yLo P.yHi Q.yLo Q.yHi ^ 2

/-- Squared reach `reach(P, Q)²` of two integer boxes. -/
def reachSq (P Q : IntBox) : Int :=
  reach1 P.xLo P.xHi Q.xLo Q.xHi ^ 2 + reach1 P.yLo P.yHi Q.yLo Q.yHi ^ 2

theorem gapSq_le_distSq {P Q : IntBox} {p q : ℝ × ℝ} (hp : InBox P p) (hq : InBox Q q) :
    ((gapSq P Q : Int) : ℝ) ≤ distSq p q := by
  unfold gapSq distSq
  push_cast
  exact add_le_add (gap1_sq_le ⟨hp.1, hp.2.1⟩ ⟨hq.1, hq.2.1⟩)
    (gap1_sq_le ⟨hp.2.2.1, hp.2.2.2⟩ ⟨hq.2.2.1, hq.2.2.2⟩)

theorem distSq_le_reachSq {P Q : IntBox} {p q : ℝ × ℝ} (hp : InBox P p) (hq : InBox Q q) :
    distSq p q ≤ ((reachSq P Q : Int) : ℝ) := by
  unfold reachSq distSq
  push_cast
  exact add_le_add (sq_le_reach1_sq ⟨hp.1, hp.2.1⟩ ⟨hq.1, hq.2.1⟩)
    (sq_le_reach1_sq ⟨hp.2.2.1, hp.2.2.2⟩ ⟨hq.2.2.1, hq.2.2.2⟩)

/-! ### Interval leaf `0` (Proposition `interval-farkas`(a)) -/

/-- Interval leaf, gap form: `gap(B_i, B_j)² > U²` excludes every admissible point. -/
theorem interval_leaf_gap {k : ℕ} {U : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    {B : Fin (k + 2) → IntBox} (hX : Admissible U s X) (hB : InBoxes B X) (i j : Fin (k + 2))
    (h : U ^ 2 < gapSq (B i) (B j)) : False := by
  have h1 := gapSq_le_distSq (hB i) (hB j)
  have h2 := hX.upper i j
  have h3 : ((U ^ 2 : Int) : ℝ) < ((gapSq (B i) (B j) : Int) : ℝ) := by exact_mod_cast h
  push_cast at h3
  linarith

/-- Interval leaf, reach form: `reach(B_i, B_j)² < L` excludes every admissible point
(for any integer cutoff `L ≤ s`). -/
theorem interval_leaf_reach {k : ℕ} {U L : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    {B : Fin (k + 2) → IntBox} (hX : Admissible U s X) (hL : (L : ℝ) ≤ s) (hB : InBoxes B X)
    (i j : Fin (k + 2)) (hij : i ≠ j) (h : reachSq (B i) (B j) < L) : False := by
  have h1 := distSq_le_reachSq (hB i) (hB j)
  have h2 := hX.lower i j hij
  have h3 : ((reachSq (B i) (B j) : Int) : ℝ) < (L : ℝ) := by exact_mod_cast h
  linarith

/-- Interval leaf, empty `x`-interval. -/
theorem interval_leaf_empty_x {n : ℕ} {X : Fin n → ℝ × ℝ} {B : Fin n → IntBox}
    (hB : InBoxes B X) (i : Fin n) (h : (B i).xHi < (B i).xLo) : False := by
  have h1 := (hB i).1.trans (hB i).2.1
  have h2 : (((B i).xHi : Int) : ℝ) < (((B i).xLo : Int) : ℝ) := by exact_mod_cast h
  linarith

/-- Interval leaf, empty `y`-interval. -/
theorem interval_leaf_empty_y {n : ℕ} {X : Fin n → ℝ × ℝ} {B : Fin n → IntBox}
    (hB : InBoxes B X) (i : Fin n) (h : (B i).yHi < (B i).yLo) : False := by
  have h1 := (hB i).2.2.1.trans (hB i).2.2.2
  have h2 : (((B i).yHi : Int) : ℝ) < (((B i).yLo : Int) : ℝ) := by exact_mod_cast h
  linarith

/-- Interval leaf, negative `x`-reach (reference: `fx_v < 0`, `max_o < 0`). -/
theorem interval_leaf_reach1_x {n : ℕ} {X : Fin n → ℝ × ℝ} {B : Fin n → IntBox}
    (hB : InBoxes B X) (i j : Fin n)
    (h : reach1 (B i).xLo (B i).xHi (B j).xLo (B j).xHi < 0) : False :=
  absurd (reach1_nonneg_of_mem ⟨(hB i).1, (hB i).2.1⟩ ⟨(hB j).1, (hB j).2.1⟩) (not_le.mpr h)

/-- Interval leaf, negative `y`-reach. -/
theorem interval_leaf_reach1_y {n : ℕ} {X : Fin n → ℝ × ℝ} {B : Fin n → IntBox}
    (hB : InBoxes B X) (i j : Fin n)
    (h : reach1 (B i).yLo (B i).yHi (B j).yLo (B j).yHi < 0) : False :=
  absurd (reach1_nonneg_of_mem ⟨(hB i).2.2.1, (hB i).2.2.2⟩ ⟨(hB j).2.2.1, (hB j).2.2.2⟩)
    (not_le.mpr h)

/-! ### Witness-form narrowing, one axis

Throughout, `x` and `y` are the same coordinate of the two points, `o` is the difference of
their *other* coordinate, `g`/`f` are the integer gap/reach of the other axis, `U2` is the
upper pair bound and `L` the lower pair bound. -/

/-- **Upper narrowing** ("if `up * up ≥ rem` then `|Δ| ≤ up`"): with
`rem = U2 - g²` and a witness `0 ≤ up`, `rem ≤ up * up`, every admissible pair has
`y - up ≤ x ≤ y + up`; in particular `b0 - up ≤ x ≤ b1 + up`. -/
theorem narrow_upper_1d {x y o : ℝ} {b0 b1 U2 g up : Int}
    (hy : (b0 : ℝ) ≤ y ∧ y ≤ (b1 : ℝ)) (hd : (x - y) ^ 2 + o ^ 2 ≤ (U2 : ℝ))
    (hg : (g : ℝ) ^ 2 ≤ o ^ 2) (hup0 : 0 ≤ up) (hup : U2 - g * g ≤ up * up) :
    (b0 : ℝ) - (up : ℝ) ≤ x ∧ x ≤ (b1 : ℝ) + (up : ℝ) := by
  have hupR : ((U2 : ℝ) - (g : ℝ) * (g : ℝ)) ≤ (up : ℝ) * (up : ℝ) := by exact_mod_cast hup
  have hup0R : (0 : ℝ) ≤ (up : ℝ) := by exact_mod_cast hup0
  have hsq : (x - y) ^ 2 ≤ (up : ℝ) ^ 2 := by nlinarith
  have habs := abs_le_of_sq_le_sq' hsq hup0R
  constructor <;> linarith [habs.1, habs.2, hy.1, hy.2]

/-- **Lower trimming, upper end** ("if `lk * lk ≤ z` then `|Δ| ≥ lk`"): with
`z = L - f²` and a witness `lk * lk ≤ z`, if `a1 - b0 < lk` (so `x - y ≥ lk` is impossible)
then `x ≤ y - lk`; in particular `x ≤ b1 - lk`. -/
theorem narrow_lower_hi_1d {x y o : ℝ} {a1 b0 b1 L f lk : Int}
    (hx : x ≤ (a1 : ℝ)) (hy : (b0 : ℝ) ≤ y ∧ y ≤ (b1 : ℝ))
    (hd : (L : ℝ) ≤ (x - y) ^ 2 + o ^ 2) (hf : o ^ 2 ≤ (f : ℝ) ^ 2)
    (hlk : lk * lk ≤ L - f * f) (hbc : a1 - b0 < lk) :
    x ≤ (b1 : ℝ) - (lk : ℝ) := by
  have hlkR : (lk : ℝ) * (lk : ℝ) ≤ (L : ℝ) - (f : ℝ) * (f : ℝ) := by exact_mod_cast hlk
  have hbcR : (a1 : ℝ) - (b0 : ℝ) < (lk : ℝ) := by exact_mod_cast hbc
  have hsq : (lk : ℝ) ^ 2 ≤ (x - y) ^ 2 := by nlinarith
  have habs : |(lk : ℝ)| ≤ |x - y| := sq_le_sq.mp hsq
  have h1 : x - y < (lk : ℝ) := by linarith [hy.1]
  have h2 : (lk : ℝ) ≤ |x - y| := (le_abs_self _).trans habs
  have h3 : |x - y| = -(x - y) := by
    rcases abs_choice (x - y) with h | h
    · linarith
    · exact h
  linarith [hy.2]

/-- **Lower trimming, lower end**: with `z = L - f²` and a witness `lk * lk ≤ z`, if
`b1 - a0 < lk` (so `y - x ≥ lk` is impossible) then `y + lk ≤ x`; in particular
`b0 + lk ≤ x`. -/
theorem narrow_lower_lo_1d {x y o : ℝ} {a0 b0 b1 L f lk : Int}
    (hx : (a0 : ℝ) ≤ x) (hy : (b0 : ℝ) ≤ y ∧ y ≤ (b1 : ℝ))
    (hd : (L : ℝ) ≤ (x - y) ^ 2 + o ^ 2) (hf : o ^ 2 ≤ (f : ℝ) ^ 2)
    (hlk : lk * lk ≤ L - f * f) (hda : b1 - a0 < lk) :
    (b0 : ℝ) + (lk : ℝ) ≤ x := by
  have hlkR : (lk : ℝ) * (lk : ℝ) ≤ (L : ℝ) - (f : ℝ) * (f : ℝ) := by exact_mod_cast hlk
  have hdaR : (b1 : ℝ) - (a0 : ℝ) < (lk : ℝ) := by exact_mod_cast hda
  have hsq : (lk : ℝ) ^ 2 ≤ (x - y) ^ 2 := by nlinarith
  have habs : |(lk : ℝ)| ≤ |x - y| := sq_le_sq.mp hsq
  have h1 : y - x < (lk : ℝ) := by linarith [hy.2]
  have h2 : (lk : ℝ) ≤ |x - y| := (le_abs_self _).trans habs
  have h3 : |x - y| = x - y := by
    rcases abs_choice (x - y) with h | h
    · exact h
    · linarith
  linarith [hy.1]

/-- Upper rule of `narrow1`: `some u` gives `[max p0 (q0 - u), min p1 (q1 + u)]`. -/
def narrowUp (p0 p1 q0 q1 : Int) : Option Int → Int × Int
  | none => (p0, p1)
  | some u => (max p0 (q0 - u), min p1 (q1 + u))

/-- Lower rule of `narrow1`, applied to the interval `ab` produced by the upper rule and guarded
by the original endpoints `p0`, `p1`. -/
def narrowLk (p0 p1 q0 q1 : Int) (ab : Int × Int) : Option Int → Int × Int
  | none => ab
  | some l =>
    (if q1 - p0 < l then max ab.1 (q0 + l) else ab.1,
     if p1 - q0 < l then min ab.2 (q1 - l) else ab.2)

/-- Witnessed one-axis narrowing of `[p0, p1]` against `[q0, q1]`, in the order used by the
reference verifier (`narrow(px, qx, ny, fy)` in `propagate_5sweep_flat`):

* `up = some u` applies the upper rule: `[max p0 (q0 - u), min p1 (q1 + u)]`;
* `lk = some l` then applies the one-sided lower trims, guarded by the *original* endpoints:
  `p1 - q0 < l` lowers the upper end to `q1 - l`, `q1 - p0 < l` raises the lower end to
  `q0 + l`.

`none` skips the corresponding rule (the reference skips it when its guard fails). -/
def narrow1 (p0 p1 q0 q1 : Int) (up lk : Option Int) : Int × Int :=
  narrowLk p0 p1 q0 q1 (narrowUp p0 p1 q0 q1 up) lk

/-- Soundness of `narrow1`: if the witnesses satisfy `0 ≤ u`, `U2 - g * g ≤ u * u` and
`l * l ≤ L - f * f`, every real pair `(x, y) ∈ [p0, p1] × [q0, q1]` whose points satisfy the
pair bounds keeps `x` inside the narrowed interval. -/
theorem narrow1_sound {x y o : ℝ} {p0 p1 q0 q1 L U2 g f : Int} {up lk : Option Int}
    (hx : (p0 : ℝ) ≤ x ∧ x ≤ (p1 : ℝ)) (hy : (q0 : ℝ) ≤ y ∧ y ≤ (q1 : ℝ))
    (hlo : (L : ℝ) ≤ (x - y) ^ 2 + o ^ 2) (hhi : (x - y) ^ 2 + o ^ 2 ≤ (U2 : ℝ))
    (hg : (g : ℝ) ^ 2 ≤ o ^ 2) (hf : o ^ 2 ≤ (f : ℝ) ^ 2)
    (hup : ∀ u, up = some u → 0 ≤ u ∧ U2 - g * g ≤ u * u)
    (hlk : ∀ l, lk = some l → l * l ≤ L - f * f) :
    (((narrow1 p0 p1 q0 q1 up lk).1 : Int) : ℝ) ≤ x ∧
      x ≤ (((narrow1 p0 p1 q0 q1 up lk).2 : Int) : ℝ) := by
  have hab : (((narrowUp p0 p1 q0 q1 up).1 : Int) : ℝ) ≤ x ∧
      x ≤ (((narrowUp p0 p1 q0 q1 up).2 : Int) : ℝ) := by
    cases up with
    | none => exact hx
    | some u =>
      have h := narrow_upper_1d hy hhi hg (hup u rfl).1 (hup u rfl).2
      simp only [narrowUp]
      push_cast
      exact ⟨max_le hx.1 h.1, le_min hx.2 h.2⟩
  unfold narrow1
  cases lk with
  | none => exact hab
  | some l =>
    have hl := hlk l rfl
    simp only [narrowLk]
    constructor
    · split_ifs with hc
      · have h := narrow_lower_lo_1d hx.1 hy hlo hf hl hc
        push_cast
        exact max_le hab.1 h
      · exact hab.1
    · split_ifs with hc
      · have h := narrow_lower_hi_1d hx.2 hy hlo hf hl hc
        push_cast
        exact le_min hab.2 h
      · exact hab.2

/-! ### Box-level narrowing corollaries -/

/-- Replace the `x`-interval of a box by its intersection with `[lo, hi]`. -/
def IntBox.clampX (b : IntBox) (lo hi : Int) : IntBox :=
  { b with xLo := max b.xLo lo, xHi := min b.xHi hi }

/-- Replace the `y`-interval of a box by its intersection with `[lo, hi]`. -/
def IntBox.clampY (b : IntBox) (lo hi : Int) : IntBox :=
  { b with yLo := max b.yLo lo, yHi := min b.yHi hi }

theorem inBox_clampX {b : IntBox} {p : ℝ × ℝ} {lo hi : Int} (h : InBox b p)
    (hlo : (lo : ℝ) ≤ p.1) (hhi : p.1 ≤ (hi : ℝ)) : InBox (b.clampX lo hi) p := by
  unfold InBox IntBox.clampX
  push_cast
  exact ⟨max_le h.1 hlo, le_min h.2.1 hhi, h.2.2.1, h.2.2.2⟩

theorem inBox_clampY {b : IntBox} {p : ℝ × ℝ} {lo hi : Int} (h : InBox b p)
    (hlo : (lo : ℝ) ≤ p.2) (hhi : p.2 ≤ (hi : ℝ)) : InBox (b.clampY lo hi) p := by
  unfold InBox IntBox.clampY
  push_cast
  exact ⟨h.1, h.2.1, max_le h.2.2.1 hlo, le_min h.2.2.2 hhi⟩

/-- Witnessed narrowing of the `x`-interval of `P` against `Q`
(other axis: gap/reach of the `y`-intervals). -/
def narrowX (P Q : IntBox) (up lk : Option Int) : IntBox :=
  { P with xLo := (narrow1 P.xLo P.xHi Q.xLo Q.xHi up lk).1
           xHi := (narrow1 P.xLo P.xHi Q.xLo Q.xHi up lk).2 }

/-- Witnessed narrowing of the `y`-interval of `P` against `Q`
(other axis: gap/reach of the `x`-intervals). -/
def narrowY (P Q : IntBox) (up lk : Option Int) : IntBox :=
  { P with yLo := (narrow1 P.yLo P.yHi Q.yLo Q.yHi up lk).1
           yHi := (narrow1 P.yLo P.yHi Q.yLo Q.yHi up lk).2 }

/-- FBBT `x`-narrowing is sound: witnesses `u` with `0 ≤ u`, `U2 - gap_y² ≤ u * u` and `l` with
`l * l ≤ L - reach_y²` keep every pair `(p, q) ∈ P × Q` with `L ≤ ‖p - q‖² ≤ U2` inside. -/
theorem fbbt_narrowX_sound {P Q : IntBox} {p q : ℝ × ℝ} {L U2 : Int} {up lk : Option Int}
    (hp : InBox P p) (hq : InBox Q q)
    (hlo : (L : ℝ) ≤ distSq p q) (hhi : distSq p q ≤ (U2 : ℝ))
    (hup : ∀ u, up = some u →
      0 ≤ u ∧ U2 - gap1 P.yLo P.yHi Q.yLo Q.yHi * gap1 P.yLo P.yHi Q.yLo Q.yHi ≤ u * u)
    (hlk : ∀ l, lk = some l →
      l * l ≤ L - reach1 P.yLo P.yHi Q.yLo Q.yHi * reach1 P.yLo P.yHi Q.yLo Q.yHi) :
    InBox (narrowX P Q up lk) p := by
  have h := narrow1_sound (x := p.1) (y := q.1) (o := p.2 - q.2) (L := L) (U2 := U2)
    ⟨hp.1, hp.2.1⟩ ⟨hq.1, hq.2.1⟩ hlo hhi
    (gap1_sq_le ⟨hp.2.2.1, hp.2.2.2⟩ ⟨hq.2.2.1, hq.2.2.2⟩)
    (sq_le_reach1_sq ⟨hp.2.2.1, hp.2.2.2⟩ ⟨hq.2.2.1, hq.2.2.2⟩) hup hlk
  exact ⟨h.1, h.2, hp.2.2.1, hp.2.2.2⟩

/-- FBBT `y`-narrowing is sound (mirror image of `fbbt_narrowX_sound`). -/
theorem fbbt_narrowY_sound {P Q : IntBox} {p q : ℝ × ℝ} {L U2 : Int} {up lk : Option Int}
    (hp : InBox P p) (hq : InBox Q q)
    (hlo : (L : ℝ) ≤ distSq p q) (hhi : distSq p q ≤ (U2 : ℝ))
    (hup : ∀ u, up = some u →
      0 ≤ u ∧ U2 - gap1 P.xLo P.xHi Q.xLo Q.xHi * gap1 P.xLo P.xHi Q.xLo Q.xHi ≤ u * u)
    (hlk : ∀ l, lk = some l →
      l * l ≤ L - reach1 P.xLo P.xHi Q.xLo Q.xHi * reach1 P.xLo P.xHi Q.xLo Q.xHi) :
    InBox (narrowY P Q up lk) p := by
  have hlo' : (L : ℝ) ≤ (p.2 - q.2) ^ 2 + (p.1 - q.1) ^ 2 := by
    unfold distSq at hlo; linarith
  have hhi' : (p.2 - q.2) ^ 2 + (p.1 - q.1) ^ 2 ≤ (U2 : ℝ) := by
    unfold distSq at hhi; linarith
  have h := narrow1_sound (x := p.2) (y := q.2) (o := p.1 - q.1) (L := L) (U2 := U2)
    ⟨hp.2.2.1, hp.2.2.2⟩ ⟨hq.2.2.1, hq.2.2.2⟩ hlo' hhi'
    (gap1_sq_le ⟨hp.1, hp.2.1⟩ ⟨hq.1, hq.2.1⟩)
    (sq_le_reach1_sq ⟨hp.1, hp.2.1⟩ ⟨hq.1, hq.2.1⟩) hup hlk
  exact ⟨hp.1, hp.2.1, h.1, h.2⟩

/-- Configuration-level FBBT step: narrowing box `i` against box `j` (`i ≠ j`) on the `x`-axis
keeps every admissible configuration of the product box. -/
theorem fbbt_stepX_sound {k : ℕ} {U L : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    {B : Fin (k + 2) → IntBox} (hX : Admissible U s X) (hL : (L : ℝ) ≤ s) (hB : InBoxes B X)
    {i j : Fin (k + 2)} (hij : i ≠ j) {up lk : Option Int}
    (hup : ∀ u, up = some u → 0 ≤ u ∧
      U ^ 2 - gap1 (B i).yLo (B i).yHi (B j).yLo (B j).yHi *
        gap1 (B i).yLo (B i).yHi (B j).yLo (B j).yHi ≤ u * u)
    (hlk : ∀ l, lk = some l →
      l * l ≤ L - reach1 (B i).yLo (B i).yHi (B j).yLo (B j).yHi *
        reach1 (B i).yLo (B i).yHi (B j).yLo (B j).yHi) :
    InBoxes (Function.update B i (narrowX (B i) (B j) up lk)) X := by
  intro m
  by_cases hm : m = i
  · subst hm
    rw [Function.update_self]
    exact fbbt_narrowX_sound (L := L) (U2 := U ^ 2) (hB m) (hB j)
      (hL.trans (hX.lower m j hij)) (by push_cast; exact hX.upper m j) hup hlk
  · rw [Function.update_of_ne hm]
    exact hB m

/-- Configuration-level FBBT step on the `y`-axis. -/
theorem fbbt_stepY_sound {k : ℕ} {U L : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    {B : Fin (k + 2) → IntBox} (hX : Admissible U s X) (hL : (L : ℝ) ≤ s) (hB : InBoxes B X)
    {i j : Fin (k + 2)} (hij : i ≠ j) {up lk : Option Int}
    (hup : ∀ u, up = some u → 0 ≤ u ∧
      U ^ 2 - gap1 (B i).xLo (B i).xHi (B j).xLo (B j).xHi *
        gap1 (B i).xLo (B i).xHi (B j).xLo (B j).xHi ≤ u * u)
    (hlk : ∀ l, lk = some l →
      l * l ≤ L - reach1 (B i).xLo (B i).xHi (B j).xLo (B j).xHi *
        reach1 (B i).xLo (B i).xHi (B j).xLo (B j).xHi) :
    InBoxes (Function.update B i (narrowY (B i) (B j) up lk)) X := by
  intro m
  by_cases hm : m = i
  · subst hm
    rw [Function.update_self]
    exact fbbt_narrowY_sound (L := L) (U2 := U ^ 2) (hB m) (hB j)
      (hL.trans (hX.lower m j hij)) (by push_cast; exact hX.upper m j) hup hlk
  · rw [Function.update_of_ne hm]
    exact hB m

/-! ### Closed binary splits `[lo, cut] ∪ [cut, hi]` -/

theorem inBox_split_x {b : IntBox} {p : ℝ × ℝ} (h : InBox b p) (cut : Int) :
    InBox { b with xHi := cut } p ∨ InBox { b with xLo := cut } p := by
  rcases le_total p.1 (cut : ℝ) with hc | hc
  · exact Or.inl ⟨h.1, hc, h.2.2.1, h.2.2.2⟩
  · exact Or.inr ⟨hc, h.2.1, h.2.2.1, h.2.2.2⟩

theorem inBox_split_y {b : IntBox} {p : ℝ × ℝ} (h : InBox b p) (cut : Int) :
    InBox { b with yHi := cut } p ∨ InBox { b with yLo := cut } p := by
  rcases le_total p.2 (cut : ℝ) with hc | hc
  · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, hc⟩
  · exact Or.inr ⟨h.1, h.2.1, hc, h.2.2.2⟩

/-- Configuration-level closed split of box `i` along the `x`-axis. -/
theorem inBoxes_split_x {n : ℕ} {B : Fin n → IntBox} {X : Fin n → ℝ × ℝ} (hB : InBoxes B X)
    (i : Fin n) (cut : Int) :
    InBoxes (Function.update B i { B i with xHi := cut }) X ∨
      InBoxes (Function.update B i { B i with xLo := cut }) X := by
  rcases inBox_split_x (hB i) cut with h | h
  · left
    intro m
    by_cases hm : m = i
    · subst hm; rw [Function.update_self]; exact h
    · rw [Function.update_of_ne hm]; exact hB m
  · right
    intro m
    by_cases hm : m = i
    · subst hm; rw [Function.update_self]; exact h
    · rw [Function.update_of_ne hm]; exact hB m

/-- Configuration-level closed split of box `i` along the `y`-axis. -/
theorem inBoxes_split_y {n : ℕ} {B : Fin n → IntBox} {X : Fin n → ℝ × ℝ} (hB : InBoxes B X)
    (i : Fin n) (cut : Int) :
    InBoxes (Function.update B i { B i with yHi := cut }) X ∨
      InBoxes (Function.update B i { B i with yLo := cut }) X := by
  rcases inBox_split_y (hB i) cut with h | h
  · left
    intro m
    by_cases hm : m = i
    · subst hm; rw [Function.update_self]; exact h
    · rw [Function.update_of_ne hm]; exact hB m
  · right
    intro m
    by_cases hm : m = i
    · subst hm; rw [Function.update_self]; exact h
    · rw [Function.update_of_ne hm]; exact hB m

end N101213Core
