module

public import N101213Core.Lemma31
public import N101213Core.LPoly
public import Mathlib.Analysis.Real.Sqrt

/-!
# `n = 10, 12, 13` core (M4a): outward rational interval arithmetic

Arithmetic on the closed rational intervals `QIv` of `Lemma31.lean`, mirroring the `RatBox`
class of the reference verifier (`gpu_certified/phase1/verify_exact_cert.py`), with one
soundness lemma per operation: if the real arguments lie in the argument intervals, the real
result lies in the result interval. All endpoints are exact rationals; nothing is rounded.

* `QIv.ofRat`, `add`, `sub`, `neg`, `mul` (min / max of the four endpoint products), `sq`,
  `inv` and `div` (for intervals with positive lower end), `subset`;
* `QIv.mem_*` — the soundness lemmas; `QIv.mem_sqrt` encloses a square root between two
  rational witnesses `s_lo, s_hi` with `s_lo² ≤ lo` and `hi ≤ s_hi²`;
* `QIv.ivEval` — interval Horner evaluation of an integer polynomial (`p_eval_box`), with
  `QIv.mem_ivEval`;
* `propIv`, `propMap` — the reference's frame change `(dx·vx + dy·vy, dy·vx − dx·vy)` on boxes
  and on points; `frameMap` — the same divided by a scale `z`; their algebra
  (`frameMap_anchor0`, `frameMap_anchor1`, `distSq_frameMap`, `propMap_frameMap`).
-/

@[expose] public section

namespace N101213Core

namespace QIv

/-- `min` on `ℚ`, by an explicit comparison. -/
def qmin (a b : ℚ) : ℚ := if a ≤ b then a else b

/-- `max` on `ℚ`, by an explicit comparison. -/
def qmax (a b : ℚ) : ℚ := if a ≤ b then b else a

theorem qmin_eq (a b : ℚ) : qmin a b = min a b := by
  unfold qmin; split
  · next h => exact (min_eq_left h).symm
  · next h => exact (min_eq_right (le_of_not_ge h)).symm

theorem qmax_eq (a b : ℚ) : qmax a b = max a b := by
  unfold qmax; split
  · next h => exact (max_eq_right h).symm
  · next h => exact (max_eq_left (le_of_not_ge h)).symm

/-- The point interval `[q, q]`. -/
def ofRat (q : ℚ) : QIv := ⟨q, q⟩

/-- `[a, b] + [c, d] = [a + c, b + d]`. -/
def add (I J : QIv) : QIv := ⟨I.lo + J.lo, I.hi + J.hi⟩

/-- `[a, b] - [c, d] = [a - d, b - c]`. -/
def sub (I J : QIv) : QIv := ⟨I.lo - J.hi, I.hi - J.lo⟩

/-- `-[a, b] = [-b, -a]`. -/
def neg (I : QIv) : QIv := ⟨-I.hi, -I.lo⟩

/-- `[a, b] · [c, d]`: min and max of the four endpoint products. -/
def mul (I J : QIv) : QIv :=
  ⟨qmin (qmin (I.lo * J.lo) (I.lo * J.hi)) (qmin (I.hi * J.lo) (I.hi * J.hi)),
    qmax (qmax (I.lo * J.lo) (I.lo * J.hi)) (qmax (I.hi * J.lo) (I.hi * J.hi))⟩

/-- `[a, b]²` (the reference's `RatBox.square`). -/
def sq (I : QIv) : QIv :=
  if I.lo ≤ 0 ∧ 0 ≤ I.hi then ⟨0, qmax (I.lo * I.lo) (I.hi * I.hi)⟩
  else ⟨qmin (I.lo * I.lo) (I.hi * I.hi), qmax (I.lo * I.lo) (I.hi * I.hi)⟩

/-- `1 / [a, b] = [1 / b, 1 / a]`; sound for `0 < a`. -/
def inv (I : QIv) : QIv := ⟨1 / I.hi, 1 / I.lo⟩

/-- `I / J = I · (1 / J)`; sound for `0 < J.lo`. -/
def div (I J : QIv) : QIv := I.mul J.inv

/-- `I ⊆ J`. -/
def subset (I J : QIv) : Bool := decide (J.lo ≤ I.lo) && decide (I.hi ≤ J.hi)

theorem mem_ofRat (q : ℚ) : (ofRat q).Mem (q : ℝ) := ⟨le_refl _, le_refl _⟩

theorem mem_add {I J : QIv} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) : (I.add J).Mem (x + y) := by
  constructor
  · show ((I.lo + J.lo : ℚ) : ℝ) ≤ x + y
    push_cast; linarith [hx.1, hy.1]
  · show x + y ≤ ((I.hi + J.hi : ℚ) : ℝ)
    push_cast; linarith [hx.2, hy.2]

theorem mem_sub {I J : QIv} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) : (I.sub J).Mem (x - y) := by
  constructor
  · show ((I.lo - J.hi : ℚ) : ℝ) ≤ x - y
    push_cast; linarith [hx.1, hy.2]
  · show x - y ≤ ((I.hi - J.lo : ℚ) : ℝ)
    push_cast; linarith [hx.2, hy.1]

theorem mem_neg {I : QIv} {x : ℝ} (hx : I.Mem x) : I.neg.Mem (-x) := by
  constructor
  · show ((-I.hi : ℚ) : ℝ) ≤ -x
    push_cast; linarith [hx.2]
  · show -x ≤ ((-I.lo : ℚ) : ℝ)
    push_cast; linarith [hx.1]

theorem mul_lower {a b c d x y : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y := by
  rcases le_total 0 y with hy | hy
  · rcases le_total 0 a with ha | ha
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by
        nlinarith [mul_nonneg ha (sub_nonneg.2 hy1), mul_nonneg (sub_nonneg.2 hx1) hy]))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (by
        nlinarith [mul_nonneg (neg_nonneg.2 ha) (sub_nonneg.2 hy2),
          mul_nonneg (sub_nonneg.2 hx1) hy]))
  · rcases le_total 0 b with hb | hb
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by
        nlinarith [mul_nonneg hb (sub_nonneg.2 hy1),
          mul_nonneg (sub_nonneg.2 hx2) (neg_nonneg.2 hy)]))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by
        nlinarith [mul_nonneg (neg_nonneg.2 hb) (sub_nonneg.2 hy2),
          mul_nonneg (sub_nonneg.2 hx2) (neg_nonneg.2 hy)]))

theorem mul_upper {a b c d x y : ℝ} (hx1 : a ≤ x) (hx2 : x ≤ b) (hy1 : c ≤ y) (hy2 : y ≤ d) :
    x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  rcases le_total 0 y with hy | hy
  · rcases le_total 0 b with hb | hb
    · exact le_trans (by
        nlinarith [mul_nonneg hb (sub_nonneg.2 hy2), mul_nonneg (sub_nonneg.2 hx2) hy])
        ((le_max_right (b * c) (b * d)).trans (le_max_right _ _))
    · exact le_trans (by
        nlinarith [mul_nonneg (neg_nonneg.2 hb) (sub_nonneg.2 hy1),
          mul_nonneg (sub_nonneg.2 hx2) hy])
        ((le_max_left (b * c) (b * d)).trans (le_max_right _ _))
  · rcases le_total 0 a with ha | ha
    · exact le_trans (by
        nlinarith [mul_nonneg ha (sub_nonneg.2 hy2),
          mul_nonneg (sub_nonneg.2 hx1) (neg_nonneg.2 hy)])
        ((le_max_right (a * c) (a * d)).trans (le_max_left _ _))
    · exact le_trans (by
        nlinarith [mul_nonneg (neg_nonneg.2 ha) (sub_nonneg.2 hy1),
          mul_nonneg (sub_nonneg.2 hx1) (neg_nonneg.2 hy)])
        ((le_max_left (a * c) (a * d)).trans (le_max_left _ _))

theorem mem_mul {I J : QIv} {x y : ℝ} (hx : I.Mem x) (hy : J.Mem y) : (I.mul J).Mem (x * y) := by
  constructor
  · show ((qmin (qmin (I.lo * J.lo) (I.lo * J.hi)) (qmin (I.hi * J.lo) (I.hi * J.hi)) : ℚ) : ℝ) ≤ _
    simp only [qmin_eq]
    push_cast
    exact mul_lower hx.1 hx.2 hy.1 hy.2
  · show _ ≤ ((qmax (qmax (I.lo * J.lo) (I.lo * J.hi)) (qmax (I.hi * J.lo) (I.hi * J.hi)) : ℚ) : ℝ)
    simp only [qmax_eq]
    push_cast
    exact mul_upper hx.1 hx.2 hy.1 hy.2

theorem mem_sq {I : QIv} {x : ℝ} (hx : I.Mem x) : I.sq.Mem (x ^ 2) := by
  have hm := mem_mul hx hx
  have hup : x ^ 2 ≤ ((qmax (I.lo * I.lo) (I.hi * I.hi) : ℚ) : ℝ) := by
    rw [qmax_eq]; push_cast
    rcases le_total 0 x with h0 | h0
    · exact le_trans (by nlinarith [hx.2]) (le_max_right _ _)
    · exact le_trans (by nlinarith [hx.1]) (le_max_left _ _)
  unfold sq
  split
  · exact ⟨by simpa using sq_nonneg x, hup⟩
  · next hns =>
    refine ⟨?_, hup⟩
    show ((qmin (I.lo * I.lo) (I.hi * I.hi) : ℚ) : ℝ) ≤ x ^ 2
    rw [qmin_eq]; push_cast
    rcases not_and_or.1 hns with h | h
    · have h0 : (0 : ℝ) < I.lo := by exact_mod_cast not_le.1 h
      exact (min_le_left _ _).trans (by nlinarith [hx.1])
    · have h0 : ((I.hi : ℚ) : ℝ) < 0 := by exact_mod_cast not_le.1 h
      exact (min_le_right _ _).trans (by nlinarith [hx.2])

theorem mem_inv {I : QIv} {x : ℝ} (hpos : 0 < I.lo) (hx : I.Mem x) : I.inv.Mem (1 / x) := by
  have h0 : (0 : ℝ) < I.lo := by exact_mod_cast hpos
  have hxpos : 0 < x := lt_of_lt_of_le h0 hx.1
  constructor
  · show ((1 / I.hi : ℚ) : ℝ) ≤ 1 / x
    push_cast
    exact one_div_le_one_div_of_le hxpos hx.2
  · show 1 / x ≤ ((1 / I.lo : ℚ) : ℝ)
    push_cast
    exact one_div_le_one_div_of_le h0 hx.1

theorem mem_div {I J : QIv} {x y : ℝ} (hpos : 0 < J.lo) (hx : I.Mem x) (hy : J.Mem y) :
    (I.div J).Mem (x / y) := by
  rw [div_eq_mul_one_div]
  exact mem_mul hx (mem_inv hpos hy)

theorem mem_of_subset {I J : QIv} {x : ℝ} (h : subset I J = true) (hx : I.Mem x) : J.Mem x := by
  simp only [subset, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 : ((J.lo : ℚ) : ℝ) ≤ I.lo := by exact_mod_cast h.1
  have h2 : ((I.hi : ℚ) : ℝ) ≤ J.hi := by exact_mod_cast h.2
  exact ⟨h1.trans hx.1, hx.2.trans h2⟩

/-- Square root between rational witnesses: `s_lo² ≤ lo`, `hi ≤ s_hi²`, `0 ≤ s_lo`. -/
theorem mem_sqrt {I : QIv} {x : ℝ} {slo shi : ℚ} (h0 : 0 ≤ slo) (hlo : slo * slo ≤ I.lo)
    (hhi : I.hi ≤ shi * shi) (hshi : 0 ≤ shi) (hx : I.Mem x) :
    (⟨slo, shi⟩ : QIv).Mem (Real.sqrt x) := by
  have h0' : (0 : ℝ) ≤ slo := by exact_mod_cast h0
  have hs' : (0 : ℝ) ≤ shi := by exact_mod_cast hshi
  have hlo' : ((slo : ℚ) : ℝ) * slo ≤ I.lo := by exact_mod_cast hlo
  have hhi' : ((I.hi : ℚ) : ℝ) ≤ shi * shi := by exact_mod_cast hhi
  constructor
  · show ((slo : ℚ) : ℝ) ≤ Real.sqrt x
    apply Real.le_sqrt_of_sq_le
    nlinarith [hx.1]
  · show Real.sqrt x ≤ ((shi : ℚ) : ℝ)
    apply Real.sqrt_le_iff.2
    exact ⟨hs', by nlinarith [hx.2]⟩

/-- Interval Horner evaluation of an integer polynomial (the reference's `p_eval_box`). -/
def ivEval : List ℤ → QIv → QIv
  | [], _ => ofRat 0
  | a :: p, I => ((ivEval p I).mul I).add (ofRat a)

theorem mem_ivEval (p : List ℤ) {I : QIv} {x : ℝ} (hx : I.Mem x) :
    (ivEval p I).Mem (LPoly.eval₂ (Int.castRingHom ℝ) p x) := by
  induction p with
  | nil => simpa [ivEval] using mem_ofRat 0
  | cons a p ih =>
    have h := mem_add (mem_mul ih hx) (mem_ofRat (a : ℚ))
    have e : LPoly.eval₂ (Int.castRingHom ℝ) (a :: p) x =
        LPoly.eval₂ (Int.castRingHom ℝ) p x * x + (((a : ℤ) : ℚ) : ℝ) := by
      rw [LPoly.eval₂_cons]; simp; ring
    rw [e]
    exact h

end QIv

/-! ### Frame change on points and on boxes -/

/-- The reference's frame change: coordinates of `p` in the frame with origin `a` and first
axis `b - a` (not normalized): `((p - a) · (b - a), (p - a) × (b - a))`. -/
def propMap (a b p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 - a.1) * (b.1 - a.1) + (p.2 - a.2) * (b.2 - a.2),
    (p.2 - a.2) * (b.1 - a.1) - (p.1 - a.1) * (b.2 - a.2))

/-- `propMap` divided by the scale `z` (`z = ‖b - a‖²` gives the similarity sending
`a ↦ (0, 0)`, `b ↦ (1, 0)`). -/
noncomputable def frameMap (a b : ℝ × ℝ) (z : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((propMap a b p).1 / z, (propMap a b p).2 / z)

/-- `propMap` on rational boxes (`propagate_frame_quadratic_from_frame0`). -/
def propIv (A B P : QIv × QIv) : QIv × QIv :=
  (((P.1.sub A.1).mul (B.1.sub A.1)).add ((P.2.sub A.2).mul (B.2.sub A.2)),
    ((P.2.sub A.2).mul (B.1.sub A.1)).sub ((P.1.sub A.1).mul (B.2.sub A.2)))

/-- `frameMap` on rational boxes (scale interval with positive lower end). -/
def frameIv (Z : QIv) (A B P : QIv × QIv) : QIv × QIv :=
  ((propIv A B P).1.div Z, (propIv A B P).2.div Z)

theorem propIv_mem {A B P : QIv × QIv} {a b p : ℝ × ℝ} (ha : InQBox A a) (hb : InQBox B b)
    (hp : InQBox P p) : InQBox (propIv A B P) (propMap a b p) :=
  ⟨QIv.mem_add (QIv.mem_mul (QIv.mem_sub hp.1 ha.1) (QIv.mem_sub hb.1 ha.1))
      (QIv.mem_mul (QIv.mem_sub hp.2 ha.2) (QIv.mem_sub hb.2 ha.2)),
    QIv.mem_sub (QIv.mem_mul (QIv.mem_sub hp.2 ha.2) (QIv.mem_sub hb.1 ha.1))
      (QIv.mem_mul (QIv.mem_sub hp.1 ha.1) (QIv.mem_sub hb.2 ha.2))⟩

theorem frameIv_mem {Z : QIv} {A B P : QIv × QIv} {z : ℝ} {a b p : ℝ × ℝ} (hpos : 0 < Z.lo)
    (hz : Z.Mem z) (ha : InQBox A a) (hb : InQBox B b) (hp : InQBox P p) :
    InQBox (frameIv Z A B P) (frameMap a b z p) :=
  ⟨QIv.mem_div hpos (propIv_mem ha hb hp).1 hz, QIv.mem_div hpos (propIv_mem ha hb hp).2 hz⟩

theorem frameMap_anchor0 (a b : ℝ × ℝ) (z : ℝ) : frameMap a b z a = (0, 0) := by
  simp [frameMap, propMap]

theorem frameMap_anchor1 {a b : ℝ × ℝ} {z : ℝ} (hz : z ≠ 0) (hab : distSq a b = z) :
    frameMap a b z b = (1, 0) := by
  have h : (b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2) = z := by
    rw [← hab]; unfold distSq; ring
  refine Prod.ext ?_ ?_
  · show ((b.1 - a.1) * (b.1 - a.1) + (b.2 - a.2) * (b.2 - a.2)) / z = 1
    rw [h, div_self hz]
  · show ((b.2 - a.2) * (b.1 - a.1) - (b.1 - a.1) * (b.2 - a.2)) / z = 0
    rw [show (b.2 - a.2) * (b.1 - a.1) - (b.1 - a.1) * (b.2 - a.2) = 0 by ring, zero_div]

/-- `frameMap` scales squared distances by `‖b - a‖² / z²`; for `‖b - a‖² = z` by `1 / z`. -/
theorem distSq_frameMap {a b : ℝ × ℝ} {z : ℝ} (hz : z ≠ 0) (hab : distSq a b = z)
    (p q : ℝ × ℝ) : distSq (frameMap a b z p) (frameMap a b z q) = distSq p q / z := by
  have h : (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 = z := by
    rw [← hab]; unfold distSq; ring
  have key : ((propMap a b p).1 - (propMap a b q).1) ^ 2 +
      ((propMap a b p).2 - (propMap a b q).2) ^ 2 = distSq p q * z := by
    rw [← h]; unfold propMap distSq; ring
  calc distSq (frameMap a b z p) (frameMap a b z q)
      = (((propMap a b p).1 - (propMap a b q).1) ^ 2 +
          ((propMap a b p).2 - (propMap a b q).2) ^ 2) / z ^ 2 := by
        unfold distSq frameMap; ring
    _ = distSq p q * z / z ^ 2 := by rw [key]
    _ = distSq p q / z := by field_simp

/-- Changing frame inside a normalized frame: if `φ = frameMap a b z` with `‖b - a‖² = z`,
then the (division-free) `propMap` of the `φ`-images is the `frameMap` of the originals. -/
theorem propMap_frameMap {a b : ℝ × ℝ} {z : ℝ} (hz : z ≠ 0) (hab : distSq a b = z)
    (a' b' p : ℝ × ℝ) :
    propMap (frameMap a b z a') (frameMap a b z b') (frameMap a b z p) = frameMap a' b' z p := by
  have h : (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 = z := by
    rw [← hab]; unfold distSq; ring
  have k1 : ((propMap a b p).1 - (propMap a b a').1) * ((propMap a b b').1 - (propMap a b a').1) +
      ((propMap a b p).2 - (propMap a b a').2) * ((propMap a b b').2 - (propMap a b a').2) =
      (propMap a' b' p).1 * z := by
    rw [← h]; unfold propMap; ring
  have k2 : ((propMap a b p).2 - (propMap a b a').2) * ((propMap a b b').1 - (propMap a b a').1) -
      ((propMap a b p).1 - (propMap a b a').1) * ((propMap a b b').2 - (propMap a b a').2) =
      (propMap a' b' p).2 * z := by
    rw [← h]; unfold propMap; ring
  refine Prod.ext ?_ ?_
  · calc (propMap (frameMap a b z a') (frameMap a b z b') (frameMap a b z p)).1
        = (((propMap a b p).1 - (propMap a b a').1) * ((propMap a b b').1 - (propMap a b a').1) +
            ((propMap a b p).2 - (propMap a b a').2) *
              ((propMap a b b').2 - (propMap a b a').2)) / z ^ 2 := by
          simp only [frameMap, propMap]; ring
      _ = (propMap a' b' p).1 * z / z ^ 2 := by rw [k1]
      _ = (frameMap a' b' z p).1 := by simp only [frameMap]; field_simp
  · calc (propMap (frameMap a b z a') (frameMap a b z b') (frameMap a b z p)).2
        = (((propMap a b p).2 - (propMap a b a').2) * ((propMap a b b').1 - (propMap a b a').1) -
            ((propMap a b p).1 - (propMap a b a').1) *
              ((propMap a b b').2 - (propMap a b a').2)) / z ^ 2 := by
          simp only [frameMap, propMap]; ring
      _ = (propMap a' b' p).2 * z / z ^ 2 := by rw [k2]
      _ = (frameMap a' b' z p).2 := by simp only [frameMap]; field_simp

end N101213Core
