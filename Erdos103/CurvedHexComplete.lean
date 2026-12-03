module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.CurvedHex
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Complete Point-Set Diameter Refutation of Lubachevsky–Graham `6k`-Gons (`∀ k ≥ 6`)

Completes the machine-checked refutation of **Erdős #103 point-set diameter optimality** for the
Lubachevsky–Graham (1997, *Discrete Comput. Geom.* 18, 179–194) curved hexagonal `6k`-gon family
`CurvedHex.curvedHex π` (`n_k = 1 + 3 k (k + 1)`) for **every** integer `k ≥ 6`, closing the
final two remaining gap values `k = 6` (`n = 127`) and `k = 7` (`n = 169`) left above Paper 1
`v1.2.0` (`86b1e4d`, `CurvedHex.minDiam_curvedHex_lt_of_eight_le`, `k ≥ 8`; distinct from the
4-theorem `PALOMAR-2026-11-30-000030` v1 snapshot at `151464d8`).

*Scholarly Scope Clarification:* Lubachevsky & Graham (1997, pp. 180, 183, 185–186, 190–191)
introduced this family for **packing equal disks in a circular container** (circumdiameter /
container-radius objective, NOT point-set diameter) and themselves proved its sub-Thue asymptotic
container packing density limit `π² / 12 ≈ 0.8225 < π / (2 √3)` and finite-`k` breakdown (with
numerical center-radius improvements around `k = 6`). What is new here is transferring the family
to the **Erdős #103 point-set diameter objective** and certifying exact strict sub-optimality
`minDiam (1 + 3 k (k + 1)) < 1 / sin (π / (6 k))` for every `k ≥ 6` inside the Lean kernel
(`k = 1` is optimal by Bateman–Erdős 1951; `k ∈ {2, 3, 4, 5}` remain open for point-set diameter).

## Certification Architecture (Zero `native_decide`, Zero `set_option`)

Each witness `(Q, pts, hull, v0, tris)` consists of exact integer lattice coordinates scaled by
`1 / Q` into `Plane`:
1. **Strict lexicographic `x`-order** (`checkXSorted pts = true`): certifies `pts.Nodup`
   (whence `card = pts.length`) and monotonicity of `x`-coordinates.
2. **Sliding-window unit separation** (`checkAllSep Q (Q * Q) pts = true`): scans only pairs
   within `q.x < p.x + Q` and exits early once `p.x + Q ≤ q.x` (sound by `x`-monotonicity,
   since `(q.x - p.x)^2 ≥ Q^2`).
3. **Exact Reuleaux-safe diameter via Cramer fan-triangle hull inclusion**
   (`checkAllDiam D2 hull = true` + chunked `checkTriChunk v0 hull pts_i tris_i = true`):
   certifies all pairwise squared distances on the `30` (resp. `33`) extreme hull vertices are
   `≤ D2`, and writes every witness point as an exact non-negative barycentric combination of
   three hull vertices `(v0, vb, vc)` via integer `2 × 2` determinants, placing the entire point
   set inside `convexHull ℝ hull` where double `convexHull_min` on `Metric.closedBall` transfers
   the diameter bound without any circumdisk slack.
4. **Zero-Taylor trigonometric closure**: both rationalized witnesses satisfy
   `√D2 / Q < 6 * k / 3.1416 < 6 * k / π < 1 / sin (π / (6 * k))` directly via `Real.sin_lt` and
   `Real.pi_lt_d4`.

Provenance of integer coordinates (self-certified inside the Lean kernel):
- `k = 6` (`n = 127`, `Q = 1000`, `min_d2 = 1,001,450`, `max_d2 = 131,214,989`, `D ≈ 11.454911`):
  quantized from Cycle 15 archived `r3_ctrl_0` (`experiments/results/cycle15_sltp_pilot.json`).
- `k = 7` (`n = 169`, `Q = 500`, `min_d2 = 250,466`, `max_d2 = 44,383,265`, `D ≈ 13.324153`):
  quantized from an exploratory SLTP packing on already-exposed `n = 169` (`t2_belt_hole_h48`;
  zero `N_confirm` touch).

## Main Public Theorems
- `minDiam_127_lt_curvedHex_six`: `minDiam 127 < 1 / Real.sin (Real.pi / 36)`.
- `minDiam_169_lt_curvedHex_seven`: `minDiam 169 < 1 / Real.sin (Real.pi / 42)`.
- `minDiam_curvedHex_lt_of_six_le`: `∀ {k : ℕ}, 6 ≤ k → minDiam (1 + 3 * k * (k + 1)) < 1 / Real.sin (Real.pi / (6 * k))`.
- `not_isMinimiser_curvedHex_of_six_le`: `∀ {k : ℕ}, 6 ≤ k → ∀ π : Fin k ≃ ZMod k, ¬ IsMinimiser (1 + 3 * k * (k + 1)) (CurvedHex.curvedHex π)`.
-/

open scoped BigOperators Classical

@[expose] public section

namespace Erdos103

/-! ### 1. Monomorphic Integer-Point Checkers and Soundness Bridge -/

private structure PtZ where
  x : Int
  y : Int
  deriving DecidableEq

private structure TriRow where
  p : PtZ
  vb : PtZ
  vc : PtZ

private def distSqZ (a b : PtZ) : Int :=
  (a.x - b.x) * (a.x - b.x) + (a.y - b.y) * (a.y - b.y)

private def detZ (a b c : PtZ) : Int :=
  (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)

private def ltLexBool (a b : PtZ) : Bool :=
  decide (a.x < b.x) || (decide (a.x = b.x) && decide (a.y < b.y))

private def checkXSorted : List PtZ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => ltLexBool a b && checkXSorted (b :: rest)

private def checkSepFrom (Q Q2 : Int) (p : PtZ) : List PtZ → Bool
  | [] => true
  | q :: rest =>
    if decide (p.x + Q ≤ q.x) then true
    else decide (Q2 ≤ distSqZ p q) && checkSepFrom Q Q2 p rest

private def checkAllSep (Q Q2 : Int) : List PtZ → Bool
  | [] => true
  | p :: rest => checkSepFrom Q Q2 p rest && checkAllSep Q Q2 rest

private def checkDiamFrom (D2 : Int) (p : PtZ) : List PtZ → Bool
  | [] => true
  | q :: rest => decide (distSqZ p q ≤ D2) && checkDiamFrom D2 p rest

private def checkAllDiam (D2 : Int) : List PtZ → Bool
  | [] => true
  | p :: rest => checkDiamFrom D2 p rest && checkAllDiam D2 rest

private def memPtZ (a : PtZ) : List PtZ → Bool
  | [] => false
  | b :: rest => decide (a = b) || memPtZ a rest

private def checkTriChunk (v0 : PtZ) (hull : List PtZ) : List PtZ → List TriRow → Bool
  | [], [] => true
  | p :: ps, r :: rs =>
    decide (p = r.p) &&
    memPtZ r.vb hull &&
    memPtZ r.vc hull &&
    (let Δ := detZ v0 r.vb r.vc
     decide (0 < Δ) &&
     decide (0 ≤ detZ p r.vb r.vc) &&
     decide (0 ≤ detZ v0 p r.vc) &&
     decide (0 ≤ detZ v0 r.vb p)) &&
    checkTriChunk v0 hull ps rs
  | _, _ => false

private lemma memPtZ_sound {a : PtZ} {L : List PtZ} (h : memPtZ a L = true) : a ∈ L := by
  induction L with
  | nil => simp [memPtZ] at h
  | cons b rest ih =>
    simp only [memPtZ, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem b (ih hr)

private def LtLex (a b : PtZ) : Prop :=
  a.x < b.x ∨ (a.x = b.x ∧ a.y < b.y)

private lemma ltLexBool_sound {a b : PtZ} (h : ltLexBool a b = true) : LtLex a b := by
  simp only [ltLexBool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

private lemma ltLex_trans {a b c : PtZ} (h1 : LtLex a b) (h2 : LtLex b c) : LtLex a c := by
  rcases h1 with h1 | ⟨hx1, hy1⟩ <;> rcases h2 with h2 | ⟨hx2, hy2⟩
  · exact Or.inl (lt_trans h1 h2)
  · exact Or.inl (hx2 ▸ h1)
  · exact Or.inl (hx1.symm ▸ h2)
  · exact Or.inr ⟨hx1.trans hx2, lt_trans hy1 hy2⟩

private lemma ltLex_ne {a b : PtZ} (h : LtLex a b) : a ≠ b := by
  intro heq; subst heq
  rcases h with h | ⟨_, h⟩ <;> exact lt_irrefl _ h

private lemma ltLex_x_le {a b : PtZ} (h : LtLex a b) : a.x ≤ b.x := by
  rcases h with h | ⟨h, _⟩
  · exact le_of_lt h
  · exact le_of_eq h

private lemma checkXSorted_pairwise : ∀ {L : List PtZ}, checkXSorted L = true → L.Pairwise LtLex
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [checkXSorted, Bool.and_eq_true] at h
    have hab : LtLex a b := ltLexBool_sound h.1
    have hpw : (b :: rest).Pairwise LtLex := checkXSorted_pairwise h.2
    refine List.Pairwise.cons ?_ hpw
    intro c hc
    rcases List.mem_cons.1 hc with rfl | hcr
    · exact hab
    · exact ltLex_trans hab (List.rel_of_pairwise_cons hpw hcr)

private lemma pairwise_ltLex_nodup {L : List PtZ} (h : L.Pairwise LtLex) : L.Nodup :=
  h.imp (fun hlt => ltLex_ne hlt)

private lemma distSqZ_comm (a b : PtZ) : distSqZ a b = distSqZ b a := by
  unfold distSqZ; ring

private lemma distSqZ_self (a : PtZ) : distSqZ a a = 0 := by
  unfold distSqZ; ring

private lemma checkSepFrom_sound {Q : Int} (hQ : 0 < Q) {p : PtZ} :
    ∀ {rest : List PtZ}, (p :: rest).Pairwise LtLex → checkSepFrom Q (Q * Q) p rest = true →
      ∀ q ∈ rest, Q * Q ≤ distSqZ p q
  | [], _, _, _, hmem => nomatch hmem
  | q0 :: tail, hpw, hchk, q, hmem => by
    unfold checkSepFrom at hchk
    by_cases hcut : p.x + Q ≤ q0.x
    · have hle : q0.x ≤ q.x := by
        rcases List.mem_cons.1 hmem with rfl | hqt
        · exact le_refl _
        · exact ltLex_x_le (List.rel_of_pairwise_cons (List.Pairwise.of_cons hpw) hqt)
      have hdx : Q ≤ q.x - p.x := by omega
      have hsq : Q * Q ≤ (p.x - q.x) * (p.x - q.x) := by nlinarith
      have hysq : 0 ≤ (p.y - q.y) * (p.y - q.y) := mul_self_nonneg _
      unfold distSqZ
      linarith
    · have hcutb : decide (p.x + Q ≤ q0.x) = false := decide_eq_false hcut
      rw [hcutb] at hchk
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
      rcases List.mem_cons.1 hmem with rfl | hqt
      · exact hchk.1
      · have hpw' : (p :: tail).Pairwise LtLex :=
          List.Pairwise.cons (fun r hr => List.rel_of_pairwise_cons hpw (List.mem_cons_of_mem q0 hr))
            (List.Pairwise.of_cons (List.Pairwise.of_cons hpw))
        exact checkSepFrom_sound hQ hpw' hchk.2 q hqt

private lemma checkAllSep_sound {Q : Int} (hQ : 0 < Q) :
    ∀ {L : List PtZ}, L.Pairwise LtLex → checkAllSep Q (Q * Q) L = true →
      ∀ a ∈ L, ∀ b ∈ L, a ≠ b → Q * Q ≤ distSqZ a b
  | [], _, _, _, ha, _, _, _ => nomatch ha
  | p :: rest, hpw, hchk, a, ha, b, hb, hab => by
    simp only [checkAllSep, Bool.and_eq_true] at hchk
    rcases List.mem_cons.1 ha with rfl | har <;> rcases List.mem_cons.1 hb with rfl | hbr
    · exact (hab rfl).elim
    · exact checkSepFrom_sound hQ hpw hchk.1 b hbr
    · rw [distSqZ_comm]
      exact checkSepFrom_sound hQ hpw hchk.1 a har
    · exact checkAllSep_sound hQ (List.Pairwise.of_cons hpw) hchk.2 a har b hbr hab

private lemma checkDiamFrom_sound {D2 : Int} {p : PtZ} :
    ∀ {rest : List PtZ}, checkDiamFrom D2 p rest = true → ∀ q ∈ rest, distSqZ p q ≤ D2
  | [], _, _, hmem => nomatch hmem
  | q0 :: tail, hchk, q, hmem => by
    simp only [checkDiamFrom, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases List.mem_cons.1 hmem with rfl | hqt
    · exact hchk.1
    · exact checkDiamFrom_sound hchk.2 q hqt

private lemma checkAllDiam_sound {D2 : Int} (hD2 : 0 ≤ D2) :
    ∀ {L : List PtZ}, checkAllDiam D2 L = true → ∀ a ∈ L, ∀ b ∈ L, distSqZ a b ≤ D2
  | [], _, _, ha, _, _ => nomatch ha
  | p :: rest, hchk, a, ha, b, hb => by
    simp only [checkAllDiam, Bool.and_eq_true] at hchk
    rcases List.mem_cons.1 ha with rfl | har <;> rcases List.mem_cons.1 hb with rfl | hbr
    · rw [distSqZ_self]; exact hD2
    · exact checkDiamFrom_sound hchk.1 b hbr
    · rw [distSqZ_comm]; exact checkDiamFrom_sound hchk.1 a har
    · exact checkAllDiam_sound hD2 hchk.2 a har b hbr

/-! ### 2. Scaling Map into `Plane`, Cramer Convex-Hull Inclusion, and Diameter Transfer -/

private noncomputable def ptOfZ (Q : Int) (p : PtZ) : Plane :=
  !₂[(p.x : ℝ) / (Q : ℝ), (p.y : ℝ) / (Q : ℝ)]

private lemma ptOfZ_inj {Q : Int} (hQ : 0 < Q) : Function.Injective (ptOfZ Q) := by
  intro a b hab
  have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hQ)
  have hx : (a.x : ℝ) / (Q : ℝ) = (b.x : ℝ) / (Q : ℝ) := congrArg (fun v : Plane => v 0) hab
  have hy : (a.y : ℝ) / (Q : ℝ) = (b.y : ℝ) / (Q : ℝ) := congrArg (fun v : Plane => v 1) hab
  have hx' : (a.x : ℝ) = (b.x : ℝ) := (div_left_inj₀ hQR).1 hx
  have hy' : (a.y : ℝ) = (b.y : ℝ) := (div_left_inj₀ hQR).1 hy
  have hax : a.x = b.x := by exact_mod_cast hx'
  have hay : a.y = b.y := by exact_mod_cast hy'
  cases a; cases b; simp_all

private lemma dist_sq_ptOfZ {Q : Int} (hQ : 0 < Q) (a b : PtZ) :
    dist (ptOfZ Q a) (ptOfZ Q b) ^ 2 = ((distSqZ a b : ℤ) : ℝ) / ((Q : ℝ) ^ 2) := by
  have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hQ)
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, ptOfZ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, distSqZ]
  push_cast
  field_simp [hQR]

private lemma mem_convexHull_of_cramer {Q : Int} (hQ : 0 < Q) {S : Set Plane}
    {v0 vb vc p : PtZ}
    (hv0 : ptOfZ Q v0 ∈ S) (hvb : ptOfZ Q vb ∈ S) (hvc : ptOfZ Q vc ∈ S)
    (hΔ : 0 < detZ v0 vb vc)
    (hw0 : 0 ≤ detZ p vb vc) (hwb : 0 ≤ detZ v0 p vc) (hwc : 0 ≤ detZ v0 vb p) :
    ptOfZ Q p ∈ convexHull ℝ S := by
  set ΔR : ℝ := ((detZ v0 vb vc : ℤ) : ℝ)
  set w0 : ℝ := ((detZ p vb vc : ℤ) : ℝ) / ΔR
  set wb : ℝ := ((detZ v0 p vc : ℤ) : ℝ) / ΔR
  set wc : ℝ := ((detZ v0 vb p : ℤ) : ℝ) / ΔR
  have hΔR : 0 < ΔR := Int.cast_pos.2 hΔ
  have hΔne : ΔR ≠ 0 := ne_of_gt hΔR
  have hw0_nn : 0 ≤ w0 := div_nonneg (Int.cast_nonneg hw0) hΔR.le
  have hwb_nn : 0 ≤ wb := div_nonneg (Int.cast_nonneg hwb) hΔR.le
  have hwc_nn : 0 ≤ wc := div_nonneg (Int.cast_nonneg hwc) hΔR.le
  have hsum : w0 + wb + wc = 1 := by
    dsimp only [w0, wb, wc]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hΔne]
    dsimp only [ΔR, detZ]
    push_cast
    ring
  have hQR : (Q : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hQ)
  have hcomb : w0 • ptOfZ Q v0 + wb • ptOfZ Q vb + wc • ptOfZ Q vc = ptOfZ Q p := by
    ext i
    fin_cases i
    · change w0 * ((v0.x : ℝ) / (Q : ℝ)) + wb * ((vb.x : ℝ) / (Q : ℝ)) +
          wc * ((vc.x : ℝ) / (Q : ℝ)) = (p.x : ℝ) / (Q : ℝ)
      dsimp only [w0, wb, wc]
      field_simp [hΔne, hQR]
      dsimp only [ΔR, detZ]
      push_cast
      ring
    · change w0 * ((v0.y : ℝ) / (Q : ℝ)) + wb * ((vb.y : ℝ) / (Q : ℝ)) +
          wc * ((vc.y : ℝ) / (Q : ℝ)) = (p.y : ℝ) / (Q : ℝ)
      dsimp only [w0, wb, wc]
      field_simp [hΔne, hQR]
      dsimp only [ΔR, detZ]
      push_cast
      ring
  have hconv : Convex ℝ (convexHull ℝ S) := convex_convexHull ℝ S
  have ha0 : ptOfZ Q v0 ∈ convexHull ℝ S := subset_convexHull ℝ S hv0
  have hab : ptOfZ Q vb ∈ convexHull ℝ S := subset_convexHull ℝ S hvb
  have hac : ptOfZ Q vc ∈ convexHull ℝ S := subset_convexHull ℝ S hvc
  rw [← hcomb]
  by_cases hbc : wb + wc = 0
  · have hwb0 : wb = 0 := by linarith
    have hwc0 : wc = 0 := by linarith
    have hw01 : w0 = 1 := by linarith
    rw [hwb0, hwc0, hw01, zero_smul, zero_smul, one_smul, add_zero, add_zero]
    exact ha0
  · have hbc_pos : 0 < wb + wc := lt_of_le_of_ne (add_nonneg hwb_nn hwc_nn) (Ne.symm hbc)
    have hm : (wb / (wb + wc)) • ptOfZ Q vb + (wc / (wb + wc)) • ptOfZ Q vc ∈ convexHull ℝ S :=
      hconv hab hac (div_nonneg hwb_nn hbc_pos.le) (div_nonneg hwc_nn hbc_pos.le)
        (by field_simp [hbc])
    have hmem := hconv ha0 hm hw0_nn hbc_pos.le (by linarith)
    have heq : w0 • ptOfZ Q v0 + (wb + wc) •
        ((wb / (wb + wc)) • ptOfZ Q vb + (wc / (wb + wc)) • ptOfZ Q vc) =
        w0 • ptOfZ Q v0 + wb • ptOfZ Q vb + wc • ptOfZ Q vc := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hbc, mul_div_cancel₀ _ hbc, add_assoc]
    rwa [heq] at hmem

private noncomputable def hullSet (Q : Int) (hull : List PtZ) : Set Plane :=
  ((hull.toFinset.image (ptOfZ Q) : Finset Plane) : Set Plane)

private lemma mem_convexHull_of_checkTriChunk {Q : Int} (hQ : 0 < Q)
    {v0 : PtZ} {hull : List PtZ} (hv0 : v0 ∈ hull) :
    ∀ {ps : List PtZ} {rs : List TriRow},
      checkTriChunk v0 hull ps rs = true →
      ∀ p ∈ ps, ptOfZ Q p ∈ convexHull ℝ (hullSet Q hull)
  | [], [], _, _, hp => nomatch hp
  | [], _ :: _, h, _, _ => by simp [checkTriChunk] at h
  | _ :: _, [], h, _, _ => by simp [checkTriChunk] at h
  | p0 :: ps, r :: rs, hchk, p, hp => by
    simp only [checkTriChunk, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases List.mem_cons.1 hp with rfl | hps
    · have hvb : r.vb ∈ hull := memPtZ_sound hchk.1.1.1.2
      have hvc : r.vc ∈ hull := memPtZ_sound hchk.1.1.2
      have hΔ : 0 < detZ v0 r.vb r.vc := hchk.1.2.1.1.1
      have hw0 : 0 ≤ detZ p r.vb r.vc := hchk.1.2.1.1.2
      have hwb : 0 ≤ detZ v0 p r.vc := hchk.1.2.1.2
      have hwc : 0 ≤ detZ v0 r.vb p := hchk.1.2.2
      have hmemS : ∀ q ∈ hull, ptOfZ Q q ∈ hullSet Q hull := fun q hq => by
        simp only [hullSet, Finset.mem_coe, Finset.mem_image, List.mem_toFinset]
        exact ⟨q, hq, rfl⟩
      exact mem_convexHull_of_cramer hQ (hmemS v0 hv0) (hmemS r.vb hvb) (hmemS r.vc hvc)
        hΔ hw0 hwb hwc
    · exact mem_convexHull_of_checkTriChunk hQ hv0 hchk.2 p hps

private lemma minDiam_le_of_certified_witness {Q D2 : Int} (hQ : 0 < Q) (hD2 : 0 ≤ D2)
    {pts hull : List PtZ}
    (hsort : checkXSorted pts = true)
    (hsep : checkAllSep Q (Q * Q) pts = true)
    (hdiam : checkAllDiam D2 hull = true)
    (hsub : ∀ p ∈ pts, ptOfZ Q p ∈ convexHull ℝ (hullSet Q hull)) :
    minDiam pts.length ≤ Real.sqrt (D2 : ℝ) / (Q : ℝ) := by
  have hpw : pts.Pairwise LtLex := checkXSorted_pairwise hsort
  have hnodup : pts.Nodup := pairwise_ltLex_nodup hpw
  set A : Finset Plane := pts.toFinset.image (ptOfZ Q)
  have hcard : A.card = pts.length := by
    rw [Finset.card_image_of_injective _ (ptOfZ_inj hQ), List.toFinset_card_of_nodup hnodup]
  have hQR : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hsepA : IsSeparated' 1 (A : Set Plane) := by
    intro x hx y hy hxy
    simp only [A, Finset.mem_coe, Finset.mem_image, List.mem_toFinset] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    have hab : a ≠ b := fun h => hxy (congrArg (ptOfZ Q) h)
    have hdZ : Q * Q ≤ distSqZ a b := checkAllSep_sound hQ hpw hsep a ha b hb hab
    have hdR : ((Q : ℝ) ^ 2) ≤ ((distSqZ a b : ℤ) : ℝ) := by
      have : ((Q * Q : ℤ) : ℝ) ≤ ((distSqZ a b : ℤ) : ℝ) := by exact_mod_cast hdZ
      push_cast at this; linarith
    have hdsq : 1 ≤ dist (ptOfZ Q a) (ptOfZ Q b) ^ 2 := by
      rw [dist_sq_ptOfZ hQ, one_le_div (by positivity)]
      exact hdR
    have hdist : 1 ≤ dist (ptOfZ Q a) (ptOfZ Q b) := by
      nlinarith [dist_nonneg (x := ptOfZ Q a) (y := ptOfZ Q b)]
    rw [edist_dist]
    exact_mod_cast (ENNReal.ofReal_le_ofReal hdist)
  set R : ℝ := Real.sqrt (D2 : ℝ) / (Q : ℝ)
  have hRnn : 0 ≤ R := by positivity
  have hD2R : (0 : ℝ) ≤ (D2 : ℝ) := by exact_mod_cast hD2
  have hhull_dist : ∀ x ∈ hullSet Q hull, ∀ y ∈ hullSet Q hull, dist x y ≤ R := by
    intro x hx y hy
    simp only [hullSet, Finset.mem_coe, Finset.mem_image, List.mem_toFinset] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    have hdZ : distSqZ a b ≤ D2 := checkAllDiam_sound hD2 hdiam a ha b hb
    have hdR : ((distSqZ a b : ℤ) : ℝ) ≤ (D2 : ℝ) := by exact_mod_cast hdZ
    have hdsq : dist (ptOfZ Q a) (ptOfZ Q b) ^ 2 ≤ R ^ 2 := by
      rw [dist_sq_ptOfZ hQ]
      dsimp only [R]
      rw [div_pow, Real.sq_sqrt hD2R]
      exact div_le_div_of_nonneg_right hdR (by positivity)
    nlinarith [dist_nonneg (x := ptOfZ Q a) (y := ptOfZ Q b)]
  have hstep1 : ∀ x ∈ convexHull ℝ (hullSet Q hull), ∀ y ∈ hullSet Q hull, dist x y ≤ R := by
    intro x hx y hy
    have hsub1 : hullSet Q hull ⊆ Metric.closedBall y R := fun z hz => by
      rw [Metric.mem_closedBall]; exact hhull_dist z hz y hy
    have hmem : x ∈ Metric.closedBall y R :=
      convexHull_min hsub1 (convex_closedBall y R) hx
    rwa [Metric.mem_closedBall] at hmem
  have hstep2 : ∀ x ∈ convexHull ℝ (hullSet Q hull), ∀ y ∈ convexHull ℝ (hullSet Q hull), dist x y ≤ R := by
    intro x hx y hy
    have hsub2 : hullSet Q hull ⊆ Metric.closedBall x R := fun z hz => by
      rw [Metric.mem_closedBall, dist_comm]; exact hstep1 x hx z hz
    have hmem : y ∈ Metric.closedBall x R :=
      convexHull_min hsub2 (convex_closedBall x R) hy
    rw [Metric.mem_closedBall, dist_comm] at hmem
    exact hmem
  have hdiamA : Metric.diam (A : Set Plane) ≤ R := by
    refine Metric.diam_le_of_forall_dist_le hRnn fun x hx y hy => ?_
    simp only [A, Finset.mem_coe, Finset.mem_image, List.mem_toFinset] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    exact hstep2 _ (hsub a ha) _ (hsub b hb)
  exact (minDiam_le_of_mem ⟨hcard, hsepA⟩).trans hdiamA

/-! ### 3. Exact Integer Witness for `k = 6` (`n = 127`, `Q = 1000`, `D2 = 131,214,989`) -/

private def w6V0 : PtZ := ⟨-5455, 1740⟩

private def w6Hull : List PtZ :=
[
  ⟨-5455, 1740⟩, ⟨-5642, -78⟩, ⟨-5456, -1675⟩, ⟨-5040, -2586⟩, ⟨-4539, -3454⟩, ⟨-3962, -4273⟩,
  ⟨-2460, -5140⟩, ⟨-1506, -5446⟩, ⟨-510, -5617⟩, ⟨492, -5617⟩, ⟨1482, -5465⟩, ⟨2915, -4964⟩,
  ⟨4378, -3780⟩, ⟨5050, -2826⟩, ⟨5472, -1696⟩, ⟨5811, -283⟩, ⟨5746, 717⟩, ⟨5494, 1686⟩,
  ⟨5158, 2630⟩, ⟨4532, 3412⟩, ⟨3749, 4197⟩, ⟨2980, 4838⟩, ⟨2079, 5376⟩, ⟨1132, 5701⟩,
  ⟨-753, 5769⟩, ⟨-1720, 5511⟩, ⟨-2618, 5066⟩, ⟨-3473, 4544⟩, ⟨-4429, 3544⟩, ⟨-4955, 2692⟩
]

private def w6Pts0 : List PtZ :=
[
  ⟨-5642, -78⟩, ⟨-5456, -1675⟩, ⟨-5455, 1740⟩, ⟨-5141, 789⟩, ⟨-5040, -2586⟩, ⟨-4956, -808⟩,
  ⟨-4955, 2692⟩, ⟨-4539, -3454⟩, ⟨-4455, -1675⟩, ⟨-4455, 59⟩, ⟨-4455, 1794⟩, ⟨-4429, 3544⟩,
  ⟨-4038, -2586⟩, ⟨-3962, -4273⟩, ⟨-3954, -808⟩, ⟨-3954, 927⟩, ⟨-3954, 2662⟩, ⟨-3473, 4544⟩,
  ⟨-3462, -3405⟩, ⟨-3453, -1675⟩, ⟨-3453, 59⟩, ⟨-3453, 1794⟩, ⟨-3427, 3544⟩, ⟨-2961, -4273⟩,
  ⟨-2952, -2543⟩, ⟨-2952, -808⟩, ⟨-2952, 927⟩, ⟨-2952, 2662⟩, ⟨-2618, 5066⟩, ⟨-2460, -5140⟩,
  ⟨-2452, -3410⟩, ⟨-2452, -1675⟩, ⟨-2452, 59⟩, ⟨-2452, 1794⟩, ⟨-2433, 3671⟩, ⟨-1951, -4278⟩,
  ⟨-1951, -2543⟩, ⟨-1951, -808⟩, ⟨-1951, 927⟩, ⟨-1951, 2672⟩, ⟨-1819, 4462⟩, ⟨-1720, 5511⟩,
  ⟨-1506, -5446⟩, ⟨-1450, -3410⟩, ⟨-1450, -1675⟩
]

private def w6Tris0 : List TriRow :=
[
  ⟨⟨-5642, -78⟩, ⟨-5642, -78⟩, ⟨-5456, -1675⟩⟩, ⟨⟨-5456, -1675⟩, ⟨-5642, -78⟩, ⟨-5456, -1675⟩⟩,
  ⟨⟨-5455, 1740⟩, ⟨-5642, -78⟩, ⟨-5456, -1675⟩⟩, ⟨⟨-5141, 789⟩, ⟨-3962, -4273⟩, ⟨-2460, -5140⟩⟩,
  ⟨⟨-5040, -2586⟩, ⟨-5456, -1675⟩, ⟨-5040, -2586⟩⟩, ⟨⟨-4956, -808⟩, ⟨-4539, -3454⟩, ⟨-3962, -4273⟩⟩,
  ⟨⟨-4955, 2692⟩, ⟨-4429, 3544⟩, ⟨-4955, 2692⟩⟩, ⟨⟨-4539, -3454⟩, ⟨-5040, -2586⟩, ⟨-4539, -3454⟩⟩,
  ⟨⟨-4455, -1675⟩, ⟨-3962, -4273⟩, ⟨-2460, -5140⟩⟩, ⟨⟨-4455, 59⟩, ⟨-1506, -5446⟩, ⟨-510, -5617⟩⟩,
  ⟨⟨-4455, 1794⟩, ⟨5494, 1686⟩, ⟨5158, 2630⟩⟩, ⟨⟨-4429, 3544⟩, ⟨-3473, 4544⟩, ⟨-4429, 3544⟩⟩,
  ⟨⟨-4038, -2586⟩, ⟨-3962, -4273⟩, ⟨-2460, -5140⟩⟩, ⟨⟨-3962, -4273⟩, ⟨-4539, -3454⟩, ⟨-3962, -4273⟩⟩,
  ⟨⟨-3954, -808⟩, ⟨-1506, -5446⟩, ⟨-510, -5617⟩⟩, ⟨⟨-3954, 927⟩, ⟨4378, -3780⟩, ⟨5050, -2826⟩⟩,
  ⟨⟨-3954, 2662⟩, ⟨1132, 5701⟩, ⟨-753, 5769⟩⟩, ⟨⟨-3473, 4544⟩, ⟨-2618, 5066⟩, ⟨-3473, 4544⟩⟩,
  ⟨⟨-3462, -3405⟩, ⟨-3962, -4273⟩, ⟨-2460, -5140⟩⟩, ⟨⟨-3453, -1675⟩, ⟨-1506, -5446⟩, ⟨-510, -5617⟩⟩,
  ⟨⟨-3453, 59⟩, ⟨1482, -5465⟩, ⟨2915, -4964⟩⟩, ⟨⟨-3453, 1794⟩, ⟨5494, 1686⟩, ⟨5158, 2630⟩⟩,
  ⟨⟨-3427, 3544⟩, ⟨-753, 5769⟩, ⟨-1720, 5511⟩⟩, ⟨⟨-2961, -4273⟩, ⟨-3962, -4273⟩, ⟨-2460, -5140⟩⟩,
  ⟨⟨-2952, -2543⟩, ⟨-1506, -5446⟩, ⟨-510, -5617⟩⟩, ⟨⟨-2952, -808⟩, ⟨1482, -5465⟩, ⟨2915, -4964⟩⟩,
  ⟨⟨-2952, 927⟩, ⟨5050, -2826⟩, ⟨5472, -1696⟩⟩, ⟨⟨-2952, 2662⟩, ⟨2980, 4838⟩, ⟨2079, 5376⟩⟩,
  ⟨⟨-2618, 5066⟩, ⟨-1720, 5511⟩, ⟨-2618, 5066⟩⟩, ⟨⟨-2460, -5140⟩, ⟨-3962, -4273⟩, ⟨-2460, -5140⟩⟩,
  ⟨⟨-2452, -3410⟩, ⟨-1506, -5446⟩, ⟨-510, -5617⟩⟩, ⟨⟨-2452, -1675⟩, ⟨492, -5617⟩, ⟨1482, -5465⟩⟩,
  ⟨⟨-2452, 59⟩, ⟨4378, -3780⟩, ⟨5050, -2826⟩⟩, ⟨⟨-2452, 1794⟩, ⟨5494, 1686⟩, ⟨5158, 2630⟩⟩,
  ⟨⟨-2433, 3671⟩, ⟨1132, 5701⟩, ⟨-753, 5769⟩⟩, ⟨⟨-1951, -4278⟩, ⟨-1506, -5446⟩, ⟨-510, -5617⟩⟩,
  ⟨⟨-1951, -2543⟩, ⟨492, -5617⟩, ⟨1482, -5465⟩⟩, ⟨⟨-1951, -808⟩, ⟨2915, -4964⟩, ⟨4378, -3780⟩⟩,
  ⟨⟨-1951, 927⟩, ⟨5472, -1696⟩, ⟨5811, -283⟩⟩, ⟨⟨-1951, 2672⟩, ⟨4532, 3412⟩, ⟨3749, 4197⟩⟩,
  ⟨⟨-1819, 4462⟩, ⟨1132, 5701⟩, ⟨-753, 5769⟩⟩, ⟨⟨-1720, 5511⟩, ⟨-753, 5769⟩, ⟨-1720, 5511⟩⟩,
  ⟨⟨-1506, -5446⟩, ⟨-2460, -5140⟩, ⟨-1506, -5446⟩⟩, ⟨⟨-1450, -3410⟩, ⟨-510, -5617⟩, ⟨492, -5617⟩⟩,
  ⟨⟨-1450, -1675⟩, ⟨1482, -5465⟩, ⟨2915, -4964⟩⟩
]

private theorem w6_tri_0 : checkTriChunk w6V0 w6Hull w6Pts0 w6Tris0 = true := by decide

private def w6Pts1 : List PtZ :=
[
  ⟨-1450, 59⟩, ⟨-1450, 1794⟩, ⟨-1441, 3534⟩, ⟨-997, -4583⟩, ⟨-949, -2543⟩, ⟨-949, -808⟩,
  ⟨-949, 927⟩, ⟨-949, 2662⟩, ⟨-867, 4774⟩, ⟨-753, 5769⟩, ⟨-510, -5617⟩, ⟨-496, -3716⟩,
  ⟨-448, -1675⟩, ⟨-448, 59⟩, ⟨-448, 1794⟩, ⟨-440, 3536⟩, ⟨-9, -4750⟩, ⟨5, -2849⟩,
  ⟨52, -808⟩, ⟨52, 927⟩, ⟨53, 2663⟩, ⟨63, 4402⟩, ⟨177, 5397⟩, ⟨492, -5617⟩,
  ⟨505, -3716⟩, ⟨505, -1981⟩, ⟨553, 59⟩, ⟨553, 1794⟩, ⟨562, 3534⟩, ⟨981, -4598⟩,
  ⟨1006, -2849⟩, ⟨1006, -1114⟩, ⟨1054, 927⟩, ⟨1054, 2662⟩, ⟨1132, 5701⟩, ⟨1144, 4699⟩,
  ⟨1482, -5465⟩, ⟨1507, -3716⟩, ⟨1507, -1981⟩, ⟨1507, -246⟩, ⟨1555, 1794⟩, ⟨1564, 3524⟩,
  ⟨1982, -4598⟩, ⟨2008, -2849⟩, ⟨2008, -1114⟩
]

private def w6Tris1 : List TriRow :=
[
  ⟨⟨-1450, 59⟩, ⟨5050, -2826⟩, ⟨5472, -1696⟩⟩, ⟨⟨-1450, 1794⟩, ⟨5494, 1686⟩, ⟨5158, 2630⟩⟩,
  ⟨⟨-1441, 3534⟩, ⟨2980, 4838⟩, ⟨2079, 5376⟩⟩, ⟨⟨-997, -4583⟩, ⟨-510, -5617⟩, ⟨492, -5617⟩⟩,
  ⟨⟨-949, -2543⟩, ⟨1482, -5465⟩, ⟨2915, -4964⟩⟩, ⟨⟨-949, -808⟩, ⟨2915, -4964⟩, ⟨4378, -3780⟩⟩,
  ⟨⟨-949, 927⟩, ⟨5472, -1696⟩, ⟨5811, -283⟩⟩, ⟨⟨-949, 2662⟩, ⟨4532, 3412⟩, ⟨3749, 4197⟩⟩,
  ⟨⟨-867, 4774⟩, ⟨1132, 5701⟩, ⟨-753, 5769⟩⟩, ⟨⟨-753, 5769⟩, ⟨1132, 5701⟩, ⟨-753, 5769⟩⟩,
  ⟨⟨-510, -5617⟩, ⟨-1506, -5446⟩, ⟨-510, -5617⟩⟩, ⟨⟨-496, -3716⟩, ⟨492, -5617⟩, ⟨1482, -5465⟩⟩,
  ⟨⟨-448, -1675⟩, ⟨2915, -4964⟩, ⟨4378, -3780⟩⟩, ⟨⟨-448, 59⟩, ⟨5050, -2826⟩, ⟨5472, -1696⟩⟩,
  ⟨⟨-448, 1794⟩, ⟨5494, 1686⟩, ⟨5158, 2630⟩⟩, ⟨⟨-440, 3536⟩, ⟨3749, 4197⟩, ⟨2980, 4838⟩⟩,
  ⟨⟨-9, -4750⟩, ⟨492, -5617⟩, ⟨1482, -5465⟩⟩, ⟨⟨5, -2849⟩, ⟨1482, -5465⟩, ⟨2915, -4964⟩⟩,
  ⟨⟨52, -808⟩, ⟨4378, -3780⟩, ⟨5050, -2826⟩⟩, ⟨⟨52, 927⟩, ⟨5811, -283⟩, ⟨5746, 717⟩⟩,
  ⟨⟨53, 2663⟩, ⟨4532, 3412⟩, ⟨3749, 4197⟩⟩, ⟨⟨63, 4402⟩, ⟨2980, 4838⟩, ⟨2079, 5376⟩⟩,
  ⟨⟨177, 5397⟩, ⟨1132, 5701⟩, ⟨-753, 5769⟩⟩, ⟨⟨492, -5617⟩, ⟨-510, -5617⟩, ⟨492, -5617⟩⟩,
  ⟨⟨505, -3716⟩, ⟨1482, -5465⟩, ⟨2915, -4964⟩⟩, ⟨⟨505, -1981⟩, ⟨2915, -4964⟩, ⟨4378, -3780⟩⟩,
  ⟨⟨553, 59⟩, ⟨5472, -1696⟩, ⟨5811, -283⟩⟩, ⟨⟨553, 1794⟩, ⟨5494, 1686⟩, ⟨5158, 2630⟩⟩,
  ⟨⟨562, 3534⟩, ⟨3749, 4197⟩, ⟨2980, 4838⟩⟩, ⟨⟨981, -4598⟩, ⟨1482, -5465⟩, ⟨2915, -4964⟩⟩,
  ⟨⟨1006, -2849⟩, ⟨2915, -4964⟩, ⟨4378, -3780⟩⟩, ⟨⟨1006, -1114⟩, ⟨4378, -3780⟩, ⟨5050, -2826⟩⟩,
  ⟨⟨1054, 927⟩, ⟨5811, -283⟩, ⟨5746, 717⟩⟩, ⟨⟨1054, 2662⟩, ⟨5158, 2630⟩, ⟨4532, 3412⟩⟩,
  ⟨⟨1132, 5701⟩, ⟨2079, 5376⟩, ⟨1132, 5701⟩⟩, ⟨⟨1144, 4699⟩, ⟨2980, 4838⟩, ⟨2079, 5376⟩⟩,
  ⟨⟨1482, -5465⟩, ⟨492, -5617⟩, ⟨1482, -5465⟩⟩, ⟨⟨1507, -3716⟩, ⟨2915, -4964⟩, ⟨4378, -3780⟩⟩,
  ⟨⟨1507, -1981⟩, ⟨4378, -3780⟩, ⟨5050, -2826⟩⟩, ⟨⟨1507, -246⟩, ⟨5472, -1696⟩, ⟨5811, -283⟩⟩,
  ⟨⟨1555, 1794⟩, ⟨5494, 1686⟩, ⟨5158, 2630⟩⟩, ⟨⟨1564, 3524⟩, ⟨4532, 3412⟩, ⟨3749, 4197⟩⟩,
  ⟨⟨1982, -4598⟩, ⟨1482, -5465⟩, ⟨2915, -4964⟩⟩, ⟨⟨2008, -2849⟩, ⟨2915, -4964⟩, ⟨4378, -3780⟩⟩,
  ⟨⟨2008, -1114⟩, ⟨5050, -2826⟩, ⟨5472, -1696⟩⟩
]

private theorem w6_tri_1 : checkTriChunk w6V0 w6Hull w6Pts1 w6Tris1 = true := by decide

private def w6Pts2 : List PtZ :=
[
  ⟨2008, 621⟩, ⟨2064, 2657⟩, ⟨2079, 5376⟩, ⟨2092, 4375⟩, ⟨2509, -3716⟩, ⟨2509, -1981⟩,
  ⟨2509, -246⟩, ⟨2509, 1488⟩, ⟨2593, 3508⟩, ⟨2915, -4964⟩, ⟨2980, 4838⟩, ⟨3009, -2849⟩,
  ⟨3009, -1114⟩, ⟨3009, 621⟩, ⟨3022, 2363⟩, ⟨3431, -4106⟩, ⟨3510, -1981⟩, ⟨3510, -246⟩,
  ⟨3510, 1488⟩, ⟨3550, 3214⟩, ⟨3749, 4197⟩, ⟨4011, -2849⟩, ⟨4011, -1114⟩, ⟨4011, 621⟩,
  ⟨4176, 2432⟩, ⟨4378, -3780⟩, ⟨4512, -1981⟩, ⟨4512, 1488⟩, ⟨4532, 3412⟩, ⟨4906, 171⟩,
  ⟨4971, -829⟩, ⟨5050, -2826⟩, ⟨5158, 2630⟩, ⟨5472, -1696⟩, ⟨5494, 1686⟩, ⟨5746, 717⟩,
  ⟨5811, -283⟩
]

private def w6Tris2 : List TriRow :=
[
  ⟨⟨2008, 621⟩, ⟨5811, -283⟩, ⟨5746, 717⟩⟩, ⟨⟨2064, 2657⟩, ⟨5158, 2630⟩, ⟨4532, 3412⟩⟩,
  ⟨⟨2079, 5376⟩, ⟨2980, 4838⟩, ⟨2079, 5376⟩⟩, ⟨⟨2092, 4375⟩, ⟨3749, 4197⟩, ⟨2980, 4838⟩⟩,
  ⟨⟨2509, -3716⟩, ⟨2915, -4964⟩, ⟨4378, -3780⟩⟩, ⟨⟨2509, -1981⟩, ⟨4378, -3780⟩, ⟨5050, -2826⟩⟩,
  ⟨⟨2509, -246⟩, ⟨5472, -1696⟩, ⟨5811, -283⟩⟩, ⟨⟨2509, 1488⟩, ⟨5746, 717⟩, ⟨5494, 1686⟩⟩,
  ⟨⟨2593, 3508⟩, ⟨4532, 3412⟩, ⟨3749, 4197⟩⟩, ⟨⟨2915, -4964⟩, ⟨1482, -5465⟩, ⟨2915, -4964⟩⟩,
  ⟨⟨2980, 4838⟩, ⟨3749, 4197⟩, ⟨2980, 4838⟩⟩, ⟨⟨3009, -2849⟩, ⟨4378, -3780⟩, ⟨5050, -2826⟩⟩,
  ⟨⟨3009, -1114⟩, ⟨5050, -2826⟩, ⟨5472, -1696⟩⟩, ⟨⟨3009, 621⟩, ⟨5811, -283⟩, ⟨5746, 717⟩⟩,
  ⟨⟨3022, 2363⟩, ⟨5494, 1686⟩, ⟨5158, 2630⟩⟩, ⟨⟨3431, -4106⟩, ⟨2915, -4964⟩, ⟨4378, -3780⟩⟩,
  ⟨⟨3510, -1981⟩, ⟨5050, -2826⟩, ⟨5472, -1696⟩⟩, ⟨⟨3510, -246⟩, ⟨5472, -1696⟩, ⟨5811, -283⟩⟩,
  ⟨⟨3510, 1488⟩, ⟨5746, 717⟩, ⟨5494, 1686⟩⟩, ⟨⟨3550, 3214⟩, ⟨5158, 2630⟩, ⟨4532, 3412⟩⟩,
  ⟨⟨3749, 4197⟩, ⟨4532, 3412⟩, ⟨3749, 4197⟩⟩, ⟨⟨4011, -2849⟩, ⟨4378, -3780⟩, ⟨5050, -2826⟩⟩,
  ⟨⟨4011, -1114⟩, ⟨5472, -1696⟩, ⟨5811, -283⟩⟩, ⟨⟨4011, 621⟩, ⟨5811, -283⟩, ⟨5746, 717⟩⟩,
  ⟨⟨4176, 2432⟩, ⟨5494, 1686⟩, ⟨5158, 2630⟩⟩, ⟨⟨4378, -3780⟩, ⟨2915, -4964⟩, ⟨4378, -3780⟩⟩,
  ⟨⟨4512, -1981⟩, ⟨5050, -2826⟩, ⟨5472, -1696⟩⟩, ⟨⟨4512, 1488⟩, ⟨5746, 717⟩, ⟨5494, 1686⟩⟩,
  ⟨⟨4532, 3412⟩, ⟨5158, 2630⟩, ⟨4532, 3412⟩⟩, ⟨⟨4906, 171⟩, ⟨5811, -283⟩, ⟨5746, 717⟩⟩,
  ⟨⟨4971, -829⟩, ⟨5472, -1696⟩, ⟨5811, -283⟩⟩, ⟨⟨5050, -2826⟩, ⟨4378, -3780⟩, ⟨5050, -2826⟩⟩,
  ⟨⟨5158, 2630⟩, ⟨5494, 1686⟩, ⟨5158, 2630⟩⟩, ⟨⟨5472, -1696⟩, ⟨5050, -2826⟩, ⟨5472, -1696⟩⟩,
  ⟨⟨5494, 1686⟩, ⟨5746, 717⟩, ⟨5494, 1686⟩⟩, ⟨⟨5746, 717⟩, ⟨5811, -283⟩, ⟨5746, 717⟩⟩,
  ⟨⟨5811, -283⟩, ⟨5472, -1696⟩, ⟨5811, -283⟩⟩
]

private theorem w6_tri_2 : checkTriChunk w6V0 w6Hull w6Pts2 w6Tris2 = true := by decide


private def w6Pts : List PtZ := w6Pts0 ++ w6Pts1 ++ w6Pts2

private theorem w6_len : w6Pts.length = 127 := by
  simp only [w6Pts, List.length_append]
  have h0 : w6Pts0.length = 45 := by decide
  have h1 : w6Pts1.length = 45 := by decide
  have h2 : w6Pts2.length = 37 := by decide
  omega
private theorem w6_sorted : checkXSorted w6Pts = true := by decide
private theorem w6_sep : checkAllSep 1000 1000000 w6Pts = true := by decide
private theorem w6_diam : checkAllDiam 131214989 w6Hull = true := by decide
private theorem w6_v0_mem : w6V0 ∈ w6Hull := by decide

/-- **Explicit `k = 6` (`n = 127`) Refutation of Curved-Hex Optimality:**
`minDiam 127 < 1 / sin (π / 36)` (zero `native_decide`, zero `set_option`). -/
theorem minDiam_127_lt_curvedHex_six : minDiam 127 < 1 / Real.sin (Real.pi / 36) := by
  have hQ : (0 : Int) < 1000 := by decide
  have hD2 : (0 : Int) ≤ 131214989 := by decide
  have hsub : ∀ p ∈ w6Pts, ptOfZ 1000 p ∈ convexHull ℝ (hullSet 1000 w6Hull) := by
    intro p hp
    have hsplit : p ∈ w6Pts0 ∨ p ∈ w6Pts1 ∨ p ∈ w6Pts2 := by
      simpa [w6Pts, List.mem_append, or_assoc] using hp
    rcases hsplit with h0 | h1 | h2
    · exact mem_convexHull_of_checkTriChunk hQ w6_v0_mem w6_tri_0 p h0
    · exact mem_convexHull_of_checkTriChunk hQ w6_v0_mem w6_tri_1 p h1
    · exact mem_convexHull_of_checkTriChunk hQ w6_v0_mem w6_tri_2 p h2
  have hle := minDiam_le_of_certified_witness hQ hD2 w6_sorted w6_sep w6_diam hsub
  rw [w6_len] at hle
  have hsin_pos : 0 < Real.sin (Real.pi / 36) := by
    have h := CurvedHex.sin_pi_div_6k_pos (k := 6) (by decide)
    have h36 : (6 * ((6 : ℕ) : ℝ)) = 36 := by norm_num
    rwa [h36] at h
  have hsin_lt : Real.sin (Real.pi / 36) < (3.1416 : ℝ) / 36 := by
    have h1 : Real.sin (Real.pi / 36) < Real.pi / 36 := Real.sin_lt (by positivity)
    have h2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    linarith
  have hlt : Real.sqrt (131214989 : ℝ) / (1000 : ℝ) < 1 / Real.sin (Real.pi / 36) := by
    rw [lt_div_iff₀ hsin_pos]
    have hsq : Real.sqrt (131214989 : ℝ) ^ 2 = (131214989 : ℝ) := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt (131214989 : ℝ) := Real.sqrt_nonneg _
    have hsqrt_lt : Real.sqrt (131214989 : ℝ) < (11455 : ℝ) := by nlinarith
    nlinarith
  exact lt_of_le_of_lt (by simpa using hle) hlt

/-! ### 4. Exact Integer Witness for `k = 7` (`n = 169`, `Q = 500`, `D2 = 44,383,265`) -/

private def w7V0 : PtZ := ⟨-73, 3373⟩

private def w7Hull : List PtZ :=
[
  ⟨-73, 3373⟩, ⟨-882, 3222⟩, ⟨-1344, 3027⟩, ⟨-2094, 2616⟩, ⟨-2446, 2259⟩, ⟨-2752, 1857⟩,
  ⟨-2992, 1417⟩, ⟨-3180, 952⟩, ⟨-3328, 175⟩, ⟨-3208, -761⟩, ⟨-3057, -1368⟩, ⟨-2796, -1874⟩,
  ⟨-2414, -2345⟩, ⟨-2039, -2678⟩, ⟨-1257, -3102⟩, ⟨-769, -3216⟩, ⟨-273, -3286⟩, ⟨241, -3281⟩,
  ⟨741, -3239⟩, ⟨1476, -3008⟩, ⟨2242, -2441⟩, ⟨2704, -1966⟩, ⟨2975, -1544⟩, ⟨3214, -918⟩,
  ⟨3307, -425⟩, ⟨3323, 548⟩, ⟨3158, 1022⟩, ⟨2925, 1539⟩, ⟨2652, 1960⟩, ⟨2190, 2469⟩,
  ⟨1791, 2772⟩, ⟨1358, 3025⟩, ⟨504, 3322⟩
]

private def w7Pts0 : List PtZ :=
[
  ⟨-3328, 175⟩, ⟨-3208, -761⟩, ⟨-3180, 952⟩, ⟨-3099, -271⟩, ⟨-3057, -1368⟩, ⟨-2992, 1417⟩,
  ⟨-2951, 505⟩, ⟨-2796, -1874⟩, ⟨-2752, -969⟩, ⟨-2752, 1857⟩, ⟨-2721, 59⟩, ⟨-2679, 927⟩,
  ⟨-2643, -480⟩, ⟨-2559, -1432⟩, ⟨-2491, 1392⟩, ⟨-2450, 481⟩, ⟨-2446, 2259⟩, ⟨-2414, -2345⟩,
  ⟨-2294, -1858⟩, ⟨-2264, -855⟩, ⟨-2222, 13⟩, ⟨-2218, 1813⟩, ⟨-2178, 902⟩, ⟨-2094, 2616⟩,
  ⟨-2070, -1321⟩, ⟨-2039, -2678⟩, ⟨-1993, -433⟩, ⟨-1989, 1367⟩, ⟨-1950, 434⟩, ⟨-1866, 2169⟩,
  ⟨-1805, -1747⟩, ⟨-1781, -2248⟩, ⟨-1763, -879⟩, ⟨-1721, -12⟩, ⟨-1679, 856⟩, ⟨-1636, 1723⟩,
  ⟨-1593, 2592⟩, ⟨-1538, -2686⟩, ⟨-1534, -1325⟩, ⟨-1492, -458⟩, ⟨-1449, 410⟩, ⟨-1407, 1278⟩,
  ⟨-1365, 2145⟩, ⟨-1344, 3027⟩, ⟨-1305, -1771⟩
]

private def w7Tris0 : List TriRow :=
[
  ⟨⟨-3328, 175⟩, ⟨-3180, 952⟩, ⟨-3328, 175⟩⟩, ⟨⟨-3208, -761⟩, ⟨-3328, 175⟩, ⟨-3208, -761⟩⟩,
  ⟨⟨-3180, 952⟩, ⟨-2992, 1417⟩, ⟨-3180, 952⟩⟩, ⟨⟨-3099, -271⟩, ⟨-3328, 175⟩, ⟨-3208, -761⟩⟩,
  ⟨⟨-3057, -1368⟩, ⟨-3208, -761⟩, ⟨-3057, -1368⟩⟩, ⟨⟨-2992, 1417⟩, ⟨-2752, 1857⟩, ⟨-2992, 1417⟩⟩,
  ⟨⟨-2951, 505⟩, ⟨-3328, 175⟩, ⟨-3208, -761⟩⟩, ⟨⟨-2796, -1874⟩, ⟨-3057, -1368⟩, ⟨-2796, -1874⟩⟩,
  ⟨⟨-2752, -969⟩, ⟨-3057, -1368⟩, ⟨-2796, -1874⟩⟩, ⟨⟨-2752, 1857⟩, ⟨-2446, 2259⟩, ⟨-2752, 1857⟩⟩,
  ⟨⟨-2721, 59⟩, ⟨-3328, 175⟩, ⟨-3208, -761⟩⟩, ⟨⟨-2679, 927⟩, ⟨-3180, 952⟩, ⟨-3328, 175⟩⟩,
  ⟨⟨-2643, -480⟩, ⟨-3208, -761⟩, ⟨-3057, -1368⟩⟩, ⟨⟨-2559, -1432⟩, ⟨-2796, -1874⟩, ⟨-2414, -2345⟩⟩,
  ⟨⟨-2491, 1392⟩, ⟨-3180, 952⟩, ⟨-3328, 175⟩⟩, ⟨⟨-2450, 481⟩, ⟨-3328, 175⟩, ⟨-3208, -761⟩⟩,
  ⟨⟨-2446, 2259⟩, ⟨-2094, 2616⟩, ⟨-2446, 2259⟩⟩, ⟨⟨-2414, -2345⟩, ⟨-2796, -1874⟩, ⟨-2414, -2345⟩⟩,
  ⟨⟨-2294, -1858⟩, ⟨-2796, -1874⟩, ⟨-2414, -2345⟩⟩, ⟨⟨-2264, -855⟩, ⟨-2796, -1874⟩, ⟨-2414, -2345⟩⟩,
  ⟨⟨-2222, 13⟩, ⟨-3208, -761⟩, ⟨-3057, -1368⟩⟩, ⟨⟨-2218, 1813⟩, ⟨-2992, 1417⟩, ⟨-3180, 952⟩⟩,
  ⟨⟨-2178, 902⟩, ⟨-3328, 175⟩, ⟨-3208, -761⟩⟩, ⟨⟨-2094, 2616⟩, ⟨-1344, 3027⟩, ⟨-2094, 2616⟩⟩,
  ⟨⟨-2070, -1321⟩, ⟨-2796, -1874⟩, ⟨-2414, -2345⟩⟩, ⟨⟨-2039, -2678⟩, ⟨-2414, -2345⟩, ⟨-2039, -2678⟩⟩,
  ⟨⟨-1993, -433⟩, ⟨-2796, -1874⟩, ⟨-2414, -2345⟩⟩, ⟨⟨-1989, 1367⟩, ⟨-3328, 175⟩, ⟨-3208, -761⟩⟩,
  ⟨⟨-1950, 434⟩, ⟨-3208, -761⟩, ⟨-3057, -1368⟩⟩, ⟨⟨-1866, 2169⟩, ⟨-2992, 1417⟩, ⟨-3180, 952⟩⟩,
  ⟨⟨-1805, -1747⟩, ⟨-2414, -2345⟩, ⟨-2039, -2678⟩⟩, ⟨⟨-1781, -2248⟩, ⟨-2039, -2678⟩, ⟨-1257, -3102⟩⟩,
  ⟨⟨-1763, -879⟩, ⟨-2414, -2345⟩, ⟨-2039, -2678⟩⟩, ⟨⟨-1721, -12⟩, ⟨-2796, -1874⟩, ⟨-2414, -2345⟩⟩,
  ⟨⟨-1679, 856⟩, ⟨-3208, -761⟩, ⟨-3057, -1368⟩⟩, ⟨⟨-1636, 1723⟩, ⟨-3328, 175⟩, ⟨-3208, -761⟩⟩,
  ⟨⟨-1593, 2592⟩, ⟨-2446, 2259⟩, ⟨-2752, 1857⟩⟩, ⟨⟨-1538, -2686⟩, ⟨-2039, -2678⟩, ⟨-1257, -3102⟩⟩,
  ⟨⟨-1534, -1325⟩, ⟨-2039, -2678⟩, ⟨-1257, -3102⟩⟩, ⟨⟨-1492, -458⟩, ⟨-2414, -2345⟩, ⟨-2039, -2678⟩⟩,
  ⟨⟨-1449, 410⟩, ⟨-2796, -1874⟩, ⟨-2414, -2345⟩⟩, ⟨⟨-1407, 1278⟩, ⟨-3208, -761⟩, ⟨-3057, -1368⟩⟩,
  ⟨⟨-1365, 2145⟩, ⟨-3180, 952⟩, ⟨-3328, 175⟩⟩, ⟨⟨-1344, 3027⟩, ⟨-882, 3222⟩, ⟨-1344, 3027⟩⟩,
  ⟨⟨-1305, -1771⟩, ⟨-2039, -2678⟩, ⟨-1257, -3102⟩⟩
]

private theorem w7_tri_0 : checkTriChunk w7V0 w7Hull w7Pts0 w7Tris0 = true := by decide

private def w7Pts1 : List PtZ :=
[
  ⟨-1262, -904⟩, ⟨-1257, -3102⟩, ⟨-1257, -2270⟩, ⟨-1220, -36⟩, ⟨-1178, 832⟩, ⟨-1136, 1699⟩,
  ⟨-1091, 2594⟩, ⟨-1033, -1349⟩, ⟨-991, -482⟩, ⟨-977, -2686⟩, ⟨-948, 386⟩, ⟨-906, 1253⟩,
  ⟨-882, 3222⟩, ⟨-864, 2121⟩, ⟨-804, -1795⟩, ⟨-769, -3216⟩, ⟨-761, -928⟩, ⟨-719, -60⟩,
  ⟨-681, -2282⟩, ⟨-677, 807⟩, ⟨-635, 1675⟩, ⟨-592, 2542⟩, ⟨-532, -1374⟩, ⟨-490, -506⟩,
  ⟨-489, -2801⟩, ⟨-447, 361⟩, ⟨-425, 3015⟩, ⟨-405, 1229⟩, ⟨-363, 2096⟩, ⟨-311, -1889⟩,
  ⟨-273, -3286⟩, ⟨-260, -952⟩, ⟨-218, -85⟩, ⟨-188, -2375⟩, ⟨-176, 783⟩, ⟨-134, 1650⟩,
  ⟨-92, 2518⟩, ⟨-73, 3373⟩, ⟨-31, -1398⟩, ⟨11, -531⟩, ⟨12, -2835⟩, ⟨53, 337⟩,
  ⟨96, 1204⟩, ⟨138, 2072⟩, ⟨180, 2940⟩
]

private def w7Tris1 : List TriRow :=
[
  ⟨⟨-1262, -904⟩, ⟨-2039, -2678⟩, ⟨-1257, -3102⟩⟩, ⟨⟨-1257, -3102⟩, ⟨-2039, -2678⟩, ⟨-1257, -3102⟩⟩,
  ⟨⟨-1257, -2270⟩, ⟨-2039, -2678⟩, ⟨-1257, -3102⟩⟩, ⟨⟨-1220, -36⟩, ⟨-2414, -2345⟩, ⟨-2039, -2678⟩⟩,
  ⟨⟨-1178, 832⟩, ⟨-2796, -1874⟩, ⟨-2414, -2345⟩⟩, ⟨⟨-1136, 1699⟩, ⟨-3208, -761⟩, ⟨-3057, -1368⟩⟩,
  ⟨⟨-1091, 2594⟩, ⟨-2992, 1417⟩, ⟨-3180, 952⟩⟩, ⟨⟨-1033, -1349⟩, ⟨-2039, -2678⟩, ⟨-1257, -3102⟩⟩,
  ⟨⟨-991, -482⟩, ⟨-2039, -2678⟩, ⟨-1257, -3102⟩⟩, ⟨⟨-977, -2686⟩, ⟨-1257, -3102⟩, ⟨-769, -3216⟩⟩,
  ⟨⟨-948, 386⟩, ⟨-2039, -2678⟩, ⟨-1257, -3102⟩⟩, ⟨⟨-906, 1253⟩, ⟨-2414, -2345⟩, ⟨-2039, -2678⟩⟩,
  ⟨⟨-882, 3222⟩, ⟨-882, 3222⟩, ⟨-1344, 3027⟩⟩, ⟨⟨-864, 2121⟩, ⟨-3208, -761⟩, ⟨-3057, -1368⟩⟩,
  ⟨⟨-804, -1795⟩, ⟨-1257, -3102⟩, ⟨-769, -3216⟩⟩, ⟨⟨-769, -3216⟩, ⟨-1257, -3102⟩, ⟨-769, -3216⟩⟩,
  ⟨⟨-761, -928⟩, ⟨-1257, -3102⟩, ⟨-769, -3216⟩⟩, ⟨⟨-719, -60⟩, ⟨-2039, -2678⟩, ⟨-1257, -3102⟩⟩,
  ⟨⟨-681, -2282⟩, ⟨-1257, -3102⟩, ⟨-769, -3216⟩⟩, ⟨⟨-677, 807⟩, ⟨-2039, -2678⟩, ⟨-1257, -3102⟩⟩,
  ⟨⟨-635, 1675⟩, ⟨-2414, -2345⟩, ⟨-2039, -2678⟩⟩, ⟨⟨-592, 2542⟩, ⟨-3057, -1368⟩, ⟨-2796, -1874⟩⟩,
  ⟨⟨-532, -1374⟩, ⟨-769, -3216⟩, ⟨-273, -3286⟩⟩, ⟨⟨-490, -506⟩, ⟨-1257, -3102⟩, ⟨-769, -3216⟩⟩,
  ⟨⟨-489, -2801⟩, ⟨-769, -3216⟩, ⟨-273, -3286⟩⟩, ⟨⟨-447, 361⟩, ⟨-1257, -3102⟩, ⟨-769, -3216⟩⟩,
  ⟨⟨-425, 3015⟩, ⟨-3328, 175⟩, ⟨-3208, -761⟩⟩, ⟨⟨-405, 1229⟩, ⟨-1257, -3102⟩, ⟨-769, -3216⟩⟩,
  ⟨⟨-363, 2096⟩, ⟨-2039, -2678⟩, ⟨-1257, -3102⟩⟩, ⟨⟨-311, -1889⟩, ⟨-769, -3216⟩, ⟨-273, -3286⟩⟩,
  ⟨⟨-273, -3286⟩, ⟨-769, -3216⟩, ⟨-273, -3286⟩⟩, ⟨⟨-260, -952⟩, ⟨-769, -3216⟩, ⟨-273, -3286⟩⟩,
  ⟨⟨-218, -85⟩, ⟨-769, -3216⟩, ⟨-273, -3286⟩⟩, ⟨⟨-188, -2375⟩, ⟨-273, -3286⟩, ⟨241, -3281⟩⟩,
  ⟨⟨-176, 783⟩, ⟨-769, -3216⟩, ⟨-273, -3286⟩⟩, ⟨⟨-134, 1650⟩, ⟨-769, -3216⟩, ⟨-273, -3286⟩⟩,
  ⟨⟨-92, 2518⟩, ⟨-273, -3286⟩, ⟨241, -3281⟩⟩, ⟨⟨-73, 3373⟩, ⟨-882, 3222⟩, ⟨-1344, 3027⟩⟩,
  ⟨⟨-31, -1398⟩, ⟨-273, -3286⟩, ⟨241, -3281⟩⟩, ⟨⟨11, -531⟩, ⟨-273, -3286⟩, ⟨241, -3281⟩⟩,
  ⟨⟨12, -2835⟩, ⟨-273, -3286⟩, ⟨241, -3281⟩⟩, ⟨⟨53, 337⟩, ⟨-273, -3286⟩, ⟨241, -3281⟩⟩,
  ⟨⟨96, 1204⟩, ⟨241, -3281⟩, ⟨741, -3239⟩⟩, ⟨⟨138, 2072⟩, ⟨741, -3239⟩, ⟨1476, -3008⟩⟩,
  ⟨⟨180, 2940⟩, ⟨2704, -1966⟩, ⟨2975, -1544⟩⟩
]

private theorem w7_tri_1 : checkTriChunk w7V0 w7Hull w7Pts1 w7Tris1 = true := by decide

private def w7Pts2 : List PtZ :=
[
  ⟨198, -1844⟩, ⟨241, -3281⟩, ⟨241, -977⟩, ⟨283, -109⟩, ⟨312, -2333⟩, ⟨325, 758⟩,
  ⟨367, 1626⟩, ⟨409, 2494⟩, ⟨470, -1423⟩, ⟨504, 3322⟩, ⟨511, -2793⟩, ⟨512, -555⟩,
  ⟨554, 312⟩, ⟨597, 1180⟩, ⟨639, 2048⟩, ⟨699, -1869⟩, ⟨741, -3239⟩, ⟨742, -1001⟩,
  ⟨784, -133⟩, ⟨813, -2357⟩, ⟨826, 734⟩, ⟨859, 2968⟩, ⟨868, 1602⟩, ⟨910, 2469⟩,
  ⟨971, -1447⟩, ⟨1012, -2817⟩, ⟨1013, -579⟩, ⟨1055, 288⟩, ⟨1097, 1156⟩, ⟨1140, 2023⟩,
  ⟨1200, -1893⟩, ⟨1242, -1025⟩, ⟨1285, -158⟩, ⟨1314, -2382⟩, ⟨1327, 710⟩, ⟨1358, 3025⟩,
  ⟨1369, 1577⟩, ⟨1411, 2445⟩, ⟨1472, -1471⟩, ⟨1476, -3008⟩, ⟨1514, -604⟩, ⟨1556, 264⟩,
  ⟨1598, 1131⟩, ⟨1641, 1999⟩, ⟨1726, -2097⟩
]

private def w7Tris2 : List TriRow :=
[
  ⟨⟨198, -1844⟩, ⟨241, -3281⟩, ⟨741, -3239⟩⟩, ⟨⟨241, -3281⟩, ⟨-273, -3286⟩, ⟨241, -3281⟩⟩,
  ⟨⟨241, -977⟩, ⟨241, -3281⟩, ⟨741, -3239⟩⟩, ⟨⟨283, -109⟩, ⟨241, -3281⟩, ⟨741, -3239⟩⟩,
  ⟨⟨312, -2333⟩, ⟨241, -3281⟩, ⟨741, -3239⟩⟩, ⟨⟨325, 758⟩, ⟨741, -3239⟩, ⟨1476, -3008⟩⟩,
  ⟨⟨367, 1626⟩, ⟨1476, -3008⟩, ⟨2242, -2441⟩⟩, ⟨⟨409, 2494⟩, ⟨2704, -1966⟩, ⟨2975, -1544⟩⟩,
  ⟨⟨470, -1423⟩, ⟨241, -3281⟩, ⟨741, -3239⟩⟩, ⟨⟨504, 3322⟩, ⟨1358, 3025⟩, ⟨504, 3322⟩⟩,
  ⟨⟨511, -2793⟩, ⟨241, -3281⟩, ⟨741, -3239⟩⟩, ⟨⟨512, -555⟩, ⟨741, -3239⟩, ⟨1476, -3008⟩⟩,
  ⟨⟨554, 312⟩, ⟨741, -3239⟩, ⟨1476, -3008⟩⟩, ⟨⟨597, 1180⟩, ⟨1476, -3008⟩, ⟨2242, -2441⟩⟩,
  ⟨⟨639, 2048⟩, ⟨2704, -1966⟩, ⟨2975, -1544⟩⟩, ⟨⟨699, -1869⟩, ⟨741, -3239⟩, ⟨1476, -3008⟩⟩,
  ⟨⟨741, -3239⟩, ⟨241, -3281⟩, ⟨741, -3239⟩⟩, ⟨⟨742, -1001⟩, ⟨741, -3239⟩, ⟨1476, -3008⟩⟩,
  ⟨⟨784, -133⟩, ⟨1476, -3008⟩, ⟨2242, -2441⟩⟩, ⟨⟨813, -2357⟩, ⟨741, -3239⟩, ⟨1476, -3008⟩⟩,
  ⟨⟨826, 734⟩, ⟨1476, -3008⟩, ⟨2242, -2441⟩⟩, ⟨⟨859, 2968⟩, ⟨2652, 1960⟩, ⟨2190, 2469⟩⟩,
  ⟨⟨868, 1602⟩, ⟨2704, -1966⟩, ⟨2975, -1544⟩⟩, ⟨⟨910, 2469⟩, ⟨3307, -425⟩, ⟨3323, 548⟩⟩,
  ⟨⟨971, -1447⟩, ⟨741, -3239⟩, ⟨1476, -3008⟩⟩, ⟨⟨1012, -2817⟩, ⟨741, -3239⟩, ⟨1476, -3008⟩⟩,
  ⟨⟨1013, -579⟩, ⟨1476, -3008⟩, ⟨2242, -2441⟩⟩, ⟨⟨1055, 288⟩, ⟨1476, -3008⟩, ⟨2242, -2441⟩⟩,
  ⟨⟨1097, 1156⟩, ⟨2704, -1966⟩, ⟨2975, -1544⟩⟩, ⟨⟨1140, 2023⟩, ⟨3307, -425⟩, ⟨3323, 548⟩⟩,
  ⟨⟨1200, -1893⟩, ⟨741, -3239⟩, ⟨1476, -3008⟩⟩, ⟨⟨1242, -1025⟩, ⟨1476, -3008⟩, ⟨2242, -2441⟩⟩,
  ⟨⟨1285, -158⟩, ⟨1476, -3008⟩, ⟨2242, -2441⟩⟩, ⟨⟨1314, -2382⟩, ⟨741, -3239⟩, ⟨1476, -3008⟩⟩,
  ⟨⟨1327, 710⟩, ⟨2704, -1966⟩, ⟨2975, -1544⟩⟩, ⟨⟨1358, 3025⟩, ⟨1791, 2772⟩, ⟨1358, 3025⟩⟩,
  ⟨⟨1369, 1577⟩, ⟨3214, -918⟩, ⟨3307, -425⟩⟩, ⟨⟨1411, 2445⟩, ⟨3158, 1022⟩, ⟨2925, 1539⟩⟩,
  ⟨⟨1472, -1471⟩, ⟨1476, -3008⟩, ⟨2242, -2441⟩⟩, ⟨⟨1476, -3008⟩, ⟨741, -3239⟩, ⟨1476, -3008⟩⟩,
  ⟨⟨1514, -604⟩, ⟨2242, -2441⟩, ⟨2704, -1966⟩⟩, ⟨⟨1556, 264⟩, ⟨2704, -1966⟩, ⟨2975, -1544⟩⟩,
  ⟨⟨1598, 1131⟩, ⟨2975, -1544⟩, ⟨3214, -918⟩⟩, ⟨⟨1641, 1999⟩, ⟨3323, 548⟩, ⟨3158, 1022⟩⟩,
  ⟨⟨1726, -2097⟩, ⟨1476, -3008⟩, ⟨2242, -2441⟩⟩
]

private theorem w7_tri_2 : checkTriChunk w7V0 w7Hull w7Pts2 w7Tris2 = true := by decide

private def w7Pts3 : List PtZ :=
[
  ⟨1743, -1050⟩, ⟨1766, -2599⟩, ⟨1786, -182⟩, ⟨1791, 2772⟩, ⟨1828, 685⟩, ⟨1870, 1553⟩,
  ⟨1973, -1496⟩, ⟨2015, -628⟩, ⟨2057, 239⟩, ⟨2099, 1107⟩, ⟨2150, 1969⟩, ⟨2190, 2469⟩,
  ⟨2203, -1941⟩, ⟨2242, -2441⟩, ⟨2244, -1074⟩, ⟨2286, -207⟩, ⟨2329, 661⟩, ⟨2380, 1523⟩,
  ⟨2475, -1520⟩, ⟨2516, -653⟩, ⟨2558, 215⟩, ⟨2652, 1960⟩, ⟨2665, 1110⟩, ⟨2704, -1966⟩,
  ⟨2746, -1098⟩, ⟨2787, -231⟩, ⟨2830, 637⟩, ⟨2925, 1539⟩, ⟨2975, -1544⟩, ⟨3158, 1022⟩,
  ⟨3193, 64⟩, ⟨3214, -918⟩, ⟨3307, -425⟩, ⟨3323, 548⟩
]

private def w7Tris3 : List TriRow :=
[
  ⟨⟨1743, -1050⟩, ⟨2242, -2441⟩, ⟨2704, -1966⟩⟩, ⟨⟨1766, -2599⟩, ⟨1476, -3008⟩, ⟨2242, -2441⟩⟩,
  ⟨⟨1786, -182⟩, ⟨2704, -1966⟩, ⟨2975, -1544⟩⟩, ⟨⟨1791, 2772⟩, ⟨2190, 2469⟩, ⟨1791, 2772⟩⟩,
  ⟨⟨1828, 685⟩, ⟨2975, -1544⟩, ⟨3214, -918⟩⟩, ⟨⟨1870, 1553⟩, ⟨3307, -425⟩, ⟨3323, 548⟩⟩,
  ⟨⟨1973, -1496⟩, ⟨2242, -2441⟩, ⟨2704, -1966⟩⟩, ⟨⟨2015, -628⟩, ⟨2704, -1966⟩, ⟨2975, -1544⟩⟩,
  ⟨⟨2057, 239⟩, ⟨2975, -1544⟩, ⟨3214, -918⟩⟩, ⟨⟨2099, 1107⟩, ⟨3307, -425⟩, ⟨3323, 548⟩⟩,
  ⟨⟨2150, 1969⟩, ⟨3158, 1022⟩, ⟨2925, 1539⟩⟩, ⟨⟨2190, 2469⟩, ⟨2652, 1960⟩, ⟨2190, 2469⟩⟩,
  ⟨⟨2203, -1941⟩, ⟨2242, -2441⟩, ⟨2704, -1966⟩⟩, ⟨⟨2242, -2441⟩, ⟨1476, -3008⟩, ⟨2242, -2441⟩⟩,
  ⟨⟨2244, -1074⟩, ⟨2704, -1966⟩, ⟨2975, -1544⟩⟩, ⟨⟨2286, -207⟩, ⟨2975, -1544⟩, ⟨3214, -918⟩⟩,
  ⟨⟨2329, 661⟩, ⟨3214, -918⟩, ⟨3307, -425⟩⟩, ⟨⟨2380, 1523⟩, ⟨3323, 548⟩, ⟨3158, 1022⟩⟩,
  ⟨⟨2475, -1520⟩, ⟨2704, -1966⟩, ⟨2975, -1544⟩⟩, ⟨⟨2516, -653⟩, ⟨2975, -1544⟩, ⟨3214, -918⟩⟩,
  ⟨⟨2558, 215⟩, ⟨3214, -918⟩, ⟨3307, -425⟩⟩, ⟨⟨2652, 1960⟩, ⟨2925, 1539⟩, ⟨2652, 1960⟩⟩,
  ⟨⟨2665, 1110⟩, ⟨3323, 548⟩, ⟨3158, 1022⟩⟩, ⟨⟨2704, -1966⟩, ⟨2242, -2441⟩, ⟨2704, -1966⟩⟩,
  ⟨⟨2746, -1098⟩, ⟨2975, -1544⟩, ⟨3214, -918⟩⟩, ⟨⟨2787, -231⟩, ⟨3214, -918⟩, ⟨3307, -425⟩⟩,
  ⟨⟨2830, 637⟩, ⟨3307, -425⟩, ⟨3323, 548⟩⟩, ⟨⟨2925, 1539⟩, ⟨3158, 1022⟩, ⟨2925, 1539⟩⟩,
  ⟨⟨2975, -1544⟩, ⟨2704, -1966⟩, ⟨2975, -1544⟩⟩, ⟨⟨3158, 1022⟩, ⟨3323, 548⟩, ⟨3158, 1022⟩⟩,
  ⟨⟨3193, 64⟩, ⟨3307, -425⟩, ⟨3323, 548⟩⟩, ⟨⟨3214, -918⟩, ⟨2975, -1544⟩, ⟨3214, -918⟩⟩,
  ⟨⟨3307, -425⟩, ⟨3214, -918⟩, ⟨3307, -425⟩⟩, ⟨⟨3323, 548⟩, ⟨3307, -425⟩, ⟨3323, 548⟩⟩
]

private theorem w7_tri_3 : checkTriChunk w7V0 w7Hull w7Pts3 w7Tris3 = true := by decide


private def w7Pts : List PtZ := w7Pts0 ++ w7Pts1 ++ w7Pts2 ++ w7Pts3

private theorem w7_len : w7Pts.length = 169 := by
  simp only [w7Pts, List.length_append]
  have h0 : w7Pts0.length = 45 := by decide
  have h1 : w7Pts1.length = 45 := by decide
  have h2 : w7Pts2.length = 45 := by decide
  have h3 : w7Pts3.length = 34 := by decide
  omega
private theorem w7_sorted : checkXSorted w7Pts = true := by decide
private theorem w7_sep : checkAllSep 500 250000 w7Pts = true := by decide
private theorem w7_diam : checkAllDiam 44383265 w7Hull = true := by decide
private theorem w7_v0_mem : w7V0 ∈ w7Hull := by decide

/-- **Explicit `k = 7` (`n = 169`) Refutation of Curved-Hex Optimality:**
`minDiam 169 < 1 / sin (π / 42)` (zero `native_decide`, zero `set_option`). -/
theorem minDiam_169_lt_curvedHex_seven : minDiam 169 < 1 / Real.sin (Real.pi / 42) := by
  have hQ : (0 : Int) < 500 := by decide
  have hD2 : (0 : Int) ≤ 44383265 := by decide
  have hsub : ∀ p ∈ w7Pts, ptOfZ 500 p ∈ convexHull ℝ (hullSet 500 w7Hull) := by
    intro p hp
    have hsplit : p ∈ w7Pts0 ∨ p ∈ w7Pts1 ∨ p ∈ w7Pts2 ∨ p ∈ w7Pts3 := by
      simpa [w7Pts, List.mem_append, or_assoc] using hp
    rcases hsplit with h0 | h1 | h2 | h3
    · exact mem_convexHull_of_checkTriChunk hQ w7_v0_mem w7_tri_0 p h0
    · exact mem_convexHull_of_checkTriChunk hQ w7_v0_mem w7_tri_1 p h1
    · exact mem_convexHull_of_checkTriChunk hQ w7_v0_mem w7_tri_2 p h2
    · exact mem_convexHull_of_checkTriChunk hQ w7_v0_mem w7_tri_3 p h3
  have hle := minDiam_le_of_certified_witness hQ hD2 w7_sorted w7_sep w7_diam hsub
  rw [w7_len] at hle
  have hsin_pos : 0 < Real.sin (Real.pi / 42) := by
    have h := CurvedHex.sin_pi_div_6k_pos (k := 7) (by decide)
    have h42 : (6 * ((7 : ℕ) : ℝ)) = 42 := by norm_num
    rwa [h42] at h
  have hsin_lt : Real.sin (Real.pi / 42) < (3.1416 : ℝ) / 42 := by
    have h1 : Real.sin (Real.pi / 42) < Real.pi / 42 := Real.sin_lt (by positivity)
    have h2 : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    linarith
  have hlt : Real.sqrt (44383265 : ℝ) / (500 : ℝ) < 1 / Real.sin (Real.pi / 42) := by
    rw [lt_div_iff₀ hsin_pos]
    have hsq : Real.sqrt (44383265 : ℝ) ^ 2 = (44383265 : ℝ) := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt (44383265 : ℝ) := Real.sqrt_nonneg _
    have hsqrt_lt : Real.sqrt (44383265 : ℝ) < (6663 : ℝ) := by nlinarith
    nlinarith
  exact lt_of_le_of_lt (by simpa using hle) hlt

/-! ### 5. Complete Unconditional Refutation for All `k ≥ 6` -/

/-- **Complete Formal Point-Set Diameter Refutation of Lubachevsky–Graham `6k`-Gons (`∀ k ≥ 6`):**
Combines `minDiam_127_lt_curvedHex_six` (`k = 6`), `minDiam_169_lt_curvedHex_seven` (`k = 7`),
and Paper 1 `v1.2.0` (`86b1e4d`) `CurvedHex.minDiam_curvedHex_lt_of_eight_le` (`k ≥ 8`).
(Lubachevsky–Graham 1997 already established asymptotic sub-optimality for circular-container
disk packing; this theorem gives the machine-checked exact refutation for all `k ≥ 6` under the
Erdős #103 point-set diameter objective.) -/
theorem minDiam_curvedHex_lt_of_six_le {k : ℕ} (hk : 6 ≤ k) :
    minDiam (1 + 3 * k * (k + 1)) < 1 / Real.sin (Real.pi / (6 * (k : ℝ))) := by
  by_cases hk8 : 8 ≤ k
  · exact minDiam_curvedHex_lt_of_eight_le hk8
  · have hk67 : k = 6 ∨ k = 7 := by omega
    rcases hk67 with rfl | rfl
    · have h1 : 1 + 3 * 6 * (6 + 1) = 127 := by decide
      have h2 : (6 * ((6 : ℕ) : ℝ)) = 36 := by norm_num
      rw [h1, h2]
      exact minDiam_127_lt_curvedHex_six
    · have h1 : 1 + 3 * 7 * (7 + 1) = 169 := by decide
      have h2 : (6 * ((7 : ℕ) : ℝ)) = 42 := by norm_num
      rw [h1, h2]
      exact minDiam_169_lt_curvedHex_seven

/-- Every Lubachevsky–Graham `6k`-gon configuration `CurvedHex.curvedHex π` is NOT a diameter
minimiser for any `k ≥ 6`. -/
theorem not_isMinimiser_curvedHex_of_six_le {k : ℕ} (hk : 6 ≤ k) (π : Fin k ≃ ZMod k) :
    ¬ IsMinimiser (1 + 3 * k * (k + 1)) (CurvedHex.curvedHex π) := by
  intro hmin
  have hdiam := hmin.diam_eq
  rw [CurvedHex.curvedHex_diam (by omega) π] at hdiam
  have hlt := minDiam_curvedHex_lt_of_six_le hk
  change minDiam (1 + 3 * k * (k + 1)) < CurvedHex.diamK k at hlt
  linarith

end Erdos103
