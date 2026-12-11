module

public import N101213Core.Lemma31
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Fintype

/-!
# `n = 10, 12, 13` core (M2): local-leaf transfer, Lemma 3.1(b)

Soundness of the `"L"` leaf `["L", [f, sx, sy], pi]` (paper Lemma `lemma31`(b); reference
`verify_local_flat` in `gpu_certified/phase1/verify_exact_cert.py`).

A local leaf on an integer box `B` of the grid frame names a frame certificate `F`, two
reflection bits `sx, sy` and an assignment `τ` of grid indices to frame vertices
(encoding-independent form of the permutation `pi`: `τ (2 + s) = v_{π(s)}`, and `τ` sends the
grid anchors `0, 1` to the frame anchors `a_f, b_f`, swapped when `sx = 1`).
`localCheck` tests the outward containment (paper eq. (outward-contain))

  `B_i.hi / U - q̃_lo ≤ R_f`   and   `q̃_hi - B_i.lo / U ≤ R_f`

on both axes of every free index `i`, where `q̃ = g_{sx,sy}(Q_f*(τ i))`.
`local_leaf_sound` then transfers Lemma 3.1(a): every admissible `X ∈ B` whose scale satisfies
`U² u_n ≤ s` has `s = U² u_n` and `X_i = U · g_{sx,sy}(q*_f(τ i))` for all `i`.
-/

@[expose] public section

namespace N101213Core

variable {k : ℕ}

/-! ### The reflections `g_{sx,sy}` -/

/-- `g_{sx,sy}(x, y) = ((-1)^{sx} x + sx, (-1)^{sy} y)` in unit-diameter coordinates. -/
def reflPt (sx sy : Bool) (p : ℝ × ℝ) : ℝ × ℝ :=
  (if sx then 1 - p.1 else p.1, if sy then -p.2 else p.2)

theorem reflPt_reflPt (sx sy : Bool) (p : ℝ × ℝ) : reflPt sx sy (reflPt sx sy p) = p := by
  cases sx <;> cases sy <;> simp [reflPt]

theorem distSq_reflPt (sx sy : Bool) (p q : ℝ × ℝ) :
    distSq (reflPt sx sy p) (reflPt sx sy q) = distSq p q := by
  cases sx <;> cases sy <;> simp only [reflPt, distSq, Bool.false_eq_true, ite_false, ite_true]
    <;> ring

/-- The transformed enclosure `g_{sx,sy}(Q)` (reference: `tilde_q[sx][sy]`). -/
def reflQ (sx sy : Bool) (Q : QIv × QIv) : QIv × QIv :=
  (if sx then ⟨1 - Q.1.hi, 1 - Q.1.lo⟩ else Q.1, if sy then ⟨-Q.2.hi, -Q.2.lo⟩ else Q.2)

theorem reflQ_mem {sx sy : Bool} {Q : QIv × QIv} {p : ℝ × ℝ} (h : InQBox Q p) :
    InQBox (reflQ sx sy Q) (reflPt sx sy p) := by
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := h
  unfold InQBox QIv.Mem reflQ reflPt
  cases sx <;> cases sy <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    push_cast <;> refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith

/-! ### The local-leaf check -/

/-- Exact rational local-leaf test: `U > 0`; `τ` is injective and sends the grid anchors to the
frame anchors (swapped when `sx = 1`); and on every free index the box, scaled by `1 / U`, lies
within `R_f` of the transformed enclosure, in the outward sense of eq. (outward-contain). -/
def localCheck (F : Frame31 (k + 2)) (U : Int) (B : Fin (k + 2) → IntBox) (sx sy : Bool)
    (τ : Fin (k + 2) → Fin (k + 2)) : Bool :=
  decide (0 < U) && decide (τ 0 = if sx then F.b else F.a) &&
    decide (τ 1 = if sx then F.a else F.b) && decide (List.ofFn τ).Nodup &&
    (List.finRange (k + 2)).all fun i => decide (i = 0) || decide (i = 1) ||
      (decide (((B i).xHi : ℚ) / (U : ℚ) - (reflQ sx sy (F.Q (τ i))).1.lo ≤ F.R) &&
        decide ((reflQ sx sy (F.Q (τ i))).1.hi - ((B i).xLo : ℚ) / (U : ℚ) ≤ F.R) &&
        decide (((B i).yHi : ℚ) / (U : ℚ) - (reflQ sx sy (F.Q (τ i))).2.lo ≤ F.R) &&
        decide ((reflQ sx sy (F.Q (τ i))).2.hi - ((B i).yLo : ℚ) / (U : ℚ) ≤ F.R))

theorem localCheck_spec {F : Frame31 (k + 2)} {U : Int} {B : Fin (k + 2) → IntBox}
    {sx sy : Bool} {τ : Fin (k + 2) → Fin (k + 2)} (h : localCheck F U B sx sy τ = true) :
    0 < U ∧ τ 0 = (if sx then F.b else F.a) ∧ τ 1 = (if sx then F.a else F.b) ∧
      Function.Injective τ ∧ ∀ i, i ≠ 0 → i ≠ 1 →
        ((B i).xHi : ℚ) / (U : ℚ) - (reflQ sx sy (F.Q (τ i))).1.lo ≤ F.R ∧
        (reflQ sx sy (F.Q (τ i))).1.hi - ((B i).xLo : ℚ) / (U : ℚ) ≤ F.R ∧
        ((B i).yHi : ℚ) / (U : ℚ) - (reflQ sx sy (F.Q (τ i))).2.lo ≤ F.R ∧
        (reflQ sx sy (F.Q (τ i))).2.hi - ((B i).yLo : ℚ) / (U : ℚ) ≤ F.R := by
  unfold localCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    Bool.or_eq_true, true_implies] at h
  obtain ⟨⟨⟨⟨hU, h0⟩, h1⟩, hnd⟩, hall⟩ := h
  refine ⟨hU, h0, h1, List.nodup_ofFn.mp hnd, ?_⟩
  intro i hi0 hi1
  rcases hall i with (h | h) | h
  · exact absurd h hi0
  · exact absurd h hi1
  · exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- One-axis transfer of the outward containment: a point of `[lo, hi] / U` and a point of the
enclosure `[tlo, thi]` are within `R` of each other. -/
theorem abs_sub_le_of_outward {x t lo hi tlo thi R U : ℝ} (hU : 0 < U)
    (hx : lo ≤ x ∧ x ≤ hi) (ht : tlo ≤ t ∧ t ≤ thi)
    (h1 : hi / U - tlo ≤ R) (h2 : thi - lo / U ≤ R) : |x / U - t| ≤ R := by
  have hlo : lo / U ≤ x / U := div_le_div_of_nonneg_right hx.1 hU.le
  have hhi : x / U ≤ hi / U := div_le_div_of_nonneg_right hx.2 hU.le
  rw [abs_le]
  constructor <;> linarith [ht.1, ht.2]

/-- **Lemma 3.1(b), local-leaf transfer.** Let the frame certificate `F` pass `Frame31.check`
and let `q* ∈ Q_f*` be the exact normalized frame (`q*(a_f) = (0, 0)`, `q*(b_f) = (1, 0)`, unit
edges at squared length `u_n > 0`, diameter edges at squared length `1`). If the local-leaf
check passes on the box `B`, then every admissible `X ∈ B` whose scale satisfies
`U² u_n ≤ s` has

* `s = U² u_n` (scale recovery, i.e. `D(n)² = z_n*` for a normalized optimal configuration),
* `τ` is a bijection and `X_i = U · g_{sx,sy}(q*(τ i))` for every `i`, and consequently
* `‖X_i - X_j‖² = U² ‖q*(τ i) - q*(τ j)‖²` for all `i, j`. -/
theorem local_leaf_sound (F : Frame31 (k + 2)) (hF : F.check = true)
    {qs : Fin (k + 2) → ℝ × ℝ} (hQ : ∀ m, InQBox (F.Q m) (qs m))
    (hqa : qs F.a = (0, 0)) (hqb : qs F.b = (1, 0)) {un : ℝ} (hun : 0 < un)
    (hunit : ∀ e ∈ F.edges, e.diam = false → distSq (qs e.i) (qs e.j) = un)
    (hdiam : ∀ e ∈ F.edges, e.diam = true → distSq (qs e.i) (qs e.j) = 1)
    {U : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ} {B : Fin (k + 2) → IntBox}
    (hX : Admissible U s X) (hs : (U : ℝ) ^ 2 * un ≤ s) (hB : InBoxes B X)
    {sx sy : Bool} {τ : Fin (k + 2) → Fin (k + 2)} (hchk : localCheck F U B sx sy τ = true) :
    s = (U : ℝ) ^ 2 * un ∧ Function.Bijective τ ∧
      (∀ i, X i = smulPt (U : ℝ) (reflPt sx sy (qs (τ i)))) ∧
      ∀ i j, distSq (X i) (X j) = (U : ℝ) ^ 2 * distSq (qs (τ i)) (qs (τ j)) := by
  obtain ⟨hU, hτ0, hτ1, hinj, hcont⟩ := localCheck_spec hchk
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast hU
  have hUne : (U : ℝ) ≠ 0 := hUR.ne'
  have hbij : Function.Bijective τ := Finite.injective_iff_bijective.mp hinj
  let σ : Fin (k + 2) ≃ Fin (k + 2) := Equiv.ofBijective τ hbij
  have hσ : ∀ i, σ i = τ i := fun i => rfl
  -- the pulled-back unit-diameter configuration
  let q : Fin (k + 2) → ℝ × ℝ := fun v => reflPt sx sy (smulPt (1 / (U : ℝ)) (X (σ.symm v)))
  have hqτ : ∀ i, q (τ i) = reflPt sx sy (smulPt (1 / (U : ℝ)) (X i)) := by
    intro i
    show reflPt sx sy (smulPt (1 / (U : ℝ)) (X (σ.symm (τ i)))) = _
    rw [← hσ i, Equiv.symm_apply_apply]
  have hqdist : ∀ i j, distSq (q (τ i)) (q (τ j)) = distSq (X i) (X j) / (U : ℝ) ^ 2 := by
    intro i j
    rw [hqτ, hqτ, distSq_reflPt, distSq_smulPt]
    field_simp
  have hq0 : q (τ 0) = (if sx then ((1 : ℝ), (0 : ℝ)) else (0, 0)) := by
    rw [hqτ, hX.anchor0]
    cases sx <;> cases sy <;> simp [reflPt, smulPt]
  have hq1 : q (τ 1) = (if sx then ((0 : ℝ), (0 : ℝ)) else (1, 0)) := by
    rw [hqτ, hX.anchor1]
    cases sx <;> cases sy <;> simp [reflPt, smulPt, hUne]
  have ha : q F.a = qs F.a := by
    rw [hqa]
    cases sx
    · have h := hq0; rw [hτ0] at h; simpa using h
    · have h := hq1; rw [hτ1] at h; simpa using h
  have hb : q F.b = qs F.b := by
    rw [hqb]
    cases sx
    · have h := hq1; rw [hτ1] at h; simpa using h
    · have h := hq0; rw [hτ0] at h; simpa using h
  have hmov : ∀ m, m ≠ F.a → m ≠ F.b → ∃ i, i ≠ 0 ∧ i ≠ 1 ∧ τ i = m := by
    intro m hma hmb
    obtain ⟨i, rfl⟩ := hbij.2 m
    refine ⟨i, ?_, ?_, rfl⟩
    · rintro rfl
      rw [hτ0] at hma hmb
      cases sx
      · exact hma rfl
      · exact hmb rfl
    · rintro rfl
      rw [hτ1] at hma hmb
      cases sx
      · exact hmb rfl
      · exact hma rfl
  have hclose : ∀ m, m ≠ F.a → m ≠ F.b →
      |(q m).1 - (qs m).1| ≤ (F.R : ℝ) ∧ |(q m).2 - (qs m).2| ≤ (F.R : ℝ) := by
    intro m hma hmb
    obtain ⟨i, hi0, hi1, rfl⟩ := hmov m hma hmb
    obtain ⟨c1, c2, c3, c4⟩ := hcont i hi0 hi1
    have hin := hB i
    have hmem := reflQ_mem (sx := sx) (sy := sy) (hQ (τ i))
    -- compare `X i / U` with `g(q*)`, then undo the reflection
    have hx : |(X i).1 / (U : ℝ) - (reflPt sx sy (qs (τ i))).1| ≤ (F.R : ℝ) := by
      refine abs_sub_le_of_outward hUR ⟨hin.1, hin.2.1⟩ hmem.1 ?_ ?_
      · have : ((((B i).xHi : ℚ) / (U : ℚ) - (reflQ sx sy (F.Q (τ i))).1.lo : ℚ) : ℝ) ≤
            ((F.R : ℚ) : ℝ) := by exact_mod_cast c1
        push_cast at this
        exact this
      · have : (((reflQ sx sy (F.Q (τ i))).1.hi - ((B i).xLo : ℚ) / (U : ℚ) : ℚ) : ℝ) ≤
            ((F.R : ℚ) : ℝ) := by exact_mod_cast c2
        push_cast at this
        exact this
    have hy : |(X i).2 / (U : ℝ) - (reflPt sx sy (qs (τ i))).2| ≤ (F.R : ℝ) := by
      refine abs_sub_le_of_outward hUR ⟨hin.2.2.1, hin.2.2.2⟩ hmem.2 ?_ ?_
      · have : ((((B i).yHi : ℚ) / (U : ℚ) - (reflQ sx sy (F.Q (τ i))).2.lo : ℚ) : ℝ) ≤
            ((F.R : ℚ) : ℝ) := by exact_mod_cast c3
        push_cast at this
        exact this
      · have : (((reflQ sx sy (F.Q (τ i))).2.hi - ((B i).yLo : ℚ) / (U : ℚ) : ℚ) : ℝ) ≤
            ((F.R : ℚ) : ℝ) := by exact_mod_cast c4
        push_cast at this
        exact this
    rw [hqτ]
    constructor
    · cases sx
      · simpa [reflPt, smulPt, div_eq_inv_mul] using hx
      · have e : (reflPt true sy (smulPt (1 / (U : ℝ)) (X i))).1 - (qs (τ i)).1 =
            -((X i).1 / (U : ℝ) - (reflPt true sy (qs (τ i))).1) := by
          simp [reflPt, smulPt]; ring
        rw [e, abs_neg]; exact hx
    · cases sy
      · simpa [reflPt, smulPt, div_eq_inv_mul] using hy
      · have e : (reflPt sx true (smulPt (1 / (U : ℝ)) (X i))).2 - (qs (τ i)).2 =
            -((X i).2 / (U : ℝ) - (reflPt sx true (qs (τ i))).2) := by
          simp [reflPt, smulPt]; ring
        rw [e, abs_neg]; exact hy
  have hU2 : (0 : ℝ) < (U : ℝ) ^ 2 := by positivity
  have hunit' : ∀ e ∈ F.edges, e.diam = false →
      distSq (qs e.i) (qs e.j) = un ∧ s / (U : ℝ) ^ 2 ≤ distSq (q e.i) (q e.j) := by
    intro e he hed
    have h1 := hunit e he hed
    refine ⟨h1, ?_⟩
    obtain ⟨i, hi⟩ := hbij.2 e.i
    obtain ⟨j, hj⟩ := hbij.2 e.j
    have hij : i ≠ j := by
      rintro rfl
      rw [← hi, ← hj, distSq_self] at h1
      exact hun.ne h1
    rw [← hi, ← hj, hqdist]
    exact div_le_div_of_nonneg_right (hX.lower i j hij) hU2.le
  have hdiam' : ∀ e ∈ F.edges, e.diam = true →
      distSq (qs e.i) (qs e.j) = 1 ∧ distSq (q e.i) (q e.j) ≤ 1 := by
    intro e he hed
    refine ⟨hdiam e he hed, ?_⟩
    obtain ⟨i, hi⟩ := hbij.2 e.i
    obtain ⟨j, hj⟩ := hbij.2 e.j
    rw [← hi, ← hj, hqdist, div_le_one hU2]
    exact hX.upper i j
  have hu : un ≤ s / (U : ℝ) ^ 2 := by
    rw [le_div_iff₀ hU2]; linarith
  obtain ⟨hqeq, hscale⟩ := F.check_sound hF hQ ha hb hclose hunit' hdiam' hu
  have hXi : ∀ i, X i = smulPt (U : ℝ) (reflPt sx sy (qs (τ i))) := by
    intro i
    have h := hqτ i
    rw [hqeq] at h
    rw [h, reflPt_reflPt]
    unfold smulPt
    ext <;> field_simp
  refine ⟨?_, hbij, hXi, ?_⟩
  · rw [← hscale]; field_simp
  · intro i j
    rw [hXi i, hXi j, distSq_smulPt, distSq_reflPt]

end N101213Core
