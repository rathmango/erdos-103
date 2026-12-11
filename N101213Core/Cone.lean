module

public import N101213Core.Interval
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Continuity

/-!
# `n = 10, 12, 13` core (M2): cone leaves, box-only candidate rule

Frame-level part of paper Lemma `cone` ("scale-free anchor active-cone pruning", `"C"` leaf;
reference `verify_cone_flat` in `gpu_certified/phase1/verify_exact_cert.py`).

* `ConeImprovable U s X` — the semantic condition: for an anchor `a ∈ {0, 1}` and a direction
  `h`, every active unit neighbour `j` of `a` (`‖X_a - X_j‖² = s`) has `(X_a - X_j) · h > 0`
  and every active diameter neighbour (`‖X_a - X_j‖² = U²`) has `(X_a - X_j) · h < 0`.
* `sMax B` — `S_max(B) = min_{i<j} reach(B_i, B_j)²`; `coneCheck U B a hx hy` — the exact
  integer test with the **box-only** candidate rule
  `Cand_U = {j ≠ a : gap(p_a, B_j)² ≤ S_max(B)}`, `Cand_D = {j ≠ a : reach(p_a, B_j)² ≥ U²}`,
  `min_{q ∈ B_j} (p_a - q) · h > 0` on `Cand_U`, `max_{q ∈ B_j} (p_a - q) · h < 0` on `Cand_D`.
* `coneCheck_sound` — every admissible `X ∈ B` (any scale `s`, *not* assumed known) is
  `ConeImprovable`; `coneCheckS_sound` is the same with any supplied bound `S ≥ s`
  (e.g. the reach of a single witness pair, `le_reachSq_of_admissible`).
* `cone_perturb` — the first-order perturbation: if `X` is `ConeImprovable`, the anchor `a` can
  be moved to a point `p` with `s < ‖p - X_j‖² < U²` for **all** `j ≠ a`.

The consequence for diameter minimisers (a minimiser with strictly more rattlers) is drawn in
`N101213Core.Global`.
-/

@[expose] public section

namespace N101213Core

open Filter Topology

variable {k : ℕ}

/-! ### The semantic cone condition -/

/-- `(p - q) · h`. -/
def dotSub (p q h : ℝ × ℝ) : ℝ := (p.1 - q.1) * h.1 + (p.2 - q.2) * h.2

/-- The anchor `a ∈ {0, 1}` of `X` admits a direction `h` separating its active unit
neighbours (at squared distance exactly `s`) from its active diameter neighbours (at squared
distance exactly `U²`), paper eqs. (cone-unit), (cone-diam) evaluated at the configuration. -/
def ConeImprovable (U : Int) (s : ℝ) (X : Fin (k + 2) → ℝ × ℝ) : Prop :=
  ∃ a : Fin (k + 2), (a = 0 ∨ a = 1) ∧ ∃ h : ℝ × ℝ,
    (∀ j, j ≠ a → distSq (X a) (X j) = s → 0 < dotSub (X a) (X j) h) ∧
    (∀ j, j ≠ a → distSq (X a) (X j) = (U : ℝ) ^ 2 → dotSub (X a) (X j) h < 0)

/-- **First-order perturbation of Lemma `cone`.** If `X` is admissible and `ConeImprovable`,
then some anchor `a ∈ {0, 1}` can be moved to a point `p` (`p = X_a + ε h` for a small
`ε > 0`) such that every pair at `a` lies strictly inside the pair bounds:
`s < ‖p - X_j‖² < U²` for all `j ≠ a`. All other pairs are untouched. -/
theorem cone_perturb {U : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    (hX : Admissible U s X) (hcone : ConeImprovable U s X) :
    ∃ a : Fin (k + 2), (a = 0 ∨ a = 1) ∧ ∃ p : ℝ × ℝ,
      ∀ j, j ≠ a → s < distSq p (X j) ∧ distSq p (X j) < (U : ℝ) ^ 2 := by
  obtain ⟨a, ha, h, hunit, hdiam⟩ := hcone
  set H : ℝ := h.1 ^ 2 + h.2 ^ 2 with hH
  have hH0 : 0 ≤ H := by positivity
  let f : Fin (k + 2) → ℝ → ℝ := fun j ε =>
    distSq ((X a).1 + ε * h.1, (X a).2 + ε * h.2) (X j)
  have hf : ∀ j ε, f j ε = distSq (X a) (X j) + ε * (2 * dotSub (X a) (X j) h + ε * H) := by
    intro j ε
    simp only [f, distSq, dotSub, hH]
    ring
  have hf0 : ∀ j, f j 0 = distSq (X a) (X j) := by
    intro j; rw [hf]; ring
  have hcont : ∀ j, Continuous (f j) := by
    intro j
    have : f j = fun ε => distSq (X a) (X j) + ε * (2 * dotSub (X a) (X j) h + ε * H) :=
      funext (hf j)
    rw [this]
    fun_prop
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := eventually_mem_nhdsWithin
  have key : ∀ j, j ≠ a → ∀ᶠ ε in 𝓝[>] (0 : ℝ), s < f j ε ∧ f j ε < (U : ℝ) ^ 2 := by
    intro j hj
    have htend : Tendsto (f j) (𝓝 0) (𝓝 (distSq (X a) (X j))) := by
      have := (hcont j).continuousAt (x := 0)
      rw [ContinuousAt, hf0] at this
      exact this
    have hlo : ∀ᶠ ε in 𝓝[>] (0 : ℝ), s < f j ε := by
      rcases (hX.lower a j hj.symm).lt_or_eq with hlt | heq
      · exact (htend.eventually_const_lt hlt).filter_mono nhdsWithin_le_nhds
      · have hc := hunit j hj heq.symm
        filter_upwards [hpos] with ε hε
        rw [hf, ← heq]
        have : 0 < ε * (2 * dotSub (X a) (X j) h + ε * H) :=
          mul_pos hε (by nlinarith [mul_nonneg hε.le hH0])
        linarith
    have hhi : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f j ε < (U : ℝ) ^ 2 := by
      rcases (hX.upper a j).lt_or_eq with hlt | heq
      · exact (htend.eventually_lt_const hlt).filter_mono nhdsWithin_le_nhds
      · have hc := hdiam j hj heq
        have hg : Tendsto (fun ε : ℝ => 2 * dotSub (X a) (X j) h + ε * H) (𝓝 0)
            (𝓝 (2 * dotSub (X a) (X j) h + 0 * H)) :=
          (Continuous.tendsto (by fun_prop) 0)
        have hneg : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * dotSub (X a) (X j) h + ε * H < 0 :=
          (hg.eventually_lt_const (by linarith)).filter_mono nhdsWithin_le_nhds
        filter_upwards [hpos, hneg] with ε hε hn
        rw [hf, heq]
        have : ε * (2 * dotSub (X a) (X j) h + ε * H) < 0 := mul_neg_of_pos_of_neg hε hn
        linarith
    exact hlo.and hhi
  have hall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, j ≠ a → s < f j ε ∧ f j ε < (U : ℝ) ^ 2 := by
    rw [Filter.eventually_all]
    intro j
    by_cases hj : j = a
    · exact Filter.Eventually.of_forall fun _ hne => absurd hj hne
    · exact (key j hj).mono fun ε hε _ => hε
  obtain ⟨ε, hε⟩ := hall.exists
  exact ⟨a, ha, ((X a).1 + ε * h.1, (X a).2 + ε * h.2), hε⟩

/-! ### The exact integer cone check with the box-only candidate rule -/

/-- `x`-coordinate of the anchor `p_a`: `0` for `a = 0`, `U` otherwise (`a = 1`). -/
def anchorX (U : Int) (a : Fin (k + 2)) : Int := if a = 0 then 0 else U

/-- `S_max(B) = min_{i < j} reach(B_i, B_j)²` (reference: `s_max`). -/
def sMax (B : Fin (k + 2) → IntBox) : Int :=
  ((List.finRange (k + 2)).flatMap fun i =>
    ((List.finRange (k + 2)).filter fun j => decide (i < j)).map fun j =>
      reachSq (B i) (B j)).foldl min (reachSq (B 0) (B 1))

/-- `min_{q ∈ B_j} (p_a - q) · h` by coordinatewise corner evaluation. -/
def minDot (ax hx hy : Int) (Bj : IntBox) : Int :=
  min ((ax - Bj.xLo) * hx) ((ax - Bj.xHi) * hx) + min ((-Bj.yLo) * hy) ((-Bj.yHi) * hy)

/-- `max_{q ∈ B_j} (p_a - q) · h` by coordinatewise corner evaluation. -/
def maxDot (ax hx hy : Int) (Bj : IntBox) : Int :=
  max ((ax - Bj.xLo) * hx) ((ax - Bj.xHi) * hx) + max ((-Bj.yLo) * hy) ((-Bj.yHi) * hy)

/-- Cone test with a supplied candidate threshold `S` (sound for every `S ≥ s`). -/
def coneCheckS (U : Int) (B : Fin (k + 2) → IntBox) (a : Fin (k + 2)) (hx hy S : Int) : Bool :=
  decide (a = 0 ∨ a = 1) &&
    (List.finRange (k + 2)).all fun j => decide (j = a) ||
      ((!decide (gapSq (IntBox.point (anchorX U a) 0) (B j) ≤ S) ||
          decide (0 < minDot (anchorX U a) hx hy (B j))) &&
        (!decide (U ^ 2 ≤ reachSq (IntBox.point (anchorX U a) 0) (B j)) ||
          decide (maxDot (anchorX U a) hx hy (B j) < 0)))

/-- The cone test of the reference verifier: candidate threshold `S_max(B)`. -/
def coneCheck (U : Int) (B : Fin (k + 2) → IntBox) (a : Fin (k + 2)) (hx hy : Int) : Bool :=
  coneCheckS U B a hx hy (sMax B)

theorem le_foldl_min {s : ℝ} (l : List Int) (init : Int) (hinit : s ≤ (init : ℝ))
    (hl : ∀ x ∈ l, s ≤ ((x : Int) : ℝ)) : s ≤ ((l.foldl min init : Int) : ℝ) := by
  induction l generalizing init with
  | nil => simpa using hinit
  | cons x l ih =>
    rw [List.foldl_cons]
    refine ih (min init x) ?_ fun y hy => hl y (List.mem_cons_of_mem _ hy)
    push_cast
    exact le_min hinit (hl x List.mem_cons_self)

/-- The scale of an admissible configuration in `B` is at most the reach of any pair. -/
theorem le_reachSq_of_admissible {U : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    {B : Fin (k + 2) → IntBox} (hX : Admissible U s X) (hB : InBoxes B X)
    {i j : Fin (k + 2)} (hij : i ≠ j) : s ≤ ((reachSq (B i) (B j) : Int) : ℝ) :=
  (hX.lower i j hij).trans (distSq_le_reachSq (hB i) (hB j))

/-- `s* ≤ S_max(B)` for every admissible configuration in `B` — the scale-free step of
Lemma `cone` (no knowledge of `D(n)` is used). -/
theorem le_sMax {U : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ} {B : Fin (k + 2) → IntBox}
    (hX : Admissible U s X) (hB : InBoxes B X) : s ≤ ((sMax B : Int) : ℝ) := by
  unfold sMax
  refine le_foldl_min _ _ (le_reachSq_of_admissible hX hB (zero_ne_one_fin k)) ?_
  intro x hx
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
    decide_eq_true_eq] at hx
  obtain ⟨i, j, hij, rfl⟩ := hx
  exact le_reachSq_of_admissible hX hB hij.ne

/-- Corner evaluation: for `t ∈ [lo, hi]` the product `(A - t) c` lies between the minimum and
the maximum of its two endpoint values. -/
theorem corner_bounds {A t lo hi c : ℝ} (h : lo ≤ t ∧ t ≤ hi) :
    min ((A - lo) * c) ((A - hi) * c) ≤ (A - t) * c ∧
      (A - t) * c ≤ max ((A - lo) * c) ((A - hi) * c) := by
  rcases le_total 0 c with hc | hc
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonneg_right (by linarith [h.2]) hc),
      (mul_le_mul_of_nonneg_right (by linarith [h.1]) hc).trans (le_max_left _ _)⟩
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonpos_right (by linarith [h.1]) hc),
      (mul_le_mul_of_nonpos_right (by linarith [h.2]) hc).trans (le_max_right _ _)⟩

/-- Soundness of the cone test for any threshold `S ≥ s`. -/
theorem coneCheckS_sound {U : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ} {B : Fin (k + 2) → IntBox}
    (hX : Admissible U s X) (hB : InBoxes B X) {a : Fin (k + 2)} {hx hy S : Int}
    (hS : s ≤ (S : ℝ)) (hchk : coneCheckS U B a hx hy S = true) : ConeImprovable U s X := by
  unfold coneCheckS at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    true_implies, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hchk
  obtain ⟨ha, hall⟩ := hchk
  have hXa : X a = (((anchorX U a : Int) : ℝ), ((0 : Int) : ℝ)) := by
    rcases ha with rfl | rfl
    · simp [anchorX, hX.anchor0]
    · have h10 : (1 : Fin (k + 2)) ≠ 0 := (zero_ne_one_fin k).symm
      simp [anchorX, h10, hX.anchor1]
  have hpa : InBox (IntBox.point (anchorX U a) 0) (X a) := (inBox_point_iff _ _ _).mpr hXa
  have hdot : ∀ j, ((minDot (anchorX U a) hx hy (B j) : Int) : ℝ) ≤
      dotSub (X a) (X j) (((hx : Int) : ℝ), ((hy : Int) : ℝ)) ∧
      dotSub (X a) (X j) (((hx : Int) : ℝ), ((hy : Int) : ℝ)) ≤
        ((maxDot (anchorX U a) hx hy (B j) : Int) : ℝ) := by
    intro j
    have hj := hB j
    have h1 := corner_bounds (A := ((anchorX U a : Int) : ℝ)) (c := ((hx : Int) : ℝ))
      ⟨hj.1, hj.2.1⟩
    have h2 := corner_bounds (A := (0 : ℝ)) (c := ((hy : Int) : ℝ)) ⟨hj.2.2.1, hj.2.2.2⟩
    unfold minDot maxDot dotSub
    rw [hXa]
    push_cast
    simp only [zero_sub] at h2
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  refine ⟨a, ha, (((hx : Int) : ℝ), ((hy : Int) : ℝ)), ?_, ?_⟩
  · intro j hj hd
    rcases hall j with h | ⟨h, -⟩
    · exact absurd h hj
    · rcases h with h | h
      · exfalso
        have hg := gapSq_le_distSq hpa (hB j)
        have hlt : (S : ℝ) < ((gapSq (IntBox.point (anchorX U a) 0) (B j) : Int) : ℝ) := by
          exact_mod_cast h
        linarith
      · have hpos : (0 : ℝ) < ((minDot (anchorX U a) hx hy (B j) : Int) : ℝ) := by
          exact_mod_cast h
        exact lt_of_lt_of_le hpos (hdot j).1
  · intro j hj hd
    rcases hall j with h | ⟨-, h⟩
    · exact absurd h hj
    · rcases h with h | h
      · exfalso
        have hr := distSq_le_reachSq hpa (hB j)
        have hlt : ((reachSq (IntBox.point (anchorX U a) 0) (B j) : Int) : ℝ) <
            ((U ^ 2 : Int) : ℝ) := by exact_mod_cast h
        push_cast at hlt
        linarith
      · have hneg : ((maxDot (anchorX U a) hx hy (B j) : Int) : ℝ) < 0 := by
          exact_mod_cast h
        exact lt_of_le_of_lt (hdot j).2 hneg

/-- **Cone leaf, box level** (Lemma `cone`, first paragraph of the proof): if the exact integer
cone test with the box-only candidate rule passes on `B`, every admissible configuration in
`B` — whatever its scale `s` — is `ConeImprovable`. -/
theorem coneCheck_sound {U : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ} {B : Fin (k + 2) → IntBox}
    (hX : Admissible U s X) (hB : InBoxes B X) {a : Fin (k + 2)} {hx hy : Int}
    (hchk : coneCheck U B a hx hy = true) : ConeImprovable U s X :=
  coneCheckS_sound hX hB (le_sMax hX hB) hchk

end N101213Core
