module

public import N101213Core.Global

/-!
# `n = 10, 12, 13` core (M2): non-vacuity smoke tests

The hypotheses of `global_soundness` are jointly satisfiable: instantiating the closing theorem
at `n = 2` (`k = 0`, `U = 1`, `z = 1`, candidate `S* = {(0, 0), (1, 0)}`) proves
`minDiam 2 = 1` and `h 2 = 1`. The only admissible normalized configuration is the anchor pair
itself, which is `FrameIdentified` with `τ = id`.

`three_via_local_leaf` (L3 audit 024, ADV-6; adapted from the auditor's
`LocalLeafInstance.lean`) is a stronger witness: `minDiam 3 = 1` and `h 3 = 1` through a genuine
Lemma 3.1 `"L"` leaf. The equilateral-triangle frame certificate `sanityTriF` passes
`Frame31.check` and `localCheck` by kernel evaluation, `boxClosed_local` closes the single leaf
box `sanityTriB`, and `global_soundness_of_boxCover` is applied with the cover "identity or
`flipY`".

This file is a sanity check of the interface only; it is not used by the certificates.
-/

@[expose] public section

namespace N101213Core

open Erdos103

/-- End-to-end instance of `global_soundness` at `n = 2`. -/
theorem sanity_two : minDiam 2 = 1 ∧ h 2 = 1 := by
  have hS1 : ∀ i j : Fin (0 + 2), i ≠ j →
      1 ≤ distSq ((![(0, 0), (1, 0)] : Fin (0 + 2) → ℝ × ℝ) i) (![(0, 0), (1, 0)] j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [distSq]
  have hS2 : ∀ i j : Fin (0 + 2),
      distSq ((![(0, 0), (1, 0)] : Fin (0 + 2) → ℝ × ℝ) i) (![(0, 0), (1, 0)] j) ≤ 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [distSq]
  have hSact : ∀ i : Fin (0 + 2), ∃ j, j ≠ i ∧
      (distSq ((![(0, 0), (1, 0)] : Fin (0 + 2) → ℝ × ℝ) i) (![(0, 0), (1, 0)] j) = 1 ∨
        distSq ((![(0, 0), (1, 0)] : Fin (0 + 2) → ℝ × ℝ) i) (![(0, 0), (1, 0)] j) = 1) := by
    intro i
    fin_cases i
    · exact ⟨1, by decide, by simp [distSq]⟩
    · exact ⟨0, by decide, by simp [distSq]⟩
  have key := global_soundness (k := 0) (U := 1) one_pos (z := 1) one_pos
    ![(0, 0), (1, 0)] hS1 hS2 hSact (fun s X hs hX => by
      refine ⟨X, GridEquiv.refl X, hX, Or.inr ⟨?_, id, Function.bijective_id, ?_⟩⟩
      · have h1 := hX.lower 0 1 (by decide)
        rw [hX.distSq_anchors] at h1
        exact le_antisymm (by simpa using h1) hs
      · intro i j
        fin_cases i <;> fin_cases j <;> simp [distSq, hX.anchor0, hX.anchor1])
  refine ⟨by simpa using key.1, key.2.2.2⟩

/-! ### `n = 3` through a Lemma 3.1 local leaf -/

/-- Rational enclosure of the equilateral triangle `(0, 0), (1, 0), (1/2, √3/2)`. -/
def sanityTriQ : Fin 3 → QIv × QIv :=
  ![(⟨0, 0⟩, ⟨0, 0⟩), (⟨1, 1⟩, ⟨0, 0⟩), (⟨1/2, 1/2⟩, ⟨866025/1000000, 866026/1000000⟩)]

/-- Edges of the triangle frame: both sides at the moving vertex, once as unit edges and once
as diameter edges (`z = 1`). -/
def sanityTriE : List (Edge 3) := [⟨0, 2, false⟩, ⟨1, 2, false⟩, ⟨0, 2, true⟩, ⟨1, 2, true⟩]

/-- Lemma 3.1 weights of the triangle frame (scale `10⁴`). -/
def sanityTriW : Fin 3 → Bool → Bool → List ℕ := fun _ ax sg =>
  match ax, sg with
  | false, false => [0, 5000, 5000, 0]
  | false, true => [5000, 0, 0, 5000]
  | true, false => [0, 0, 2887, 2887]
  | true, true => [2887, 2887, 0, 0]

/-- The triangle frame certificate (`R = 1/2`). -/
def sanityTriF : Frame31 3 := ⟨0, 1, sanityTriE, sanityTriQ, 1/2, 10000, sanityTriW⟩

/-- The exact equilateral triangle. -/
noncomputable def sanityTriS : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 0), (1/2, Real.sqrt 3 / 2)]

/-- A genuine (nonempty) leaf box at grid scale `U = 1000`. -/
def sanityTriB : Fin 3 → IntBox := ![IntBox.point 0 0, IntBox.point 1000 0, ⟨500, 500, 866, 867⟩]

theorem sanity_sqrt3_bounds :
    (1732050 / 1000000 : ℝ) ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 1732052 / 1000000 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

/-- The leaf box is closed by the local-leaf rule. -/
theorem sanityTriB_closed : BoxClosed 1000 1 sanityTriS sanityTriB := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hlo, hhi⟩ := sanity_sqrt3_bounds
  refine boxClosed_local (U := 1000) (S := sanityTriS) (B := sanityTriB) one_pos sanityTriF
    (by decide +kernel) (qs := sanityTriS) ?_ (by simp [sanityTriS, sanityTriF])
    (by simp [sanityTriS, sanityTriF]) ?_ ?_ (fun v w => by simp)
    (sx := false) (sy := false) (τ := ![0, 1, 2]) (by decide +kernel)
  · intro m
    fin_cases m <;> simp [InQBox, QIv.Mem, sanityTriF, sanityTriQ, sanityTriS]
    constructor <;> linarith
  · intro e he hd
    simp only [sanityTriF, sanityTriE, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [sanityTriS, distSq] <;> nlinarith
  · intro e he hd
    simp only [sanityTriF, sanityTriE, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [sanityTriS, distSq] <;> nlinarith

/-- End-to-end `n = 3` instance of the closing theorem through a Lemma 3.1 `"L"` leaf
(cover: the identity or `flipY`, one leaf box): `D(3) = 1` and `h 3 = 1`. -/
theorem three_via_local_leaf : minDiam 3 = 1 ∧ h 3 = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hS1 : ∀ i j : Fin (1 + 2), i ≠ j → 1 ≤ distSq (sanityTriS i) (sanityTriS j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [sanityTriS, distSq] <;>
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hS2 : ∀ i j : Fin (1 + 2), distSq (sanityTriS i) (sanityTriS j) ≤ 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [sanityTriS, distSq] <;> nlinarith
  have hSact : ∀ i : Fin (1 + 2), ∃ j, j ≠ i ∧
      (distSq (sanityTriS i) (sanityTriS j) = 1 ∨ distSq (sanityTriS i) (sanityTriS j) = 1) := by
    intro i
    fin_cases i
    · exact ⟨1, by decide, Or.inl (by simp [sanityTriS, distSq])⟩
    · exact ⟨0, by decide, Or.inl (by simp [sanityTriS, distSq])⟩
    · exact ⟨0, by decide, Or.inl (by simp [sanityTriS, distSq]; nlinarith)⟩
  have key := global_soundness_of_boxCover (k := 1) (U := 1000) (by norm_num) (z := 1) one_pos
    sanityTriS hS1 hS2 hSact (fun s X hs hX => by
      have h02 := hX.lower 0 2 (by decide)
      have h12 := hX.lower 1 2 (by decide)
      have u02 := hX.upper 0 2
      have u12 := hX.upper 1 2
      rw [hX.anchor0] at h02 u02
      rw [hX.anchor1] at h12 u12
      simp only [distSq] at h02 h12 u02 u12
      push_cast at hs h02 h12 u02 u12
      have hx : (X 2).1 = 500 := by nlinarith
      have hy2 : (X 2).2 ^ 2 = 750000 := by nlinarith
      rcases le_total 0 (X 2).2 with hy | hy
      · refine ⟨X, GridEquiv.refl X, hX, sanityTriB, ?_, sanityTriB_closed⟩
        intro i
        fin_cases i
        · simp [sanityTriB, InBox, IntBox.point, hX.anchor0]
        · simp [sanityTriB, InBox, IntBox.point, hX.anchor1]
        · simp only [sanityTriB, InBox]
          simp [hx]
          constructor <;> nlinarith
      · refine ⟨flipY X, gridEquiv_flipY X, hX.flipY, sanityTriB, ?_, sanityTriB_closed⟩
        intro i
        fin_cases i
        · simp [sanityTriB, InBox, IntBox.point, flipY, hX.anchor0]
        · simp [sanityTriB, InBox, IntBox.point, flipY, hX.anchor1]
        · simp only [sanityTriB, InBox, flipY]
          simp [hx]
          constructor <;> nlinarith)
  exact ⟨by simpa using key.1, key.2.2.2⟩

end N101213Core
