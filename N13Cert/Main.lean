module

public import N13Cert.Frames

/-!
# `N13Cert`: the conditional theorem for `n = 13`

`n13_conditional` — **covering hypothesis ⇒ `P13` has exactly one root `z` in `[9.93, 9.94]`,
`minDiam 13 = √z`, and `h 13 = 1`**, in the statement shape of Decision 017 §1: `P13` is the
explicit integer polynomial of `Root.lean` and `[9.93, 9.94]` the published rational bracket
(seal 009, `constants.n13.z_bracket_lo/hi`).

The covering hypothesis `Cover13` is the one of `N101213Core.global_soundness_of_boxCover` at
`k = 11`, `U = U13 = 9 · 2²⁵`, `z = z13`, `S = S13`: every admissible normalized configuration is, up
to relabelling and a planar isometry (`GridEquiv`), an admissible configuration lying in a
`BoxClosed` product box. Every other hypothesis of the closing theorem is proved in
`Root.lean` and `Candidate.lean`; the leaf rules that produce `BoxClosed` need only `cutoff13`
(interval, FBBT and Farkas rules) and `boxClosed_local_n13` (local leaves), all proved here. No
hypothesis about the root, the candidate, the frames or the cutoff remains.

Variants: `n13_conditional_existsUnique` (the same with `∃!`), `n13_conditional_of_bracket`
(any rational sign-change bracket inside `[9.93, 9.94]`), `n13_conditional_cert` (the
certificate's `z_bracket`, width `2 · 10⁻³⁸`), `n13_conditional_seal` (seal 009
`z_lo, z_hi`), `n13_conditional_of_cover` (abstract cover of `global_soundness`).
-/

@[expose] public section

namespace N13Cert

open N101213Core Erdos103

/-- The covering hypothesis of `n = 13` (box form): every admissible normalized configuration
with scale `s ≥ U13² / z13` is `GridEquiv` to an admissible configuration inside a `BoxClosed`
product box. -/
def Cover13 : Prop :=
  ∀ (s : ℝ) (X : Fin 13 → ℝ × ℝ), (U13 : ℝ) ^ 2 / z13 ≤ s → Admissible (k := 11) U13 s X →
    ∃ X', GridEquiv X X' ∧ Admissible (k := 11) U13 s X' ∧
      ∃ B : Fin 13 → IntBox, InBoxes B X' ∧ BoxClosed (k := 11) U13 z13 S13 B

/-- Full conclusion of the closing theorem for `n = 13` under the covering hypothesis. -/
theorem n13_global (hcover : Cover13) :
    minDiam 13 = Real.sqrt z13 ∧ IsMinimiser 13 (candidateSet S13) ∧
      (∀ A, IsMinimiser 13 A → Congruent A (candidateSet S13)) ∧ h 13 = 1 :=
  global_soundness_of_boxCover (k := 11) U13_pos z13_pos S13 S13_sep S13_le_z13 S13_active hcover

/-- **Conditional result for `n = 13`** (Decision 017 §1 shape): under the covering
hypothesis, `P13` has a root `z` in `[9.93, 9.94]`, it is the only root there,
`D(13) = √z`, and `h(13) = 1`. -/
theorem n13_conditional (hcover : Cover13) :
    (∃ z : ℝ, P13 z = 0 ∧ 993 / 100 ≤ z ∧ z ≤ 994 / 100 ∧
      (∀ w : ℝ, 993 / 100 ≤ w → w ≤ 994 / 100 → P13 w = 0 → w = z) ∧
      minDiam 13 = Real.sqrt z) ∧ h 13 = 1 :=
  ⟨⟨z13, z13_root, z13_mem_wide.1, z13_mem_wide.2, fun _ h1 h2 hw => P13_root_unique h1 h2 hw,
    (n13_global hcover).1⟩, (n13_global hcover).2.2.2⟩

/-- The same with `∃!`: there is exactly one `z ∈ [9.93, 9.94]` with `P13 z = 0` and
`D(13) = √z`. (The uniqueness of the root itself is `P13_existsUnique_root`.) -/
theorem n13_conditional_existsUnique (hcover : Cover13) :
    (∃! z : ℝ, z ∈ Set.Icc (993 / 100 : ℝ) (994 / 100) ∧ P13 z = 0 ∧
      minDiam 13 = Real.sqrt z) ∧ h 13 = 1 :=
  ⟨⟨z13, ⟨⟨z13_mem_wide.1, z13_mem_wide.2⟩, z13_root, (n13_global hcover).1⟩,
    fun _ hw => P13_root_unique hw.1.1 hw.1.2 hw.2.1⟩, (n13_global hcover).2.2.2⟩

/-- The conditional result on any rational sign-change bracket inside `[9.93, 9.94]`. -/
theorem n13_conditional_of_bracket {lo hi : ℚ} (hb : Bracket13 lo hi) (hcover : Cover13) :
    (∃ z : ℝ, P13 z = 0 ∧ (lo : ℝ) ≤ z ∧ z ≤ (hi : ℝ) ∧
      (∀ w : ℝ, (lo : ℝ) ≤ w → w ≤ (hi : ℝ) → P13 w = 0 → w = z) ∧
      minDiam 13 = Real.sqrt z) ∧ h 13 = 1 := by
  have hz := z13_mem_of_bracket hb
  obtain ⟨h1, -, h3, -, -⟩ := hb
  exact ⟨⟨z13, z13_root, hz.1, hz.2,
    fun _ hw1 hw2 hw => P13_root_unique ((cast_wide_lo h1).trans hw1) (hw2.trans (cast_wide_hi h3)) hw,
    (n13_global hcover).1⟩, (n13_global hcover).2.2.2⟩

/-- The conditional result on the certificate's `z_bracket` (width `2 · 10⁻³⁸`). -/
theorem n13_conditional_cert (hcover : Cover13) :
    (∃ z : ℝ, P13 z = 0 ∧ (zCertLo : ℝ) ≤ z ∧ z ≤ (zCertHi : ℝ) ∧
      (∀ w : ℝ, (zCertLo : ℝ) ≤ w → w ≤ (zCertHi : ℝ) → P13 w = 0 → w = z) ∧
      minDiam 13 = Real.sqrt z) ∧ h 13 = 1 :=
  n13_conditional_of_bracket bracket_cert hcover

/-- The conditional result on the 50-decimal bracket of seal 009 (`z_lo`, `z_hi`). -/
theorem n13_conditional_seal (hcover : Cover13) :
    (∃ z : ℝ, P13 z = 0 ∧ (zSealLo : ℝ) ≤ z ∧ z ≤ (zSealHi : ℝ) ∧
      (∀ w : ℝ, (zSealLo : ℝ) ≤ w → w ≤ (zSealHi : ℝ) → P13 w = 0 → w = z) ∧
      minDiam 13 = Real.sqrt z) ∧ h 13 = 1 :=
  n13_conditional_of_bracket bracket_seal hcover

/-- The same conclusion from the abstract cover of `global_soundness` (cone-improvable or
frame-identified representatives instead of closed boxes). -/
theorem n13_conditional_of_cover
    (hcover : ∀ (s : ℝ) (X : Fin 13 → ℝ × ℝ), (U13 : ℝ) ^ 2 / z13 ≤ s →
      Admissible (k := 11) U13 s X →
      ∃ X', GridEquiv X X' ∧ Admissible (k := 11) U13 s X' ∧
        (ConeImprovable (k := 11) U13 s X' ∨ FrameIdentified (k := 11) U13 z13 S13 s X')) :
    (∃ z : ℝ, P13 z = 0 ∧ 993 / 100 ≤ z ∧ z ≤ 994 / 100 ∧
      (∀ w : ℝ, 993 / 100 ≤ w → w ≤ 994 / 100 → P13 w = 0 → w = z) ∧
      minDiam 13 = Real.sqrt z) ∧ h 13 = 1 :=
  have key := global_soundness (k := 11) U13_pos z13_pos S13 S13_sep S13_le_z13 S13_active hcover
  ⟨⟨z13, z13_root, z13_mem_wide.1, z13_mem_wide.2, fun _ h1 h2 hw => P13_root_unique h1 h2 hw,
    key.1⟩, key.2.2.2⟩

end N13Cert
