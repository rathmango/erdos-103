module

public import N10Cert.Frames

/-!
# `N10Cert`: the conditional theorem for `n = 10`

`n10_conditional` — **covering hypothesis ⇒ `P10` has exactly one root `z` in `[7.71, 7.72]`,
`minDiam 10 = √z`, and `h 10 = 1`**, in the statement shape of Decision 017 §1: `P10` is the
explicit integer polynomial of `Root.lean` and `[7.71, 7.72]` the published rational bracket
(seal 009, `constants.n10.z_bracket_lo/hi`).

The covering hypothesis `Cover10` is the one of `N101213Core.global_soundness_of_boxCover` at
`k = 8`, `U = U10 = 2²⁵`, `z = z10`, `S = S10`: every admissible normalized configuration is, up
to relabelling and a planar isometry (`GridEquiv`), an admissible configuration lying in a
`BoxClosed` product box. Every other hypothesis of the closing theorem is proved in
`Root.lean` and `Candidate.lean`; the leaf rules that produce `BoxClosed` need only `cutoff10`
(interval, FBBT and Farkas rules) and `boxClosed_local_n10` (local leaves), all proved here. No
hypothesis about the root, the candidate, the frames or the cutoff remains.

Variants: `n10_conditional_existsUnique` (the same with `∃!`), `n10_conditional_of_bracket`
(any rational sign-change bracket inside `[7.71, 7.72]`), `n10_conditional_cert` (the
certificate's `z_bracket`, width `< 1.2 · 10⁻³⁴`), `n10_conditional_seal` (seal 009
`z_lo, z_hi`), `n10_conditional_of_cover` (abstract cover of `global_soundness`).
-/

@[expose] public section

namespace N10Cert

open N101213Core Erdos103

/-- The covering hypothesis of `n = 10` (box form): every admissible normalized configuration
with scale `s ≥ U10² / z10` is `GridEquiv` to an admissible configuration inside a `BoxClosed`
product box. -/
def Cover10 : Prop :=
  ∀ (s : ℝ) (X : Fin 10 → ℝ × ℝ), (U10 : ℝ) ^ 2 / z10 ≤ s → Admissible (k := 8) U10 s X →
    ∃ X', GridEquiv X X' ∧ Admissible (k := 8) U10 s X' ∧
      ∃ B : Fin 10 → IntBox, InBoxes B X' ∧ BoxClosed (k := 8) U10 z10 S10 B

/-- Full conclusion of the closing theorem for `n = 10` under the covering hypothesis. -/
theorem n10_global (hcover : Cover10) :
    minDiam 10 = Real.sqrt z10 ∧ IsMinimiser 10 (candidateSet S10) ∧
      (∀ A, IsMinimiser 10 A → Congruent A (candidateSet S10)) ∧ h 10 = 1 :=
  global_soundness_of_boxCover (k := 8) U10_pos z10_pos S10 S10_sep S10_le_z10 S10_active hcover

/-- **Conditional result for `n = 10`** (Decision 017 §1 shape): under the covering
hypothesis, `P10` has a root `z` in `[7.71, 7.72]`, it is the only root there,
`D(10) = √z`, and `h(10) = 1`. -/
theorem n10_conditional (hcover : Cover10) :
    (∃ z : ℝ, P10 z = 0 ∧ 771 / 100 ≤ z ∧ z ≤ 772 / 100 ∧
      (∀ w : ℝ, 771 / 100 ≤ w → w ≤ 772 / 100 → P10 w = 0 → w = z) ∧
      minDiam 10 = Real.sqrt z) ∧ h 10 = 1 :=
  ⟨⟨z10, z10_root, z10_mem_wide.1, z10_mem_wide.2, fun _ h1 h2 hw => P10_root_unique h1 h2 hw,
    (n10_global hcover).1⟩, (n10_global hcover).2.2.2⟩

/-- The same with `∃!`: there is exactly one `z ∈ [7.71, 7.72]` with `P10 z = 0` and
`D(10) = √z`. (The uniqueness of the root itself is `P10_existsUnique_root`.) -/
theorem n10_conditional_existsUnique (hcover : Cover10) :
    (∃! z : ℝ, z ∈ Set.Icc (771 / 100 : ℝ) (772 / 100) ∧ P10 z = 0 ∧
      minDiam 10 = Real.sqrt z) ∧ h 10 = 1 :=
  ⟨⟨z10, ⟨⟨z10_mem_wide.1, z10_mem_wide.2⟩, z10_root, (n10_global hcover).1⟩,
    fun _ hw => P10_root_unique hw.1.1 hw.1.2 hw.2.1⟩, (n10_global hcover).2.2.2⟩

/-- The conditional result on any rational sign-change bracket inside `[7.71, 7.72]`. -/
theorem n10_conditional_of_bracket {lo hi : ℚ} (hb : Bracket10 lo hi) (hcover : Cover10) :
    (∃ z : ℝ, P10 z = 0 ∧ (lo : ℝ) ≤ z ∧ z ≤ (hi : ℝ) ∧
      (∀ w : ℝ, (lo : ℝ) ≤ w → w ≤ (hi : ℝ) → P10 w = 0 → w = z) ∧
      minDiam 10 = Real.sqrt z) ∧ h 10 = 1 := by
  have hz := z10_mem_of_bracket hb
  obtain ⟨h1, -, h3, -, -⟩ := hb
  exact ⟨⟨z10, z10_root, hz.1, hz.2,
    fun _ hw1 hw2 hw => P10_root_unique ((cast_wide_lo h1).trans hw1) (hw2.trans (cast_wide_hi h3)) hw,
    (n10_global hcover).1⟩, (n10_global hcover).2.2.2⟩

/-- The conditional result on the certificate's `z_bracket` (width `< 1.2 · 10⁻³⁴`). -/
theorem n10_conditional_cert (hcover : Cover10) :
    (∃ z : ℝ, P10 z = 0 ∧ (zCertLo : ℝ) ≤ z ∧ z ≤ (zCertHi : ℝ) ∧
      (∀ w : ℝ, (zCertLo : ℝ) ≤ w → w ≤ (zCertHi : ℝ) → P10 w = 0 → w = z) ∧
      minDiam 10 = Real.sqrt z) ∧ h 10 = 1 :=
  n10_conditional_of_bracket bracket_cert hcover

/-- The conditional result on the 50-decimal bracket of seal 009 (`z_lo`, `z_hi`). -/
theorem n10_conditional_seal (hcover : Cover10) :
    (∃ z : ℝ, P10 z = 0 ∧ (zSealLo : ℝ) ≤ z ∧ z ≤ (zSealHi : ℝ) ∧
      (∀ w : ℝ, (zSealLo : ℝ) ≤ w → w ≤ (zSealHi : ℝ) → P10 w = 0 → w = z) ∧
      minDiam 10 = Real.sqrt z) ∧ h 10 = 1 :=
  n10_conditional_of_bracket bracket_seal hcover

/-- The same conclusion from the abstract cover of `global_soundness` (cone-improvable or
frame-identified representatives instead of closed boxes). -/
theorem n10_conditional_of_cover
    (hcover : ∀ (s : ℝ) (X : Fin 10 → ℝ × ℝ), (U10 : ℝ) ^ 2 / z10 ≤ s →
      Admissible (k := 8) U10 s X →
      ∃ X', GridEquiv X X' ∧ Admissible (k := 8) U10 s X' ∧
        (ConeImprovable (k := 8) U10 s X' ∨ FrameIdentified (k := 8) U10 z10 S10 s X')) :
    (∃ z : ℝ, P10 z = 0 ∧ 771 / 100 ≤ z ∧ z ≤ 772 / 100 ∧
      (∀ w : ℝ, 771 / 100 ≤ w → w ≤ 772 / 100 → P10 w = 0 → w = z) ∧
      minDiam 10 = Real.sqrt z) ∧ h 10 = 1 :=
  have key := global_soundness (k := 8) U10_pos z10_pos S10 S10_sep S10_le_z10 S10_active hcover
  ⟨⟨z10, z10_root, z10_mem_wide.1, z10_mem_wide.2, fun _ h1 h2 hw => P10_root_unique h1 h2 hw,
    key.1⟩, key.2.2.2⟩

end N10Cert
