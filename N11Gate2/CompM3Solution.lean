module

public import N11Gate2.Lemma31

namespace N11Gate2

public theorem gate2a_m3_core_and_all6_frames :
    minDiam 11 ≤ D11 ∧
    (∀ (sStar : ℝ) (P : Fin 11 → ℝ × ℝ),
      (U2 : ℝ) / z11 < sStar →
      P ⟨0, by decide⟩ = ((OFFSET : ℝ), (OFFSET : ℝ)) →
      P ⟨1, by decide⟩ = ((OFFSET_PLUS_U : ℝ), (OFFSET : ℝ)) →
      (∀ i j : Fin 11, i ≠ j → sStar ≤ distSq (P i) (P j)) →
      (∀ i j : Fin 11, i ≠ j → distSq (P i) (P j) ≤ (U2 : ℝ)) →
      LocalFramesRefuted P) :=
  ⟨minDiam_11_le_D11, fun _ _ hs h0 h1 hsep hdiam =>
    localFramesRefuted_of_strict_sStar hs h0 h1 hsep hdiam⟩

end N11Gate2
