import N10Cert

/-! L3: `Cover10` is not vacuous: its domain contains the normalized copy of the candidate, at
the critical scale `s = U10² / z10`, and that configuration is `FrameIdentified` (so the
conclusion required by `Cover10` is attainable there). -/

namespace L3Cover

open N101213Core N10Cert

noncomputable def σ : Equiv.Perm (Fin 10) := Equiv.swap 1 2

noncomputable def X (i : Fin 10) : ℝ × ℝ := ((U10 : ℝ) * (q0 (σ i)).1, (U10 : ℝ) * (q0 (σ i)).2)

theorem X_distSq (i j : Fin 10) :
    distSq (X i) (X j) = (U10 : ℝ) ^ 2 / z10 * distSq (S10 (σ i)) (S10 (σ j)) := by
  have h := S10_distSq_q0 (σ i) (σ j)
  have hz := z10_pos.ne'
  have e : distSq (X i) (X j) = (U10 : ℝ) ^ 2 * distSq (q0 (σ i)) (q0 (σ j)) := by
    unfold X distSq; ring
  rw [e, h]; field_simp

theorem X_admissible : Admissible (k := 8) U10 ((U10 : ℝ) ^ 2 / z10) X := by
  have hU : (0 : ℝ) < (U10 : ℝ) := by exact_mod_cast U10_pos
  have hc : 0 < (U10 : ℝ) ^ 2 / z10 := by have := z10_pos; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · show X 0 = (0, 0)
    have : σ 0 = 0 := by decide
    simp only [X, this, q0_zero, mul_zero]
  · show X 1 = ((U10 : ℝ), 0)
    have : σ 1 = 2 := by decide
    simp only [X, this, q0_two, mul_one, mul_zero]
  · intro i j hij
    rw [X_distSq]
    have h1 := S10_sep (σ i) (σ j) (fun h => hij (σ.injective h))
    nlinarith
  · intro i j
    rw [X_distSq]
    have h2 := S10_le_z10 (σ i) (σ j)
    have hz := z10_pos
    calc (U10 : ℝ) ^ 2 / z10 * distSq (S10 (σ i)) (S10 (σ j)) ≤ (U10 : ℝ) ^ 2 / z10 * z10 :=
          mul_le_mul_of_nonneg_left h2 hc.le
      _ = (U10 : ℝ) ^ 2 := by field_simp

theorem X_frameIdentified :
    FrameIdentified (k := 8) U10 z10 S10 ((U10 : ℝ) ^ 2 / z10) X :=
  ⟨rfl, σ, σ.bijective, X_distSq⟩

/-- The antecedent of `Cover10` is satisfiable (so `Cover10` is not vacuously true). -/
theorem cover10_domain_nonempty :
    ∃ s X, (U10 : ℝ) ^ 2 / z10 ≤ s ∧ Admissible (k := 8) U10 s X :=
  ⟨_, X, le_rfl, X_admissible⟩

end L3Cover
