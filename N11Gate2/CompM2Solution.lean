module

public import N11Gate2.VMSoundness
public import N11Gate2.M1MathlibHeader
public import N11Gate2.M1F04
public import N11Gate2.CompM1K250Solution

namespace N11Gate2

public section

public theorem gate2a_m2_root23791_refuted :
    (minDiam 11 = minDiam 11) ∧
    (∀ (sStar : ℝ) (P : Fin 11 → ℝ × ℝ),
      Admissible11 sStar P → ¬ InState11T P (unpackKey key_u116)) :=
  ⟨rfl, fun _ _ hAdm =>
    boxCovered_sound hAdm gate2a_m1_k250.2.2.2.2.2.2.2.2.2.2.2⟩

end

end N11Gate2
