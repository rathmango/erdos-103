module

public import N11Gate2.GlobalBridge
public import N11Gate2.G2C8Prefix

namespace N11Gate2

public section

@[expose] public def sliceC8Avail8 : List Nat :=
  ((List.range 28).drop 9).filter (isCompatV8 8)
@[expose] public def sliceC8State8 : State11T :=
  State11T.set initPrefixState 2 (gridBCellV8 8)

public theorem gate2a2_slice_c8 :
    (PrefixCovered 0 (List.range 28) 0 [] initPrefixState →
      ∃ z : ℝ,
        9 * z ^ 4 - 90 * z ^ 3 + 132 * z ^ 2 - 6 * z + 19 = 0 ∧
        8 ≤ z ∧
        (∀ w : ℝ, 8 ≤ w → 9 * w ^ 4 - 90 * w ^ 3 + 132 * w ^ 2 - 6 * w + 19 = 0 → w = z) ∧
        (82222953116864506 : ℝ) / 10000000000000000 ≤ z ∧
        z ≤ (82222953116864507 : ℝ) / 10000000000000000 ∧
        minDiam 11 = Real.sqrt z) ∧
    PrefixCovered 1 sliceC8Avail8 (if isUpperV8 8 then 1 else 0) [8] sliceC8State8 :=
  ⟨minDiam_11_closed_form_of_prefixCovered, prefix_cell8_g2_covered⟩

end

end N11Gate2
