module

public import N11Gate2.GlobalBridge
public import N11Gate2.G2C6Prefix
public import N11Gate2.G2C4Prefix

namespace N11Gate2

public section

@[expose] public def sliceC64Avail6 : List Nat :=
  ((List.range 28).drop 7).filter (isCompatV8 6)
@[expose] public def sliceC64State6 : State11T :=
  State11T.set initPrefixState 2 (gridBCellV8 6)
@[expose] public def sliceC64Avail4 : List Nat :=
  ((List.range 28).drop 5).filter (isCompatV8 4)
@[expose] public def sliceC64State4 : State11T :=
  State11T.set initPrefixState 2 (gridBCellV8 4)

public theorem gate2a2_slice_c64 :
    (PrefixCovered 0 (List.range 28) 0 [] initPrefixState →
      ∃ z : ℝ,
        9 * z ^ 4 - 90 * z ^ 3 + 132 * z ^ 2 - 6 * z + 19 = 0 ∧
        8 ≤ z ∧
        (∀ w : ℝ, 8 ≤ w → 9 * w ^ 4 - 90 * w ^ 3 + 132 * w ^ 2 - 6 * w + 19 = 0 → w = z) ∧
        (82222953116864506 : ℝ) / 10000000000000000 ≤ z ∧
        z ≤ (82222953116864507 : ℝ) / 10000000000000000 ∧
        minDiam 11 = Real.sqrt z) ∧
    PrefixCovered 1 sliceC64Avail6 (if isUpperV8 6 then 1 else 0) [6] sliceC64State6 ∧
    PrefixCovered 1 sliceC64Avail4 (if isUpperV8 4 then 1 else 0) [4] sliceC64State4 :=
  ⟨minDiam_11_closed_form_of_prefixCovered, prefix_cell6_g2_covered, prefix_cell4_g2_covered⟩

end

end N11Gate2
