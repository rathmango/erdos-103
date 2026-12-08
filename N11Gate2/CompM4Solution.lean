module

public import N11Gate2.GlobalBridge
public import N11Gate2.M4Cell8

namespace N11Gate2

public section

@[expose] public def compM4Avail8 : List Nat :=
  ((List.range 28).drop 9).filter (isCompatV8 8)

@[expose] public def compM4State8 : State11T :=
  State11T.set initPrefixState 2 (gridBCellV8 8)

public theorem gate2a_m4_master_bridge :
    PrefixCovered 0 (List.range 28) 0 [] initPrefixState → minDiam 11 = D11 :=
  minDiam_11_eq_D11_of_prefixCovered

public theorem gate2a_m4_closed_form_bridge :
    PrefixCovered 0 (List.range 28) 0 [] initPrefixState →
      ∃ z : ℝ,
        9 * z ^ 4 - 90 * z ^ 3 + 132 * z ^ 2 - 6 * z + 19 = 0 ∧
        8 ≤ z ∧
        (∀ w : ℝ, 8 ≤ w → 9 * w ^ 4 - 90 * w ^ 3 + 132 * w ^ 2 - 6 * w + 19 = 0 → w = z) ∧
        (82222953116864506 : ℝ) / 10000000000000000 ≤ z ∧
        z ≤ (82222953116864507 : ℝ) / 10000000000000000 ∧
        minDiam 11 = Real.sqrt z :=
  minDiam_11_closed_form_of_prefixCovered

public theorem gate2a_m4_bridge_and_cell8 :
    (PrefixCovered 0 (List.range 28) 0 [] initPrefixState → minDiam 11 = D11) ∧
    PrefixCovered 1 compM4Avail8 (if isUpperV8 8 then 1 else 0) [8] compM4State8 :=
  ⟨minDiam_11_eq_D11_of_prefixCovered, prefix_cell8_covered⟩

end

end N11Gate2
