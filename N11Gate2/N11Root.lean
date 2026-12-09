module

public import N11Gate2.GridBData
public import N11Gate2.G2C0Prefix
public import N11Gate2.G2C2Prefix
public import N11Gate2.G2C4Prefix
public import N11Gate2.G2C6Prefix
public import N11Gate2.G2C8Prefix

/-! Gate 2B Unconditional Depth-0 Root Stitch (`PrefixCovered 0 (List.range 28) 0 [] initPrefixState`). -/

namespace N11Gate2

public section

public theorem prefix_root_covered :
    PrefixCovered 0 (List.range 28) 0 [] initPrefixState :=
  PrefixCovered.branchEq (post := initPrefixState) (code := .empty) rfl rfl rfl (
    PrefixChildrenCovered.cons (prefix_cell0_g2_covered) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedMirror rfl) (
    PrefixChildrenCovered.cons (prefix_cell2_g2_covered) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedMirror rfl) (
    PrefixChildrenCovered.cons (prefix_cell4_g2_covered) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedMirror rfl) (
    PrefixChildrenCovered.cons (prefix_cell6_g2_covered) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedMirror rfl) (
    PrefixChildrenCovered.cons (prefix_cell8_g2_covered) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedMirror rfl) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedUpperB rfl) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedUpperB rfl) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedUpperB rfl) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedUpperB rfl) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedUpperB rfl) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedUpperB rfl) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedUpperB rfl) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedUpperB rfl) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedUpperB rfl) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedUpperB rfl) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedCountB rfl) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedCountB rfl) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedCountB rfl) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedCountB rfl) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedCountB rfl) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedCountB rfl) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedCountB rfl) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedCountB rfl) (
    PrefixChildrenCovered.nil)))))))))))))))))))))))))))))

end

end N11Gate2
