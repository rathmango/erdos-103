module

public import N11Gate2.GridBData
public import N11Gate2.G2C6P0
public import N11Gate2.G2C6P1
public import N11Gate2.G2C6P10
public import N11Gate2.G2C6P11
public import N11Gate2.G2C6P12
public import N11Gate2.G2C6P13
public import N11Gate2.G2C6P14
public import N11Gate2.G2C6P15
public import N11Gate2.G2C6P16
public import N11Gate2.G2C6P17
public import N11Gate2.G2C6P18
public import N11Gate2.G2C6P2
public import N11Gate2.G2C6P3
public import N11Gate2.G2C6P4
public import N11Gate2.G2C6P5
public import N11Gate2.G2C6P6
public import N11Gate2.G2C6P7
public import N11Gate2.G2C6P8
public import N11Gate2.G2C6P9

/-! Gate 2A.2 Real Unified Cell `v0 = 6` (`PrefixCovered` Certificate, `W_max <= 700`). -/

namespace N11Gate2

public section

@[expose] public def availCell6G2 : List Nat :=
  ((List.range 28).drop 7).filter (isCompatV8 6)

@[expose] public def stateCell6G2 : State11T :=
  State11T.set initPrefixState 2 (gridBCellV8 6)

private def g2c6r_st_0 : State11T :=
  unpackPState
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000055000004e0000050000004800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)

private def g2c6r_st_1 : State11T :=
  unpackPState
    (nat_lit 0x80000000000000a000000000000055000004e000005800000500000055000004e0000050000004800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)

private def g2c6r_st_2 : State11T :=
  unpackPState
    (nat_lit 0x4e0000047000004800000400000055000004e00000580000050b0fbd55000004e000004f4f0434800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)

private def g2c6r_st_3 : State11T :=
  unpackPState
    (nat_lit 0x4e0000047c7dc8480000040f5d8c55000004e00000580000050b0fbd55000004e000004f4f0434800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a00000000000004e00000470000060000005800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)

private def g2c6r_ps_3 : State11T :=
  unpackPState
    (nat_lit 0x4e0000047c7dc8480000040f5d8c55000004e00000580000050b0fbd55000004e000004f4f0434800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a00000000000004e0000047c7dc85f0a2745800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
private theorem g2c6r_t_3 :
    PrefixCovered 4 [10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
      4 [6, 7, 8, 9] g2c6r_st_3 :=
  PrefixCovered.branchEq (post := g2c6r_ps_3) (code :=
    (.blk1 (nat_lit
      0x7c289d1028000001f1f7238a8000007ce6641028))
  ) rfl rfl rfl (
    PrefixChildrenCovered.cons (g2c6_p0_cov) (
    PrefixChildrenCovered.cons (g2c6_p1_cov) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedMirror rfl) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedMirror rfl) (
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
    PrefixChildrenCovered.nil)))))))))))))))

private def g2c6r_st_4 : State11T :=
  unpackPState
    (nat_lit 0x4e0000047c7dc8480000040f5d8c55000004e00000580000050b0fbd55000004e000004f4f0434800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a00000000000004700000400000050000004800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)

private def g2c6r_ps_4 : State11T :=
  unpackPState
    (nat_lit 0x4e0000047c7dc8480000040f5d8c55000004e00000580000050b0fbd55000004e000004f4f0434800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000047000004000000500000048b0fbd)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
private theorem g2c6r_t_4 :
    PrefixCovered 4 [11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
      4 [6, 7, 8, 10] g2c6r_st_4 :=
  PrefixCovered.branchEq (post := g2c6r_ps_4) (code :=
    (.blk1 (nat_lit
      0x22c3ef7028))
  ) rfl rfl rfl (
    PrefixChildrenCovered.cons (g2c6_p2_cov) (
    PrefixChildrenCovered.cons (g2c6_p3_cov) (
    PrefixChildrenCovered.cons (g2c6_p4_cov) (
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
    PrefixChildrenCovered.nil))))))))))))))

private def g2c6r_ps_2 : State11T :=
  unpackPState
    (nat_lit 0x4e0000047c7dc8480000040f5d8c55000004e00000580000050b0fbd55000004e000004f4f0434800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
private theorem g2c6r_t_2 :
    PrefixCovered 3 [9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
      3 [6, 7, 8] g2c6r_st_2 :=
  PrefixCovered.branchEq (post := g2c6r_ps_2) (code :=
    (.blk1 (nat_lit
      0x7c289d00a0000001f1f723820))
  ) rfl rfl rfl (
    PrefixChildrenCovered.cons (g2c6r_t_3) (
    PrefixChildrenCovered.cons (g2c6r_t_4) (
    PrefixChildrenCovered.cons (g2c6_p5_cov) (
    PrefixChildrenCovered.cons (g2c6_p6_cov) (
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
    PrefixChildrenCovered.nil))))))))))))))))

private def g2c6r_st_5 : State11T :=
  unpackPState
    (nat_lit 0x4e0000047000005000000480000055000004e00000580000050b0fbd55000004e000004f4f0434800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)

private theorem g2c6r_t_5 :
    PrefixCovered 3 [12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
      3 [6, 7, 11] g2c6r_st_5 :=
  (verifyPrefix_covered 3 [12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
    3 [6, 7, 11] g2c6r_st_5
    (.branch
      .empty
      [
      .prunedMirror,
      .prunedUpper,
      .prunedUpper,
      .prunedUpper,
      .prunedUpper,
      .prunedUpper,
      .prunedUpper,
      .prunedCount,
      .prunedCount,
      .prunedCount,
      .prunedCount,
      .prunedCount
      ])
    []
    [] rfl
    BoxListCovered.nil).1

private def g2c6r_ps_1 : State11T :=
  unpackPState
    (nat_lit 0x80000000000000a000000000000055000004e00000580000050b0fbd55000004e000004f4f0434800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
private theorem g2c6r_t_1 :
    PrefixCovered 2 [8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
      2 [6, 7] g2c6r_st_1 :=
  PrefixCovered.branchEq (post := g2c6r_ps_1) (code :=
    (.blk1 (nat_lit
      0x22c3ef61900000022c3ef7118))
  ) rfl rfl rfl (
    PrefixChildrenCovered.cons (g2c6r_t_2) (
    PrefixChildrenCovered.cons (PrefixCovered.prunedMirror rfl) (
    PrefixChildrenCovered.cons (g2c6_p7_cov) (
    PrefixChildrenCovered.cons (g2c6r_t_5) (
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
    PrefixChildrenCovered.nil)))))))))))))))))

private def g2c6r_st_6 : State11T :=
  unpackPState
    (nat_lit 0x80000000000000a00000000000004e0000047000004800000400000055000004e0000050000004800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)

private def g2c6r_st_7 : State11T :=
  unpackPState
    (nat_lit 0x4e000004700000600000058000004e0000047c7dc8480000040f5d8c55000004e0000050000004800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)

private def g2c6r_st_8 : State11T :=
  unpackPState
    (nat_lit 0x4e0000047c7dc85f0a27458000004e0000047c7dc8480000040f5d8c55000004e0000050000004800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a00000000000004700000400000050000004800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)

private def g2c6r_ps_8 : State11T :=
  unpackPState
    (nat_lit 0x4e0000047c7dc85f0a27458000004e0000047c7dc8480000040f5d8c55000004e0000050000004800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000047000004000000500000048b0fbd)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
private theorem g2c6r_t_8 :
    PrefixCovered 4 [11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
      4 [6, 8, 9, 10] g2c6r_st_8 :=
  PrefixCovered.branchEq (post := g2c6r_ps_8) (code :=
    (.blk1 (nat_lit
      0x22c3ef7028))
  ) rfl rfl rfl (
    PrefixChildrenCovered.cons (g2c6_p8_cov) (
    PrefixChildrenCovered.cons (g2c6_p9_cov) (
    PrefixChildrenCovered.cons (g2c6_p10_cov) (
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
    PrefixChildrenCovered.nil))))))))))))))

private def g2c6r_st_9 : State11T :=
  unpackPState
    (nat_lit 0x4e0000047c7dc85f0a27458000004e0000047c7dc8480000040f5d8c55000004e0000050000004800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a00000000000004e00000470000050000004800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)

private def g2c6r_ps_9 : State11T :=
  unpackPState
    (nat_lit 0x4e0000047c7dc85f0a27458000004e00000486ef61474f04341219c655000004ec7dc850000004800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a00000000000004d382384700000500000049d2983)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
private theorem g2c6r_t_9 :
    PrefixCovered 4 [12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
      4 [6, 8, 9, 11] g2c6r_st_9 :=
  PrefixCovered.branchEq (post := g2c6r_ps_9) (code :=
    (.big1
      (hex_pack![
        "22c3ef71a8000007b798e80980000021bbd878180000022c3ef62980000022c3ef71a8000001f1f723a9000000",
        "1f1f722928"
      ]))
  ) rfl rfl rfl (
    PrefixChildrenCovered.cons (g2c6_p11_cov) (
    PrefixChildrenCovered.cons (g2c6_p12_cov) (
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
    PrefixChildrenCovered.nil)))))))))))))

private def g2c6r_ps_7 : State11T :=
  unpackPState
    (nat_lit 0x4e0000047c7dc85f0a27458000004e0000047c7dc8480000040f5d8c55000004e0000050000004800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
private theorem g2c6r_t_7 :
    PrefixCovered 3 [10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
      3 [6, 8, 9] g2c6r_st_7 :=
  PrefixCovered.branchEq (post := g2c6r_ps_7) (code :=
    (.blk1 (nat_lit
      0x7c289d1020000001f1f7238a0000007ce6641020))
  ) rfl rfl rfl (
    PrefixChildrenCovered.cons (g2c6r_t_8) (
    PrefixChildrenCovered.cons (g2c6r_t_9) (
    PrefixChildrenCovered.cons (g2c6_p13_cov) (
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
    PrefixChildrenCovered.nil)))))))))))))))

private def g2c6r_ps_6 : State11T :=
  unpackPState
    (nat_lit 0x80000000000000a00000000000004e0000047c7dc8480000040f5d8c55000004e0000050000004800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
private theorem g2c6r_t_6 :
    PrefixCovered 2 [9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
      2 [6, 8] g2c6r_st_6 :=
  PrefixCovered.branchEq (post := g2c6r_ps_6) (code :=
    (.blk1 (nat_lit
      0x7c289d0098000001f1f723818))
  ) rfl rfl rfl (
    PrefixChildrenCovered.cons (g2c6r_t_7) (
    PrefixChildrenCovered.cons (g2c6_p14_cov) (
    PrefixChildrenCovered.cons (g2c6_p15_cov) (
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
    PrefixChildrenCovered.nil))))))))))))))))

private def g2c6r_st_10 : State11T :=
  unpackPState
    (nat_lit 0x80000000000000a00000000000004e0000047000006000000580000055000004e0000050000004800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)

private def g2c6r_st_11 : State11T :=
  unpackPState
    (nat_lit 0x47000004000000500000048000004e0000047c7dc85f0a274580000055000004e0000050000004800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)

private def g2c6r_ps_11 : State11T :=
  unpackPState
    (nat_lit 0x47000004000000500000048b0fbd4e0000047c7dc85f0a274580000055000004e0000050000004800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
private theorem g2c6r_t_11 :
    PrefixCovered 3 [11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
      3 [6, 9, 10] g2c6r_st_11 :=
  PrefixCovered.branchEq (post := g2c6r_ps_11) (code :=
    (.blk1 (nat_lit
      0x22c3ef7020))
  ) rfl rfl rfl (
    PrefixChildrenCovered.cons (g2c6_p16_cov) (
    PrefixChildrenCovered.cons (g2c6_p17_cov) (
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
    PrefixChildrenCovered.nil))))))))))))))

private def g2c6r_ps_10 : State11T :=
  unpackPState
    (nat_lit 0x80000000000000a00000000000004e0000047c7dc85f0a274580000055000004e0000050000004800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
private theorem g2c6r_t_10 :
    PrefixCovered 2 [10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
      2 [6, 9] g2c6r_st_10 :=
  PrefixCovered.branchEq (post := g2c6r_ps_10) (code :=
    (.blk1 (nat_lit
      0x7c289d1018000001f1f723898000007ce6641018))
  ) rfl rfl rfl (
    PrefixChildrenCovered.cons (g2c6r_t_11) (
    PrefixChildrenCovered.cons (g2c6_p18_cov) (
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
    PrefixChildrenCovered.nil)))))))))))))))

private def g2c6r_st_12 : State11T :=
  unpackPState
    (nat_lit 0x80000000000000a0000000000000470000040000005000000480000055000004e0000050000004800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)

private theorem g2c6r_t_12 :
    PrefixCovered 2 [11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
      2 [6, 10] g2c6r_st_12 :=
  (verifyPrefix_covered 2 [11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
    2 [6, 10] g2c6r_st_12
    (.branch
      (.blk1 (nat_lit
        0x22c3ef7018))
      [
      (.branch
        (.blk1 (nat_lit
          0x26faae7018000001f1f722a18000001f1f7239a0000001f1f722920))
        [
        (.branch
          (.big1
            (hex_pack![
              "22c3ef71a800000294d80b0180000023f1ccaa180000023f1ccb9a00000022c3ef62980000022c3ef71a800000",
              "22c3ef60a8"
            ]))
          [
          (.prunedProp
            (.big1
              (hex_pack![
                "6b000002a57c7a298000002a57c7b1a8000002a57c7a0a8000002a1ba12a18000002a1ba139a00000029de3c2b",
                "280000029de3c3ab00000027e14323200000027e14332300000028a357a2980000028a357b1a80000028a357a0",
                "a800000258769eb2800000258769fab000000251071a32000000251071b230"
              ]))),
          .prunedUpper,
          .prunedUpper,
          .prunedUpper,
          .prunedUpper,
          .prunedUpper,
          .prunedUpper,
          .prunedCount,
          .prunedCount,
          .prunedCount,
          .prunedCount
          ]),
        .prunedUpper,
        .prunedUpper,
        .prunedUpper,
        .prunedUpper,
        .prunedUpper,
        .prunedUpper,
        .prunedCount,
        .prunedCount,
        .prunedCount,
        .prunedCount,
        .prunedCount
        ]),
      .prunedUpper,
      .prunedUpper,
      .prunedUpper,
      .prunedUpper,
      .prunedUpper,
      .prunedUpper,
      .prunedCount,
      .prunedCount,
      .prunedCount,
      .prunedCount,
      .prunedCount,
      .prunedCount
      ])
    []
    [] rfl
    BoxListCovered.nil).1

private def g2c6r_ps_0 : State11T :=
  unpackPState
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000055000004e0000050000004800000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
    (nat_lit 0x80000000000000a000000000000080000000000000a000000000000080000000000000a0000000000000)
private theorem g2c6r_t_0 :
    PrefixCovered 1 [7, 8, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]
      1 [6] g2c6r_st_0 :=
  PrefixCovered.branchEq (post := g2c6r_ps_0) (code :=
    .empty
  ) rfl rfl rfl (
    PrefixChildrenCovered.cons (g2c6r_t_1) (
    PrefixChildrenCovered.cons (g2c6r_t_6) (
    PrefixChildrenCovered.cons (g2c6r_t_10) (
    PrefixChildrenCovered.cons (g2c6r_t_12) (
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
    PrefixChildrenCovered.nil))))))))))))))))))

public theorem prefix_cell6_g2_covered :
    PrefixCovered 1 availCell6G2 (if isUpperV8 6 then 1 else 0) [6] stateCell6G2 :=
  g2c6r_t_0

end

end N11Gate2
