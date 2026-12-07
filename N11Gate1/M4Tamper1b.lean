module

public import N11Gate1.TreeVerifier

namespace N11Gate1

public section

/-- T4a: Split cut == lo_c (degenerate left/right boundary) MUST reject. -/
public theorem t4_split_cut_eq_lo :
    (match splitState (unpackState972 (nat_lit 0x9c000011c0000300000058000007200000c80000300000058000009c000011c00002c0000050000008e000010000002c0000050000008000000e400002c0000050000008e00001000000280000048000006400000ac0000280000048000009c000011c0000240000040000007200000c8000024000004000000)) (nat_lit 2) (nat_lit 0) (nat_lit 67108864) with
     | none => true | some _ => false) = true := rfl

/-- T4b: Split cut == hi_c MUST reject. -/
public theorem t4_split_cut_eq_hi :
    (match splitState (unpackState972 (nat_lit 0x9c000011c0000300000058000007200000c80000300000058000009c000011c00002c0000050000008e000010000002c0000050000008000000e400002c0000050000008e00001000000280000048000006400000ac0000280000048000009c000011c0000240000040000007200000c8000024000004000000)) (nat_lit 2) (nat_lit 0) (nat_lit 75497472) with
     | none => true | some _ => false) = true := rfl

/-- T4c: Split on anchor index 0 or 1 MUST reject. -/
public theorem t4_split_anchor0 :
    (match splitState (unpackState972 (nat_lit 0x9c000011c0000300000058000007200000c80000300000058000009c000011c00002c0000050000008e000010000002c0000050000008000000e400002c0000050000008e00001000000280000048000006400000ac0000280000048000009c000011c0000240000040000007200000c8000024000004000000)) (nat_lit 0) (nat_lit 0) (nat_lit 67108864) with
     | none => true | some _ => false) = true := rfl

/-- T4d: Split with invalid axis = 2 MUST reject. -/
public theorem t4_split_bad_axis :
    (match splitState (unpackState972 (nat_lit 0x9c000011c0000300000058000007200000c80000300000058000009c000011c00002c0000050000008e000010000002c0000050000008000000e400002c0000050000008e00001000000280000048000006400000ac0000280000048000009c000011c0000240000040000007200000c8000024000004000000)) (nat_lit 2) (nat_lit 2) (nat_lit 67108865) with
     | none => true | some _ => false) = true := rfl

/-- T5_pos: Real local rigidity leaf from root 24344 (frame 5) MUST accept! -/
public theorem t5_local_real_accepts :
    checkLocalRigidity (unpackState972 (nat_lit 0x97bb9912f4a0eaede36f5db36616c5b010d8852c6d6221d5ab3dc39c0000136f63ca83bae5d000000886476d107d102ad4623d5a126574a7aaee931a728327a3505cc0b87ae13d0f0b452541069ca7a6f15e6aee4bc9a7f67c00004f700009a9d36b3514ec2251797c4959b76d09df0d9eb4e22f1854c5dad6e)) (nat_lit 5) (nat_lit 1) (nat_lit 1) (nat_lit 0x75692041a3) = true := rfl

/-- T5a: Local rigidity with dist == rad (violating +1 center slack: dist + 1 <= rad) MUST reject! -/
public theorem t5_local_slack_offby1 :
    checkLocalRigidity (unpackState972 (nat_lit 0x97bb9912f4a0eaede36f5db36616c5b010d8852c6d6221d5ab3dc39c0000136f63ca83bae5d000000886476d107d102ad4623d5a126574a7aaee931a728327a3505cc0b87ae13d0f0b452541069ca7a6f15e6aee4bc9a7f67c00004f700009a9d36b3514ec2254ec6c4959b76d09df0d9eb4e22f1854c5dad6e)) (nat_lit 5) (nat_lit 1) (nat_lit 1) (nat_lit 0x75692041a3) = false := rfl

/-- T5b: Local rigidity with duplicate slot in labels_10 MUST reject! -/
public theorem t5_local_dup_labels :
    checkLocalRigidity (unpackState972 (nat_lit 0x97bb9912f4a0eaede36f5db36616c5b010d8852c6d6221d5ab3dc39c0000136f63ca83bae5d000000886476d107d102ad4623d5a126574a7aaee931a728327a3505cc0b87ae13d0f0b452541069ca7a6f15e6aee4bc9a7f67c00004f700009a9d36b3514ec2251797c4959b76d09df0d9eb4e22f1854c5dad6e)) (nat_lit 5) (nat_lit 1) (nat_lit 1) (nat_lit 0x7569204133) = false := rfl

/-- T5c: Local rigidity with flipped sx anchor swap MUST reject! -/
public theorem t5_local_wrong_sx :
    checkLocalRigidity (unpackState972 (nat_lit 0x97bb9912f4a0eaede36f5db36616c5b010d8852c6d6221d5ab3dc39c0000136f63ca83bae5d000000886476d107d102ad4623d5a126574a7aaee931a728327a3505cc0b87ae13d0f0b452541069ca7a6f15e6aee4bc9a7f67c00004f700009a9d36b3514ec2251797c4959b76d09df0d9eb4e22f1854c5dad6e)) (nat_lit 5) (nat_lit 0) (nat_lit 1) (nat_lit 0x75692041a3) = false := rfl

/-- T5d: Local rigidity with out-of-range frame index 6 MUST reject! -/
public theorem t5_local_bad_frame :
    checkLocalRigidity (unpackState972 (nat_lit 0x97bb9912f4a0eaede36f5db36616c5b010d8852c6d6221d5ab3dc39c0000136f63ca83bae5d000000886476d107d102ad4623d5a126574a7aaee931a728327a3505cc0b87ae13d0f0b452541069ca7a6f15e6aee4bc9a7f67c00004f700009a9d36b3514ec2251797c4959b76d09df0d9eb4e22f1854c5dad6e)) (nat_lit 6) (nat_lit 1) (nat_lit 1) (nat_lit 0x75692041a3) = false := rfl

/-- T6_cov: Non-tautological root-coverage omission check (dropping root 3 from [0,1,2,3,4] MUST reject, full coverage accepts). -/
public theorem t6_coverage_full_accepts :
    checkRootCoverage [nat_lit 0, nat_lit 1, nat_lit 2, nat_lit 3, nat_lit 4]
                      [nat_lit 0, nat_lit 1, nat_lit 2, nat_lit 3, nat_lit 4] = true := rfl

public theorem t6_coverage_omitted_rejects :
    checkRootCoverage [nat_lit 0, nat_lit 1, nat_lit 2, nat_lit 3, nat_lit 4]
                      [nat_lit 0, nat_lit 1, nat_lit 2, nat_lit 4] = false := rfl

end

end N11Gate1
