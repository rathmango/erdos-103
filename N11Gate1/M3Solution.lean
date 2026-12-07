module

public import N11Gate1.M3_A3_Chunked16

namespace N11Gate1

public theorem m3_comparator_target :
    Tree4.all verifyRootA3 M3_A3_Chunked16_chunk_4 = true ∧
    Tree4.all verifyRootA3 M3_A3_Chunked16_chunk_5 = true ∧
    Tree4.all verifyRootA3 M3_A3_Chunked16_chunk_6 = true ∧
    Tree4.all verifyRootA3 M3_A3_Chunked16_chunk_7 = true :=
  ⟨M3_A3_Chunked16_ok_4, M3_A3_Chunked16_ok_5, M3_A3_Chunked16_ok_6, M3_A3_Chunked16_ok_7⟩

end N11Gate1
