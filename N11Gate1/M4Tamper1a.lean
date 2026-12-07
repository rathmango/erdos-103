module

public import N11Gate1.Core

namespace N11Gate1

@[expose] public def tamperSt0 : State11 := ⟨anchor0,anchor1,⟨71974045,75497472,46414186,48715296⟩,⟨68370014,74068891,55514734,57996023⟩,⟨68631177,73164321,77101025,81788928⟩,⟨78187203,83886080,59768832,61783576⟩,⟨77830623,78882538,69782023,71775737⟩,⟨79352936,83886080,79795214,81788928⟩,⟨83886080,92274688,46240782,52428800⟩,⟨88561552,89613467,67108864,68751462⟩,⟨93376249,96012805,76131689,77774287⟩⟩

/-- T1a: Farkas exact boundary minimum == rhs (anchor pair (0,1) at distance U, single upper term) MUST reject. -/
public theorem t1_farkas_boundary_eq : checkFarkasE1 tamperSt0 [(3, 1)] = false := rfl

/-- T1b: Farkas zero weight w = 0 MUST reject. -/
public theorem t1_farkas_zero_w : checkFarkasE1 tamperSt0 [(3, 0)] = false := rfl

/-- T1c: Farkas empty term list MUST reject. -/
public theorem t1_farkas_empty : checkFarkasE1 tamperSt0 [] = false := rfl

/-- T1d: Farkas invalid edge i >= j (code = 2*(1*11+0) + 1 = 23) MUST reject. -/
public theorem t1_farkas_bad_edge : checkFarkasE1 tamperSt0 [(23, 1)] = false := rfl

/-- T2a: Cone min_dot == 0 and max_dot == 0 at anchor a=0, h=(0,1) against anchor 1 MUST reject. -/
public theorem t2_cone_zero_dot :
    checkConeWitness1 (unpackState972 0x935cc4b25eab8eda8a575b31d139ec3fe93cb92ca8ec71ad1b969a8ad670f05be642a6ed5a50dc7277200000de77ce2a0000051724cf8f66f171c0000258b0124a5b8a77d12f5ce40000259f57748b0fbd5eccc76b81191e8000004e4f4da9c0000129f6dfa1c989741aa8ea6400000c3bffe22c9a2cc45e51c) 0 false 0 false 1 0 1 = false := rfl

/-- T2b: Cone invalid witness wi == wj MUST reject. -/
public theorem t2_cone_eq_witness :
    checkConeWitness1 (unpackState972 0x935cc4b25eab8eda8a575b31d139ec3fe93cb92ca8ec71ad1b969a8ad670f05be642a6ed5a50dc7277200000de77ce2a0000051724cf8f66f171c0000258b0124a5b8a77d12f5ce40000259f57748b0fbd5eccc76b81191e8000004e4f4da9c0000129f6dfa1c989741aa8ea6400000c3bffe22c9a2cc45e51c) 1 true 703014 true 711176 3 3 = false := rfl

/-- T2c: Cone zero direction vector (hx, hy) = (0, 0) MUST reject. -/
public theorem t2_cone_zero_vec :
    checkConeScan55 (unpackState972 0x935cc4b25eab8eda8a575b31d139ec3fe93cb92ca8ec71ad1b969a8ad670f05be642a6ed5a50dc7277200000de77ce2a0000051724cf8f66f171c0000258b0124a5b8a77d12f5ce40000259f57748b0fbd5eccc76b81191e8000004e4f4da9c0000129f6dfa1c989741aa8ea6400000c3bffe22c9a2cc45e51c) 0 false 0 false 0 = false := rfl

/-- T3a: Exact ceil_isqrt off-by-1 (u - 1) MUST reject. -/
public theorem t3_ceil_sqrt_offby1 : checkExactCeilSqrt 1125899905842624 33554431 = false := rfl

/-- T3b: Exact floor_isqrt off-by-1 (l + 1) MUST reject. -/
public theorem t3_floor_sqrt_offby1 : checkExactFloorSqrt 136932554224861 11701819 = false := rfl

/-- T3c: A3 relational upper bound off-by-1 (k = u - 1, k^2 + minO^2 < U2) MUST reject. -/
public theorem t3_a3_upper_offby1 :
    checkRelationalStepA3 67108864 100663296 100663296 100663296 1000 1000 0 33554431 = none := rfl

/-- T3d: A3 relational lower bound off-by-1 (k = l + 1, k^2 + maxO^2 > L11) MUST reject. -/
public theorem t3_a3_lower_offby1 :
    checkRelationalStepA3 67108864 67108964 67108864 67108964 1000 1000 2 11701819 = none := rfl

/-- T3e: A3 relational lower guard boundary b == c + k (NOT strictly <) MUST reject. -/
public theorem t3_a3_lower_guard_eq :
    checkRelationalStepA3 67108864 78810682 67108864 78810682 1000 1000 2 11701818 = none := rfl

/-- Real propagateA2 bit-exact parity check against Python propagate on sample root box. -/
@[expose] public def propParityIn : State11 := ⟨anchor0,anchor1,⟨67108864,75497472,45088768,52428800⟩,⟨67108864,75497472,52428800,59768832⟩,⟨67108864,75497472,74448896,81788928⟩,⟨75497472,83886080,59768832,67108864⟩,⟨75497472,83886080,67108864,74448896⟩,⟨75497472,83886080,74448896,81788928⟩,⟨83886080,92274688,45088768,52428800⟩,⟨83886080,92274688,67108864,74448896⟩,⟨92274688,100663296,74448896,81788928⟩⟩
@[expose] public def propParityExpected : State11 := ⟨anchor0,anchor1,⟨71974045,75497472,46414186,48715296⟩,⟨68370014,74068891,55514734,57996023⟩,⟨68631177,73164321,77101025,81788928⟩,⟨78187203,83886080,59768832,61783576⟩,⟨77830623,78882538,69782023,71775737⟩,⟨79352936,83886080,79795214,81788928⟩,⟨83886080,92274688,46240782,52428800⟩,⟨88561552,89613467,67108864,68751462⟩,⟨93376249,96012805,76131689,77774287⟩⟩

@[expose] public def stateEq (a b : State11) : Bool :=
  Box2.eq a.p0 b.p0 && Box2.eq a.p1 b.p1 && Box2.eq a.p2 b.p2 && Box2.eq a.p3 b.p3 &&
  Box2.eq a.p4 b.p4 && Box2.eq a.p5 b.p5 && Box2.eq a.p6 b.p6 && Box2.eq a.p7 b.p7 &&
  Box2.eq a.p8 b.p8 && Box2.eq a.p9 b.p9 && Box2.eq a.p10 b.p10

public theorem t3_propagate_parity_ok :
    (match propagateA2 propParityIn with
     | none => false
     | some out => stateEq out propParityExpected) = true := rfl

end N11Gate1
