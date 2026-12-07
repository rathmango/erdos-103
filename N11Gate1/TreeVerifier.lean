module

public import N11Gate1.Core

namespace N11Gate1

public section

/-! ### End-to-End Tree Verifiers (A3 Relational-Stream & A2 Full-Propagate)
Supports all 4 leaf types (Interval, Farkas E2-256, Cone-1, Local Rigidity across all 6 real frames)
and strict interior bisection splits using 100% pure Core-10 Nat primitives. -/

@[expose] public def FIVE_U : Nat := nat_lit 167772160
@[expose] public def FOUR_U : Nat := nat_lit 134217728
@[expose] public def SHIFT_37 : Nat := nat_lit 137438953472
@[expose] public def SHIFT_26 : Nat := nat_lit 67108864
@[expose] public def SHIFT_16 : Nat := nat_lit 16

public structure Pt2 where
  x : Nat
  y : Nat

public structure Frame10 where
  fa  : Nat
  fb  : Nat
  rad : Nat
  c0  : Pt2
  c1  : Pt2
  c2  : Pt2
  c3  : Pt2
  c4  : Pt2
  c5  : Pt2
  c6  : Pt2
  c7  : Pt2
  c8  : Pt2
  c9  : Pt2

@[expose] public def frame0 : Frame10 :=
  ⟨nat_lit 0, nat_lit 3, nat_lit 58140,
   ⟨nat_lit 67108864, nat_lit 67108864⟩, ⟨nat_lit 77474519, nat_lit 91361297⟩, ⟨nat_lit 89979460, nat_lit 89382582⟩, ⟨nat_lit 100663296, nat_lit 67108864⟩, ⟨nat_lit 78576931, nat_lit 57824980⟩,
   ⟨nat_lit 90026220, nat_lit 60242899⟩, ⟨nat_lit 97798084, nat_lit 80676166⟩, ⟨nat_lit 90007442, nat_lit 71944703⟩, ⟨nat_lit 78558153, nat_lit 69526783⟩, ⟨nat_lit 82188818, nat_lit 80651118⟩⟩
@[expose] public def frame1 : Frame10 :=
  ⟨nat_lit 0, nat_lit 6, nat_lit 61540,
   ⟨nat_lit 67108864, nat_lit 67108864⟩, ⟨nat_lit 86395555, nat_lit 85099164⟩, ⟨nat_lit 97032631, nat_lit 78233199⟩, ⟨nat_lit 97798084, nat_lit 53541562⟩, ⟨nat_lit 73843854, nat_lit 53980765⟩,
   ⟨nat_lit 85293143, nat_lit 51562846⟩, ⟨nat_lit 100663296, nat_lit 67108864⟩, ⟨nat_lit 90007442, nat_lit 62273025⟩, ⟨nat_lit 78558153, nat_lit 64690945⟩, ⟨nat_lit 86376777, nat_lit 73397360⟩⟩
@[expose] public def frame2 : Frame10 :=
  ⟨nat_lit 1, nat_lit 3, nat_lit 56071,
   ⟨nat_lit 77474519, nat_lit 42856431⟩, ⟨nat_lit 67108864, nat_lit 67108864⟩, ⟨nat_lit 77180945, nat_lit 74779721⟩, ⟨nat_lit 100663296, nat_lit 67108864⟩, ⟨nat_lit 92110059, nat_lit 44729406⟩,
   ⟨nat_lit 98274806, nat_lit 54675684⟩, ⟨nat_lit 88877048, nat_lit 74414033⟩, ⟨nat_lit 89804013, nat_lit 62748987⟩, ⟨nat_lit 83639266, nat_lit 52802709⟩, ⟨nat_lit 78107910, nat_lit 63114675⟩⟩
@[expose] public def frame3 : Frame10 :=
  ⟨nat_lit 1, nat_lit 4, nat_lit 57799,
   ⟨nat_lit 91007647, nat_lit 55952005⟩, ⟨nat_lit 67108864, nat_lit 67108864⟩, ⟨nat_lit 69497354, nat_lit 79542044⟩, ⟨nat_lit 92110059, nat_lit 89488322⟩, ⟨nat_lit 100663296, nat_lit 67108864⟩,
   ⟨nat_lit 98622842, nat_lit 78631412⟩, ⟨nat_lit 78455946, nat_lit 87070403⟩, ⟨nat_lit 86926739, nat_lit 78997100⟩, ⟨nat_lit 88967193, nat_lit 67474552⟩, ⟨nat_lit 77968147, nat_lit 71468741⟩⟩
@[expose] public def frame4 : Frame10 :=
  ⟨nat_lit 1, nat_lit 5, nat_lit 55407,
   ⟨nat_lit 85723105, nat_lit 48423646⟩, ⟨nat_lit 67108864, nat_lit 67108864⟩, ⟨nat_lit 73621647, nat_lit 77965775⟩, ⟨nat_lit 98274806, nat_lit 79542044⟩, ⟨nat_lit 98622842, nat_lit 55586316⟩,
   ⟨nat_lit 100663296, nat_lit 67108864⟩, ⟨nat_lit 84620693, nat_lit 81959964⟩, ⟨nat_lit 89804013, nat_lit 71468741⟩, ⟨nat_lit 87763559, nat_lit 59946194⟩, ⟨nat_lit 78804967, nat_lit 67474552⟩⟩
@[expose] public def frame5 : Frame10 :=
  ⟨nat_lit 2, nat_lit 4, nat_lit 55698,
   ⟨nat_lit 95828997, nat_lit 53168397⟩, ⟨nat_lit 69497354, nat_lit 54675684⟩, ⟨nat_lit 67108864, nat_lit 67108864⟩, ⟨nat_lit 84426468, nat_lit 84725999⟩, ⟨nat_lit 100663296, nat_lit 67108864⟩,
   ⟨nat_lit 94498549, nat_lit 77055142⟩, ⟨nat_lit 72640220, nat_lit 77420831⟩, ⟨nat_lit 83499503, nat_lit 73060953⟩, ⟨nat_lit 89664250, nat_lit 63114675⟩, ⟨nat_lit 77968147, nat_lit 62748987⟩⟩

@[expose] public def getFrame (fIdx : Nat) : Option Frame10 :=
  match Nat.ble fIdx (nat_lit 2) with
  | true =>
    match Nat.beq fIdx (nat_lit 0) with
    | true => some frame0
    | false => match Nat.beq fIdx (nat_lit 1) with | true => some frame1 | false => some frame2
  | false =>
    match Nat.beq fIdx (nat_lit 3) with
    | true => some frame3
    | false => match Nat.beq fIdx (nat_lit 4) with
      | true => some frame4
      | false => match Nat.beq fIdx (nat_lit 5) with | true => some frame5 | false => none

@[expose] public def natAbsDiff (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => Nat.sub b a
  | false => Nat.sub a b

@[expose] public def checkCorePt (st : State11) (slot : Nat) (c : Pt2) (sx sy rad : Nat) : Bool :=
  match c with
  | ⟨cxs, cys⟩ =>
    let tx := match Nat.beq sx (nat_lit 0) with | true => cxs | false => Nat.sub FIVE_U cxs
    let ty := match Nat.beq sy (nat_lit 0) with | true => cys | false => Nat.sub FOUR_U cys
    match State11.get st slot with
    | ⟨bx0, bx1, by0, by1⟩ =>
      let d := nmax (nmax (natAbsDiff bx0 tx) (natAbsDiff bx1 tx))
                    (nmax (natAbsDiff by0 ty) (natAbsDiff by1 ty))
      -- +1 accounts for |U*B_10* - c| <= 1, giving |X - B_10*| <= rad
      Nat.ble (Nat.add d (nat_lit 1)) rad

@[expose] public def ne1 (a b : Nat) : Bool :=
  match Nat.beq a b with | true => false | false => true

@[expose] public def distinctFrom (x : Nat) : List Nat → Bool
  | [] => true
  | y :: ys => band (ne1 x y) (distinctFrom x ys)

@[expose] public def allDistinct : List Nat → Bool
  | [] => true
  | x :: xs => band (distinctFrom x xs) (allDistinct xs)

@[expose] public def labelAt (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 idx : Nat) : Nat :=
  match Nat.ble idx (nat_lit 4) with
  | true =>
    match Nat.ble idx (nat_lit 1) with
    | true => match Nat.beq idx (nat_lit 0) with | true => l0 | false => l1
    | false => match Nat.beq idx (nat_lit 2) with
      | true => l2 | false => match Nat.beq idx (nat_lit 3) with | true => l3 | false => l4
  | false =>
    match Nat.ble idx (nat_lit 7) with
    | true => match Nat.beq idx (nat_lit 5) with
      | true => l5 | false => match Nat.beq idx (nat_lit 6) with | true => l6 | false => l7
    | false => match Nat.beq idx (nat_lit 8) with | true => l8 | false => l9

/-- Faithful local rigidity leaf verifier across all 6 integer frames (Lemma 3.1). -/
@[expose] public def checkLocalRigidity (st : State11) (fIdx sx sy labels40 : Nat) : Bool :=
  let sxOk := Nat.ble sx (nat_lit 1)
  let syOk := Nat.ble sy (nat_lit 1)
  match band sxOk syOk with
  | false => false
  | true =>
    match getFrame fIdx with
    | none => false
    | some ⟨fa, fb, rad, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ =>
      let l0 := Nat.mod labels40 SHIFT_16; let r0 := Nat.div labels40 SHIFT_16
      let l1 := Nat.mod r0 SHIFT_16;       let r1 := Nat.div r0 SHIFT_16
      let l2 := Nat.mod r1 SHIFT_16;       let r2 := Nat.div r1 SHIFT_16
      let l3 := Nat.mod r2 SHIFT_16;       let r3 := Nat.div r2 SHIFT_16
      let l4 := Nat.mod r3 SHIFT_16;       let r4 := Nat.div r3 SHIFT_16
      let l5 := Nat.mod r4 SHIFT_16;       let r5 := Nat.div r4 SHIFT_16
      let l6 := Nat.mod r5 SHIFT_16;       let r6 := Nat.div r5 SHIFT_16
      let l7 := Nat.mod r6 SHIFT_16;       let r7 := Nat.div r6 SHIFT_16
      let l8 := Nat.mod r7 SHIFT_16;       let r8 := Nat.div r7 SHIFT_16
      let l9 := Nat.mod r8 SHIFT_16
      let inBounds :=
        band (nlt l0 (nat_lit 11)) (band (nlt l1 (nat_lit 11)) (band (nlt l2 (nat_lit 11))
        (band (nlt l3 (nat_lit 11)) (band (nlt l4 (nat_lit 11)) (band (nlt l5 (nat_lit 11))
        (band (nlt l6 (nat_lit 11)) (band (nlt l7 (nat_lit 11)) (band (nlt l8 (nat_lit 11))
              (nlt l9 (nat_lit 11))))))))))
      match inBounds with
      | false => false
      | true =>
        match allDistinct [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9] with
        | false => false
        | true =>
          let la := labelAt l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 fa
          let lb := labelAt l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 fb
          let expA := match Nat.beq sx (nat_lit 0) with | true => nat_lit 0 | false => nat_lit 1
          let expB := match Nat.beq sx (nat_lit 0) with | true => nat_lit 1 | false => nat_lit 0
          match band (Nat.beq la expA) (Nat.beq lb expB) with
          | false => false
          | true =>
            band (checkCorePt st l0 c0 sx sy rad)
            (band (checkCorePt st l1 c1 sx sy rad)
            (band (checkCorePt st l2 c2 sx sy rad)
            (band (checkCorePt st l3 c3 sx sy rad)
            (band (checkCorePt st l4 c4 sx sy rad)
            (band (checkCorePt st l5 c5 sx sy rad)
            (band (checkCorePt st l6 c6 sx sy rad)
            (band (checkCorePt st l7 c7 sx sy rad)
            (band (checkCorePt st l8 c8 sx sy rad)
                  (checkCorePt st l9 c9 sx sy rad)))))))))

/-- Check Farkas leaf directly on an already-propagated State11 using E2-256 term blobs. -/
@[expose] public def checkFarkasInTree (st : State11) (t0 t1 t2 : Nat) : Bool :=
  match Nat.beq (Nat.mod t0 (nat_lit 32)) (nat_lit 0) with
  | true => false
  | false =>
    match foldCountedBlob st t0 ⟨Coef11.zero, nat_lit 0, nat_lit 0⟩ with
    | none => false
    | some a1 => match foldCountedBlob st t1 a1 with
      | none => false
      | some a2 => match foldCountedBlob st t2 a2 with
        | none => false
        | some a3 => farkasFinish st a3

/-- Verify pair (wi < wj < 11) witnesses an infeasible interval box (gap^2 > U2 or reach^2 < L11). -/
@[expose] public def checkEmptyWitness (st : State11) (wi wj : Nat) : Bool :=
  match Nat.ble wj wi with
  | true => false
  | false =>
    match Nat.ble (nat_lit 11) wj with
    | true => false
    | false =>
      match State11.get st wi, State11.get st wj with
      | ⟨ix0, ix1, iy0, iy1⟩, ⟨jx0, jx1, jy0, jy1⟩ =>
        let gx := natGap ix0 ix1 jx0 jx1
        let gy := natGap iy0 iy1 jy0 jy1
        match nlt U2 (Nat.add (Nat.mul gx gx) (Nat.mul gy gy)) with
        | true => true
        | false =>
          let rx := natReach ix0 ix1 jx0 jx1
          let ry := natReach iy0 iy1 jy0 jy1
          nlt (Nat.add (Nat.mul rx rx) (Nat.mul ry ry)) L11

/-- Apply one packed 37-bit A3 relational narrowing micro-step:
    w37 = i(4b) | j(4b) | axis(1b) | kind(2b) | k(26b). -/
@[expose] public def applyRelStepWord (st : State11) (w37 : Nat) : Option State11 :=
  let i := Nat.mod w37 SHIFT_16;       let r1 := Nat.div w37 SHIFT_16
  let j := Nat.mod r1 SHIFT_16;        let r2 := Nat.div r1 SHIFT_16
  let axis := Nat.mod r2 (nat_lit 2);  let r3 := Nat.div r2 (nat_lit 2)
  let kind := Nat.mod r3 (nat_lit 4);  let k  := Nat.div r3 (nat_lit 4)
  match band (nlt i (nat_lit 11)) (band (nlt j (nat_lit 11)) (ne1 i j)) with
  | false => none
  | true =>
    match State11.get st i, State11.get st j with
    | ⟨ix0, ix1, iy0, iy1⟩, ⟨jx0, jx1, jy0, jy1⟩ =>
      match Nat.beq axis (nat_lit 0) with
      | true =>
        let minO := natGap iy0 iy1 jy0 jy1
        let maxO := natReach iy0 iy1 jy0 jy1
        match checkRelationalStepA3 ix0 ix1 jx0 jx1 minO maxO kind k with
        | none => none
        | some (nx0, nx1) => some (State11.set st i ⟨nx0, nx1, iy0, iy1⟩)
      | false =>
        let minO := natGap ix0 ix1 jx0 jx1
        let maxO := natReach ix0 ix1 jx0 jx1
        match checkRelationalStepA3 iy0 iy1 jy0 jy1 minO maxO kind k with
        | none => none
        | some (ny0, ny1) => some (State11.set st i ⟨ix0, ix1, ny0, ny1⟩)

/-- Unpack `cnt` 37-bit relational steps from one <=225-bit Nat blob (E2-256 sweet spot). -/
@[expose] public def applyRelBlobFuel (st : State11) : Nat → Nat → Option State11
  | 0, _ => some st
  | c + 1, blob =>
    match applyRelStepWord st (Nat.mod blob SHIFT_37) with
    | none => none
    | some st' => applyRelBlobFuel st' c (Nat.div blob SHIFT_37)

@[expose] public def applyRelBlobs (st : State11) : List Nat → Option State11
  | [] => some st
  | b :: rest =>
    match applyRelBlobFuel st (Nat.mod b (nat_lit 8)) (Nat.div b (nat_lit 8)) with
    | none => none
    | some st' => applyRelBlobs st' rest

/-- Strict interior bisection split helper (enforces 2 <= idx < 11, axis <= 1, lo < cut < hi). -/
@[expose] public def splitState (st : State11) (idx axis cut : Nat) : Option (State11 × State11) :=
  match band (Nat.ble (nat_lit 2) idx) (band (nlt idx (nat_lit 11)) (Nat.ble axis (nat_lit 1))) with
  | false => none
  | true =>
    match State11.get st idx with
    | ⟨x0, x1, y0, y1⟩ =>
      match Nat.beq axis (nat_lit 0) with
      | true =>
        match band (nlt x0 cut) (nlt cut x1) with
        | false => none
        | true => some (State11.set st idx ⟨x0, cut, y0, y1⟩, State11.set st idx ⟨cut, x1, y0, y1⟩)
      | false =>
        match band (nlt y0 cut) (nlt cut y1) with
        | false => none
        | true => some (State11.set st idx ⟨x0, x1, y0, cut⟩, State11.set st idx ⟨x0, x1, cut, y1⟩)

/-! ### Architecture A3: End-to-End Tree Verifier (Zero isqrt, Zero 55-pair Scan!) -/

public inductive ProofNodeA3 where
  | interval (steps : List Nat) (wi wj : Nat) : ProofNodeA3
  | farkas   (steps : List Nat) (t0 t1 t2 : Nat) : ProofNodeA3
  | cone     (steps : List Nat) (a : Nat) (hxNeg : Bool) (hxAbs : Nat) (hyNeg : Bool) (hyAbs : Nat) (wi wj : Nat) : ProofNodeA3
  | localRig (steps : List Nat) (fIdx sx sy labels40 : Nat) : ProofNodeA3
  | split    (steps : List Nat) (idx axis cut : Nat) (left right : ProofNodeA3) : ProofNodeA3

@[expose] public def verifyNodeA3 (st : State11) : ProofNodeA3 → Bool
  | .interval steps wi wj =>
    match applyRelBlobs st steps with
    | none => false
    | some st' => checkEmptyWitness st' wi wj
  | .farkas steps t0 t1 t2 =>
    match applyRelBlobs st steps with
    | none => false
    | some st' => checkFarkasInTree st' t0 t1 t2
  | .cone steps a hxNeg hxAbs hyNeg hyAbs wi wj =>
    match applyRelBlobs st steps with
    | none => false
    | some st' => checkConeWitness1 st' a hxNeg hxAbs hyNeg hyAbs wi wj
  | .localRig steps fIdx sx sy labels40 =>
    match applyRelBlobs st steps with
    | none => false
    | some st' => checkLocalRigidity st' fIdx sx sy labels40
  | .split steps idx axis cut left right =>
    match applyRelBlobs st steps with
    | none => false
    | some st' =>
      match splitState st' idx axis cut with
      | none => false
      | some (stL, stR) =>
        match verifyNodeA3 stL left with
        | false => false
        | true => verifyNodeA3 stR right

public structure RootProofA3 where
  rootBoxBlob : Nat
  tree        : ProofNodeA3

@[expose] public def verifyRootA3 (rp : RootProofA3) : Bool :=
  match rp with
  | ⟨blob, tree⟩ => verifyNodeA3 (unpackState972 blob) tree

/-! ### Architecture A2: End-to-End Tree AST (See N11Gate1.A2Exact for verified residual-dirty verifier) -/

public inductive ProofNodeA2 where
  | interval : ProofNodeA2
  | farkas   (t0 t1 t2 : Nat) : ProofNodeA2
  | cone     (a : Nat) (hxNeg : Bool) (hxAbs : Nat) (hyNeg : Bool) (hyAbs : Nat) (wi wj : Nat) : ProofNodeA2
  | localRig (fIdx sx sy labels40 : Nat) : ProofNodeA2
  | split    (idx axis cut : Nat) (left right : ProofNodeA2) : ProofNodeA2

public structure RootProofA2 where
  rootBoxBlob : Nat
  tree        : ProofNodeA2

/-- Check that every required root ID in `expected` appears in `covered` (for non-tautological T6). -/
@[expose] public def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => match Nat.beq x y with | true => true | false => memNat x ys

@[expose] public def checkRootCoverage (expected covered : List Nat) : Bool :=
  match expected with
  | [] => true
  | r :: rs => band (memNat r covered) (checkRootCoverage rs covered)

end

end N11Gate1
