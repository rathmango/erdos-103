module

public import N11Gate2.VM

/-!
# Gate 2A M4: Exact 28-Cell V8 Grid B Tables & Kernel `rfl` Soundness Certificates

Pure `Nat`/`Bool` tables and checkers for the upper-first (`V8`) 28-cell Grid B partition.
Zero floating-point arithmetic, zero `ofReduceBool`/`native_decide`.
-/

namespace N11Gate2

public section

@[expose] public def GRID_DX : Nat := nat_lit 8388608
@[expose] public def GRID_DY : Nat := nat_lit 7340032
@[expose] public def GRID_YMAX : Nat := nat_lit 29360128
@[expose] public def GRID_Y0 : Nat := nat_lit 37748736

@[expose] public def UNIV_BOX : Box2 := ⟨nat_lit 0, FIVE_U, nat_lit 0, FOUR_U⟩

@[expose] public def initPrefixState : State11T :=
  ⟨⟨⟨OFFSET, OFFSET, OFFSET, OFFSET⟩, ⟨OFFSET_PLUS_U, OFFSET_PLUS_U, OFFSET, OFFSET⟩,
    UNIV_BOX, UNIV_BOX⟩,
   ⟨UNIV_BOX, UNIV_BOX, UNIV_BOX, UNIV_BOX⟩,
   ⟨UNIV_BOX, UNIV_BOX, UNIV_BOX⟩⟩

@[expose] public def rawGridBCell (ix iy : Nat) : Box2 :=
  ⟨OFFSET + ix * GRID_DX, OFFSET + (ix + 1) * GRID_DX,
   GRID_Y0 + iy * GRID_DY, GRID_Y0 + (iy + 1) * GRID_DY⟩

@[expose] public def raw32ToV8 (raw : Nat) : Nat :=
  match raw with
  | 0 => 14
  | 1 => 18
  | 2 => 22
  | 3 => 28
  | 4 => 28
  | 5 => 8
  | 6 => 4
  | 7 => 0
  | 8 => 16
  | 9 => 20
  | 10 => 24
  | 11 => 25
  | 12 => 10
  | 13 => 11
  | 14 => 6
  | 15 => 2
  | 16 => 17
  | 17 => 21
  | 18 => 26
  | 19 => 27
  | 20 => 12
  | 21 => 13
  | 22 => 7
  | 23 => 3
  | 24 => 15
  | 25 => 19
  | 26 => 23
  | 27 => 28
  | 28 => 28
  | 29 => 9
  | 30 => 5
  | 31 => 1
  | _ => 28

@[expose] public def gridBCellV8 (v : Nat) : Box2 :=
  match v with
  | 0 => ⟨nat_lit 67108864, nat_lit 75497472, nat_lit 89128960, nat_lit 96468992⟩
  | 1 => ⟨nat_lit 92274688, nat_lit 100663296, nat_lit 89128960, nat_lit 96468992⟩
  | 2 => ⟨nat_lit 75497472, nat_lit 83886080, nat_lit 89128960, nat_lit 96468992⟩
  | 3 => ⟨nat_lit 83886080, nat_lit 92274688, nat_lit 89128960, nat_lit 96468992⟩
  | 4 => ⟨nat_lit 67108864, nat_lit 75497472, nat_lit 81788928, nat_lit 89128960⟩
  | 5 => ⟨nat_lit 92274688, nat_lit 100663296, nat_lit 81788928, nat_lit 89128960⟩
  | 6 => ⟨nat_lit 75497472, nat_lit 83886080, nat_lit 81788928, nat_lit 89128960⟩
  | 7 => ⟨nat_lit 83886080, nat_lit 92274688, nat_lit 81788928, nat_lit 89128960⟩
  | 8 => ⟨nat_lit 67108864, nat_lit 75497472, nat_lit 74448896, nat_lit 81788928⟩
  | 9 => ⟨nat_lit 92274688, nat_lit 100663296, nat_lit 74448896, nat_lit 81788928⟩
  | 10 => ⟨nat_lit 75497472, nat_lit 83886080, nat_lit 67108864, nat_lit 74448896⟩
  | 11 => ⟨nat_lit 75497472, nat_lit 83886080, nat_lit 74448896, nat_lit 81788928⟩
  | 12 => ⟨nat_lit 83886080, nat_lit 92274688, nat_lit 67108864, nat_lit 74448896⟩
  | 13 => ⟨nat_lit 83886080, nat_lit 92274688, nat_lit 74448896, nat_lit 81788928⟩
  | 14 => ⟨nat_lit 67108864, nat_lit 75497472, nat_lit 37748736, nat_lit 45088768⟩
  | 15 => ⟨nat_lit 92274688, nat_lit 100663296, nat_lit 37748736, nat_lit 45088768⟩
  | 16 => ⟨nat_lit 75497472, nat_lit 83886080, nat_lit 37748736, nat_lit 45088768⟩
  | 17 => ⟨nat_lit 83886080, nat_lit 92274688, nat_lit 37748736, nat_lit 45088768⟩
  | 18 => ⟨nat_lit 67108864, nat_lit 75497472, nat_lit 45088768, nat_lit 52428800⟩
  | 19 => ⟨nat_lit 92274688, nat_lit 100663296, nat_lit 45088768, nat_lit 52428800⟩
  | 20 => ⟨nat_lit 75497472, nat_lit 83886080, nat_lit 45088768, nat_lit 52428800⟩
  | 21 => ⟨nat_lit 83886080, nat_lit 92274688, nat_lit 45088768, nat_lit 52428800⟩
  | 22 => ⟨nat_lit 67108864, nat_lit 75497472, nat_lit 52428800, nat_lit 59768832⟩
  | 23 => ⟨nat_lit 92274688, nat_lit 100663296, nat_lit 52428800, nat_lit 59768832⟩
  | 24 => ⟨nat_lit 75497472, nat_lit 83886080, nat_lit 52428800, nat_lit 59768832⟩
  | 25 => ⟨nat_lit 75497472, nat_lit 83886080, nat_lit 59768832, nat_lit 67108864⟩
  | 26 => ⟨nat_lit 83886080, nat_lit 92274688, nat_lit 52428800, nat_lit 59768832⟩
  | 27 => ⟨nat_lit 83886080, nat_lit 92274688, nat_lit 59768832, nat_lit 67108864⟩
  | _ => UNIV_BOX

@[expose] public def isUpperV8 (v : Nat) : Bool :=
  match v with
  | 0 => true
  | 1 => true
  | 2 => true
  | 3 => true
  | 4 => true
  | 5 => true
  | 6 => true
  | 7 => true
  | 8 => true
  | 9 => true
  | 10 => true
  | 11 => true
  | 12 => true
  | 13 => true
  | 14 => false
  | 15 => false
  | 16 => false
  | 17 => false
  | 18 => false
  | 19 => false
  | 20 => false
  | 21 => false
  | 22 => false
  | 23 => false
  | 24 => false
  | 25 => false
  | 26 => false
  | 27 => false
  | _ => false

@[expose] public def mirrorV8 (v : Nat) : Nat :=
  match v with
  | 0 => 1
  | 1 => 0
  | 2 => 3
  | 3 => 2
  | 4 => 5
  | 5 => 4
  | 6 => 7
  | 7 => 6
  | 8 => 9
  | 9 => 8
  | 10 => 12
  | 11 => 13
  | 12 => 10
  | 13 => 11
  | 14 => 15
  | 15 => 14
  | 16 => 17
  | 17 => 16
  | 18 => 19
  | 19 => 18
  | 20 => 21
  | 21 => 20
  | 22 => 23
  | 23 => 22
  | 24 => 26
  | 25 => 27
  | 26 => 24
  | 27 => 25
  | _ => 28

@[expose] public def yflipV8 (v : Nat) : Nat :=
  match v with
  | 0 => 14
  | 1 => 15
  | 2 => 16
  | 3 => 17
  | 4 => 18
  | 5 => 19
  | 6 => 20
  | 7 => 21
  | 8 => 22
  | 9 => 23
  | 10 => 25
  | 11 => 24
  | 12 => 27
  | 13 => 26
  | 14 => 0
  | 15 => 1
  | 16 => 2
  | 17 => 3
  | 18 => 4
  | 19 => 5
  | 20 => 6
  | 21 => 7
  | 22 => 8
  | 23 => 9
  | 24 => 11
  | 25 => 10
  | 26 => 13
  | 27 => 12
  | _ => 28

@[expose] public def compatMaskV8 (v : Nat) : Nat :=
  match v with
  | 0 => nat_lit 255868926
  | 1 => nat_lit 260063229
  | 2 => nat_lit 264257531
  | 3 => nat_lit 264257527
  | 4 => nat_lit 267665391
  | 5 => nat_lit 267927519
  | 6 => nat_lit 268189631
  | 7 => nat_lit 268189567
  | 8 => nat_lit 268402431
  | 9 => nat_lit 268418559
  | 10 => nat_lit 268434431
  | 11 => nat_lit 268433407
  | 12 => nat_lit 268431359
  | 13 => nat_lit 268427263
  | 14 => nat_lit 268418304
  | 15 => nat_lit 268402176
  | 16 => nat_lit 268369664
  | 17 => nat_lit 268304128
  | 18 => nat_lit 268173264
  | 19 => nat_lit 267911136
  | 20 => nat_lit 267386864
  | 21 => nat_lit 266338288
  | 22 => nat_lit 264241149
  | 23 => nat_lit 260046846
  | 24 => nat_lit 251658239
  | 25 => nat_lit 234881023
  | 26 => nat_lit 201326591
  | 27 => nat_lit 134217727
  | _ => 0

@[expose] public def isCompatV8 (a b : Nat) : Bool :=
  Nat.beq (Nat.mod (Nat.div (compatMaskV8 a) (Nat.pow (nat_lit 2) b)) (nat_lit 2)) (nat_lit 1)

@[expose] public def boxPairPossible (b1 b2 : Box2) : Bool :=
  let gx := natGap b1.x0 b1.x1 b2.x0 b2.x1
  let gy := natGap b1.y0 b1.y1 b2.y0 b2.y1
  let rx := natReach b1.x0 b1.x1 b2.x0 b2.x1
  let ry := natReach b1.y0 b1.y1 b2.y0 b2.y1
  band (Nat.ble (Nat.add (Nat.mul gx gx) (Nat.mul gy gy)) U2)
       (Nat.ble L11 (Nat.add (Nat.mul rx rx) (Nat.mul ry ry)))

@[expose] public def anchor0Box : Box2 := ⟨OFFSET, OFFSET, OFFSET, OFFSET⟩
@[expose] public def anchor1Box : Box2 := ⟨OFFSET_PLUS_U, OFFSET_PLUS_U, OFFSET, OFFSET⟩

@[expose] public def checkRaw32Sound : Bool :=
  (List.range 4).all fun ix =>
    (List.range 8).all fun iy =>
      let raw := ix * 8 + iy
      let v := raw32ToV8 raw
      let b := rawGridBCell ix iy
      if v < 28 then
        box2Eq (gridBCellV8 v) b && (isUpperV8 v == decide (4 ≤ iy))
      else
        !(boxPairPossible b anchor0Box && boxPairPossible b anchor1Box)

@[expose] public def checkV8TablesSound : Bool :=
  (List.range 28).all fun a =>
    let ba := gridBCellV8 a
    let ma := mirrorV8 a
    let ya := yflipV8 a
    let bma := gridBCellV8 ma
    let bya := gridBCellV8 ya
    (ma < 28) && (ya < 28) && (mirrorV8 ma == a) && (yflipV8 ya == a) &&
    (isUpperV8 ma == isUpperV8 a) && (isUpperV8 ya == !(isUpperV8 a)) &&
    (ba.x1 ≤ FIVE_U) && (ba.y1 ≤ FOUR_U) &&
    (bma.x0 == FIVE_U - ba.x1) && (bma.x1 == FIVE_U - ba.x0) &&
    (bma.y0 == ba.y0) && (bma.y1 == ba.y1) &&
    (bya.x0 == ba.x0) && (bya.x1 == ba.x1) &&
    (bya.y0 == FOUR_U - ba.y1) && (bya.y1 == FOUR_U - ba.y0) &&
    (List.range 28).all fun b =>
      if a == b then true
      else if isCompatV8 a b then true
      else !(boxPairPossible ba (gridBCellV8 b))

public theorem gridB_raw32_ok : checkRaw32Sound = true := rfl
public theorem gridB_v8_tables_ok : checkV8TablesSound = true := rfl
public theorem gridB_diag_lt_L11 : GRID_DX * GRID_DX + GRID_DY * GRID_DY < L11 := by decide
public theorem gridB_ymax_covers : 3 * U2 < 4 * GRID_YMAX * GRID_YMAX := by decide

/-! ### Exact Prefix-Tree Soundness Structures (`PrefixCert` + `PrefixCovered`) -/

@[expose] public def insertSortedNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSortedNat x ys

@[expose] public def sortNatList : List Nat → List Nat
  | [] => []
  | x :: xs => insertSortedNat x (sortNatList xs)

@[expose] public def lexLtNat : List Nat → List Nat → Bool
  | [], _ => false
  | _, [] => false
  | a :: as, b :: bs => if a < b then true else if a == b then lexLtNat as bs else false

@[expose] public def mirPrunable (pref : List Nat) : Bool :=
  lexLtNat (sortNatList (pref.map mirrorV8)) pref

public inductive PrefixCert where
  | prunedCount : PrefixCert
  | prunedUpper : PrefixCert
  | prunedMirror : PrefixCert
  | prunedProp (code : Code360) : PrefixCert
  | leaf : PrefixCert
  | branch (code : Code360) (children : List PrefixCert) : PrefixCert

@[expose] public def vmActiveClean (vm : VMState) : Bool :=
  match vm with
  | ⟨true, true, _, [], [], _, false⟩ => true
  | _ => false

mutual
@[expose] public noncomputable def verifyPrefix (d : Nat) (av : List Nat) (uc : Nat) (pref : List Nat)
    (cur : State11T) (c : PrefixCert) (deps : List BoxKey) : Option (List BoxKey) :=
  match c with
  | .prunedCount => if av.length < 9 - d then some deps else none
  | .prunedUpper => if uc + (av.filter isUpperV8).length < 5 then some deps else none
  | .prunedMirror => if mirPrunable pref then some deps else none
  | .prunedProp code =>
    if vmAccepted (runCode360S ⟨true, true, cur, [], [], FarkasAccT.zero, false⟩ code)
    then some deps else none
  | .leaf =>
    if d == 9 then
      match deps with
      | [] => none
      | k :: ks => if stateEq cur (unpackKey k) then some ks else none
    else none
  | .branch code chs =>
    if d < 9 then
      let vm1 := runCode360S ⟨true, true, cur, [], [], FarkasAccT.zero, false⟩ code
      if vmActiveClean vm1 then verifyPrefixChildren d av uc pref vm1.cur chs deps
      else none
    else none

@[expose] public noncomputable def verifyPrefixChildren (d : Nat) (av : List Nat) (uc : Nat) (pref : List Nat)
    (cur : State11T) (chs : List PrefixCert) (deps : List BoxKey) : Option (List BoxKey) :=
  match av, chs with
  | [], [] => some deps
  | v :: rest, ch :: restChs =>
    match verifyPrefix (d + 1) (rest.filter (isCompatV8 v))
        (uc + if isUpperV8 v then 1 else 0) (pref ++ [v])
        (State11T.set cur (d + 2) (gridBCellV8 v)) ch deps with
    | none => none
    | some deps1 => verifyPrefixChildren d rest uc pref cur restChs deps1
  | _, _ => none
end

mutual
public inductive PrefixCovered : Nat → List Nat → Nat → List Nat → State11T → Prop where
  | prunedCount {d : Nat} {av : List Nat} {uc : Nat} {pref : List Nat} {cur : State11T}
      (h : av.length < 9 - d) :
      PrefixCovered d av uc pref cur
  | prunedUpper {d : Nat} {av : List Nat} {uc : Nat} {pref : List Nat} {cur : State11T}
      (h : uc + (av.filter isUpperV8).length < 5) :
      PrefixCovered d av uc pref cur
  | prunedMirror {d : Nat} {av : List Nat} {uc : Nat} {pref : List Nat} {cur : State11T}
      (h : mirPrunable pref = true) :
      PrefixCovered d av uc pref cur
  | prunedProp {d : Nat} {av : List Nat} {uc : Nat} {pref : List Nat} {cur : State11T}
      {code : Code360}
      (h : vmAccepted (runCode360S ⟨true, true, cur, [], [], FarkasAccT.zero, false⟩ code) = true) :
      PrefixCovered d av uc pref cur
  | leaf {av : List Nat} {uc : Nat} {pref : List Nat} {cur : State11T} {root : BoxKey}
      (heq : stateEq cur (unpackKey root) = true)
      (hcov : BoxCovered root) :
      PrefixCovered 9 av uc pref cur
  | branch {d : Nat} {av : List Nat} {uc : Nat} {pref : List Nat} {cur : State11T}
      {code : Code360}
      (hd : d < 9)
      (hrun : vmActiveClean
        (runCode360S ⟨true, true, cur, [], [], FarkasAccT.zero, false⟩ code) = true)
      (hchs : PrefixChildrenCovered d av uc pref
        (runCode360S ⟨true, true, cur, [], [], FarkasAccT.zero, false⟩ code).cur) :
      PrefixCovered d av uc pref cur

public inductive PrefixChildrenCovered : Nat → List Nat → Nat → List Nat → State11T → Prop where
  | nil {d uc : Nat} {pref : List Nat} {cur : State11T} :
      PrefixChildrenCovered d [] uc pref cur
  | cons {d v uc : Nat} {rest : List Nat} {pref : List Nat} {cur : State11T}
      (hhead : PrefixCovered (d + 1) (rest.filter (isCompatV8 v))
        (uc + if isUpperV8 v then 1 else 0) (pref ++ [v])
        (State11T.set cur (d + 2) (gridBCellV8 v)))
      (htail : PrefixChildrenCovered d rest uc pref cur) :
      PrefixChildrenCovered d (v :: rest) uc pref cur
end

mutual
public theorem verifyPrefix_covered (d : Nat) (av : List Nat) (uc : Nat) (pref : List Nat)
    (cur : State11T) (c : PrefixCert) (deps rem : List BoxKey)
    (hok : verifyPrefix d av uc pref cur c deps = some rem)
    (hdeps : BoxListCovered BoxCovered deps) :
    PrefixCovered d av uc pref cur ∧ BoxListCovered BoxCovered rem := by
  cases c with
  | prunedCount =>
    unfold verifyPrefix at hok; split at hok
    · cases hok; exact ⟨.prunedCount ‹_›, hdeps⟩
    · cases hok
  | prunedUpper =>
    unfold verifyPrefix at hok; split at hok
    · cases hok; exact ⟨.prunedUpper ‹_›, hdeps⟩
    · cases hok
  | prunedMirror =>
    unfold verifyPrefix at hok; split at hok
    · cases hok; exact ⟨.prunedMirror ‹_›, hdeps⟩
    · cases hok
  | prunedProp code =>
    unfold verifyPrefix at hok; split at hok
    · cases hok; exact ⟨.prunedProp ‹_›, hdeps⟩
    · cases hok
  | leaf =>
    unfold verifyPrefix at hok; split at hok
    · rename_i hd9; have hd9' : d = 9 := beq_iff_eq.mp hd9; subst hd9'
      cases deps with
      | nil => cases hok
      | cons k ks =>
        cases hdeps with
        | cons hk hks =>
          dsimp only at hok; split at hok
          · cases hok; exact ⟨.leaf ‹_› hk, hks⟩
          · cases hok
    · cases hok
  | branch code chs =>
    unfold verifyPrefix at hok; split at hok
    · rename_i hd9; dsimp only at hok; split at hok
      · rename_i hvm
        have ⟨hchs, hrem⟩ := verifyPrefixChildren_covered d av uc pref _ chs deps rem hok hdeps
        exact ⟨.branch hd9 hvm hchs, hrem⟩
      · cases hok
    · cases hok

public theorem verifyPrefixChildren_covered (d : Nat) (av : List Nat) (uc : Nat) (pref : List Nat)
    (cur : State11T) (chs : List PrefixCert) (deps rem : List BoxKey)
    (hok : verifyPrefixChildren d av uc pref cur chs deps = some rem)
    (hdeps : BoxListCovered BoxCovered deps) :
    PrefixChildrenCovered d av uc pref cur ∧ BoxListCovered BoxCovered rem := by
  cases av with
  | nil =>
    cases chs with
    | nil => unfold verifyPrefixChildren at hok; cases hok; exact ⟨.nil, hdeps⟩
    | cons _ _ => unfold verifyPrefixChildren at hok; cases hok
  | cons v rest =>
    cases chs with
    | nil => unfold verifyPrefixChildren at hok; cases hok
    | cons ch restChs =>
      unfold verifyPrefixChildren at hok
      cases h1 : verifyPrefix (d + 1) (rest.filter (isCompatV8 v))
          (uc + if isUpperV8 v then 1 else 0) (pref ++ [v])
          (State11T.set cur (d + 2) (gridBCellV8 v)) ch deps with
      | none => rw [h1] at hok; cases hok
      | some deps1 =>
        rw [h1] at hok
        have ⟨hhead, hd1⟩ := verifyPrefix_covered _ _ _ _ _ ch deps deps1 h1 hdeps
        have ⟨htail, hrem⟩ := verifyPrefixChildren_covered d rest uc pref cur restChs deps1 rem hok hd1
        exact ⟨.cons hhead htail, hrem⟩
end

/-! ### Compact 28-bit Packed Prefix State & Zero-Motive `branchEq` Helpers -/

@[expose] public def SHIFT_28 : Nat := nat_lit 268435456
@[expose] public def SHIFT_56 : Nat := nat_lit 72057594037927936
@[expose] public def SHIFT_112 : Nat := nat_lit 5192296858534827628530496329220096

@[expose] public def unpackBox112 (w : Nat) : Box2 :=
  let wx := Nat.mod w SHIFT_56
  let wy := Nat.div w SHIFT_56
  ⟨Nat.mod wx SHIFT_28, Nat.div wx SHIFT_28, Nat.mod wy SHIFT_28, Nat.div wy SHIFT_28⟩

@[expose] public def unpackPState (b0 b1 b2 : Nat) : State11T :=
  let p2 := unpackBox112 (Nat.mod b0 SHIFT_112); let r0 := Nat.div b0 SHIFT_112
  let p3 := unpackBox112 (Nat.mod r0 SHIFT_112); let p4 := unpackBox112 (Nat.div r0 SHIFT_112)
  let p5 := unpackBox112 (Nat.mod b1 SHIFT_112); let r1 := Nat.div b1 SHIFT_112
  let p6 := unpackBox112 (Nat.mod r1 SHIFT_112); let p7 := unpackBox112 (Nat.div r1 SHIFT_112)
  let p8 := unpackBox112 (Nat.mod b2 SHIFT_112); let r2 := Nat.div b2 SHIFT_112
  let p9 := unpackBox112 (Nat.mod r2 SHIFT_112); let p10 := unpackBox112 (Nat.div r2 SHIFT_112)
  ⟨⟨anchor0, anchor1, p2, p3⟩, ⟨p4, p5, p6, p7⟩, ⟨p8, p9, p10⟩⟩

public theorem PrefixCovered.branchEq {d : Nat} {av : List Nat} {uc : Nat} {pref : List Nat}
    {cur post : State11T} {code : Code360}
    (hd : nlt d (nat_lit 9) = true)
    (hrun : vmActiveClean
      (runCode360S ⟨true, true, cur, [], [], FarkasAccT.zero, false⟩ code) = true)
    (hst : (runCode360S ⟨true, true, cur, [], [], FarkasAccT.zero, false⟩ code).cur = post)
    (hchs : PrefixChildrenCovered d av uc pref post) :
    PrefixCovered d av uc pref cur :=
  PrefixCovered.branch (by
    unfold nlt at hd; cases h : Nat.ble (nat_lit 9) d
    · exact Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h)
    · rw [h] at hd; cases hd) hrun (hst ▸ hchs)

public theorem PrefixCovered.prunedCountB {d : Nat} {av : List Nat} {uc : Nat} {pref : List Nat}
    {cur : State11T} (h : nlt av.length (9 - d) = true) :
    PrefixCovered d av uc pref cur :=
  PrefixCovered.prunedCount (by
    unfold nlt at h; cases hb : Nat.ble (9 - d) av.length
    · exact Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq.mpr hle] at hb; cases hb)
    · rw [hb] at h; cases h)

public theorem PrefixCovered.prunedUpperB {d : Nat} {av : List Nat} {uc : Nat} {pref : List Nat}
    {cur : State11T} (h : nlt (uc + (av.filter isUpperV8).length) 5 = true) :
    PrefixCovered d av uc pref cur :=
  PrefixCovered.prunedUpper (by
    unfold nlt at h; cases hb : Nat.ble 5 (uc + (av.filter isUpperV8).length)
    · exact Nat.lt_of_not_le (fun hle => by rw [Nat.ble_eq.mpr hle] at hb; cases hb)
    · rw [hb] at h; cases h)

end

end N11Gate2
