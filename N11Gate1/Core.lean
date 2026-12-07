module

namespace N11Gate1

public section

/-! ### Raw Core-10 Nat Constants & Zero-Wrapper Primitives
All hot-path verifiers bypass HAdd/HSub/HMul/HDiv/HMod/OfNat/ite/Decidable/record-update
wrappers to prevent call-by-name WHNF thunk blowup across all 6 Lean 4.36.0 kernels. -/

@[expose] public def U : Nat := nat_lit 33554432
@[expose] public def U2 : Nat := nat_lit 1125899906842624
@[expose] public def L11 : Nat := nat_lit 136932555224861
@[expose] public def OFFSET : Nat := nat_lit 67108864 -- 2 * U, shifted coords in [37.75M, 100.66M]
@[expose] public def OFFSET_PLUS_U : Nat := nat_lit 100663296 -- 3 * U
@[expose] public def U_PLUS_2 : Nat := nat_lit 33554434
@[expose] public def FIVE_U2 : Nat := nat_lit 5629499534213120

@[expose] public def SHIFT_27 : Nat := nat_lit 134217728       -- 2^27
@[expose] public def SHIFT_35 : Nat := nat_lit 34359738368     -- 2^35 (code: 8b + w: 27b)
@[expose] public def SHIFT_8  : Nat := nat_lit 256             -- 2^8
@[expose] public def SHIFT_54 : Nat := nat_lit 18014398509481984 -- 2^54 (2 coords)
@[expose] public def SHIFT_108 : Nat := nat_lit 324518553658426726783156020576256 -- 2^108 (1 box)

@[expose] public def nmin (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => a
  | false => b

@[expose] public def nmax (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => b
  | false => a

@[expose] public def nlt (a b : Nat) : Bool :=
  match Nat.ble b a with
  | true => false
  | false => true

@[expose] public def band (a b : Bool) : Bool :=
  match a with
  | true => b
  | false => false

@[expose] public def bor (a b : Bool) : Bool :=
  match a with
  | true => true
  | false => b

/-- Balanced 4-way / 8-word tree for compact kernel-friendly sequences (depth <= 8). -/
public inductive WordTree where
  | empty : WordTree
  | blk1 (w0 : Nat) : WordTree
  | blk4 (w0 w1 w2 w3 : Nat) : WordTree
  | blk8 (w0 w1 w2 w3 w4 w5 w6 w7 : Nat) : WordTree
  | node2 (a b : WordTree) : WordTree
  | node4 (a b c d : WordTree) : WordTree

/-- Shifted (+2U) 11-point box state stored as flat tuple of 11 boxes (44 Nats). -/
public structure Box2 where
  x0 : Nat
  x1 : Nat
  y0 : Nat
  y1 : Nat

@[expose] public def Box2.eq (a b : Box2) : Bool :=
  match a, b with
  | ⟨ax0, ax1, ay0, ay1⟩, ⟨bx0, bx1, by0, by1⟩ =>
    match Nat.beq ax0 bx0 with
    | false => false
    | true => match Nat.beq ax1 bx1 with
      | false => false
      | true => match Nat.beq ay0 by0 with
        | false => false
        | true => Nat.beq ay1 by1

public structure State11 where
  p0  : Box2
  p1  : Box2
  p2  : Box2
  p3  : Box2
  p4  : Box2
  p5  : Box2
  p6  : Box2
  p7  : Box2
  p8  : Box2
  p9  : Box2
  p10 : Box2

/-- Binary-tree Nat.ble lookup (at most 4 Nat.ble steps, never unfolds Nat.succ). -/
@[expose] public def State11.get (s : State11) (i : Nat) : Box2 :=
  match s with
  | ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ =>
    match Nat.ble i (nat_lit 5) with
    | true =>
      match Nat.ble i (nat_lit 2) with
      | true =>
        match Nat.beq i (nat_lit 0) with
        | true => p0
        | false => match Nat.beq i (nat_lit 1) with | true => p1 | false => p2
      | false =>
        match Nat.beq i (nat_lit 3) with
        | true => p3
        | false => match Nat.beq i (nat_lit 4) with | true => p4 | false => p5
    | false =>
      match Nat.ble i (nat_lit 8) with
      | true =>
        match Nat.beq i (nat_lit 6) with
        | true => p6
        | false => match Nat.beq i (nat_lit 7) with | true => p7 | false => p8
      | false =>
        match Nat.beq i (nat_lit 9) with | true => p9 | false => p10

/-- Explicit destructuring State11.set: forces `s` ONCE (zero exponential record-update thunks!). -/
@[expose] public def State11.set (s : State11) (i : Nat) (b : Box2) : State11 :=
  match s with
  | ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ =>
    match Nat.ble i (nat_lit 5) with
    | true =>
      match Nat.ble i (nat_lit 2) with
      | true =>
        match Nat.beq i (nat_lit 0) with
        | true => ⟨b, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩
        | false => match Nat.beq i (nat_lit 1) with
          | true => ⟨p0, b, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩
          | false => ⟨p0, p1, b, p3, p4, p5, p6, p7, p8, p9, p10⟩
      | false =>
        match Nat.beq i (nat_lit 3) with
        | true => ⟨p0, p1, p2, b, p4, p5, p6, p7, p8, p9, p10⟩
        | false => match Nat.beq i (nat_lit 4) with
          | true => ⟨p0, p1, p2, p3, b, p5, p6, p7, p8, p9, p10⟩
          | false => ⟨p0, p1, p2, p3, p4, b, p6, p7, p8, p9, p10⟩
    | false =>
      match Nat.ble i (nat_lit 8) with
      | true =>
        match Nat.beq i (nat_lit 6) with
        | true => ⟨p0, p1, p2, p3, p4, p5, b, p7, p8, p9, p10⟩
        | false => match Nat.beq i (nat_lit 7) with
          | true => ⟨p0, p1, p2, p3, p4, p5, p6, b, p8, p9, p10⟩
          | false => ⟨p0, p1, p2, p3, p4, p5, p6, p7, b, p9, p10⟩
      | false =>
        match Nat.beq i (nat_lit 9) with
        | true => ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, b, p10⟩
        | false => ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, b⟩

@[expose] public def anchor0 : Box2 := ⟨OFFSET, OFFSET, OFFSET, OFFSET⟩
@[expose] public def anchor1 : Box2 := ⟨OFFSET_PLUS_U, OFFSET_PLUS_U, OFFSET, OFFSET⟩

/-- Dual (pos, neg) Nat accumulator for 11 x 2 Farkas linear coefficients (44 Nats, zero Int!). -/
public structure CoefPair where
  xp : Nat
  xn : Nat
  yp : Nat
  yn : Nat

@[expose] public def CoefPair.zero : CoefPair := ⟨nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0⟩

@[expose] public def CoefPair.add (p : CoefPair) (dxp dxn dyp dyn : Nat) : CoefPair :=
  match p with
  | ⟨xp, xn, yp, yn⟩ => ⟨Nat.add xp dxp, Nat.add xn dxn, Nat.add yp dyp, Nat.add yn dyn⟩

public structure Coef11 where
  c0  : CoefPair
  c1  : CoefPair
  c2  : CoefPair
  c3  : CoefPair
  c4  : CoefPair
  c5  : CoefPair
  c6  : CoefPair
  c7  : CoefPair
  c8  : CoefPair
  c9  : CoefPair
  c10 : CoefPair

@[expose] public def Coef11.zero : Coef11 :=
  ⟨.zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .zero⟩

/-- Explicit destructuring Coef11.addAt: forces `c` ONCE via Coef11.casesOn! -/
@[expose] public def Coef11.addAt (c : Coef11) (i dxp dxn dyp dyn : Nat) : Coef11 :=
  match c with
  | ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ =>
    match Nat.ble i (nat_lit 5) with
    | true =>
      match Nat.ble i (nat_lit 2) with
      | true =>
        match Nat.beq i (nat_lit 0) with
        | true => ⟨CoefPair.add c0 dxp dxn dyp dyn, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩
        | false => match Nat.beq i (nat_lit 1) with
          | true => ⟨c0, CoefPair.add c1 dxp dxn dyp dyn, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩
          | false => ⟨c0, c1, CoefPair.add c2 dxp dxn dyp dyn, c3, c4, c5, c6, c7, c8, c9, c10⟩
      | false =>
        match Nat.beq i (nat_lit 3) with
        | true => ⟨c0, c1, c2, CoefPair.add c3 dxp dxn dyp dyn, c4, c5, c6, c7, c8, c9, c10⟩
        | false => match Nat.beq i (nat_lit 4) with
          | true => ⟨c0, c1, c2, c3, CoefPair.add c4 dxp dxn dyp dyn, c5, c6, c7, c8, c9, c10⟩
          | false => ⟨c0, c1, c2, c3, c4, CoefPair.add c5 dxp dxn dyp dyn, c6, c7, c8, c9, c10⟩
    | false =>
      match Nat.ble i (nat_lit 8) with
      | true =>
        match Nat.beq i (nat_lit 6) with
        | true => ⟨c0, c1, c2, c3, c4, c5, CoefPair.add c6 dxp dxn dyp dyn, c7, c8, c9, c10⟩
        | false => match Nat.beq i (nat_lit 7) with
          | true => ⟨c0, c1, c2, c3, c4, c5, c6, CoefPair.add c7 dxp dxn dyp dyn, c8, c9, c10⟩
          | false => ⟨c0, c1, c2, c3, c4, c5, c6, c7, CoefPair.add c8 dxp dxn dyp dyn, c9, c10⟩
      | false =>
        match Nat.beq i (nat_lit 9) with
        | true => ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, CoefPair.add c9 dxp dxn dyp dyn, c10⟩
        | false => ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, CoefPair.add c10 dxp dxn dyp dyn⟩

public structure FarkasAcc where
  coef : Coef11
  rp   : Nat
  rn   : Nat

public structure AxisDelta where
  dp  : Nat
  dn  : Nat
  drp : Nat
  drn : Nat

@[expose] public def farkasAxisUpper (sAbs w : Nat) (sPos : Bool) : AxisDelta :=
  let f := Nat.mul (Nat.mul (nat_lit 4) w) sAbs
  let drp := Nat.mul w (Nat.mul sAbs sAbs)
  match sPos with
  | true => ⟨f, nat_lit 0, drp, nat_lit 0⟩
  | false => ⟨nat_lit 0, f, drp, nat_lit 0⟩

@[expose] public def farkasAxisLower (x0 x1 y0 y1 sAbs w : Nat) (sPos : Bool) : AxisDelta :=
  let f := Nat.mul w sAbs
  let dp := match sPos with | true => nat_lit 0 | false => f
  let dn := match sPos with | true => f | false => nat_lit 0
  match Nat.ble y1 x0 with
  | true => ⟨dp, dn, nat_lit 0, Nat.mul w (Nat.mul (Nat.sub x0 y1) (Nat.sub x1 y0))⟩
  | false =>
    match Nat.ble x1 y0 with
    | true => ⟨dp, dn, nat_lit 0, Nat.mul w (Nat.mul (Nat.sub y1 x0) (Nat.sub y0 x1))⟩
    | false => ⟨dp, dn, Nat.mul w (Nat.mul (Nat.sub y1 x0) (Nat.sub x1 y0)), nat_lit 0⟩

@[expose] public def farkasAxis (x0 x1 y0 y1 w : Nat) (isUpper : Bool) : AxisDelta :=
  let spos := Nat.add x0 x1
  let sneg := Nat.add y0 y1
  match Nat.ble sneg spos with
  | true =>
    let sAbs := Nat.sub spos sneg
    match isUpper with
    | true => farkasAxisUpper sAbs w true
    | false => farkasAxisLower x0 x1 y0 y1 sAbs w true
  | false =>
    let sAbs := Nat.sub sneg spos
    match isUpper with
    | true => farkasAxisUpper sAbs w false
    | false => farkasAxisLower x0 x1 y0 y1 sAbs w false

@[expose] public def farkasStep (st : State11) (acc : FarkasAcc) (code w : Nat) : Option FarkasAcc :=
  match Nat.beq w (nat_lit 0) with
  | true => none
  | false =>
    let isUpper := Nat.beq (Nat.mod code (nat_lit 2)) (nat_lit 1)
    let edge := Nat.div code (nat_lit 2)
    let i := Nat.div edge (nat_lit 11)
    let j := Nat.mod edge (nat_lit 11)
    match Nat.ble j i with
    | true => none
    | false =>
      match Nat.ble (nat_lit 11) j with
      | true => none
      | false =>
        match acc with
        | ⟨coef, rp, rn⟩ =>
          match State11.get st i, State11.get st j with
          | ⟨ix0, ix1, iy0, iy1⟩, ⟨jx0, jx1, jy0, jy1⟩ =>
            match farkasAxis ix0 ix1 jx0 jx1 w isUpper, farkasAxis iy0 iy1 jy0 jy1 w isUpper with
            | ⟨dxp, dxn, drpx, drnx⟩, ⟨dyp, dyn, drpy, drny⟩ =>
              let c1 := Coef11.addAt coef i dxp dxn dyp dyn
              let c2 := Coef11.addAt c1 j dxn dxp dyn dyp
              match isUpper with
              | true =>
                let rp1 := Nat.add (Nat.add (Nat.add rp drpx) drpy) (Nat.mul (Nat.mul (nat_lit 4) w) U2)
                let rn1 := Nat.add (Nat.add rn drnx) drny
                some ⟨c2, rp1, rn1⟩
              | false =>
                let rp1 := Nat.add (Nat.add rp drpx) drpy
                let rn1 := Nat.add (Nat.add (Nat.add rn drnx) drny) (Nat.mul w L11)
                some ⟨c2, rp1, rn1⟩

public structure MinPair where
  mp : Nat
  mn : Nat

@[expose] public def evalBoxMin (b : Box2) (cp : CoefPair) (acc : MinPair) : MinPair :=
  match b, cp, acc with
  | ⟨x0, x1, y0, y1⟩, ⟨xp, xn, yp, yn⟩, ⟨mp, mn⟩ =>
    match Nat.ble xn xp with
    | true =>
      let mp1 := Nat.add mp (Nat.mul (Nat.sub xp xn) x0)
      match Nat.ble yn yp with
      | true => ⟨Nat.add mp1 (Nat.mul (Nat.sub yp yn) y0), mn⟩
      | false => ⟨mp1, Nat.add mn (Nat.mul (Nat.sub yn yp) y1)⟩
    | false =>
      let mn1 := Nat.add mn (Nat.mul (Nat.sub xn xp) x1)
      match Nat.ble yn yp with
      | true => ⟨Nat.add mp (Nat.mul (Nat.sub yp yn) y0), mn1⟩
      | false => ⟨mp, Nat.add mn1 (Nat.mul (Nat.sub yn yp) y1)⟩

@[expose] public def farkasFinish (st : State11) (acc : FarkasAcc) : Bool :=
  match st, acc with
  | ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩,
    ⟨⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩, rp, rn⟩ =>
    let m0 := evalBoxMin p0 c0 ⟨nat_lit 0, nat_lit 0⟩
    let m1 := evalBoxMin p1 c1 m0
    let m2 := evalBoxMin p2 c2 m1
    let m3 := evalBoxMin p3 c3 m2
    let m4 := evalBoxMin p4 c4 m3
    let m5 := evalBoxMin p5 c5 m4
    let m6 := evalBoxMin p6 c6 m5
    let m7 := evalBoxMin p7 c7 m6
    let m8 := evalBoxMin p8 c8 m7
    let m9 := evalBoxMin p9 c9 m8
    match evalBoxMin p10 c10 m9 with
    | ⟨mp, mn⟩ => nlt (Nat.add rp mn) (Nat.add mp rn)

/-! ### M1 Encodings: E1 (Inductive AST), E2-60, E2-256, E2-1024 -/

@[expose] public def checkFarkasE1Go (st : State11) : List (Nat × Nat) → FarkasAcc → Bool
  | [], acc => farkasFinish st acc
  | (code, w) :: rest, acc =>
    match farkasStep st acc code w with
    | none => false
    | some acc' => checkFarkasE1Go st rest acc'

@[expose] public def checkFarkasE1 (st : State11) (terms : List (Nat × Nat)) : Bool :=
  match terms with
  | [] => false
  | _ => checkFarkasE1Go st terms ⟨Coef11.zero, nat_lit 0, nat_lit 0⟩

@[expose] public def checkFarkasPairE1 (x : State11 × List (Nat × Nat)) : Bool :=
  match x with
  | (st, ts) => checkFarkasE1 st ts

@[expose] public def checkBatchE1 : List (State11 × List (Nat × Nat)) → Bool
  | [] => true
  | (st, ts) :: rest =>
    match checkFarkasE1 st ts with
    | true => checkBatchE1 rest
    | false => false

@[expose] public def unpackBox54 (wx wy : Nat) : Box2 :=
  ⟨Nat.mod wx SHIFT_27, Nat.div wx SHIFT_27, Nat.mod wy SHIFT_27, Nat.div wy SHIFT_27⟩

@[expose] public def unpackBox108 (w : Nat) : Box2 :=
  unpackBox54 (Nat.mod w SHIFT_54) (Nat.div w SHIFT_54)

@[expose] public def checkFarkasPackedWord (st : State11) (acc : FarkasAcc) (w35 : Nat) : Option FarkasAcc :=
  farkasStep st acc (Nat.mod w35 SHIFT_8) (Nat.div w35 SHIFT_8)

@[expose] public def foldWordTree (st : State11) (t : WordTree) (acc : FarkasAcc) : Option FarkasAcc :=
  match t with
  | .empty => some acc
  | .blk1 w0 => checkFarkasPackedWord st acc w0
  | .blk4 w0 w1 w2 w3 =>
    match checkFarkasPackedWord st acc w0 with
    | none => none
    | some a1 => match checkFarkasPackedWord st a1 w1 with
      | none => none
      | some a2 => match checkFarkasPackedWord st a2 w2 with
        | none => none
        | some a3 => checkFarkasPackedWord st a3 w3
  | .blk8 w0 w1 w2 w3 w4 w5 w6 w7 =>
    match checkFarkasPackedWord st acc w0 with
    | none => none
    | some a1 => match checkFarkasPackedWord st a1 w1 with
      | none => none
      | some a2 => match checkFarkasPackedWord st a2 w2 with
        | none => none
        | some a3 => match checkFarkasPackedWord st a3 w3 with
          | none => none
          | some a4 => match checkFarkasPackedWord st a4 w4 with
            | none => none
            | some a5 => match checkFarkasPackedWord st a5 w5 with
              | none => none
              | some a6 => match checkFarkasPackedWord st a6 w6 with
                | none => none
                | some a7 => checkFarkasPackedWord st a7 w7
  | .node2 a b =>
    match foldWordTree st a acc with
    | none => none
    | some a1 => foldWordTree st b a1
  | .node4 a b c d =>
    match foldWordTree st a acc with
    | none => none
    | some a1 => match foldWordTree st b a1 with
      | none => none
      | some a2 => match foldWordTree st c a2 with
        | none => none
        | some a3 => foldWordTree st d a3

public structure FarkasLeaf60 where
  b2x  : Nat
  b2y  : Nat
  b3x  : Nat
  b3y  : Nat
  b4x  : Nat
  b4y  : Nat
  b5x  : Nat
  b5y  : Nat
  b6x  : Nat
  b6y  : Nat
  b7x  : Nat
  b7y  : Nat
  b8x  : Nat
  b8y  : Nat
  b9x  : Nat
  b9y  : Nat
  b10x : Nat
  b10y : Nat
  terms : WordTree

@[expose] public def checkFarkasLeaf60 (lf : FarkasLeaf60) : Bool :=
  match lf with
  | ⟨b2x, b2y, b3x, b3y, b4x, b4y, b5x, b5y, b6x, b6y, b7x, b7y, b8x, b8y, b9x, b9y, b10x, b10y, terms⟩ =>
    match terms with
    | .empty => false
    | _ =>
      let st : State11 :=
        ⟨anchor0, anchor1,
         unpackBox54 b2x b2y, unpackBox54 b3x b3y, unpackBox54 b4x b4y,
         unpackBox54 b5x b5y, unpackBox54 b6x b6y, unpackBox54 b7x b7y,
         unpackBox54 b8x b8y, unpackBox54 b9x b9y, unpackBox54 b10x b10y⟩
      match foldWordTree st terms ⟨Coef11.zero, nat_lit 0, nat_lit 0⟩ with
      | none => false
      | some acc => farkasFinish st acc

public inductive Tree4 (α : Type) where
  | empty : Tree4 α
  | leaf (x : α) : Tree4 α
  | blk4 (a b c d : α) : Tree4 α
  | node2 (a b : Tree4 α) : Tree4 α
  | node4 (a b c d : Tree4 α) : Tree4 α

@[expose] public def Tree4.all {α : Type} (f : α → Bool) : Tree4 α → Bool
  | .empty => true
  | .leaf x => f x
  | .blk4 a b c d =>
    match f a with
    | false => false
    | true => match f b with
      | false => false
      | true => match f c with
        | false => false
        | true => f d
  | .node2 a b =>
    match Tree4.all f a with
    | false => false
    | true => Tree4.all f b
  | .node4 a b c d =>
    match Tree4.all f a with
    | false => false
    | true => match Tree4.all f b with
      | false => false
      | true => match Tree4.all f c with
        | false => false
        | true => Tree4.all f d

@[expose] public def foldPackedBlob (st : State11) : Nat → Nat → FarkasAcc → Option FarkasAcc
  | 0, _, acc => some acc
  | k + 1, blob, acc =>
    match checkFarkasPackedWord st acc (Nat.mod blob SHIFT_35) with
    | none => none
    | some acc' => foldPackedBlob st k (Nat.div blob SHIFT_35) acc'

@[expose] public def foldCountedBlob (st : State11) (blob : Nat) (acc : FarkasAcc) : Option FarkasAcc :=
  foldPackedBlob st (Nat.mod blob (nat_lit 32)) (Nat.div blob (nat_lit 32)) acc

public structure FarkasLeaf256 where
  b23 : Nat
  b45 : Nat
  b67 : Nat
  b89 : Nat
  b10 : Nat
  t0  : Nat
  t1  : Nat
  t2  : Nat

@[expose] public def checkFarkasLeaf256 (lf : FarkasLeaf256) : Bool :=
  match lf with
  | ⟨b23, b45, b67, b89, b10, t0, t1, t2⟩ =>
    match Nat.beq (Nat.mod t0 (nat_lit 32)) (nat_lit 0) with
    | true => false
    | false =>
      let st : State11 :=
        ⟨anchor0, anchor1,
         unpackBox108 (Nat.mod b23 SHIFT_108), unpackBox108 (Nat.div b23 SHIFT_108),
         unpackBox108 (Nat.mod b45 SHIFT_108), unpackBox108 (Nat.div b45 SHIFT_108),
         unpackBox108 (Nat.mod b67 SHIFT_108), unpackBox108 (Nat.div b67 SHIFT_108),
         unpackBox108 (Nat.mod b89 SHIFT_108), unpackBox108 (Nat.div b89 SHIFT_108),
         unpackBox108 b10⟩
      match foldCountedBlob st t0 ⟨Coef11.zero, nat_lit 0, nat_lit 0⟩ with
      | none => false
      | some a1 => match foldCountedBlob st t1 a1 with
        | none => false
        | some a2 => match foldCountedBlob st t2 a2 with
          | none => false
          | some a3 => farkasFinish st a3

public structure FarkasLeaf1024 where
  boxBlob  : Nat
  termBlob : Nat

@[expose] public def unpackState972 (blob : Nat) : State11 :=
  let p2 := unpackBox108 (Nat.mod blob SHIFT_108); let r2 := Nat.div blob SHIFT_108
  let p3 := unpackBox108 (Nat.mod r2 SHIFT_108);   let r3 := Nat.div r2 SHIFT_108
  let p4 := unpackBox108 (Nat.mod r3 SHIFT_108);   let r4 := Nat.div r3 SHIFT_108
  let p5 := unpackBox108 (Nat.mod r4 SHIFT_108);   let r5 := Nat.div r4 SHIFT_108
  let p6 := unpackBox108 (Nat.mod r5 SHIFT_108);   let r6 := Nat.div r5 SHIFT_108
  let p7 := unpackBox108 (Nat.mod r6 SHIFT_108);   let r7 := Nat.div r6 SHIFT_108
  let p8 := unpackBox108 (Nat.mod r7 SHIFT_108);   let r8 := Nat.div r7 SHIFT_108
  let p9 := unpackBox108 (Nat.mod r8 SHIFT_108);   let r9 := Nat.div r8 SHIFT_108
  let p10 := unpackBox108 r9
  ⟨anchor0, anchor1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩

@[expose] public def checkFarkasLeaf1024 (lf : FarkasLeaf1024) : Bool :=
  match lf with
  | ⟨boxBlob, termBlob⟩ =>
    match Nat.beq (Nat.mod termBlob (nat_lit 32)) (nat_lit 0) with
    | true => false
    | false =>
      let st := unpackState972 boxBlob
      match foldCountedBlob st termBlob ⟨Coef11.zero, nat_lit 0, nat_lit 0⟩ with
      | none => false
      | some acc => farkasFinish st acc

/-! ### Core-10 Nat Square Root & Narrowing Architectures (A1, A2, A2-SqrtStream, A3) -/

@[expose] public def natSqrtFuel (n : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    match Nat.ble hi (Nat.add lo (nat_lit 1)) with
    | true => lo
    | false =>
      let mid := Nat.div (Nat.add lo hi) (nat_lit 2)
      match Nat.ble (Nat.mul mid mid) n with
      | true => natSqrtFuel n fuel mid hi
      | false => natSqrtFuel n fuel lo mid

@[expose] public def natIsqrt52 (n : Nat) : Nat :=
  match Nat.beq n (nat_lit 0) with
  | true => nat_lit 0
  | false => natSqrtFuel n (nat_lit 28) (nat_lit 0) U_PLUS_2

@[expose] public def natCeilIsqrt52 (n : Nat) : Nat :=
  match Nat.beq n (nat_lit 0) with
  | true => nat_lit 0
  | false => Nat.add (natIsqrt52 (Nat.sub n (nat_lit 1))) (nat_lit 1)

@[expose] public def natGap (a b c d : Nat) : Nat :=
  nmax (Nat.sub a d) (Nat.sub c b)

@[expose] public def natReach (a b c d : Nat) : Nat :=
  nmax (Nat.sub b c) (Nat.sub d a)

/-- A1 naive baseline: Int coordinates, stdlib Nat.sqrt, no pre-filter, no pair-sharing. -/
@[expose] public def intCeilIsqrt (n : Int) : Int :=
  if n <= 0 then 0
  else Int.ofNat (Nat.sqrt (Int.toNat (n - 1)) + 1)

@[expose] public def narrowOneAxisA1 (a b c d minO maxO : Int) : Option (Int × Int) :=
  let remHi : Int := (U2 : Int) - minO * minO
  if remHi < 0 then none
  else
    let upper := intCeilIsqrt remHi
    let u := if a >= c - upper then a else c - upper
    let v := if b <= d + upper then b else d + upper
    let z : Int := (L11 : Int) - maxO * maxO
    let (u', v') :=
      if z > 0 then
        let lower : Int := Int.ofNat (Nat.sqrt (Int.toNat z))
        let v1 := if b - c < lower && d - lower < v then d - lower else v
        let u1 := if d - a < lower && c + lower > u then c + lower else u
        (u1, v1)
      else (u, v)
    if v' < u' then none else some (u', v')

@[expose] public def narrowPairAxisA1 (a b c d minO maxO : Int) : Option (Int × Int × Int × Int) :=
  match narrowOneAxisA1 a b c d minO maxO with
  | none => none
  | some (pu, pv) =>
    match narrowOneAxisA1 c d a b minO maxO with
    | none => none
    | some (qu, qv) => some (pu, pv, qu, qv)

public structure QuadNat where
  pu : Nat
  pv : Nat
  qu : Nat
  qv : Nat

/-- Exact A2 pair-shared algebraic-prefiltered narrowing on one axis (pure Core-10 Nat). -/
@[expose] public def narrowPairAxisA2Lower (a b c d pu pv qu qv maxO : Nat) : Option QuadNat :=
  match nlt pv pu with
  | true => none
  | false =>
    match nlt qv qu with
    | true => none
    | false =>
      let maxO2 := Nat.mul maxO maxO
      match Nat.ble L11 maxO2 with
      | true => some ⟨pu, pv, qu, qv⟩
      | false =>
        let z := Nat.sub L11 maxO2
        let k1 := nmax (Nat.sub b c) (nmin (Nat.sub d pv) (Nat.sub qu a))
        let k2 := nmax (Nat.sub d a) (nmin (Nat.sub pu c) (Nat.sub b qv))
        let K := nmin k1 k2
        let kp1 := Nat.add K (nat_lit 1)
        match Nat.ble (Nat.mul kp1 kp1) z with
        | false => some ⟨pu, pv, qu, qv⟩
        | true =>
          let l := natIsqrt52 z
          let cond1 := nlt b (Nat.add c l)
          let cond2 := nlt d (Nat.add a l)
          let pv' := match cond1 with | true => nmin pv (Nat.sub d l) | false => pv
          let pu' := match cond2 with | true => nmax pu (Nat.add c l) | false => pu
          let qv' := match cond2 with | true => nmin qv (Nat.sub b l) | false => qv
          let qu' := match cond1 with | true => nmax qu (Nat.add a l) | false => qu
          match nlt pv' pu' with
          | true => none
          | false =>
            match nlt qv' qu' with
            | true => none
            | false => some ⟨pu', pv', qu', qv'⟩

@[expose] public def narrowPairAxisA2 (a b c d minO maxO : Nat) : Option QuadNat :=
  let minO2 := Nat.mul minO minO
  match nlt U2 minO2 with
  | true => none
  | false =>
    let remHi := Nat.sub U2 minO2
    let m1 := nmax (Nat.sub a c) (Nat.sub c a)
    let m2 := nmax (Nat.sub b d) (Nat.sub d b)
    let M := nmax m1 m2
    match Nat.ble (nat_lit 1) M with
    | false => narrowPairAxisA2Lower a b c d a b c d maxO
    | true =>
      let mm1 := Nat.sub M (nat_lit 1)
      match Nat.ble remHi (Nat.mul mm1 mm1) with
      | false => narrowPairAxisA2Lower a b c d a b c d maxO
      | true =>
        let u := natCeilIsqrt52 remHi
        narrowPairAxisA2Lower a b c d
          (nmax a (Nat.sub c u)) (nmin b (Nat.add d u))
          (nmax c (Nat.sub a u)) (nmin d (Nat.add b u))
          maxO

@[expose] public def checkExactCeilSqrt (remHi k : Nat) : Bool :=
  match Nat.beq remHi (nat_lit 0) with
  | true => Nat.beq k (nat_lit 0)
  | false =>
    match Nat.beq k (nat_lit 0) with
    | true => false
    | false =>
      let k2 := Nat.mul k k
      match nlt (Nat.add k2 (nat_lit 1)) (Nat.add remHi (Nat.mul (nat_lit 2) k)) with
      | false => false
      | true => Nat.ble remHi k2

@[expose] public def checkExactFloorSqrt (z k : Nat) : Bool :=
  let k2 := Nat.mul k k
  match Nat.ble k2 z with
  | false => false
  | true => nlt z (Nat.add (Nat.add k2 (Nat.mul (nat_lit 2) k)) (nat_lit 1))

@[expose] public def narrowPairAxisSqrtLower (a b c d pu pv qu qv maxO lW : Nat) : Option QuadNat :=
  match nlt pv pu with
  | true => none
  | false =>
    match nlt qv qu with
    | true => none
    | false =>
      let maxO2 := Nat.mul maxO maxO
      match Nat.ble L11 maxO2 with
      | true => some ⟨pu, pv, qu, qv⟩
      | false =>
        let z := Nat.sub L11 maxO2
        let k1 := nmax (Nat.sub b c) (nmin (Nat.sub d pv) (Nat.sub qu a))
        let k2 := nmax (Nat.sub d a) (nmin (Nat.sub pu c) (Nat.sub b qv))
        let K := nmin k1 k2
        let kp1 := Nat.add K (nat_lit 1)
        match Nat.ble (Nat.mul kp1 kp1) z with
        | false => some ⟨pu, pv, qu, qv⟩
        | true =>
          match checkExactFloorSqrt z lW with
          | false => none
          | true =>
            let cond1 := nlt b (Nat.add c lW)
            let cond2 := nlt d (Nat.add a lW)
            let pv' := match cond1 with | true => nmin pv (Nat.sub d lW) | false => pv
            let pu' := match cond2 with | true => nmax pu (Nat.add c lW) | false => pu
            let qv' := match cond2 with | true => nmin qv (Nat.sub b lW) | false => qv
            let qu' := match cond1 with | true => nmax qu (Nat.add a lW) | false => qu
            match nlt pv' pu' with
            | true => none
            | false =>
              match nlt qv' qu' with
              | true => none
              | false => some ⟨pu', pv', qu', qv'⟩

@[expose] public def narrowPairAxisSqrtStream (a b c d minO maxO uW lW : Nat) : Option QuadNat :=
  let minO2 := Nat.mul minO minO
  match nlt U2 minO2 with
  | true => none
  | false =>
    let remHi := Nat.sub U2 minO2
    let m1 := nmax (Nat.sub a c) (Nat.sub c a)
    let m2 := nmax (Nat.sub b d) (Nat.sub d b)
    let M := nmax m1 m2
    match Nat.ble (nat_lit 1) M with
    | false => narrowPairAxisSqrtLower a b c d a b c d maxO lW
    | true =>
      let mm1 := Nat.sub M (nat_lit 1)
      match Nat.ble remHi (Nat.mul mm1 mm1) with
      | false => narrowPairAxisSqrtLower a b c d a b c d maxO lW
      | true =>
        match checkExactCeilSqrt remHi uW with
        | false => none
        | true =>
          narrowPairAxisSqrtLower a b c d
            (nmax a (Nat.sub c uW)) (nmin b (Nat.add d uW))
            (nmax c (Nat.sub a uW)) (nmin d (Nat.add b uW))
            maxO lW

@[expose] public def checkRelationalStepA3 (a b c d minO maxO kind k : Nat) : Option (Nat × Nat) :=
  match Nat.beq kind (nat_lit 0) with
  | true =>
    match Nat.ble U2 (Nat.add (Nat.mul k k) (Nat.mul minO minO)) with
    | false => none
    | true =>
      let u := nmax a (Nat.sub c k)
      match nlt b u with | true => none | false => some (u, b)
  | false =>
    match Nat.beq kind (nat_lit 1) with
    | true =>
      match Nat.ble U2 (Nat.add (Nat.mul k k) (Nat.mul minO minO)) with
      | false => none
      | true =>
        let v := nmin b (Nat.add d k)
        match nlt v a with | true => none | false => some (a, v)
    | false =>
      match Nat.beq kind (nat_lit 2) with
      | true =>
        match Nat.ble (Nat.add (Nat.mul k k) (Nat.mul maxO maxO)) L11 with
        | false => none
        | true =>
          match nlt b (Nat.add c k) with
          | false => none
          | true =>
            let v := nmin b (Nat.sub d k)
            match nlt v a with | true => none | false => some (a, v)
      | false =>
        match Nat.ble (Nat.add (Nat.mul k k) (Nat.mul maxO maxO)) L11 with
        | false => none
        | true =>
          match nlt d (Nat.add a k) with
          | false => none
          | true =>
            let u := nmax a (Nat.add c k)
            match nlt b u with | true => none | false => some (u, b)

/-! ### Full A2 Propagation Engine (Explicit Destructuring Dirty11 + Canonical Order) -/

public structure Dirty11 where
  d0  : Bool
  d1  : Bool
  d2  : Bool
  d3  : Bool
  d4  : Bool
  d5  : Bool
  d6  : Bool
  d7  : Bool
  d8  : Bool
  d9  : Bool
  d10 : Bool

@[expose] public def Dirty11.allTrue : Dirty11 :=
  ⟨true, true, true, true, true, true, true, true, true, true, true⟩

@[expose] public def Dirty11.allFalse : Dirty11 :=
  ⟨false, false, false, false, false, false, false, false, false, false, false⟩

@[expose] public def Dirty11.get (d : Dirty11) (i : Nat) : Bool :=
  match d with
  | ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ =>
    match Nat.ble i (nat_lit 5) with
    | true =>
      match Nat.ble i (nat_lit 2) with
      | true =>
        match Nat.beq i (nat_lit 0) with
        | true => d0
        | false => match Nat.beq i (nat_lit 1) with | true => d1 | false => d2
      | false =>
        match Nat.beq i (nat_lit 3) with
        | true => d3
        | false => match Nat.beq i (nat_lit 4) with | true => d4 | false => d5
    | false =>
      match Nat.ble i (nat_lit 8) with
      | true =>
        match Nat.beq i (nat_lit 6) with
        | true => d6
        | false => match Nat.beq i (nat_lit 7) with | true => d7 | false => d8
      | false =>
        match Nat.beq i (nat_lit 9) with | true => d9 | false => d10

@[expose] public def Dirty11.setTrue (d : Dirty11) (i : Nat) : Dirty11 :=
  match d with
  | ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ =>
    match Nat.ble i (nat_lit 5) with
    | true =>
      match Nat.ble i (nat_lit 2) with
      | true =>
        match Nat.beq i (nat_lit 0) with
        | true => ⟨true, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩
        | false => match Nat.beq i (nat_lit 1) with
          | true => ⟨d0, true, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩
          | false => ⟨d0, d1, true, d3, d4, d5, d6, d7, d8, d9, d10⟩
      | false =>
        match Nat.beq i (nat_lit 3) with
        | true => ⟨d0, d1, d2, true, d4, d5, d6, d7, d8, d9, d10⟩
        | false => match Nat.beq i (nat_lit 4) with
          | true => ⟨d0, d1, d2, d3, true, d5, d6, d7, d8, d9, d10⟩
          | false => ⟨d0, d1, d2, d3, d4, true, d6, d7, d8, d9, d10⟩
    | false =>
      match Nat.ble i (nat_lit 8) with
      | true =>
        match Nat.beq i (nat_lit 6) with
        | true => ⟨d0, d1, d2, d3, d4, d5, true, d7, d8, d9, d10⟩
        | false => match Nat.beq i (nat_lit 7) with
          | true => ⟨d0, d1, d2, d3, d4, d5, d6, true, d8, d9, d10⟩
          | false => ⟨d0, d1, d2, d3, d4, d5, d6, d7, true, d9, d10⟩
      | false =>
        match Nat.beq i (nat_lit 9) with
        | true => ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, true, d10⟩
        | false => ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, true⟩

@[expose] public def Dirty11.any (d : Dirty11) : Bool :=
  match d with
  | ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10⟩ =>
    bor d0 (bor d1 (bor d2 (bor d3 (bor d4 (bor d5 (bor d6 (bor d7 (bor d8 (bor d9 d10)))))))))

public structure PropState where
  st : State11
  curDirty : Dirty11
  nxtDirty : Dirty11

@[expose] public def propPairA2 (ps : PropState) (i j : Nat) : Option PropState :=
  match ps with
  | ⟨st, curDirty, nxtDirty⟩ =>
    let active :=
      match Dirty11.get curDirty i with
      | true => true
      | false => Dirty11.get curDirty j
    match active with
    | false => some ⟨st, curDirty, nxtDirty⟩
    | true =>
      match State11.get st i, State11.get st j with
      | ⟨ix0, ix1, iy0, iy1⟩, ⟨jx0, jx1, jy0, jy1⟩ =>
        let nx := natGap ix0 ix1 jx0 jx1
        let ny := natGap iy0 iy1 jy0 jy1
        match nlt U2 (Nat.add (Nat.mul nx nx) (Nat.mul ny ny)) with
        | true => none
        | false =>
          let fx := natReach ix0 ix1 jx0 jx1
          let fy := natReach iy0 iy1 jy0 jy1
          match nlt (Nat.add (Nat.mul fx fx) (Nat.mul fy fy)) L11 with
          | true => none
          | false =>
            match narrowPairAxisA2 ix0 ix1 jx0 jx1 ny fy with
            | none => none
            | some ⟨pix0, pix1, pjx0, pjx1⟩ =>
              match narrowPairAxisA2 iy0 iy1 jy0 jy1 nx fx with
              | none => none
              | some ⟨piy0, piy1, pjy0, pjy1⟩ =>
                let newP : Box2 := ⟨pix0, pix1, piy0, piy1⟩
                let newQ : Box2 := ⟨pjx0, pjx1, pjy0, pjy1⟩
                let pCh := match Box2.eq newP ⟨ix0, ix1, iy0, iy1⟩ with | true => false | false => true
                let qCh := match Box2.eq newQ ⟨jx0, jx1, jy0, jy1⟩ with | true => false | false => true
                match pCh, qCh with
                | false, false => some ⟨st, curDirty, nxtDirty⟩
                | true, false =>
                  some ⟨State11.set st i newP, Dirty11.setTrue curDirty i, Dirty11.setTrue nxtDirty i⟩
                | false, true =>
                  some ⟨State11.set st j newQ, Dirty11.setTrue curDirty j, Dirty11.setTrue nxtDirty j⟩
                | true, true =>
                  some ⟨State11.set (State11.set st i newP) j newQ,
                        Dirty11.setTrue (Dirty11.setTrue curDirty i) j,
                        Dirty11.setTrue (Dirty11.setTrue nxtDirty i) j⟩

@[expose] public def propSweepRow (i : Nat) : Nat → PropState → Option PropState
  | 0, ps => some ps
  | j + 1, ps =>
    match propSweepRow i j ps with
    | none => none
    | some ps1 => propPairA2 ps1 i j

@[expose] public def propSweepRows : Nat → PropState → Option PropState
  | 0, ps => some ps
  | i + 1, ps =>
    match propSweepRows i ps with
    | none => none
    | some ps1 => propSweepRow i i ps1

@[expose] public def propLoopA2 : Nat → State11 → Dirty11 → Option State11
  | 0, st, _ => some st
  | fuel + 1, st, dirty =>
    match propSweepRows (nat_lit 11) ⟨st, dirty, Dirty11.allFalse⟩ with
    | none => none
    | some ⟨st', _, nxtDirty⟩ =>
      match Dirty11.any nxtDirty with
      | true => propLoopA2 fuel st' nxtDirty
      | false => some st'

@[expose] public def propagateA2 (st : State11) : Option State11 :=
  propLoopA2 (nat_lit 5) st Dirty11.allTrue

@[expose] public def propagateA2FromSplit (st : State11) (splitIdx : Nat) : Option State11 :=
  propLoopA2 (nat_lit 5) st (Dirty11.setTrue Dirty11.allFalse splitIdx)

/-! ### Shifted-Nat Anchor Active-Cone Check (Cone-1 vs Cone-55, Pure Core-10 Nat) -/

@[expose] public def coneDotSign (a b0 b1 hAbs : Nat) (hNeg isMax : Bool) : Nat × Nat :=
  let v :=
    match hNeg, isMax with
    | false, false => b1
    | false, true  => b0
    | true,  false => b0
    | true,  true  => b1
  match hNeg with
  | false =>
    match Nat.ble v a with
    | true => (Nat.mul (Nat.sub a v) hAbs, nat_lit 0)
    | false => (nat_lit 0, Nat.mul (Nat.sub v a) hAbs)
  | true =>
    match Nat.ble a v with
    | true => (Nat.mul (Nat.sub v a) hAbs, nat_lit 0)
    | false => (nat_lit 0, Nat.mul (Nat.sub a v) hAbs)

@[expose] public def coneCheckPoint (ax ay : Nat) (hxNeg : Bool) (hxAbs : Nat) (hyNeg : Bool) (hyAbs : Nat)
    (sMax : Nat) (bj : Box2) : Bool :=
  match bj with
  | ⟨bx0, bx1, by0, by1⟩ =>
    let dxMin := natGap ax ax bx0 bx1
    let dyMin := natGap ay ay by0 by1
    let unitOk :=
      match Nat.ble (Nat.add (Nat.mul dxMin dxMin) (Nat.mul dyMin dyMin)) sMax with
      | false => true
      | true =>
        match coneDotSign ax bx0 bx1 hxAbs hxNeg false, coneDotSign ay by0 by1 hyAbs hyNeg false with
        | (px, nx), (py, ny) => nlt (Nat.add nx ny) (Nat.add px py)
    match unitOk with
    | false => false
    | true =>
      let dxMax := natReach ax ax bx0 bx1
      let dyMax := natReach ay ay by0 by1
      match Nat.ble U2 (Nat.add (Nat.mul dxMax dxMax) (Nat.mul dyMax dyMax)) with
      | false => true
      | true =>
        match coneDotSign ax bx0 bx1 hxAbs hxNeg true, coneDotSign ay by0 by1 hyAbs hyNeg true with
        | (px, nx), (py, ny) => nlt (Nat.add px py) (Nat.add nx ny)

@[expose] public def boxReachSq (bi bj : Box2) : Nat :=
  match bi, bj with
  | ⟨ix0, ix1, iy0, iy1⟩, ⟨jx0, jx1, jy0, jy1⟩ =>
    let dx := natReach ix0 ix1 jx0 jx1
    let dy := natReach iy0 iy1 jy0 jy1
    Nat.add (Nat.mul dx dx) (Nat.mul dy dy)

@[expose] public def coneAllPoints (st : State11) (a : Nat) (hxNeg : Bool) (hxAbs : Nat)
    (hyNeg : Bool) (hyAbs : Nat) (sMax : Nat) : Bool :=
  let aOk := match Nat.beq a (nat_lit 0) with | true => true | false => Nat.beq a (nat_lit 1)
  match aOk with
  | false => false
  | true =>
    let zeroVec := match Nat.beq hxAbs (nat_lit 0) with | true => Nat.beq hyAbs (nat_lit 0) | false => false
    match zeroVec with
    | true => false
    | false =>
      let ax := match Nat.beq a (nat_lit 0) with | true => OFFSET | false => OFFSET_PLUS_U
      let ay := OFFSET
      match st with
      | ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩ =>
        let ok0 := match Nat.beq a (nat_lit 0) with | true => true | false => coneCheckPoint ax ay hxNeg hxAbs hyNeg hyAbs sMax p0
        let ok1 := match Nat.beq a (nat_lit 1) with | true => true | false => coneCheckPoint ax ay hxNeg hxAbs hyNeg hyAbs sMax p1
        band ok0 (band ok1
          (band (coneCheckPoint ax ay hxNeg hxAbs hyNeg hyAbs sMax p2)
          (band (coneCheckPoint ax ay hxNeg hxAbs hyNeg hyAbs sMax p3)
          (band (coneCheckPoint ax ay hxNeg hxAbs hyNeg hyAbs sMax p4)
          (band (coneCheckPoint ax ay hxNeg hxAbs hyNeg hyAbs sMax p5)
          (band (coneCheckPoint ax ay hxNeg hxAbs hyNeg hyAbs sMax p6)
          (band (coneCheckPoint ax ay hxNeg hxAbs hyNeg hyAbs sMax p7)
          (band (coneCheckPoint ax ay hxNeg hxAbs hyNeg hyAbs sMax p8)
          (band (coneCheckPoint ax ay hxNeg hxAbs hyNeg hyAbs sMax p9)
                (coneCheckPoint ax ay hxNeg hxAbs hyNeg hyAbs sMax p10))))))))))

@[expose] public def checkConeWitness1 (st : State11) (a : Nat) (hxNeg : Bool) (hxAbs : Nat)
    (hyNeg : Bool) (hyAbs : Nat) (wi wj : Nat) : Bool :=
  match Nat.ble wj wi with
  | true => false
  | false =>
    match Nat.ble (nat_lit 11) wj with
    | true => false
    | false =>
      let sMax := boxReachSq (State11.get st wi) (State11.get st wj)
      coneAllPoints st a hxNeg hxAbs hyNeg hyAbs sMax

@[expose] public def scanRowSMax (st : State11) (i : Nat) : Nat → Nat → Nat
  | 0, cur => cur
  | j + 1, cur =>
    let d2 := boxReachSq (State11.get st i) (State11.get st j)
    scanRowSMax st i j (nmin cur d2)

@[expose] public def scanAllSMax (st : State11) : Nat → Nat → Nat
  | 0, cur => cur
  | i + 1, cur => scanAllSMax st i (scanRowSMax st i i cur)

@[expose] public def checkConeScan55 (st : State11) (a : Nat) (hxNeg : Bool) (hxAbs : Nat)
    (hyNeg : Bool) (hyAbs : Nat) : Bool :=
  coneAllPoints st a hxNeg hxAbs hyNeg hyAbs (scanAllSMax st (nat_lit 11) FIVE_U2)

/-! ### M2 Micro-Benchmark Batch Structures & Evaluators -/

public structure NarrowCaseInt where
  a : Int
  b : Int
  c : Int
  d : Int
  minO : Int
  maxO : Int
  ePu : Int
  ePv : Int
  eQu : Int
  eQv : Int

@[expose] public def checkNarrowCaseA1 (nc : NarrowCaseInt) : Bool :=
  match narrowPairAxisA1 nc.a nc.b nc.c nc.d nc.minO nc.maxO with
  | none => false
  | some (pu, pv, qu, qv) => pu == nc.ePu && pv == nc.ePv && qu == nc.eQu && qv == nc.eQv

public structure NarrowCaseNat where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  minO : Nat
  maxO : Nat
  ePu : Nat
  ePv : Nat
  eQu : Nat
  eQv : Nat

@[expose] public def checkNarrowCaseA2 (nc : NarrowCaseNat) : Bool :=
  match nc with
  | ⟨a, b, c, d, minO, maxO, ePu, ePv, eQu, eQv⟩ =>
    match narrowPairAxisA2 a b c d minO maxO with
    | none => false
    | some ⟨pu, pv, qu, qv⟩ =>
      band (Nat.beq pu ePu) (band (Nat.beq pv ePv) (band (Nat.beq qu eQu) (Nat.beq qv eQv)))

public structure NarrowCaseSqrtStream where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  minO : Nat
  maxO : Nat
  uW : Nat
  lW : Nat
  ePu : Nat
  ePv : Nat
  eQu : Nat
  eQv : Nat

@[expose] public def checkNarrowCaseSqrtStream (nc : NarrowCaseSqrtStream) : Bool :=
  match nc with
  | ⟨a, b, c, d, minO, maxO, uW, lW, ePu, ePv, eQu, eQv⟩ =>
    match narrowPairAxisSqrtStream a b c d minO maxO uW lW with
    | none => false
    | some ⟨pu, pv, qu, qv⟩ =>
      band (Nat.beq pu ePu) (band (Nat.beq pv ePv) (band (Nat.beq qu eQu) (Nat.beq qv eQv)))

public structure RelStepCaseA3 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  minO : Nat
  maxO : Nat
  kind : Nat
  k : Nat
  eU : Nat
  eV : Nat

@[expose] public def checkRelStepCaseA3 (rc : RelStepCaseA3) : Bool :=
  match rc with
  | ⟨a, b, c, d, minO, maxO, kind, k, eU, eV⟩ =>
    match checkRelationalStepA3 a b c d minO maxO kind k with
    | none => false
    | some (u, v) =>
      match Nat.beq u eU with | false => false | true => Nat.beq v eV

public structure ConeCase where
  boxBlob : Nat
  a : Nat
  hxNeg : Bool
  hxAbs : Nat
  hyNeg : Bool
  hyAbs : Nat
  wi : Nat
  wj : Nat

@[expose] public def checkConeCase55 (cc : ConeCase) : Bool :=
  match cc with
  | ⟨boxBlob, a, hxNeg, hxAbs, hyNeg, hyAbs, _, _⟩ =>
    checkConeScan55 (unpackState972 boxBlob) a hxNeg hxAbs hyNeg hyAbs

@[expose] public def checkConeCase1 (cc : ConeCase) : Bool :=
  match cc with
  | ⟨boxBlob, a, hxNeg, hxAbs, hyNeg, hyAbs, wi, wj⟩ =>
    checkConeWitness1 (unpackState972 boxBlob) a hxNeg hxAbs hyNeg hyAbs wi wj

end

end N11Gate1
