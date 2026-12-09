module

namespace N11Gate2

public section

/-! ### Gate 2A: Zero-Wrapper Core-10 Flat Bytecode Stack-VM (`Word360` + `OP_DELEGATE`)
- `(3 x 4 x 4)` tree `State11T` & `Coef11T` (zero wrappers, Core-10 `Nat` primitives only)
- `BoxKey` (`3 x 324`-bit `Nat` = `972` bits for points `2..10`, every literal `<= 95` chars)
- `OP_DELEGATE` (`op = 2`) for sound bottom-up subtree peeling without open-stack serialization
- `Code360` (`6 x 60`-bit instructions per `360`-bit `Nat`, `<= 112` chars/line) + `Batch360` -/

@[expose] public def U : Nat := nat_lit 33554432
@[expose] public def U2 : Nat := nat_lit 1125899906842624
@[expose] public def FOUR_U2 : Nat := nat_lit 4503599627370496
@[expose] public def L11 : Nat := nat_lit 136932555224861
@[expose] public def OFFSET : Nat := nat_lit 67108864        -- 2 * U
@[expose] public def OFFSET_PLUS_U : Nat := nat_lit 100663296 -- 3 * U
@[expose] public def FIVE_U : Nat := nat_lit 167772160
@[expose] public def FOUR_U : Nat := nat_lit 134217728

@[expose] public def SHIFT_16 : Nat := nat_lit 16
@[expose] public def SHIFT_21 : Nat := nat_lit 2097152         -- 2^21
@[expose] public def CONE_OFF : Nat := nat_lit 1048576         -- 2^20 (|h| <= 1,000,000)
@[expose] public def SHIFT_27 : Nat := nat_lit 134217728       -- 2^27
@[expose] public def SHIFT_54 : Nat := nat_lit 18014398509481984
@[expose] public def SHIFT_60 : Nat := nat_lit 1152921504606846976
@[expose] public def SHIFT_108 : Nat :=
  nat_lit 0x1000000000000000000000000000
@[expose] public def SHIFT_180 : Nat :=
  nat_lit 0x1000000000000000000000000000000000000000000000

/-- Pure-syntax multi-line hex literal packer (`<= 100` chars/line, expands to raw `nat_lit`,
zero extra axioms, erased completely before kernel typechecking and `.ndjson` export). -/
syntax "hex_pack![" str,+ "]" : term

macro_rules
  | `(hex_pack![$ss,*]) => do
    let elems := ss.getElems
    if elems.isEmpty then
      Lean.Macro.throwError "hex_pack!: empty string list"
    let mut acc : Nat := 0
    let mut hasDigit : Bool := false
    for s in elems do
      for c in s.getString.toList do
        let d ←
          if '0' ≤ c && c ≤ '9' then pure (c.toNat - '0'.toNat)
          else if 'a' ≤ c && c ≤ 'f' then pure (c.toNat - 'a'.toNat + 10)
          else if 'A' ≤ c && c ≤ 'F' then pure (c.toNat - 'A'.toNat + 10)
          else Lean.Macro.throwError s!"hex_pack!: invalid hex character '{c}'"
        acc := acc * 16 + d
        hasDigit := true
    if !hasDigit then
      Lean.Macro.throwError "hex_pack!: empty hex literal"
    let lit := Lean.Syntax.mkNumLit (toString acc)
    `(nat_lit $lit)

@[expose] public def SHIFT_360 : Nat := hex_pack![
  "1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
]

@[expose] public def SHIFT_720 : Nat := hex_pack![
  "1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000",
  "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
]

@[expose] public def SHIFT_1440 : Nat := hex_pack![
  "1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000",
  "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000",
  "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000",
  "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"
]

@[expose] public def nmin (a b : Nat) : Nat :=
  match Nat.ble a b with | true => a | false => b

@[expose] public def nmax (a b : Nat) : Nat :=
  match Nat.ble a b with | true => b | false => a

@[expose] public def nlt (a b : Nat) : Bool :=
  match Nat.ble b a with | true => false | false => true

@[expose] public def band (a b : Bool) : Bool :=
  match a with | true => b | false => false

@[expose] public def ne1 (a b : Nat) : Bool :=
  match Nat.beq a b with | true => false | false => true

@[expose] public def natAbsDiff (a b : Nat) : Nat :=
  match Nat.ble a b with | true => Nat.sub b a | false => Nat.sub a b

@[expose] public def natGap (a b c d : Nat) : Nat :=
  let d1 := Nat.sub a d
  let d2 := Nat.sub c b
  match Nat.ble d1 d2 with | true => d2 | false => d1

@[expose] public def natReach (a b c d : Nat) : Nat :=
  let d1 := Nat.sub b c
  let d2 := Nat.sub d a
  match Nat.ble d1 d2 with | true => d2 | false => d1

/-! ### `(3 x 4 x 4)` Tree `State11T`, `BoxKey`, & Exact Structural Equality -/

public structure Box2 where
  x0 : Nat
  x1 : Nat
  y0 : Nat
  y1 : Nat

public structure Group4 where
  b0 : Box2
  b1 : Box2
  b2 : Box2
  b3 : Box2

public structure Group3 where
  b0 : Box2
  b1 : Box2
  b2 : Box2

public structure State11T where
  g0 : Group4 -- points 0..3
  g1 : Group4 -- points 4..7
  g2 : Group3 -- points 8..10

/-- Packed `972`-bit box state for points `2..10` split into 3 `324`-bit words (`<= 81` hex chars each). -/
public structure BoxKey where
  b0 : Nat -- points 2, 3, 4
  b1 : Nat -- points 5, 6, 7
  b2 : Nat -- points 8, 9, 10

@[expose] public def box2Eq (a b : Box2) : Bool :=
  match a, b with
  | ⟨ax0, ax1, ay0, ay1⟩, ⟨bx0, bx1, by0, by1⟩ =>
    band (Nat.beq ax0 bx0)
      (band (Nat.beq ax1 bx1) (band (Nat.beq ay0 by0) (Nat.beq ay1 by1)))

@[expose] public def group4Eq (a b : Group4) : Bool :=
  match a, b with
  | ⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩ =>
    band (box2Eq a0 b0) (band (box2Eq a1 b1) (band (box2Eq a2 b2) (box2Eq a3 b3)))

@[expose] public def group3Eq (a b : Group3) : Bool :=
  match a, b with
  | ⟨a0, a1, a2⟩, ⟨b0, b1, b2⟩ =>
    band (box2Eq a0 b0) (band (box2Eq a1 b1) (box2Eq a2 b2))

@[expose] public def stateEq (a b : State11T) : Bool :=
  match a, b with
  | ⟨ag0, ag1, ag2⟩, ⟨bg0, bg1, bg2⟩ =>
    band (group4Eq ag0 bg0) (band (group4Eq ag1 bg1) (group3Eq ag2 bg2))

@[expose] public def State11T.get (s : State11T) (i : Nat) : Box2 :=
  match s with
  | ⟨g0, g1, g2⟩ =>
    match Nat.ble i (nat_lit 3) with
    | true =>
      match g0 with
      | ⟨b0, b1, b2, b3⟩ =>
        match Nat.ble i (nat_lit 1) with
        | true => match Nat.beq i (nat_lit 0) with | true => b0 | false => b1
        | false => match Nat.beq i (nat_lit 2) with | true => b2 | false => b3
    | false =>
      match Nat.ble i (nat_lit 7) with
      | true =>
        match g1 with
        | ⟨b4, b5, b6, b7⟩ =>
          match Nat.ble i (nat_lit 5) with
          | true => match Nat.beq i (nat_lit 4) with | true => b4 | false => b5
          | false => match Nat.beq i (nat_lit 6) with | true => b6 | false => b7
      | false =>
        match g2 with
        | ⟨b8, b9, b10⟩ =>
          match Nat.beq i (nat_lit 8) with
          | true => b8
          | false => match Nat.beq i (nat_lit 9) with | true => b9 | false => b10

@[expose] public def State11T.set (s : State11T) (i : Nat) (b : Box2) : State11T :=
  match s with
  | ⟨g0, g1, g2⟩ =>
    match Nat.ble i (nat_lit 3) with
    | true =>
      match g0 with
      | ⟨b0, b1, b2, b3⟩ =>
        match Nat.ble i (nat_lit 1) with
        | true => match Nat.beq i (nat_lit 0) with
          | true => ⟨⟨b, b1, b2, b3⟩, g1, g2⟩
          | false => ⟨⟨b0, b, b2, b3⟩, g1, g2⟩
        | false => match Nat.beq i (nat_lit 2) with
          | true => ⟨⟨b0, b1, b, b3⟩, g1, g2⟩
          | false => ⟨⟨b0, b1, b2, b⟩, g1, g2⟩
    | false =>
      match Nat.ble i (nat_lit 7) with
      | true =>
        match g1 with
        | ⟨b4, b5, b6, b7⟩ =>
          match Nat.ble i (nat_lit 5) with
          | true => match Nat.beq i (nat_lit 4) with
            | true => ⟨g0, ⟨b, b5, b6, b7⟩, g2⟩
            | false => ⟨g0, ⟨b4, b, b6, b7⟩, g2⟩
          | false => match Nat.beq i (nat_lit 6) with
            | true => ⟨g0, ⟨b4, b5, b, b7⟩, g2⟩
            | false => ⟨g0, ⟨b4, b5, b6, b⟩, g2⟩
      | false =>
        match g2 with
        | ⟨b8, b9, b10⟩ =>
          match Nat.beq i (nat_lit 8) with
          | true => ⟨g0, g1, ⟨b, b9, b10⟩⟩
          | false => match Nat.beq i (nat_lit 9) with
            | true => ⟨g0, g1, ⟨b8, b, b10⟩⟩
            | false => ⟨g0, g1, ⟨b8, b9, b⟩⟩

@[expose] public def anchor0 : Box2 := ⟨OFFSET, OFFSET, OFFSET, OFFSET⟩
@[expose] public def anchor1 : Box2 := ⟨OFFSET_PLUS_U, OFFSET_PLUS_U, OFFSET, OFFSET⟩

@[expose] public def unpackBox54 (wx wy : Nat) : Box2 :=
  ⟨Nat.mod wx SHIFT_27, Nat.div wx SHIFT_27, Nat.mod wy SHIFT_27, Nat.div wy SHIFT_27⟩

@[expose] public def unpackBox108 (w : Nat) : Box2 :=
  unpackBox54 (Nat.mod w SHIFT_54) (Nat.div w SHIFT_54)

@[expose] public def unpackKey (key : BoxKey) : State11T :=
  match key with
  | ⟨b0, b1, b2⟩ =>
    let p2 := unpackBox108 (Nat.mod b0 SHIFT_108); let r0 := Nat.div b0 SHIFT_108
    let p3 := unpackBox108 (Nat.mod r0 SHIFT_108); let p4 := unpackBox108 (Nat.div r0 SHIFT_108)
    let p5 := unpackBox108 (Nat.mod b1 SHIFT_108); let r1 := Nat.div b1 SHIFT_108
    let p6 := unpackBox108 (Nat.mod r1 SHIFT_108); let p7 := unpackBox108 (Nat.div r1 SHIFT_108)
    let p8 := unpackBox108 (Nat.mod b2 SHIFT_108); let r2 := Nat.div b2 SHIFT_108
    let p9 := unpackBox108 (Nat.mod r2 SHIFT_108); let p10 := unpackBox108 (Nat.div r2 SHIFT_108)
    ⟨⟨anchor0, anchor1, p2, p3⟩, ⟨p4, p5, p6, p7⟩, ⟨p8, p9, p10⟩⟩

/-! ### `(3 x 4 x 4)` Tree `Coef11T` & Farkas Primitives -/

public structure CoefPair where
  xp : Nat
  xn : Nat
  yp : Nat
  yn : Nat

@[expose] public def CoefPair.zero : CoefPair :=
  ⟨nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0⟩

@[expose] public def CoefPair.addSigned (p : CoefPair) (xPos : Bool) (fx : Nat)
    (yPos : Bool) (fy : Nat) : CoefPair :=
  match p with
  | ⟨xp, xn, yp, yn⟩ =>
    match xPos with
    | true =>
      match yPos with
      | true  => ⟨Nat.add xp fx, xn, Nat.add yp fy, yn⟩
      | false => ⟨Nat.add xp fx, xn, yp, Nat.add yn fy⟩
    | false =>
      match yPos with
      | true  => ⟨xp, Nat.add xn fx, Nat.add yp fy, yn⟩
      | false => ⟨xp, Nat.add xn fx, yp, Nat.add yn fy⟩

public structure CGroup4 where
  c0 : CoefPair
  c1 : CoefPair
  c2 : CoefPair
  c3 : CoefPair

public structure CGroup3 where
  c0 : CoefPair
  c1 : CoefPair
  c2 : CoefPair

public structure Coef11T where
  g0 : CGroup4
  g1 : CGroup4
  g2 : CGroup3

@[expose] public def CGroup4.zero : CGroup4 := ⟨.zero, .zero, .zero, .zero⟩
@[expose] public def CGroup3.zero : CGroup3 := ⟨.zero, .zero, .zero⟩
@[expose] public def Coef11T.zero : Coef11T := ⟨.zero, .zero, .zero⟩

@[expose] public def Coef11T.addSignedAt (c : Coef11T) (i : Nat) (xPos : Bool) (fx : Nat)
    (yPos : Bool) (fy : Nat) : Coef11T :=
  match c with
  | ⟨g0, g1, g2⟩ =>
    match Nat.ble i (nat_lit 3) with
    | true =>
      match g0 with
      | ⟨c0, c1, c2, c3⟩ =>
        match Nat.ble i (nat_lit 1) with
        | true => match Nat.beq i (nat_lit 0) with
          | true => ⟨⟨CoefPair.addSigned c0 xPos fx yPos fy, c1, c2, c3⟩, g1, g2⟩
          | false => ⟨⟨c0, CoefPair.addSigned c1 xPos fx yPos fy, c2, c3⟩, g1, g2⟩
        | false => match Nat.beq i (nat_lit 2) with
          | true => ⟨⟨c0, c1, CoefPair.addSigned c2 xPos fx yPos fy, c3⟩, g1, g2⟩
          | false => ⟨⟨c0, c1, c2, CoefPair.addSigned c3 xPos fx yPos fy⟩, g1, g2⟩
    | false =>
      match Nat.ble i (nat_lit 7) with
      | true =>
        match g1 with
        | ⟨c4, c5, c6, c7⟩ =>
          match Nat.ble i (nat_lit 5) with
          | true => match Nat.beq i (nat_lit 4) with
            | true => ⟨g0, ⟨CoefPair.addSigned c4 xPos fx yPos fy, c5, c6, c7⟩, g2⟩
            | false => ⟨g0, ⟨c4, CoefPair.addSigned c5 xPos fx yPos fy, c6, c7⟩, g2⟩
          | false => match Nat.beq i (nat_lit 6) with
            | true => ⟨g0, ⟨c4, c5, CoefPair.addSigned c6 xPos fx yPos fy, c7⟩, g2⟩
            | false => ⟨g0, ⟨c4, c5, c6, CoefPair.addSigned c7 xPos fx yPos fy⟩, g2⟩
      | false =>
        match g2 with
        | ⟨c8, c9, c10⟩ =>
          match Nat.beq i (nat_lit 8) with
          | true => ⟨g0, g1, ⟨CoefPair.addSigned c8 xPos fx yPos fy, c9, c10⟩⟩
          | false => match Nat.beq i (nat_lit 9) with
            | true => ⟨g0, g1, ⟨c8, CoefPair.addSigned c9 xPos fx yPos fy, c10⟩⟩
            | false => ⟨g0, g1, ⟨c8, c9, CoefPair.addSigned c10 xPos fx yPos fy⟩⟩

public structure FarkasAccT where
  coef : Coef11T
  rp   : Nat
  rn   : Nat

@[expose] public def FarkasAccT.zero : FarkasAccT := ⟨Coef11T.zero, nat_lit 0, nat_lit 0⟩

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

@[expose] public def farkasFinishT (st : State11T) (acc : FarkasAccT) : Bool :=
  match st, acc with
  | ⟨⟨p0, p1, p2, p3⟩, ⟨p4, p5, p6, p7⟩, ⟨p8, p9, p10⟩⟩,
    ⟨⟨⟨c0, c1, c2, c3⟩, ⟨c4, c5, c6, c7⟩, ⟨c8, c9, c10⟩⟩, rp, rn⟩ =>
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

/-! ### Cone-1 & 6-Frame Local Rigidity Checkers on `State11T` -/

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

@[expose] public def coneCheckPoint (ax ay : Nat) (hxNeg : Bool) (hxAbs : Nat)
    (hyNeg : Bool) (hyAbs sMax : Nat) (bj : Box2) : Bool :=
  match bj with
  | ⟨bx0, bx1, by0, by1⟩ =>
    let dxMin := natGap ax ax bx0 bx1
    let dyMin := natGap ay ay by0 by1
    let unitOk :=
      match Nat.ble (Nat.add (Nat.mul dxMin dxMin) (Nat.mul dyMin dyMin)) sMax with
      | false => true
      | true =>
        match coneDotSign ax bx0 bx1 hxAbs hxNeg false,
              coneDotSign ay by0 by1 hyAbs hyNeg false with
        | (px, nx), (py, ny) => nlt (Nat.add nx ny) (Nat.add px py)
    match unitOk with
    | false => false
    | true =>
      let dxMax := natReach ax ax bx0 bx1
      let dyMax := natReach ay ay by0 by1
      match Nat.ble U2 (Nat.add (Nat.mul dxMax dxMax) (Nat.mul dyMax dyMax)) with
      | false => true
      | true =>
        match coneDotSign ax bx0 bx1 hxAbs hxNeg true,
              coneDotSign ay by0 by1 hyAbs hyNeg true with
        | (px, nx), (py, ny) => nlt (Nat.add px py) (Nat.add nx ny)

@[expose] public def boxReachSq (bi bj : Box2) : Nat :=
  match bi, bj with
  | ⟨ix0, ix1, iy0, iy1⟩, ⟨jx0, jx1, jy0, jy1⟩ =>
    let dx := natReach ix0 ix1 jx0 jx1
    let dy := natReach iy0 iy1 jy0 jy1
    Nat.add (Nat.mul dx dx) (Nat.mul dy dy)

@[expose] public def checkCone1T (st : State11T) (a wi wj hxOff hyOff : Nat) : Bool :=
  match band (Nat.ble a (nat_lit 1)) (band (nlt wi wj) (nlt wj (nat_lit 11))) with
  | false => false
  | true =>
    let hxNeg := nlt hxOff CONE_OFF
    let hxAbs :=
      match hxNeg with | true => Nat.sub CONE_OFF hxOff | false => Nat.sub hxOff CONE_OFF
    let hyNeg := nlt hyOff CONE_OFF
    let hyAbs :=
      match hyNeg with | true => Nat.sub CONE_OFF hyOff | false => Nat.sub hyOff CONE_OFF
    match band (Nat.beq hxAbs (nat_lit 0)) (Nat.beq hyAbs (nat_lit 0)) with
    | true => false
    | false =>
      let sMax := boxReachSq (State11T.get st wi) (State11T.get st wj)
      let ax := match Nat.beq a (nat_lit 0) with | true => OFFSET | false => OFFSET_PLUS_U
      let ay := OFFSET
      match st with
      | ⟨⟨p0, p1, p2, p3⟩, ⟨p4, p5, p6, p7⟩, ⟨p8, p9, p10⟩⟩ =>
        let ok0 :=
          match Nat.beq a (nat_lit 0) with
          | true => true
          | false => coneCheckPoint ax ay hxNeg hxAbs hyNeg hyAbs sMax p0
        let ok1 :=
          match Nat.beq a (nat_lit 1) with
          | true => true
          | false => coneCheckPoint ax ay hxNeg hxAbs hyNeg hyAbs sMax p1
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
   ⟨nat_lit 67108864, nat_lit 67108864⟩, ⟨nat_lit 77474519, nat_lit 91361297⟩,
   ⟨nat_lit 89979460, nat_lit 89382582⟩, ⟨nat_lit 100663296, nat_lit 67108864⟩,
   ⟨nat_lit 78576931, nat_lit 57824980⟩, ⟨nat_lit 90026220, nat_lit 60242899⟩,
   ⟨nat_lit 97798084, nat_lit 80676166⟩, ⟨nat_lit 90007442, nat_lit 71944703⟩,
   ⟨nat_lit 78558153, nat_lit 69526783⟩, ⟨nat_lit 82188818, nat_lit 80651118⟩⟩

@[expose] public def frame1 : Frame10 :=
  ⟨nat_lit 0, nat_lit 6, nat_lit 61540,
   ⟨nat_lit 67108864, nat_lit 67108864⟩, ⟨nat_lit 86395555, nat_lit 85099164⟩,
   ⟨nat_lit 97032631, nat_lit 78233199⟩, ⟨nat_lit 97798084, nat_lit 53541562⟩,
   ⟨nat_lit 73843854, nat_lit 53980765⟩, ⟨nat_lit 85293143, nat_lit 51562846⟩,
   ⟨nat_lit 100663296, nat_lit 67108864⟩, ⟨nat_lit 90007442, nat_lit 62273025⟩,
   ⟨nat_lit 78558153, nat_lit 64690945⟩, ⟨nat_lit 86376777, nat_lit 73397360⟩⟩

@[expose] public def frame2 : Frame10 :=
  ⟨nat_lit 1, nat_lit 3, nat_lit 56071,
   ⟨nat_lit 77474519, nat_lit 42856431⟩, ⟨nat_lit 67108864, nat_lit 67108864⟩,
   ⟨nat_lit 77180945, nat_lit 74779721⟩, ⟨nat_lit 100663296, nat_lit 67108864⟩,
   ⟨nat_lit 92110059, nat_lit 44729406⟩, ⟨nat_lit 98274806, nat_lit 54675684⟩,
   ⟨nat_lit 88877048, nat_lit 74414033⟩, ⟨nat_lit 89804013, nat_lit 62748987⟩,
   ⟨nat_lit 83639266, nat_lit 52802709⟩, ⟨nat_lit 78107910, nat_lit 63114675⟩⟩

@[expose] public def frame3 : Frame10 :=
  ⟨nat_lit 1, nat_lit 4, nat_lit 57799,
   ⟨nat_lit 91007647, nat_lit 55952005⟩, ⟨nat_lit 67108864, nat_lit 67108864⟩,
   ⟨nat_lit 69497354, nat_lit 79542044⟩, ⟨nat_lit 92110059, nat_lit 89488322⟩,
   ⟨nat_lit 100663296, nat_lit 67108864⟩, ⟨nat_lit 98622842, nat_lit 78631412⟩,
   ⟨nat_lit 78455946, nat_lit 87070403⟩, ⟨nat_lit 86926739, nat_lit 78997100⟩,
   ⟨nat_lit 88967193, nat_lit 67474552⟩, ⟨nat_lit 77968147, nat_lit 71468741⟩⟩

@[expose] public def frame4 : Frame10 :=
  ⟨nat_lit 1, nat_lit 5, nat_lit 55407,
   ⟨nat_lit 85723105, nat_lit 48423646⟩, ⟨nat_lit 67108864, nat_lit 67108864⟩,
   ⟨nat_lit 73621647, nat_lit 77965775⟩, ⟨nat_lit 98274806, nat_lit 79542044⟩,
   ⟨nat_lit 98622842, nat_lit 55586316⟩, ⟨nat_lit 100663296, nat_lit 67108864⟩,
   ⟨nat_lit 84620693, nat_lit 81959964⟩, ⟨nat_lit 89804013, nat_lit 71468741⟩,
   ⟨nat_lit 87763559, nat_lit 59946194⟩, ⟨nat_lit 78804967, nat_lit 67474552⟩⟩

@[expose] public def frame5 : Frame10 :=
  ⟨nat_lit 2, nat_lit 4, nat_lit 55698,
   ⟨nat_lit 95828997, nat_lit 53168397⟩, ⟨nat_lit 69497354, nat_lit 54675684⟩,
   ⟨nat_lit 67108864, nat_lit 67108864⟩, ⟨nat_lit 84426468, nat_lit 84725999⟩,
   ⟨nat_lit 100663296, nat_lit 67108864⟩, ⟨nat_lit 94498549, nat_lit 77055142⟩,
   ⟨nat_lit 72640220, nat_lit 77420831⟩, ⟨nat_lit 83499503, nat_lit 73060953⟩,
   ⟨nat_lit 89664250, nat_lit 63114675⟩, ⟨nat_lit 77968147, nat_lit 62748987⟩⟩

@[expose] public def getFrame (fIdx : Nat) : Option Frame10 :=
  match Nat.ble fIdx (nat_lit 2) with
  | true =>
    match Nat.beq fIdx (nat_lit 0) with
    | true => some frame0
    | false =>
      match Nat.beq fIdx (nat_lit 1) with | true => some frame1 | false => some frame2
  | false =>
    match Nat.beq fIdx (nat_lit 3) with
    | true => some frame3
    | false => match Nat.beq fIdx (nat_lit 4) with
      | true => some frame4
      | false =>
        match Nat.beq fIdx (nat_lit 5) with | true => some frame5 | false => none

@[expose] public def checkCorePtT (st : State11T) (slot : Nat) (c : Pt2)
    (sx sy rad : Nat) : Bool :=
  match c with
  | ⟨cxs, cys⟩ =>
    let tx :=
      match Nat.beq sx (nat_lit 0) with | true => cxs | false => Nat.sub FIVE_U cxs
    let ty :=
      match Nat.beq sy (nat_lit 0) with | true => cys | false => Nat.sub FOUR_U cys
    match State11T.get st slot with
    | ⟨bx0, bx1, by0, by1⟩ =>
      let d := nmax (nmax (natAbsDiff bx0 tx) (natAbsDiff bx1 tx))
                    (nmax (natAbsDiff by0 ty) (natAbsDiff by1 ty))
      Nat.ble (Nat.add d (nat_lit 1)) rad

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
      | true => l2
      | false => match Nat.beq idx (nat_lit 3) with | true => l3 | false => l4
  | false =>
    match Nat.ble idx (nat_lit 7) with
    | true => match Nat.beq idx (nat_lit 5) with
      | true => l5
      | false => match Nat.beq idx (nat_lit 6) with | true => l6 | false => l7
    | false => match Nat.beq idx (nat_lit 8) with | true => l8 | false => l9

@[expose] public def checkLocalRigidityT (st : State11T)
    (fIdx sx sy labels40 : Nat) : Bool :=
  match band (Nat.ble sx (nat_lit 1)) (Nat.ble sy (nat_lit 1)) with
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
        band (nlt l0 (nat_lit 11)) (band (nlt l1 (nat_lit 11))
        (band (nlt l2 (nat_lit 11)) (band (nlt l3 (nat_lit 11))
        (band (nlt l4 (nat_lit 11)) (band (nlt l5 (nat_lit 11))
        (band (nlt l6 (nat_lit 11)) (band (nlt l7 (nat_lit 11))
        (band (nlt l8 (nat_lit 11)) (nlt l9 (nat_lit 11))))))))))
      match inBounds with
      | false => false
      | true =>
        match allDistinct [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9] with
        | false => false
        | true =>
          let la := labelAt l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 fa
          let lb := labelAt l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 fb
          let expA :=
            match Nat.beq sx (nat_lit 0) with | true => nat_lit 0 | false => nat_lit 1
          let expB :=
            match Nat.beq sx (nat_lit 0) with | true => nat_lit 1 | false => nat_lit 0
          match band (Nat.beq la expA) (Nat.beq lb expB) with
          | false => false
          | true =>
            band (checkCorePtT st l0 c0 sx sy rad)
            (band (checkCorePtT st l1 c1 sx sy rad)
            (band (checkCorePtT st l2 c2 sx sy rad)
            (band (checkCorePtT st l3 c3 sx sy rad)
            (band (checkCorePtT st l4 c4 sx sy rad)
            (band (checkCorePtT st l5 c5 sx sy rad)
            (band (checkCorePtT st l6 c6 sx sy rad)
            (band (checkCorePtT st l7 c7 sx sy rad)
            (band (checkCorePtT st l8 c8 sx sy rad)
                  (checkCorePtT st l9 c9 sx sy rad)))))))))

/-! ### Flat Bytecode Stack-VM Core (60-bit Fixed-Width ISA + `OP_DELEGATE`)
Instruction layout (60-bit Nat word; `word = 0` is NOP):
  - `op = 0` (`OP_A3`): `i(4b) | j(4b) | ax(1b) | kind(2b) | k(26b)` (`i ≠ j`)
  - `op = 1` (`OP_SPLIT_CUT`): `idx(4b) | ax(1b) | cutShifted(27b)`
  - `op = 2` (`OP_DELEGATE`): pops next `k :: ks` from `deps`, checks `stateEq cur (unpackKey k)`
  - `op = 3` (`OP_EMPTY`): `subop(2b) | i(4b) | j(4b) | ax(1b) | kind(2b) | k(26b)`
  - `op = 4` (`OP_FARKAS_TERM`): `code(8b) | w(27b)`
  - `op = 5` (`OP_FARKAS_FINISH`): checks `fCnt > 0` and `farkasFinishT cur fAcc`
  - `op = 6` (`OP_CONE1`): `a(1b) | wi(4b) | wj(4b) | hxOff(21b) | hyOff(21b)`
  - `op = 7` (`OP_LOCAL`): `fIdx(3b) | sx(1b) | sy(1b) | labels40(40b)` -/

public structure VMState where
  ok     : Bool
  active : Bool
  cur    : State11T
  stack  : List State11T
  deps   : List BoxKey
  fAcc   : FarkasAccT
  fOpen  : Bool

@[expose] public def vmFailCur (cur : State11T) : VMState :=
  ⟨false, false, cur, [], [], FarkasAccT.zero, false⟩

@[expose] public def vmCloseLeaf (cur : State11T) (stack : List State11T)
    (deps : List BoxKey) : VMState :=
  match stack with
  | [] => ⟨true, false, cur, [], deps, FarkasAccT.zero, false⟩
  | nxt :: rest => ⟨true, true, nxt, rest, deps, FarkasAccT.zero, false⟩

@[expose] public def checkRelAxis (a b c d minO maxO kind k : Nat) : Option (Nat × Nat) :=
  match Nat.beq kind (nat_lit 0) with
  | true =>
    match Nat.ble U2 (Nat.add (Nat.mul k k) (Nat.mul minO minO)) with
    | false => none
    | true => some (nmax a (Nat.sub c k), b)
  | false =>
    match Nat.beq kind (nat_lit 1) with
    | true =>
      match Nat.ble U2 (Nat.add (Nat.mul k k) (Nat.mul minO minO)) with
      | false => none
      | true => some (a, nmin b (Nat.add d k))
    | false =>
      match Nat.beq kind (nat_lit 2) with
      | true =>
        match Nat.ble (Nat.add (Nat.mul k k) (Nat.mul maxO maxO)) L11 with
        | false => none
        | true =>
          match nlt b (Nat.add c k) with
          | false => none
          | true => some (a, nmin b (Nat.sub d k))
      | false =>
        match Nat.ble (Nat.add (Nat.mul k k) (Nat.mul maxO maxO)) L11 with
        | false => none
        | true =>
          match nlt d (Nat.add a k) with
          | false => none
          | true => some (nmax a (Nat.add c k), b)

@[expose] public def execA3 (st : State11T) (i j ax kind k : Nat)
    (expectEmpty : Bool) : Option State11T :=
  match band (nlt i (nat_lit 11)) (band (nlt j (nat_lit 11)) (ne1 i j)) with
  | false => none
  | true =>
    match State11T.get st i, State11T.get st j with
    | ⟨ix0, ix1, iy0, iy1⟩, ⟨jx0, jx1, jy0, jy1⟩ =>
      match Nat.beq ax (nat_lit 0) with
      | true =>
        let minO := natGap iy0 iy1 jy0 jy1
        let maxO := natReach iy0 iy1 jy0 jy1
        match checkRelAxis ix0 ix1 jx0 jx1 minO maxO kind k with
        | none => none
        | some (nx0, nx1) =>
          match nlt nx1 nx0 with
          | true => match expectEmpty with | true => some st | false => none
          | false =>
            match expectEmpty with
            | true => none
            | false => some (State11T.set st i ⟨nx0, nx1, iy0, iy1⟩)
      | false =>
        let minO := natGap ix0 ix1 jx0 jx1
        let maxO := natReach ix0 ix1 jx0 jx1
        match checkRelAxis iy0 iy1 jy0 jy1 minO maxO kind k with
        | none => none
        | some (ny0, ny1) =>
          match nlt ny1 ny0 with
          | true => match expectEmpty with | true => some st | false => none
          | false =>
            match expectEmpty with
            | true => none
            | false => some (State11T.set st i ⟨ix0, ix1, ny0, ny1⟩)

@[expose] public noncomputable def gapFast (a b c d : Nat) : Nat :=
  let d1 := Nat.sub a d
  let d2 := Nat.sub c b
  @Bool.rec (fun _ => Nat) d1 d2 (Nat.ble d1 d2)

@[expose] public noncomputable def reachFast (a b c d : Nat) : Nat :=
  let d1 := Nat.sub b c
  let d2 := Nat.sub d a
  @Bool.rec (fun _ => Nat) d1 d2 (Nat.ble d1 d2)

@[expose] public noncomputable def getFast (s : State11T) (i : Nat) : Box2 :=
  @State11T.rec (fun _ => Box2) (fun g0 g1 g2 =>
    @Bool.rec (fun _ => Box2)
      (@Bool.rec (fun _ => Box2)
        (@Group3.rec (fun _ => Box2) (fun b8 b9 b10 =>
          @Bool.rec (fun _ => Box2)
            (@Bool.rec (fun _ => Box2) b10 b9 (Nat.beq i (nat_lit 9)))
            b8 (Nat.beq i (nat_lit 8))) g2)
        (@Group4.rec (fun _ => Box2) (fun b4 b5 b6 b7 =>
          @Bool.rec (fun _ => Box2)
            (@Bool.rec (fun _ => Box2) b7 b6 (Nat.beq i (nat_lit 6)))
            (@Bool.rec (fun _ => Box2) b5 b4 (Nat.beq i (nat_lit 4)))
            (Nat.ble i (nat_lit 5))) g1)
        (Nat.ble i (nat_lit 7)))
      (@Group4.rec (fun _ => Box2) (fun b0 b1 b2 b3 =>
        @Bool.rec (fun _ => Box2)
          (@Bool.rec (fun _ => Box2) b3 b2 (Nat.beq i (nat_lit 2)))
          (@Bool.rec (fun _ => Box2) b1 b0 (Nat.beq i (nat_lit 0)))
          (Nat.ble i (nat_lit 1))) g0)
      (Nat.ble i (nat_lit 3))) s

@[expose] public noncomputable def setFast (s : State11T) (i : Nat) (b : Box2) : State11T :=
  @State11T.rec (fun _ => State11T) (fun g0 g1 g2 =>
    @Bool.rec (fun _ => State11T)
      (@Bool.rec (fun _ => State11T)
        (@Group3.rec (fun _ => State11T) (fun b8 b9 b10 =>
          @Bool.rec (fun _ => State11T)
            (@Bool.rec (fun _ => State11T)
              ⟨g0, g1, ⟨b8, b9, b⟩⟩ ⟨g0, g1, ⟨b8, b, b10⟩⟩ (Nat.beq i (nat_lit 9)))
            ⟨g0, g1, ⟨b, b9, b10⟩⟩ (Nat.beq i (nat_lit 8))) g2)
        (@Group4.rec (fun _ => State11T) (fun b4 b5 b6 b7 =>
          @Bool.rec (fun _ => State11T)
            (@Bool.rec (fun _ => State11T)
              ⟨g0, ⟨b4, b5, b6, b⟩, g2⟩ ⟨g0, ⟨b4, b5, b, b7⟩, g2⟩ (Nat.beq i (nat_lit 6)))
            (@Bool.rec (fun _ => State11T)
              ⟨g0, ⟨b4, b, b6, b7⟩, g2⟩ ⟨g0, ⟨b, b5, b6, b7⟩, g2⟩ (Nat.beq i (nat_lit 4)))
            (Nat.ble i (nat_lit 5))) g1)
        (Nat.ble i (nat_lit 7)))
      (@Group4.rec (fun _ => State11T) (fun b0 b1 b2 b3 =>
        @Bool.rec (fun _ => State11T)
          (@Bool.rec (fun _ => State11T)
            ⟨⟨b0, b1, b2, b⟩, g1, g2⟩ ⟨⟨b0, b1, b, b3⟩, g1, g2⟩ (Nat.beq i (nat_lit 2)))
          (@Bool.rec (fun _ => State11T)
            ⟨⟨b0, b, b2, b3⟩, g1, g2⟩ ⟨⟨b, b1, b2, b3⟩, g1, g2⟩ (Nat.beq i (nat_lit 0)))
          (Nat.ble i (nat_lit 1))) g0)
      (Nat.ble i (nat_lit 3))) s

@[expose] public noncomputable def addSignedPairFast (p : CoefPair) (xPos : Bool) (fx : Nat)
    (yPos : Bool) (fy : Nat) : CoefPair :=
  @CoefPair.rec (fun _ => CoefPair) (fun xp xn yp yn =>
    @Bool.rec (fun _ => CoefPair)
      (@Bool.rec (fun _ => CoefPair)
        ⟨xp, Nat.add xn fx, yp, Nat.add yn fy⟩
        ⟨xp, Nat.add xn fx, Nat.add yp fy, yn⟩ yPos)
      (@Bool.rec (fun _ => CoefPair)
        ⟨Nat.add xp fx, xn, yp, Nat.add yn fy⟩
        ⟨Nat.add xp fx, xn, Nat.add yp fy, yn⟩ yPos)
      xPos) p

@[expose] public noncomputable def addSignedAtFast (c : Coef11T) (i : Nat) (xPos : Bool)
    (fx : Nat) (yPos : Bool) (fy : Nat) : Coef11T :=
  @Coef11T.rec (fun _ => Coef11T) (fun g0 g1 g2 =>
    @Bool.rec (fun _ => Coef11T)
      (@Bool.rec (fun _ => Coef11T)
        (@CGroup3.rec (fun _ => Coef11T) (fun c8 c9 c10 =>
          @Bool.rec (fun _ => Coef11T)
            (@Bool.rec (fun _ => Coef11T)
              ⟨g0, g1, ⟨c8, c9, addSignedPairFast c10 xPos fx yPos fy⟩⟩
              ⟨g0, g1, ⟨c8, addSignedPairFast c9 xPos fx yPos fy, c10⟩⟩ (Nat.beq i (nat_lit 9)))
            ⟨g0, g1, ⟨addSignedPairFast c8 xPos fx yPos fy, c9, c10⟩⟩ (Nat.beq i (nat_lit 8))) g2)
        (@CGroup4.rec (fun _ => Coef11T) (fun c4 c5 c6 c7 =>
          @Bool.rec (fun _ => Coef11T)
            (@Bool.rec (fun _ => Coef11T)
              ⟨g0, ⟨c4, c5, c6, addSignedPairFast c7 xPos fx yPos fy⟩, g2⟩
              ⟨g0, ⟨c4, c5, addSignedPairFast c6 xPos fx yPos fy, c7⟩, g2⟩ (Nat.beq i (nat_lit 6)))
            (@Bool.rec (fun _ => Coef11T)
              ⟨g0, ⟨c4, addSignedPairFast c5 xPos fx yPos fy, c6, c7⟩, g2⟩
              ⟨g0, ⟨addSignedPairFast c4 xPos fx yPos fy, c5, c6, c7⟩, g2⟩ (Nat.beq i (nat_lit 4)))
            (Nat.ble i (nat_lit 5))) g1)
        (Nat.ble i (nat_lit 7)))
      (@CGroup4.rec (fun _ => Coef11T) (fun c0 c1 c2 c3 =>
        @Bool.rec (fun _ => Coef11T)
          (@Bool.rec (fun _ => Coef11T)
            ⟨⟨c0, c1, c2, addSignedPairFast c3 xPos fx yPos fy⟩, g1, g2⟩
            ⟨⟨c0, c1, addSignedPairFast c2 xPos fx yPos fy, c3⟩, g1, g2⟩ (Nat.beq i (nat_lit 2)))
          (@Bool.rec (fun _ => Coef11T)
            ⟨⟨c0, addSignedPairFast c1 xPos fx yPos fy, c2, c3⟩, g1, g2⟩
            ⟨⟨addSignedPairFast c0 xPos fx yPos fy, c1, c2, c3⟩, g1, g2⟩ (Nat.beq i (nat_lit 0)))
          (Nat.ble i (nat_lit 1))) g0)
      (Nat.ble i (nat_lit 3))) c

@[expose] public noncomputable def a3k6 (cur : State11T) (stack : List State11T)
    (deps : List BoxKey) (fAcc : FarkasAccT) (i k : Nat) (bi bj : Box2) : VMState :=
  @Box2.rec (fun _ => VMState) (fun ix0 ix1 iy0 iy1 =>
    @Box2.rec (fun _ => VMState) (fun jx0 jx1 jy0 jy1 =>
      let m := reachFast iy0 iy1 jy0 jy1
      @Bool.rec (fun _ => VMState) (vmFailCur cur)
        (@Bool.rec (fun _ => VMState)
          (let v := Nat.add jx0 k
           let nx0 := @Bool.rec (fun _ => Nat) ix0 v (Nat.ble ix0 v)
           @Bool.rec (fun _ => VMState) (vmFailCur cur)
             ⟨true, true, setFast cur i ⟨nx0, ix1, iy0, iy1⟩, stack, deps, fAcc, false⟩
             (Nat.ble nx0 ix1))
          (vmFailCur cur) (Nat.ble (Nat.add ix0 k) jx1))
        (Nat.ble (Nat.add (Nat.mul k k) (Nat.mul m m)) L11)) bj) bi

@[expose] public noncomputable def a3k7 (cur : State11T) (stack : List State11T)
    (deps : List BoxKey) (fAcc : FarkasAccT) (i k : Nat) (bi bj : Box2) : VMState :=
  @Box2.rec (fun _ => VMState) (fun ix0 ix1 iy0 iy1 =>
    @Box2.rec (fun _ => VMState) (fun jx0 jx1 jy0 jy1 =>
      let m := reachFast ix0 ix1 jx0 jx1
      @Bool.rec (fun _ => VMState) (vmFailCur cur)
        (@Bool.rec (fun _ => VMState)
          (let v := Nat.add jy0 k
           let ny0 := @Bool.rec (fun _ => Nat) iy0 v (Nat.ble iy0 v)
           @Bool.rec (fun _ => VMState) (vmFailCur cur)
             ⟨true, true, setFast cur i ⟨ix0, ix1, ny0, iy1⟩, stack, deps, fAcc, false⟩
             (Nat.ble ny0 iy1))
          (vmFailCur cur) (Nat.ble (Nat.add iy0 k) jy1))
        (Nat.ble (Nat.add (Nat.mul k k) (Nat.mul m m)) L11)) bj) bi

@[expose] public noncomputable def a3k4 (cur : State11T) (stack : List State11T)
    (deps : List BoxKey) (fAcc : FarkasAccT) (i k : Nat) (bi bj : Box2) : VMState :=
  @Box2.rec (fun _ => VMState) (fun ix0 ix1 iy0 iy1 =>
    @Box2.rec (fun _ => VMState) (fun jx0 jx1 jy0 jy1 =>
      let m := reachFast iy0 iy1 jy0 jy1
      @Bool.rec (fun _ => VMState) (vmFailCur cur)
        (@Bool.rec (fun _ => VMState)
          (let v := Nat.sub jx1 k
           let nx1 := @Bool.rec (fun _ => Nat) v ix1 (Nat.ble ix1 v)
           @Bool.rec (fun _ => VMState) (vmFailCur cur)
             ⟨true, true, setFast cur i ⟨ix0, nx1, iy0, iy1⟩, stack, deps, fAcc, false⟩
             (Nat.ble ix0 nx1))
          (vmFailCur cur) (Nat.ble (Nat.add jx0 k) ix1))
        (Nat.ble (Nat.add (Nat.mul k k) (Nat.mul m m)) L11)) bj) bi

@[expose] public noncomputable def a3k5 (cur : State11T) (stack : List State11T)
    (deps : List BoxKey) (fAcc : FarkasAccT) (i k : Nat) (bi bj : Box2) : VMState :=
  @Box2.rec (fun _ => VMState) (fun ix0 ix1 iy0 iy1 =>
    @Box2.rec (fun _ => VMState) (fun jx0 jx1 jy0 jy1 =>
      let m := reachFast ix0 ix1 jx0 jx1
      @Bool.rec (fun _ => VMState) (vmFailCur cur)
        (@Bool.rec (fun _ => VMState)
          (let v := Nat.sub jy1 k
           let ny1 := @Bool.rec (fun _ => Nat) v iy1 (Nat.ble iy1 v)
           @Bool.rec (fun _ => VMState) (vmFailCur cur)
             ⟨true, true, setFast cur i ⟨ix0, ix1, iy0, ny1⟩, stack, deps, fAcc, false⟩
             (Nat.ble iy0 ny1))
          (vmFailCur cur) (Nat.ble (Nat.add jy0 k) iy1))
        (Nat.ble (Nat.add (Nat.mul k k) (Nat.mul m m)) L11)) bj) bi

@[expose] public noncomputable def a3k2 (cur : State11T) (stack : List State11T)
    (deps : List BoxKey) (fAcc : FarkasAccT) (i k : Nat) (bi bj : Box2) : VMState :=
  @Box2.rec (fun _ => VMState) (fun ix0 ix1 iy0 iy1 =>
    @Box2.rec (fun _ => VMState) (fun _jx0 jx1 jy0 jy1 =>
      let m := gapFast iy0 iy1 jy0 jy1
      @Bool.rec (fun _ => VMState) (vmFailCur cur)
        (let v := Nat.add jx1 k
         let nx1 := @Bool.rec (fun _ => Nat) v ix1 (Nat.ble ix1 v)
         @Bool.rec (fun _ => VMState) (vmFailCur cur)
           ⟨true, true, setFast cur i ⟨ix0, nx1, iy0, iy1⟩, stack, deps, fAcc, false⟩
           (Nat.ble ix0 nx1))
        (Nat.ble U2 (Nat.add (Nat.mul k k) (Nat.mul m m)))) bj) bi

@[expose] public noncomputable def a3k3 (cur : State11T) (stack : List State11T)
    (deps : List BoxKey) (fAcc : FarkasAccT) (i k : Nat) (bi bj : Box2) : VMState :=
  @Box2.rec (fun _ => VMState) (fun ix0 ix1 iy0 iy1 =>
    @Box2.rec (fun _ => VMState) (fun jx0 jx1 _jy0 jy1 =>
      let m := gapFast ix0 ix1 jx0 jx1
      @Bool.rec (fun _ => VMState) (vmFailCur cur)
        (let v := Nat.add jy1 k
         let ny1 := @Bool.rec (fun _ => Nat) v iy1 (Nat.ble iy1 v)
         @Bool.rec (fun _ => VMState) (vmFailCur cur)
           ⟨true, true, setFast cur i ⟨ix0, ix1, iy0, ny1⟩, stack, deps, fAcc, false⟩
           (Nat.ble iy0 ny1))
        (Nat.ble U2 (Nat.add (Nat.mul k k) (Nat.mul m m)))) bj) bi

@[expose] public noncomputable def a3k0 (cur : State11T) (stack : List State11T)
    (deps : List BoxKey) (fAcc : FarkasAccT) (i k : Nat) (bi bj : Box2) : VMState :=
  @Box2.rec (fun _ => VMState) (fun ix0 ix1 iy0 iy1 =>
    @Box2.rec (fun _ => VMState) (fun jx0 _jx1 jy0 jy1 =>
      let m := gapFast iy0 iy1 jy0 jy1
      @Bool.rec (fun _ => VMState) (vmFailCur cur)
        (let v := Nat.sub jx0 k
         let nx0 := @Bool.rec (fun _ => Nat) ix0 v (Nat.ble ix0 v)
         @Bool.rec (fun _ => VMState) (vmFailCur cur)
           ⟨true, true, setFast cur i ⟨nx0, ix1, iy0, iy1⟩, stack, deps, fAcc, false⟩
           (Nat.ble nx0 ix1))
        (Nat.ble U2 (Nat.add (Nat.mul k k) (Nat.mul m m)))) bj) bi

@[expose] public noncomputable def a3k1 (cur : State11T) (stack : List State11T)
    (deps : List BoxKey) (fAcc : FarkasAccT) (i k : Nat) (bi bj : Box2) : VMState :=
  @Box2.rec (fun _ => VMState) (fun ix0 ix1 iy0 iy1 =>
    @Box2.rec (fun _ => VMState) (fun jx0 jx1 jy0 _jy1 =>
      let m := gapFast ix0 ix1 jx0 jx1
      @Bool.rec (fun _ => VMState) (vmFailCur cur)
        (let v := Nat.sub jy0 k
         let ny0 := @Bool.rec (fun _ => Nat) iy0 v (Nat.ble iy0 v)
         @Bool.rec (fun _ => VMState) (vmFailCur cur)
           ⟨true, true, setFast cur i ⟨ix0, ix1, ny0, iy1⟩, stack, deps, fAcc, false⟩
           (Nat.ble ny0 iy1))
        (Nat.ble U2 (Nat.add (Nat.mul k k) (Nat.mul m m)))) bj) bi

@[expose] public noncomputable def execA3Fast (cur : State11T) (stack : List State11T)
    (deps : List BoxKey) (fAcc : FarkasAccT) (r : Nat) : VMState :=
  let i := Nat.mod r SHIFT_16;  let r1 := Nat.div r SHIFT_16
  let j := Nat.mod r1 SHIFT_16; let r2 := Nat.div r1 SHIFT_16
  @Bool.rec (fun _ => VMState)
    (@Bool.rec (fun _ => VMState)
      (@Bool.rec (fun _ => VMState)
        (let ak := Nat.mod r2 (nat_lit 8)
         let k := Nat.div r2 (nat_lit 8)
         let bi := getFast cur i
         let bj := getFast cur j
         @Bool.rec (fun _ => VMState)
           (@Bool.rec (fun _ => VMState)
             (@Bool.rec (fun _ => VMState)
               (a3k7 cur stack deps fAcc i k bi bj)
               (a3k6 cur stack deps fAcc i k bi bj) (Nat.beq ak (nat_lit 6)))
             (@Bool.rec (fun _ => VMState)
               (a3k5 cur stack deps fAcc i k bi bj)
               (a3k4 cur stack deps fAcc i k bi bj) (Nat.beq ak (nat_lit 4)))
             (Nat.ble ak (nat_lit 5)))
           (@Bool.rec (fun _ => VMState)
             (@Bool.rec (fun _ => VMState)
               (a3k3 cur stack deps fAcc i k bi bj)
               (a3k2 cur stack deps fAcc i k bi bj) (Nat.beq ak (nat_lit 2)))
             (@Bool.rec (fun _ => VMState)
               (a3k1 cur stack deps fAcc i k bi bj)
               (a3k0 cur stack deps fAcc i k bi bj) (Nat.beq ak (nat_lit 0)))
             (Nat.ble ak (nat_lit 1)))
           (Nat.ble ak (nat_lit 3)))
        (vmFailCur cur) (Nat.beq i j))
      (vmFailCur cur) (Nat.ble (nat_lit 11) j))
    (vmFailCur cur) (Nat.ble (nat_lit 11) i)

@[expose] public def execSplitCut (cur : State11T) (stack : List State11T)
    (deps : List BoxKey) (idx ax cut : Nat) : VMState :=
  match band (Nat.ble (nat_lit 2) idx) (nlt idx (nat_lit 11)) with
  | false => vmFailCur cur
  | true =>
    match State11T.get cur idx with
    | ⟨x0, x1, y0, y1⟩ =>
      match Nat.beq ax (nat_lit 0) with
      | true =>
        match band (nlt x0 cut) (nlt cut x1) with
        | false => vmFailCur cur
        | true =>
          let stL := State11T.set cur idx ⟨x0, cut, y0, y1⟩
          let stR := State11T.set cur idx ⟨cut, x1, y0, y1⟩
          ⟨true, true, stL, stR :: stack, deps, FarkasAccT.zero, false⟩
      | false =>
        match band (nlt y0 cut) (nlt cut y1) with
        | false => vmFailCur cur
        | true =>
          let stL := State11T.set cur idx ⟨x0, x1, y0, cut⟩
          let stR := State11T.set cur idx ⟨x0, x1, cut, y1⟩
          ⟨true, true, stL, stR :: stack, deps, FarkasAccT.zero, false⟩

@[expose] public noncomputable def farkasLowerAddY (cur : State11T) (stack : List State11T)
    (deps : List BoxKey) (c2 : Coef11T) (rp rn w iy0 iy1 jy0 jy1 ap an : Nat) : VMState :=
  @Bool.rec (fun _ => VMState)
    (@Bool.rec (fun _ => VMState)
      ⟨true, true, cur, stack, deps,
        ⟨c2, Nat.add rp (Nat.mul w (Nat.add ap (Nat.mul (Nat.sub jy1 iy0) (Nat.sub iy1 jy0)))),
          Nat.add rn (Nat.mul w an)⟩, true⟩
      (let rp1 :=
         @Bool.rec (fun _ => Nat) (Nat.add rp (Nat.mul w ap)) rp (Nat.beq ap (nat_lit 0))
       ⟨true, true, cur, stack, deps,
         ⟨c2, rp1,
           Nat.add rn (Nat.mul w (Nat.add an (Nat.mul (Nat.sub jy1 iy0) (Nat.sub jy0 iy1))))⟩,
         true⟩)
      (Nat.ble iy1 jy0))
    (let rp1 :=
       @Bool.rec (fun _ => Nat) (Nat.add rp (Nat.mul w ap)) rp (Nat.beq ap (nat_lit 0))
     ⟨true, true, cur, stack, deps,
       ⟨c2, rp1,
         Nat.add rn (Nat.mul w (Nat.add an (Nat.mul (Nat.sub iy0 jy1) (Nat.sub iy1 jy0))))⟩,
       true⟩)
    (Nat.ble jy1 iy0)

@[expose] public noncomputable def farkasLowerStep (cur : State11T) (stack : List State11T)
    (deps : List BoxKey) (fAcc : FarkasAccT) (i j w : Nat) (bi bj : Box2) : VMState :=
  @FarkasAccT.rec (fun _ => VMState) (fun coef rp rn =>
    @Box2.rec (fun _ => VMState) (fun ix0 ix1 iy0 iy1 =>
      @Box2.rec (fun _ => VMState) (fun jx0 jx1 jy0 jy1 =>
        let sxp := Nat.add ix0 ix1; let sxn := Nat.add jx0 jx1
        let xLe := Nat.ble sxn sxp
        let fx := Nat.mul w (@Bool.rec (fun _ => Nat) (Nat.sub sxn sxp) (Nat.sub sxp sxn) xLe)
        let syp := Nat.add iy0 iy1; let syn := Nat.add jy0 jy1
        let yLe := Nat.ble syn syp
        let fy := Nat.mul w (@Bool.rec (fun _ => Nat) (Nat.sub syn syp) (Nat.sub syp syn) yLe)
        let c1 := addSignedAtFast coef i (@Bool.rec (fun _ => Bool) true false xLe) fx
          (@Bool.rec (fun _ => Bool) true false yLe) fy
        let c2 := addSignedAtFast c1 j xLe fx yLe fy
        @Bool.rec (fun _ => VMState)
          (@Bool.rec (fun _ => VMState)
            (farkasLowerAddY cur stack deps c2 rp rn w iy0 iy1 jy0 jy1
              (Nat.mul (Nat.sub jx1 ix0) (Nat.sub ix1 jx0)) L11)
            (farkasLowerAddY cur stack deps c2 rp rn w iy0 iy1 jy0 jy1
              (nat_lit 0) (Nat.add L11 (Nat.mul (Nat.sub jx1 ix0) (Nat.sub jx0 ix1))))
            (Nat.ble ix1 jx0))
          (farkasLowerAddY cur stack deps c2 rp rn w iy0 iy1 jy0 jy1
            (nat_lit 0) (Nat.add L11 (Nat.mul (Nat.sub ix0 jx1) (Nat.sub ix1 jx0))))
          (Nat.ble jx1 ix0)) bj) bi) fAcc

@[expose] public noncomputable def farkasUpperStep (cur : State11T) (stack : List State11T)
    (deps : List BoxKey) (fAcc : FarkasAccT) (i j w : Nat) (bi bj : Box2) : VMState :=
  @FarkasAccT.rec (fun _ => VMState) (fun coef rp rn =>
    @Box2.rec (fun _ => VMState) (fun ix0 ix1 iy0 iy1 =>
      @Box2.rec (fun _ => VMState) (fun jx0 jx1 jy0 jy1 =>
        let sxp := Nat.add ix0 ix1; let sxn := Nat.add jx0 jx1
        let xLe := Nat.ble sxn sxp
        let sAbsX := @Bool.rec (fun _ => Nat) (Nat.sub sxn sxp) (Nat.sub sxp sxn) xLe
        let syp := Nat.add iy0 iy1; let syn := Nat.add jy0 jy1
        let yLe := Nat.ble syn syp
        let sAbsY := @Bool.rec (fun _ => Nat) (Nat.sub syn syp) (Nat.sub syp syn) yLe
        let w4 := Nat.mul (nat_lit 4) w
        let fx := Nat.mul w4 sAbsX; let fy := Nat.mul w4 sAbsY
        let c1 := addSignedAtFast coef i xLe fx yLe fy
        let c2 := addSignedAtFast c1 j (@Bool.rec (fun _ => Bool) true false xLe) fx
          (@Bool.rec (fun _ => Bool) true false yLe) fy
        let sSq := Nat.add (Nat.add (Nat.mul sAbsX sAbsX) (Nat.mul sAbsY sAbsY)) FOUR_U2
        ⟨true, true, cur, stack, deps, ⟨c2, Nat.add rp (Nat.mul w sSq), rn⟩, true⟩) bj) bi) fAcc

@[expose] public noncomputable def execFarkasTermFast (cur : State11T) (stack : List State11T)
    (deps : List BoxKey) (fAcc : FarkasAccT) (code w : Nat) : VMState :=
  @Bool.rec (fun _ => VMState)
    (let edge := Nat.div code (nat_lit 2)
     let i := Nat.div edge (nat_lit 11)
     let j := Nat.mod edge (nat_lit 11)
     @Bool.rec (fun _ => VMState)
       (@Bool.rec (fun _ => VMState)
         (@Bool.rec (fun _ => VMState)
           (farkasLowerStep cur stack deps fAcc i j w (getFast cur i) (getFast cur j))
           (farkasUpperStep cur stack deps fAcc i j w (getFast cur i) (getFast cur j))
           (Nat.beq (Nat.mod code (nat_lit 2)) (nat_lit 1)))
         (vmFailCur cur) (Nat.ble (nat_lit 11) j))
       (vmFailCur cur) (Nat.ble j i))
    (vmFailCur cur) (Nat.beq w (nat_lit 0))

@[expose] public def vmStepCold (cur : State11T) (stack : List State11T)
    (deps : List BoxKey) (fAcc : FarkasAccT) (fOpen : Bool) (op r : Nat) : VMState :=
  match Nat.beq op (nat_lit 1) with
  | true => -- OP_SPLIT_CUT (1.52%)
    match fOpen with
    | true => vmFailCur cur
    | false =>
      let idx := Nat.mod r SHIFT_16; let r1 := Nat.div r SHIFT_16
      execSplitCut cur stack deps idx (Nat.mod r1 (nat_lit 2)) (Nat.div r1 (nat_lit 2))
  | false =>
    match Nat.beq op (nat_lit 5) with
    | true => -- OP_FARKAS_FINISH (0.85%)
      match fOpen with
      | false => vmFailCur cur
      | true =>
        match farkasFinishT cur fAcc with
        | true => vmCloseLeaf cur stack deps
        | false => vmFailCur cur
    | false =>
      match Nat.beq op (nat_lit 3) with
      | true => -- OP_EMPTY (0.78%)
        match fOpen with
        | true => vmFailCur cur
        | false =>
          let subop := Nat.mod r (nat_lit 4); let r1 := Nat.div r (nat_lit 4)
          let i := Nat.mod r1 SHIFT_16;       let r2 := Nat.div r1 SHIFT_16
          let j := Nat.mod r2 SHIFT_16;       let r3 := Nat.div r2 SHIFT_16
          match Nat.beq subop (nat_lit 2) with
          | true => -- E_STEP
            let ax := Nat.mod r3 (nat_lit 2);   let r4 := Nat.div r3 (nat_lit 2)
            let kind := Nat.mod r4 (nat_lit 4); let k := Nat.div r4 (nat_lit 4)
            match execA3 cur i j ax kind k true with
            | none => vmFailCur cur
            | some _ => vmCloseLeaf cur stack deps
          | false =>
            match band (nlt i (nat_lit 11)) (band (nlt j (nat_lit 11)) (ne1 i j)) with
            | false => vmFailCur cur
            | true =>
              match State11T.get cur i, State11T.get cur j with
              | ⟨ix0, ix1, iy0, iy1⟩, ⟨jx0, jx1, jy0, jy1⟩ =>
                let emptyOk :=
                  match Nat.beq subop (nat_lit 0) with
                  | true =>
                    let gx := natGap ix0 ix1 jx0 jx1
                    let gy := natGap iy0 iy1 jy0 jy1
                    nlt U2 (Nat.add (Nat.mul gx gx) (Nat.mul gy gy))
                  | false =>
                    let rx := natReach ix0 ix1 jx0 jx1
                    let ry := natReach iy0 iy1 jy0 jy1
                    nlt (Nat.add (Nat.mul rx rx) (Nat.mul ry ry)) L11
                match emptyOk with
                | true => vmCloseLeaf cur stack deps
                | false => vmFailCur cur
      | false =>
        match Nat.beq op (nat_lit 2) with
        | true => -- OP_DELEGATE
          match fOpen with
          | true => vmFailCur cur
          | false =>
            match deps with
            | [] => vmFailCur cur
            | k :: ks =>
              match stateEq cur (unpackKey k) with
              | true => vmCloseLeaf cur stack ks
              | false => vmFailCur cur
        | false =>
          match Nat.beq op (nat_lit 6) with
          | true => -- OP_CONE1
            match fOpen with
            | true => vmFailCur cur
            | false =>
              let a := Nat.mod r (nat_lit 2);   let r1 := Nat.div r (nat_lit 2)
              let wi := Nat.mod r1 SHIFT_16;    let r2 := Nat.div r1 SHIFT_16
              let wj := Nat.mod r2 SHIFT_16;    let r3 := Nat.div r2 SHIFT_16
              let hxOff := Nat.mod r3 SHIFT_21; let hyOff := Nat.div r3 SHIFT_21
              match checkCone1T cur a wi wj hxOff hyOff with
              | true => vmCloseLeaf cur stack deps
              | false => vmFailCur cur
          | false => -- OP_LOCAL
            match fOpen with
            | true => vmFailCur cur
            | false =>
              let fIdx := Nat.mod r (nat_lit 8); let r1 := Nat.div r (nat_lit 8)
              let sx := Nat.mod r1 (nat_lit 2);  let r2 := Nat.div r1 (nat_lit 2)
              let sy := Nat.mod r2 (nat_lit 2);  let labels40 := Nat.div r2 (nat_lit 2)
              match checkLocalRigidityT cur fIdx sx sy labels40 with
              | true => vmCloseLeaf cur stack deps
              | false => vmFailCur cur

@[expose] public noncomputable def vmStep (vm : VMState) (word : Nat) : VMState :=
  @Bool.rec (fun _ => VMState)
    (@VMState.rec (fun _ => VMState)
      (fun ok active cur stack deps fAcc fOpen =>
        @Bool.rec (fun _ => VMState) vm
          (@Bool.rec (fun _ => VMState) (vmFailCur cur)
            (let op := Nat.mod word (nat_lit 8)
             let r := Nat.div word (nat_lit 8)
             @Bool.rec (fun _ => VMState)
               (@Bool.rec (fun _ => VMState)
                 (vmStepCold cur stack deps fAcc fOpen op r)
                 (execFarkasTermFast cur stack deps fAcc
                   (Nat.mod r (nat_lit 256)) (Nat.div r (nat_lit 256)))
                 (Nat.beq op (nat_lit 4)))
               (@Bool.rec (fun _ => VMState)
                 (execA3Fast cur stack deps fAcc r)
                 (vmFailCur cur) fOpen)
               (Nat.beq op (nat_lit 0)))
            active)
          ok) vm)
    vm (Nat.beq word (nat_lit 0))

@[expose] public def vmInit (root : BoxKey) (deps : List BoxKey) : VMState :=
  ⟨true, true, unpackKey root, [], deps, FarkasAccT.zero, false⟩

@[expose] public def vmAccepted (vm : VMState) : Bool :=
  match vm with
  | ⟨true, false, _, [], [], _, false⟩ => true
  | _ => false

/-! ### Strict Direct `O(log_4 N)` `Word360` Bytecode Driver (`6 x 60`-bit per `Nat`, `<= 112` chars/line) -/

@[expose] public noncomputable def runWord180 (vm : VMState) (w180 : Nat) : VMState :=
  @Bool.rec (fun _ => VMState)
    (let r1 := Nat.div w180 SHIFT_60
     vmStep (vmStep (vmStep vm (Nat.mod w180 SHIFT_60)) (Nat.mod r1 SHIFT_60))
       (Nat.div r1 SHIFT_60))
    vm (Nat.beq w180 (nat_lit 0))

@[expose] public noncomputable def runWord360 (vm : VMState) (w360 : Nat) : VMState :=
  @Bool.rec (fun _ => VMState)
    (runWord180 (runWord180 vm (Nat.mod w360 SHIFT_180)) (Nat.div w360 SHIFT_180))
    vm (Nat.beq w360 (nat_lit 0))

@[expose] public noncomputable def runWord720 (vm : VMState) (w720 : Nat) : VMState :=
  @Bool.rec (fun _ => VMState)
    (runWord360 (runWord360 vm (Nat.mod w720 SHIFT_360)) (Nat.div w720 SHIFT_360))
    vm (Nat.beq w720 (nat_lit 0))

@[expose] public noncomputable def runWord1440 (vm : VMState) (w1440 : Nat) : VMState :=
  @Bool.rec (fun _ => VMState)
    (runWord720 (runWord720 vm (Nat.mod w1440 SHIFT_720)) (Nat.div w1440 SHIFT_720))
    vm (Nat.beq w1440 (nat_lit 0))

@[expose] public noncomputable def runWord2880 (vm : VMState) (w2880 : Nat) : VMState :=
  @Bool.rec (fun _ => VMState)
    (runWord1440 (runWord1440 vm (Nat.mod w2880 SHIFT_1440)) (Nat.div w2880 SHIFT_1440))
    vm (Nat.beq w2880 (nat_lit 0))

public inductive Code360 where
  | empty : Code360
  | blk1  (w0 : Nat) : Code360
  | blk4  (w0 w1 w2 w3 : Nat) : Code360
  | blk8  (w0 w1 w2 w3 w4 w5 w6 w7 : Nat) : Code360
  | big1  (w0 : Nat) : Code360
  | big4  (w0 w1 w2 w3 : Nat) : Code360
  | big8  (w0 w1 w2 w3 w4 w5 w6 w7 : Nat) : Code360
  | node2 (a b : Code360) : Code360
  | node4 (a b c d : Code360) : Code360

@[expose] public noncomputable def vmSeq (v : VMState) (f : VMState → VMState) : VMState :=
  @VMState.rec (fun _ => VMState)
    (fun ok active cur stack deps fAcc fOpen =>
      @Bool.rec (fun _ => VMState) v (f ⟨true, active, cur, stack, deps, fAcc, fOpen⟩) ok) v

@[expose] public noncomputable def runCode360S (vm : VMState) (code : Code360) : VMState :=
  @Code360.rec (fun _ => VMState → VMState)
    (fun v => v)
    (fun w0 v => runWord360 v w0)
    (fun w0 w1 w2 w3 v =>
      vmSeq (runWord360 v w0) fun v1 =>
      vmSeq (runWord360 v1 w1) fun v2 =>
      vmSeq (runWord360 v2 w2) fun v3 => runWord360 v3 w3)
    (fun w0 w1 w2 w3 w4 w5 w6 w7 v =>
      vmSeq (runWord360 v w0) fun v1 =>
      vmSeq (runWord360 v1 w1) fun v2 =>
      vmSeq (runWord360 v2 w2) fun v3 =>
      vmSeq (runWord360 v3 w3) fun v4 =>
      vmSeq (runWord360 v4 w4) fun v5 =>
      vmSeq (runWord360 v5 w5) fun v6 =>
      vmSeq (runWord360 v6 w6) fun v7 => runWord360 v7 w7)
    (fun w0 v => runWord2880 v w0)
    (fun w0 w1 w2 w3 v =>
      vmSeq (runWord2880 v w0) fun v1 =>
      vmSeq (runWord2880 v1 w1) fun v2 =>
      vmSeq (runWord2880 v2 w2) fun v3 => runWord2880 v3 w3)
    (fun w0 w1 w2 w3 w4 w5 w6 w7 v =>
      vmSeq (runWord2880 v w0) fun v1 =>
      vmSeq (runWord2880 v1 w1) fun v2 =>
      vmSeq (runWord2880 v2 w2) fun v3 =>
      vmSeq (runWord2880 v3 w3) fun v4 =>
      vmSeq (runWord2880 v4 w4) fun v5 =>
      vmSeq (runWord2880 v5 w5) fun v6 =>
      vmSeq (runWord2880 v6 w6) fun v7 => runWord2880 v7 w7)
    (fun _ _ iha ihb v => vmSeq (iha v) ihb)
    (fun _ _ _ _ iha ihb ihc ihd v =>
      vmSeq (iha v) fun v1 =>
      vmSeq (ihb v1) fun v2 =>
      vmSeq (ihc v2) ihd)
    code vm

@[expose] public noncomputable def verifyChunk360 (root : BoxKey) (deps : List BoxKey)
    (code : Code360) : Bool :=
  vmAccepted (runCode360S (vmInit root deps) code)

/-- Balanced binary batch tree combining either peeled subtrees or batched small roots. -/
public inductive Batch360 where
  | leaf (root : BoxKey) (deps : List BoxKey) (code : Code360) : Batch360
  | node (a b : Batch360) : Batch360

@[expose] public noncomputable def verifyBatch360 (b : Batch360) : Bool :=
  @Batch360.rec (fun _ => Bool)
    (fun r ds c => verifyChunk360 r ds c)
    (fun _ _ ba bb => band ba bb)
    b

/-! ### Pure `Init` Soundness Stitching Predicate (`BoxCovered`, Zero Axioms / Zero `packState`) -/

public inductive BoxListCovered (P : BoxKey → Prop) : List BoxKey → Prop where
  | nil : BoxListCovered P []
  | cons {k : BoxKey} {ks : List BoxKey} :
      P k → BoxListCovered P ks → BoxListCovered P (k :: ks)

public inductive BoxCovered : BoxKey → Prop where
  | chunk (root : BoxKey) (deps : List BoxKey) (code : Code360)
      (h_ok : verifyChunk360 root deps code = true)
      (h_deps : BoxListCovered BoxCovered deps) :
      BoxCovered root

@[expose] public def BatchCovered : Batch360 → Prop
  | .leaf r _ _ => BoxCovered r
  | .node a b => BatchCovered a ∧ BatchCovered b

@[expose] public def BatchDepsCovered : Batch360 → Prop
  | .leaf _ ds _ => BoxListCovered BoxCovered ds
  | .node a b => BatchDepsCovered a ∧ BatchDepsCovered b

public theorem verifyBatch360_covered :
    ∀ (b : Batch360), verifyBatch360 b = true → BatchDepsCovered b → BatchCovered b
  | .leaf r ds c, hok, hd => .chunk r ds c hok hd
  | .node a b, hok, ⟨hda, hdb⟩ =>
    match h1 : verifyBatch360 a, h2 : verifyBatch360 b with
    | true, true =>
      ⟨verifyBatch360_covered a h1 hda, verifyBatch360_covered b h2 hdb⟩
    | false, _ => by
      change band (verifyBatch360 a) (verifyBatch360 b) = true at hok
      rw [h1] at hok
      exact Bool.noConfusion hok
    | true, false => by
      change band (verifyBatch360 a) (verifyBatch360 b) = true at hok
      rw [h1, h2] at hok
      exact Bool.noConfusion hok

end

end N11Gate2
