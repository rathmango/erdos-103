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
    let mut acc : Nat := 0
    for s in ss.getElems do
      for c in s.getString.toList do
        let d :=
          if '0' ≤ c && c ≤ '9' then c.toNat - '0'.toNat
          else if 'a' ≤ c && c ≤ 'f' then c.toNat - 'a'.toNat + 10
          else if 'A' ≤ c && c ≤ 'F' then c.toNat - 'A'.toNat + 10
          else 0
        acc := acc * 16 + d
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
  nmax (Nat.sub a d) (Nat.sub c b)

@[expose] public def natReach (a b c d : Nat) : Nat :=
  nmax (Nat.sub b c) (Nat.sub d a)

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

@[expose] public def Group4.get (g : Group4) (k : Nat) : Box2 :=
  match g with
  | ⟨b0, b1, b2, b3⟩ =>
    match Nat.ble k (nat_lit 1) with
    | true => match Nat.beq k (nat_lit 0) with | true => b0 | false => b1
    | false => match Nat.beq k (nat_lit 2) with | true => b2 | false => b3

@[expose] public def Group4.set (g : Group4) (k : Nat) (b : Box2) : Group4 :=
  match g with
  | ⟨b0, b1, b2, b3⟩ =>
    match Nat.ble k (nat_lit 1) with
    | true => match Nat.beq k (nat_lit 0) with
      | true => ⟨b, b1, b2, b3⟩
      | false => ⟨b0, b, b2, b3⟩
    | false => match Nat.beq k (nat_lit 2) with
      | true => ⟨b0, b1, b, b3⟩
      | false => ⟨b0, b1, b2, b⟩

@[expose] public def Group3.get (g : Group3) (k : Nat) : Box2 :=
  match g with
  | ⟨b0, b1, b2⟩ =>
    match Nat.beq k (nat_lit 0) with
    | true => b0
    | false => match Nat.beq k (nat_lit 1) with | true => b1 | false => b2

@[expose] public def Group3.set (g : Group3) (k : Nat) (b : Box2) : Group3 :=
  match g with
  | ⟨b0, b1, b2⟩ =>
    match Nat.beq k (nat_lit 0) with
    | true => ⟨b, b1, b2⟩
    | false => match Nat.beq k (nat_lit 1) with
      | true => ⟨b0, b, b2⟩
      | false => ⟨b0, b1, b⟩

@[expose] public def State11T.get (s : State11T) (i : Nat) : Box2 :=
  match s with
  | ⟨g0, g1, g2⟩ =>
    match Nat.ble i (nat_lit 3) with
    | true => Group4.get g0 i
    | false =>
      match Nat.ble i (nat_lit 7) with
      | true => Group4.get g1 (Nat.sub i (nat_lit 4))
      | false => Group3.get g2 (Nat.sub i (nat_lit 8))

@[expose] public def State11T.set (s : State11T) (i : Nat) (b : Box2) : State11T :=
  match s with
  | ⟨g0, g1, g2⟩ =>
    match Nat.ble i (nat_lit 3) with
    | true => ⟨Group4.set g0 i b, g1, g2⟩
    | false =>
      match Nat.ble i (nat_lit 7) with
      | true => ⟨g0, Group4.set g1 (Nat.sub i (nat_lit 4)) b, g2⟩
      | false => ⟨g0, g1, Group3.set g2 (Nat.sub i (nat_lit 8)) b⟩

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

@[expose] public def CoefPair.add (p : CoefPair) (dxp dxn dyp dyn : Nat) : CoefPair :=
  match p with
  | ⟨xp, xn, yp, yn⟩ => ⟨Nat.add xp dxp, Nat.add xn dxn, Nat.add yp dyp, Nat.add yn dyn⟩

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

@[expose] public def CGroup4.addAt (g : CGroup4) (k dxp dxn dyp dyn : Nat) : CGroup4 :=
  match g with
  | ⟨c0, c1, c2, c3⟩ =>
    match Nat.ble k (nat_lit 1) with
    | true => match Nat.beq k (nat_lit 0) with
      | true => ⟨CoefPair.add c0 dxp dxn dyp dyn, c1, c2, c3⟩
      | false => ⟨c0, CoefPair.add c1 dxp dxn dyp dyn, c2, c3⟩
    | false => match Nat.beq k (nat_lit 2) with
      | true => ⟨c0, c1, CoefPair.add c2 dxp dxn dyp dyn, c3⟩
      | false => ⟨c0, c1, c2, CoefPair.add c3 dxp dxn dyp dyn⟩

@[expose] public def CGroup3.addAt (g : CGroup3) (k dxp dxn dyp dyn : Nat) : CGroup3 :=
  match g with
  | ⟨c0, c1, c2⟩ =>
    match Nat.beq k (nat_lit 0) with
    | true => ⟨CoefPair.add c0 dxp dxn dyp dyn, c1, c2⟩
    | false => match Nat.beq k (nat_lit 1) with
      | true => ⟨c0, CoefPair.add c1 dxp dxn dyp dyn, c2⟩
      | false => ⟨c0, c1, CoefPair.add c2 dxp dxn dyp dyn⟩

@[expose] public def Coef11T.addAt (c : Coef11T) (i dxp dxn dyp dyn : Nat) : Coef11T :=
  match c with
  | ⟨g0, g1, g2⟩ =>
    match Nat.ble i (nat_lit 3) with
    | true => ⟨CGroup4.addAt g0 i dxp dxn dyp dyn, g1, g2⟩
    | false =>
      match Nat.ble i (nat_lit 7) with
      | true => ⟨g0, CGroup4.addAt g1 (Nat.sub i (nat_lit 4)) dxp dxn dyp dyn, g2⟩
      | false => ⟨g0, g1, CGroup3.addAt g2 (Nat.sub i (nat_lit 8)) dxp dxn dyp dyn⟩

public structure FarkasAccT where
  coef : Coef11T
  rp   : Nat
  rn   : Nat

@[expose] public def FarkasAccT.zero : FarkasAccT := ⟨Coef11T.zero, nat_lit 0, nat_lit 0⟩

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
  fCnt   : Nat

@[expose] public def vmFail (vm : VMState) : VMState :=
  match vm with
  | ⟨_, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩

@[expose] public def vmCloseLeaf (cur : State11T) (stack : List State11T)
    (deps : List BoxKey) : VMState :=
  match stack with
  | [] => ⟨true, false, cur, [], deps, FarkasAccT.zero, nat_lit 0⟩
  | nxt :: rest => ⟨true, true, nxt, rest, deps, FarkasAccT.zero, nat_lit 0⟩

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

@[expose] public def execSplitCut (cur : State11T) (stack : List State11T)
    (deps : List BoxKey) (idx ax cut : Nat) : VMState :=
  match band (Nat.ble (nat_lit 2) idx) (nlt idx (nat_lit 11)) with
  | false => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
  | true =>
    match State11T.get cur idx with
    | ⟨x0, x1, y0, y1⟩ =>
      match Nat.beq ax (nat_lit 0) with
      | true =>
        match band (nlt x0 cut) (nlt cut x1) with
        | false => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
        | true =>
          let stL := State11T.set cur idx ⟨x0, cut, y0, y1⟩
          let stR := State11T.set cur idx ⟨cut, x1, y0, y1⟩
          ⟨true, true, stL, stR :: stack, deps, FarkasAccT.zero, nat_lit 0⟩
      | false =>
        match band (nlt y0 cut) (nlt cut y1) with
        | false => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
        | true =>
          let stL := State11T.set cur idx ⟨x0, x1, y0, cut⟩
          let stR := State11T.set cur idx ⟨x0, x1, cut, y1⟩
          ⟨true, true, stL, stR :: stack, deps, FarkasAccT.zero, nat_lit 0⟩

@[expose] public def execFarkasTerm (st : State11T) (acc : FarkasAccT)
    (code w : Nat) : Option FarkasAccT :=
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
          match State11T.get st i, State11T.get st j with
          | ⟨ix0, ix1, iy0, iy1⟩, ⟨jx0, jx1, jy0, jy1⟩ =>
            match farkasAxis ix0 ix1 jx0 jx1 w isUpper,
                  farkasAxis iy0 iy1 jy0 jy1 w isUpper with
            | ⟨dxp, dxn, drpx, drnx⟩, ⟨dyp, dyn, drpy, drny⟩ =>
              let c1 := Coef11T.addAt coef i dxp dxn dyp dyn
              let c2 := Coef11T.addAt c1 j dxn dxp dyn dyp
              match isUpper with
              | true =>
                let rhsTerm := Nat.mul (Nat.mul (nat_lit 4) w) U2
                let rp1 := Nat.add (Nat.add (Nat.add rp drpx) drpy) rhsTerm
                let rn1 := Nat.add (Nat.add rn drnx) drny
                some ⟨c2, rp1, rn1⟩
              | false =>
                let rp1 := Nat.add (Nat.add rp drpx) drpy
                let rn1 := Nat.add (Nat.add (Nat.add rn drnx) drny) (Nat.mul w L11)
                some ⟨c2, rp1, rn1⟩

@[expose] public def vmStep (vm : VMState) (word : Nat) : VMState :=
  match Nat.beq word (nat_lit 0) with
  | true => vm
  | false =>
    match vm with
    | ⟨false, _, _, _, _, _, _⟩ => vm
    | ⟨true, false, _, _, _, _, _⟩ => vmFail vm
    | ⟨true, true, cur, stack, deps, fAcc, fCnt⟩ =>
      let op := Nat.mod word (nat_lit 8)
      let r := Nat.div word (nat_lit 8)
      match Nat.ble op (nat_lit 3) with
      | true =>
        match Nat.ble op (nat_lit 1) with
        | true =>
          match Nat.beq op (nat_lit 0) with
          | true => -- OP_A3 (requires fCnt == 0)
            match Nat.beq fCnt (nat_lit 0) with
            | false => vmFail vm
            | true =>
              let i := Nat.mod r SHIFT_16;        let r1 := Nat.div r SHIFT_16
              let j := Nat.mod r1 SHIFT_16;       let r2 := Nat.div r1 SHIFT_16
              let ax := Nat.mod r2 (nat_lit 2);   let r3 := Nat.div r2 (nat_lit 2)
              let kind := Nat.mod r3 (nat_lit 4); let k := Nat.div r3 (nat_lit 4)
              match execA3 cur i j ax kind k false with
              | none => vmFail vm
              | some cur' => ⟨true, true, cur', stack, deps, fAcc, nat_lit 0⟩
          | false => -- OP_SPLIT_CUT (requires fCnt == 0)
            match Nat.beq fCnt (nat_lit 0) with
            | false => vmFail vm
            | true =>
              let idx := Nat.mod r SHIFT_16;    let r1 := Nat.div r SHIFT_16
              let ax := Nat.mod r1 (nat_lit 2); let cut := Nat.div r1 (nat_lit 2)
              execSplitCut cur stack deps idx ax cut
        | false =>
          match Nat.beq op (nat_lit 2) with
          | true => -- OP_DELEGATE (requires fCnt == 0)
            match Nat.beq fCnt (nat_lit 0) with
            | false => vmFail vm
            | true =>
              match deps with
              | [] => vmFail vm
              | k :: ks =>
                match stateEq cur (unpackKey k) with
                | true => vmCloseLeaf cur stack ks
                | false => vmFail vm
          | false => -- OP_EMPTY (requires fCnt == 0)
            match Nat.beq fCnt (nat_lit 0) with
            | false => vmFail vm
            | true =>
              let subop := Nat.mod r (nat_lit 4); let r1 := Nat.div r (nat_lit 4)
              let i := Nat.mod r1 SHIFT_16;       let r2 := Nat.div r1 SHIFT_16
              let j := Nat.mod r2 SHIFT_16;       let r3 := Nat.div r2 SHIFT_16
              match Nat.beq subop (nat_lit 2) with
              | true => -- E_STEP
                let ax := Nat.mod r3 (nat_lit 2);   let r4 := Nat.div r3 (nat_lit 2)
                let kind := Nat.mod r4 (nat_lit 4); let k := Nat.div r4 (nat_lit 4)
                match execA3 cur i j ax kind k true with
                | none => vmFail vm
                | some _ => vmCloseLeaf cur stack deps
              | false =>
                match band (nlt i (nat_lit 11)) (band (nlt j (nat_lit 11)) (ne1 i j)) with
                | false => vmFail vm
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
                    | false => vmFail vm
      | false =>
        match Nat.ble op (nat_lit 5) with
        | true =>
          match Nat.beq op (nat_lit 4) with
          | true => -- OP_FARKAS_TERM
            let code := Nat.mod r (nat_lit 256)
            let w := Nat.div r (nat_lit 256)
            match execFarkasTerm cur fAcc code w with
            | none => vmFail vm
            | some fAcc' => ⟨true, true, cur, stack, deps, fAcc', Nat.add fCnt (nat_lit 1)⟩
          | false => -- OP_FARKAS_FINISH
            match Nat.beq fCnt (nat_lit 0) with
            | true => vmFail vm
            | false =>
              match farkasFinishT cur fAcc with
              | true => vmCloseLeaf cur stack deps
              | false => vmFail vm
        | false =>
          match Nat.beq op (nat_lit 6) with
          | true => -- OP_CONE1 (requires fCnt == 0)
            match Nat.beq fCnt (nat_lit 0) with
            | false => vmFail vm
            | true =>
              let a := Nat.mod r (nat_lit 2);   let r1 := Nat.div r (nat_lit 2)
              let wi := Nat.mod r1 SHIFT_16;    let r2 := Nat.div r1 SHIFT_16
              let wj := Nat.mod r2 SHIFT_16;    let r3 := Nat.div r2 SHIFT_16
              let hxOff := Nat.mod r3 SHIFT_21; let hyOff := Nat.div r3 SHIFT_21
              match checkCone1T cur a wi wj hxOff hyOff with
              | true => vmCloseLeaf cur stack deps
              | false => vmFail vm
          | false => -- OP_LOCAL (requires fCnt == 0)
            match Nat.beq fCnt (nat_lit 0) with
            | false => vmFail vm
            | true =>
              let fIdx := Nat.mod r (nat_lit 8); let r1 := Nat.div r (nat_lit 8)
              let sx := Nat.mod r1 (nat_lit 2);  let r2 := Nat.div r1 (nat_lit 2)
              let sy := Nat.mod r2 (nat_lit 2);  let labels40 := Nat.div r2 (nat_lit 2)
              match checkLocalRigidityT cur fIdx sx sy labels40 with
              | true => vmCloseLeaf cur stack deps
              | false => vmFail vm

@[expose] public def vmInit (root : BoxKey) (deps : List BoxKey) : VMState :=
  ⟨true, true, unpackKey root, [], deps, FarkasAccT.zero, nat_lit 0⟩

@[expose] public def vmAccepted (vm : VMState) : Bool :=
  match vm with
  | ⟨true, false, _, [], [], _, 0⟩ => true
  | _ => false

/-! ### Strict Direct `O(log_4 N)` `Word360` Bytecode Driver (`6 x 60`-bit per `Nat`, `<= 112` chars/line) -/

@[expose] public def run3Words (vm : VMState) (w0 w1 w2 : Nat) : VMState :=
  match vmStep vm w0 with
  | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
  | v1 =>
    match vmStep v1 w1 with
    | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
    | v2 => vmStep v2 w2

@[expose] public def runWord180 (vm : VMState) (w180 : Nat) : VMState :=
  match Nat.beq w180 (nat_lit 0) with
  | true => vm
  | false =>
    let i0 := Nat.mod w180 SHIFT_60; let r1 := Nat.div w180 SHIFT_60
    let i1 := Nat.mod r1 SHIFT_60;   let i2 := Nat.div r1 SHIFT_60
    run3Words vm i0 i1 i2

@[expose] public def runWord360 (vm : VMState) (w360 : Nat) : VMState :=
  match Nat.beq w360 (nat_lit 0) with
  | true => vm
  | false =>
    let lo := Nat.mod w360 SHIFT_180
    let hi := Nat.div w360 SHIFT_180
    match runWord180 vm lo with
    | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
    | v1 => runWord180 v1 hi

@[expose] public def runWord720 (vm : VMState) (w720 : Nat) : VMState :=
  match Nat.beq w720 (nat_lit 0) with
  | true => vm
  | false =>
    let lo := Nat.mod w720 SHIFT_360
    let hi := Nat.div w720 SHIFT_360
    match runWord360 vm lo with
    | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
    | v1 => runWord360 v1 hi

@[expose] public def runWord1440 (vm : VMState) (w1440 : Nat) : VMState :=
  match Nat.beq w1440 (nat_lit 0) with
  | true => vm
  | false =>
    let lo := Nat.mod w1440 SHIFT_720
    let hi := Nat.div w1440 SHIFT_720
    match runWord720 vm lo with
    | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
    | v1 => runWord720 v1 hi

@[expose] public def runWord2880 (vm : VMState) (w2880 : Nat) : VMState :=
  match Nat.beq w2880 (nat_lit 0) with
  | true => vm
  | false =>
    let lo := Nat.mod w2880 SHIFT_1440
    let hi := Nat.div w2880 SHIFT_1440
    match runWord1440 vm lo with
    | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
    | v1 => runWord1440 v1 hi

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

@[expose] public noncomputable def runCode360S (vm : VMState) (code : Code360) : VMState :=
  @Code360.rec (fun _ => VMState → VMState)
    (fun v => v)
    (fun w0 v => runWord360 v w0)
    (fun w0 w1 w2 w3 v =>
      match runWord360 v w0 with
      | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
      | v1 => match runWord360 v1 w1 with
        | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
        | v2 => match runWord360 v2 w2 with
          | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
          | v3 => runWord360 v3 w3)
    (fun w0 w1 w2 w3 w4 w5 w6 w7 v =>
      match runWord360 v w0 with
      | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
      | v1 => match runWord360 v1 w1 with
        | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
        | v2 => match runWord360 v2 w2 with
          | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
          | v3 => match runWord360 v3 w3 with
            | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
            | v4 => match runWord360 v4 w4 with
              | ⟨false, _, cur, _, _, _, _⟩ =>
                ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
              | v5 => match runWord360 v5 w5 with
                | ⟨false, _, cur, _, _, _, _⟩ =>
                  ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
                | v6 => match runWord360 v6 w6 with
                  | ⟨false, _, cur, _, _, _, _⟩ =>
                    ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
                  | v7 => runWord360 v7 w7)
    (fun w0 v => runWord2880 v w0)
    (fun w0 w1 w2 w3 v =>
      match runWord2880 v w0 with
      | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
      | v1 => match runWord2880 v1 w1 with
        | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
        | v2 => match runWord2880 v2 w2 with
          | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
          | v3 => runWord2880 v3 w3)
    (fun w0 w1 w2 w3 w4 w5 w6 w7 v =>
      match runWord2880 v w0 with
      | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
      | v1 => match runWord2880 v1 w1 with
        | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
        | v2 => match runWord2880 v2 w2 with
          | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
          | v3 => match runWord2880 v3 w3 with
            | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
            | v4 => match runWord2880 v4 w4 with
              | ⟨false, _, cur, _, _, _, _⟩ =>
                ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
              | v5 => match runWord2880 v5 w5 with
                | ⟨false, _, cur, _, _, _, _⟩ =>
                  ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
                | v6 => match runWord2880 v6 w6 with
                  | ⟨false, _, cur, _, _, _, _⟩ =>
                    ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
                  | v7 => runWord2880 v7 w7)
    (fun _ _ iha ihb v =>
      match iha v with
      | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
      | v1 => ihb v1)
    (fun _ _ _ _ iha ihb ihc ihd v =>
      match iha v with
      | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
      | v1 => match ihb v1 with
        | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
        | v2 => match ihc v2 with
          | ⟨false, _, cur, _, _, _, _⟩ => ⟨false, false, cur, [], [], FarkasAccT.zero, nat_lit 0⟩
          | v3 => ihd v3)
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
