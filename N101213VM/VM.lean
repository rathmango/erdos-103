module

public import N101213VM.Env

/-!
# `N101213VM.VM`: the tree VM (ISA sections 3–5)

* `VM`: the state of ISA 4.1 as a four-constructor inductive: `fail` (`ok = false`), `done`
  (`active = false`, the stack is empty), `run` (`fopen = false`), `far` (`fopen = true`).
  `F = 0` whenever `fopen = false`, and `snap` is never read while `fopen`, so `run` carries
  no accumulator and `far` carries no snapshot.
* `vmStep`: one 60-bit word.  `NARROW` (95 % of all words) is the recursor-dispatched hot path
  (`execNarrow`, `nk0 … nk7`); every other op is a separate `exec*` definition whose check is a
  separate Boolean definition (`emptyOk`, `splitOk`, `farkasOk`, `coneOk`, `localOk`, ...).
* `Code`: balanced tree of 2880-bit literals (48 words each, first word in the low bits).
* `verifyChunk`, `BoxCovered`: chunk acceptance (ISA 4.9) and the covering predicate (ISA 5).

No soundness statement is proved here.
-/

namespace N101213VM

public section

/-- Farkas accumulator: coefficient tree (`x0 = x⁺`, `x1 = x⁻`, `y0 = y⁺`, `y1 = y⁻` per
point) and the right-hand side `rp - rn`. -/
public structure FAcc where
  coef : State
  rp : Nat
  rn : Nat

@[expose] public def FAcc.zero : FAcc := ⟨State.zero, nat_lit 0, nat_lit 0⟩

public inductive VM where
  | fail : VM
  | done (deps : List Key) : VM
  | run (cur snap : State) (stack : List State) (deps : List Key) : VM
  | far (cur : State) (stack : List State) (deps : List Key) (acc : FAcc) : VM

/-- `close()` of ISA 4.1. -/
@[expose] public noncomputable def closeLeaf (stack : List State) (deps : List Key) : VM :=
  @List.rec State (fun _ => VM) (VM.done deps) (fun b rest _ => VM.run b b rest deps) stack

/-! ### `NARROW` (ISA 4.2), hot path -/

/-- `NARROW` kind 0 (x HI_LO), ISA 4.2: `bi` = point `i` in `cur`, `si` = point `i` in
`snap`, `sj` = point `j` in `snap`. -/
@[expose] public noncomputable def nk0 (U2 : Nat) (cur snap : State) (stack : List State)
    (deps : List Key) (e : Bool) (i k : Nat) (bi si sj : Box2) : VM :=
  @Box2.rec (fun _ => VM) (fun ix0 ix1 iy0 iy1 =>
    @Box2.rec (fun _ => VM) (fun _ox0 _ox1 oy0 oy1 =>
      @Box2.rec (fun _ => VM) (fun jx0 _jx1 jy0 jy1 =>
      let m := gapFast oy0 oy1 jy0 jy1
      @Bool.rec (fun _ => VM) VM.fail
        (let v := Nat.sub jx0 k
           let lo := @Bool.rec (fun _ => Nat) ix0 v (Nat.ble ix0 v)
           @Bool.rec (fun _ => VM)
             (@Bool.rec (fun _ => VM) VM.fail (closeLeaf stack deps) e)
             (@Bool.rec (fun _ => VM)
               (VM.run (setFast cur i ⟨lo, ix1, iy0, iy1⟩) snap stack deps) VM.fail e)
             (Nat.ble lo ix1))
        (Nat.ble U2 (Nat.add (Nat.mul k k) (Nat.mul m m)))) sj) si) bi

/-- `NARROW` kind 1 (x HI_HI), ISA 4.2: `bi` = point `i` in `cur`, `si` = point `i` in
`snap`, `sj` = point `j` in `snap`. -/
@[expose] public noncomputable def nk1 (U2 : Nat) (cur snap : State) (stack : List State)
    (deps : List Key) (e : Bool) (i k : Nat) (bi si sj : Box2) : VM :=
  @Box2.rec (fun _ => VM) (fun ix0 ix1 iy0 iy1 =>
    @Box2.rec (fun _ => VM) (fun _ox0 _ox1 oy0 oy1 =>
      @Box2.rec (fun _ => VM) (fun _jx0 jx1 jy0 jy1 =>
      let m := gapFast oy0 oy1 jy0 jy1
      @Bool.rec (fun _ => VM) VM.fail
        (let v := Nat.add jx1 k
           let hi := @Bool.rec (fun _ => Nat) v ix1 (Nat.ble ix1 v)
           @Bool.rec (fun _ => VM)
             (@Bool.rec (fun _ => VM) VM.fail (closeLeaf stack deps) e)
             (@Bool.rec (fun _ => VM)
               (VM.run (setFast cur i ⟨ix0, hi, iy0, iy1⟩) snap stack deps) VM.fail e)
             (Nat.ble ix0 hi))
        (Nat.ble U2 (Nat.add (Nat.mul k k) (Nat.mul m m)))) sj) si) bi

/-- `NARROW` kind 2 (x LO_HI), ISA 4.2: `bi` = point `i` in `cur`, `si` = point `i` in
`snap`, `sj` = point `j` in `snap`. -/
@[expose] public noncomputable def nk2 (L : Nat) (cur snap : State) (stack : List State)
    (deps : List Key) (e : Bool) (i k : Nat) (bi si sj : Box2) : VM :=
  @Box2.rec (fun _ => VM) (fun ix0 ix1 iy0 iy1 =>
    @Box2.rec (fun _ => VM) (fun _ox0 _ox1 oy0 oy1 =>
      @Box2.rec (fun _ => VM) (fun jx0 jx1 jy0 jy1 =>
      let m := reachFast oy0 oy1 jy0 jy1
      @Bool.rec (fun _ => VM) VM.fail
        (@Bool.rec (fun _ => VM)
          (let v := Nat.sub jx1 k
           let hi := @Bool.rec (fun _ => Nat) v ix1 (Nat.ble ix1 v)
           @Bool.rec (fun _ => VM)
             (@Bool.rec (fun _ => VM) VM.fail (closeLeaf stack deps) e)
             (@Bool.rec (fun _ => VM)
               (VM.run (setFast cur i ⟨ix0, hi, iy0, iy1⟩) snap stack deps) VM.fail e)
             (Nat.ble ix0 hi))
          VM.fail (Nat.ble (Nat.add jx0 k) ix1))
        (Nat.ble (Nat.add (Nat.mul k k) (Nat.mul m m)) L)) sj) si) bi

/-- `NARROW` kind 3 (x LO_LO), ISA 4.2: `bi` = point `i` in `cur`, `si` = point `i` in
`snap`, `sj` = point `j` in `snap`. -/
@[expose] public noncomputable def nk3 (L : Nat) (cur snap : State) (stack : List State)
    (deps : List Key) (e : Bool) (i k : Nat) (bi si sj : Box2) : VM :=
  @Box2.rec (fun _ => VM) (fun ix0 ix1 iy0 iy1 =>
    @Box2.rec (fun _ => VM) (fun _ox0 _ox1 oy0 oy1 =>
      @Box2.rec (fun _ => VM) (fun jx0 jx1 jy0 jy1 =>
      let m := reachFast oy0 oy1 jy0 jy1
      @Bool.rec (fun _ => VM) VM.fail
        (@Bool.rec (fun _ => VM)
          (let v := Nat.add jx0 k
           let lo := @Bool.rec (fun _ => Nat) ix0 v (Nat.ble ix0 v)
           @Bool.rec (fun _ => VM)
             (@Bool.rec (fun _ => VM) VM.fail (closeLeaf stack deps) e)
             (@Bool.rec (fun _ => VM)
               (VM.run (setFast cur i ⟨lo, ix1, iy0, iy1⟩) snap stack deps) VM.fail e)
             (Nat.ble lo ix1))
          VM.fail (Nat.ble (Nat.add ix0 k) jx1))
        (Nat.ble (Nat.add (Nat.mul k k) (Nat.mul m m)) L)) sj) si) bi

/-- `NARROW` kind 4 (y HI_LO), ISA 4.2: `bi` = point `i` in `cur`, `si` = point `i` in
`snap`, `sj` = point `j` in `snap`. -/
@[expose] public noncomputable def nk4 (U2 : Nat) (cur snap : State) (stack : List State)
    (deps : List Key) (e : Bool) (i k : Nat) (bi si sj : Box2) : VM :=
  @Box2.rec (fun _ => VM) (fun ix0 ix1 iy0 iy1 =>
    @Box2.rec (fun _ => VM) (fun ox0 ox1 _oy0 _oy1 =>
      @Box2.rec (fun _ => VM) (fun jx0 jx1 jy0 _jy1 =>
      let m := gapFast ox0 ox1 jx0 jx1
      @Bool.rec (fun _ => VM) VM.fail
        (let v := Nat.sub jy0 k
           let lo := @Bool.rec (fun _ => Nat) iy0 v (Nat.ble iy0 v)
           @Bool.rec (fun _ => VM)
             (@Bool.rec (fun _ => VM) VM.fail (closeLeaf stack deps) e)
             (@Bool.rec (fun _ => VM)
               (VM.run (setFast cur i ⟨ix0, ix1, lo, iy1⟩) snap stack deps) VM.fail e)
             (Nat.ble lo iy1))
        (Nat.ble U2 (Nat.add (Nat.mul k k) (Nat.mul m m)))) sj) si) bi

/-- `NARROW` kind 5 (y HI_HI), ISA 4.2: `bi` = point `i` in `cur`, `si` = point `i` in
`snap`, `sj` = point `j` in `snap`. -/
@[expose] public noncomputable def nk5 (U2 : Nat) (cur snap : State) (stack : List State)
    (deps : List Key) (e : Bool) (i k : Nat) (bi si sj : Box2) : VM :=
  @Box2.rec (fun _ => VM) (fun ix0 ix1 iy0 iy1 =>
    @Box2.rec (fun _ => VM) (fun ox0 ox1 _oy0 _oy1 =>
      @Box2.rec (fun _ => VM) (fun jx0 jx1 _jy0 jy1 =>
      let m := gapFast ox0 ox1 jx0 jx1
      @Bool.rec (fun _ => VM) VM.fail
        (let v := Nat.add jy1 k
           let hi := @Bool.rec (fun _ => Nat) v iy1 (Nat.ble iy1 v)
           @Bool.rec (fun _ => VM)
             (@Bool.rec (fun _ => VM) VM.fail (closeLeaf stack deps) e)
             (@Bool.rec (fun _ => VM)
               (VM.run (setFast cur i ⟨ix0, ix1, iy0, hi⟩) snap stack deps) VM.fail e)
             (Nat.ble iy0 hi))
        (Nat.ble U2 (Nat.add (Nat.mul k k) (Nat.mul m m)))) sj) si) bi

/-- `NARROW` kind 6 (y LO_HI), ISA 4.2: `bi` = point `i` in `cur`, `si` = point `i` in
`snap`, `sj` = point `j` in `snap`. -/
@[expose] public noncomputable def nk6 (L : Nat) (cur snap : State) (stack : List State)
    (deps : List Key) (e : Bool) (i k : Nat) (bi si sj : Box2) : VM :=
  @Box2.rec (fun _ => VM) (fun ix0 ix1 iy0 iy1 =>
    @Box2.rec (fun _ => VM) (fun ox0 ox1 _oy0 _oy1 =>
      @Box2.rec (fun _ => VM) (fun jx0 jx1 jy0 jy1 =>
      let m := reachFast ox0 ox1 jx0 jx1
      @Bool.rec (fun _ => VM) VM.fail
        (@Bool.rec (fun _ => VM)
          (let v := Nat.sub jy1 k
           let hi := @Bool.rec (fun _ => Nat) v iy1 (Nat.ble iy1 v)
           @Bool.rec (fun _ => VM)
             (@Bool.rec (fun _ => VM) VM.fail (closeLeaf stack deps) e)
             (@Bool.rec (fun _ => VM)
               (VM.run (setFast cur i ⟨ix0, ix1, iy0, hi⟩) snap stack deps) VM.fail e)
             (Nat.ble iy0 hi))
          VM.fail (Nat.ble (Nat.add jy0 k) iy1))
        (Nat.ble (Nat.add (Nat.mul k k) (Nat.mul m m)) L)) sj) si) bi

/-- `NARROW` kind 7 (y LO_LO), ISA 4.2: `bi` = point `i` in `cur`, `si` = point `i` in
`snap`, `sj` = point `j` in `snap`. -/
@[expose] public noncomputable def nk7 (L : Nat) (cur snap : State) (stack : List State)
    (deps : List Key) (e : Bool) (i k : Nat) (bi si sj : Box2) : VM :=
  @Box2.rec (fun _ => VM) (fun ix0 ix1 iy0 iy1 =>
    @Box2.rec (fun _ => VM) (fun ox0 ox1 _oy0 _oy1 =>
      @Box2.rec (fun _ => VM) (fun jx0 jx1 jy0 jy1 =>
      let m := reachFast ox0 ox1 jx0 jx1
      @Bool.rec (fun _ => VM) VM.fail
        (@Bool.rec (fun _ => VM)
          (let v := Nat.add jy0 k
           let lo := @Bool.rec (fun _ => Nat) iy0 v (Nat.ble iy0 v)
           @Bool.rec (fun _ => VM)
             (@Bool.rec (fun _ => VM) VM.fail (closeLeaf stack deps) e)
             (@Bool.rec (fun _ => VM)
               (VM.run (setFast cur i ⟨ix0, ix1, lo, iy1⟩) snap stack deps) VM.fail e)
             (Nat.ble lo iy1))
          VM.fail (Nat.ble (Nat.add iy0 k) jy1))
        (Nat.ble (Nat.add (Nat.mul k k) (Nat.mul m m)) L)) sj) si) bi

/-- `NARROW`: `r = word / 8`.  Fields `s e r i(4) j(4) kind(3) k(32)`. -/
@[expose] public noncomputable def execNarrow (geo : Geo) (cur snap : State) (stack : List State)
    (deps : List Key) (r : Nat) : VM :=
  @Geo.rec (fun _ => VM) (fun n U2 L =>
    let ser := Nat.mod r (nat_lit 8); let r1 := Nat.div r (nat_lit 8)
    let i := Nat.mod r1 (nat_lit 16); let r2 := Nat.div r1 (nat_lit 16)
    let j := Nat.mod r2 (nat_lit 16); let r3 := Nat.div r2 (nat_lit 16)
    let kind := Nat.mod r3 (nat_lit 8); let k := Nat.div r3 (nat_lit 8)
    @Bool.rec (fun _ => VM) VM.fail
      (@Bool.rec (fun _ => VM)
        (@Bool.rec (fun _ => VM)
          (@Bool.rec (fun _ => VM)
            (@Bool.rec (fun _ => VM)
              (let e := Nat.ble (nat_lit 2) ser
               let bi := getFast cur i
               @Bool.rec (fun _ => VM)
            (@Bool.rec (fun _ => VM)
              (@Bool.rec (fun _ => VM)
                (@Bool.rec (fun _ => VM)
                  (nk7 L cur snap stack deps e i k bi (getFast snap i) (getFast snap j))
                  (nk6 L cur snap stack deps e i k bi (getFast snap i) (getFast snap j))
                  (Nat.beq kind (nat_lit 6)))
                (@Bool.rec (fun _ => VM)
                  (nk5 U2 cur snap stack deps e i k bi (getFast snap i) (getFast snap j))
                  (nk4 U2 cur snap stack deps e i k bi (getFast snap i) (getFast snap j))
                  (Nat.beq kind (nat_lit 4)))
                (Nat.ble kind (nat_lit 5)))
              (@Bool.rec (fun _ => VM)
                (@Bool.rec (fun _ => VM)
                  (nk3 L cur snap stack deps e i k bi (getFast snap i) (getFast snap j))
                  (nk2 L cur snap stack deps e i k bi (getFast snap i) (getFast snap j))
                  (Nat.beq kind (nat_lit 2)))
                (@Bool.rec (fun _ => VM)
                  (nk1 U2 cur snap stack deps e i k bi (getFast snap i) (getFast snap j))
                  (nk0 U2 cur snap stack deps e i k bi (getFast snap i) (getFast snap j))
                  (Nat.beq kind (nat_lit 0)))
                (Nat.ble kind (nat_lit 1)))
              (Nat.ble kind (nat_lit 3)))
            (@Bool.rec (fun _ => VM)
              (@Bool.rec (fun _ => VM)
                (@Bool.rec (fun _ => VM)
                  (nk7 L cur cur stack deps e i k bi bi (getFast cur j))
                  (nk6 L cur cur stack deps e i k bi bi (getFast cur j))
                  (Nat.beq kind (nat_lit 6)))
                (@Bool.rec (fun _ => VM)
                  (nk5 U2 cur cur stack deps e i k bi bi (getFast cur j))
                  (nk4 U2 cur cur stack deps e i k bi bi (getFast cur j))
                  (Nat.beq kind (nat_lit 4)))
                (Nat.ble kind (nat_lit 5)))
              (@Bool.rec (fun _ => VM)
                (@Bool.rec (fun _ => VM)
                  (nk3 L cur cur stack deps e i k bi bi (getFast cur j))
                  (nk2 L cur cur stack deps e i k bi bi (getFast cur j))
                  (Nat.beq kind (nat_lit 2)))
                (@Bool.rec (fun _ => VM)
                  (nk1 U2 cur cur stack deps e i k bi bi (getFast cur j))
                  (nk0 U2 cur cur stack deps e i k bi bi (getFast cur j))
                  (Nat.beq kind (nat_lit 0)))
                (Nat.ble kind (nat_lit 1)))
              (Nat.ble kind (nat_lit 3)))
                 (Nat.beq (Nat.mod ser (nat_lit 2)) (nat_lit 1)))
              VM.fail (Nat.ble SH32 k))
            VM.fail (Nat.beq i j))
          VM.fail (Nat.ble n j))
        VM.fail (Nat.ble n i))
      (Nat.ble ser (nat_lit 3))) geo

/-! ### `EMPTY` (ISA 4.3) -/

@[expose] public def bnot (a : Bool) : Bool :=
  match a with | true => false | false => true

@[expose] public def boxGapSq (bi bj : Box2) : Nat :=
  match bi, bj with
  | ⟨ix0, ix1, iy0, iy1⟩, ⟨jx0, jx1, jy0, jy1⟩ =>
    let gx := natGap ix0 ix1 jx0 jx1
    let gy := natGap iy0 iy1 jy0 jy1
    Nat.add (Nat.mul gx gx) (Nat.mul gy gy)

@[expose] public def boxReachSq (bi bj : Box2) : Nat :=
  match bi, bj with
  | ⟨ix0, ix1, iy0, iy1⟩, ⟨jx0, jx1, jy0, jy1⟩ =>
    let rx := natReach ix0 ix1 jx0 jx1
    let ry := natReach iy0 iy1 jy0 jy1
    Nat.add (Nat.mul rx rx) (Nat.mul ry ry)

/-- `sub = 0`: `U2 < gap²`; otherwise `reach² < L`. -/
@[expose] public def emptyOk (U2 L sub : Nat) (bi bj : Box2) : Bool :=
  match Nat.beq sub (nat_lit 0) with
  | true => nlt U2 (boxGapSq bi bj)
  | false => nlt (boxReachSq bi bj) L

/-- `EMPTY`: fields `sub i(4) j(4)`. -/
@[expose] public noncomputable def execEmpty (geo : Geo) (cur : State) (stack : List State)
    (deps : List Key) (r : Nat) : VM :=
  match geo with
  | ⟨n, U2, L⟩ =>
    let sub := Nat.mod r (nat_lit 2); let r1 := Nat.div r (nat_lit 2)
    let i := Nat.mod r1 (nat_lit 16); let r2 := Nat.div r1 (nat_lit 16)
    let j := Nat.mod r2 (nat_lit 16)
    match band (Nat.beq (Nat.div r2 (nat_lit 16)) (nat_lit 0))
        (band (nlt i n) (band (nlt j n) (bnot (Nat.beq i j)))) with
    | false => VM.fail
    | true =>
      match emptyOk U2 L sub (getFast cur i) (getFast cur j) with
      | true => closeLeaf stack deps
      | false => VM.fail

/-! ### `SPLIT` (ISA 4.4) -/

/-- `SPLIT`: fields `idx(4) ax cut(32)`. -/
@[expose] public noncomputable def execSplit (geo : Geo) (cur : State) (stack : List State)
    (deps : List Key) (r : Nat) : VM :=
  match geo with
  | ⟨n, _, _⟩ =>
    let idx := Nat.mod r (nat_lit 16); let r1 := Nat.div r (nat_lit 16)
    let ax := Nat.mod r1 (nat_lit 2); let cut := Nat.div r1 (nat_lit 2)
    match band (nlt cut SH32) (band (Nat.ble (nat_lit 2) idx) (nlt idx n)) with
    | false => VM.fail
    | true =>
      match getFast cur idx with
      | ⟨x0, x1, y0, y1⟩ =>
        match Nat.beq ax (nat_lit 0) with
        | true =>
          match band (nlt x0 cut) (nlt cut x1) with
          | false => VM.fail
          | true =>
            let stL := setFast cur idx ⟨x0, cut, y0, y1⟩
            VM.run stL stL (setFast cur idx ⟨cut, x1, y0, y1⟩ :: stack) deps
        | false =>
          match band (nlt y0 cut) (nlt cut y1) with
          | false => VM.fail
          | true =>
            let stL := setFast cur idx ⟨x0, x1, y0, cut⟩
            VM.run stL stL (setFast cur idx ⟨x0, x1, cut, y1⟩ :: stack) deps

/-! ### `CTRL/DELEGATE` (ISA 4.5) -/

/-- `DELEGATE`: the whole payload must be `0` (`sub = 0`, no bit above the field). -/
@[expose] public noncomputable def execDelegate (env : Env) (cur : State) (stack : List State)
    (deps : List Key) (r : Nat) : VM :=
  match Nat.beq r (nat_lit 0) with
  | false => VM.fail
  | true =>
    match deps with
    | [] => VM.fail
    | key :: rest =>
      match stateEq cur (env.rootState key) with
      | true => closeLeaf stack rest
      | false => VM.fail

/-! ### `FTERM` / `FFIN` (ISA 4.6) -/

@[expose] public def addSigned (p : Box2) (xPos : Bool) (fx : Nat) (yPos : Bool) (fy : Nat) :
    Box2 :=
  match p with
  | ⟨xp, xn, yp, yn⟩ =>
    match xPos, yPos with
    | true, true => ⟨Nat.add xp fx, xn, Nat.add yp fy, yn⟩
    | true, false => ⟨Nat.add xp fx, xn, yp, Nat.add yn fy⟩
    | false, true => ⟨xp, Nat.add xn fx, Nat.add yp fy, yn⟩
    | false, false => ⟨xp, Nat.add xn fx, yp, Nat.add yn fy⟩

@[expose] public noncomputable def addCoef (c : State) (i : Nat) (xPos : Bool) (fx : Nat)
    (yPos : Bool) (fy : Nat) : State :=
  setFast c i (addSigned (getFast c i) xPos fx yPos fy)

@[expose] public def absDiff (a b : Nat) : Nat :=
  match Nat.ble b a with | true => Nat.sub a b | false => Nat.sub b a

/-- Positive part of `(i0 - j1)·(i1 - j0)` (the product `ax·bx` of ISA 4.6). -/
@[expose] public def prodPos (i0 i1 j0 j1 : Nat) : Nat :=
  match Nat.ble j1 i0 with
  | true => Nat.mul (Nat.sub i0 j1) (Nat.sub i1 j0)
  | false =>
    match Nat.ble i1 j0 with
    | true => Nat.mul (Nat.sub j1 i0) (Nat.sub j0 i1)
    | false => nat_lit 0

/-- Negative part of `(i0 - j1)·(i1 - j0)`. -/
@[expose] public def prodNeg (i0 i1 j0 j1 : Nat) : Nat :=
  match Nat.ble j1 i0 with
  | true => nat_lit 0
  | false =>
    match Nat.ble i1 j0 with
    | true => nat_lit 0
    | false => Nat.mul (Nat.sub j1 i0) (Nat.sub i1 j0)

/-- Lower term (`t = 0`, `|p_i - p_j|² ≥ L`) with weight `w`. -/
@[expose] public noncomputable def farkasLower (L w i j : Nat) (bi bj : Box2) (acc : FAcc) : FAcc :=
  match bi, bj, acc with
  | ⟨ix0, ix1, iy0, iy1⟩, ⟨jx0, jx1, jy0, jy1⟩, ⟨coef, rp, rn⟩ =>
    let sxp := Nat.add ix0 ix1; let sxn := Nat.add jx0 jx1
    let syp := Nat.add iy0 iy1; let syn := Nat.add jy0 jy1
    let xle := Nat.ble sxn sxp; let yle := Nat.ble syn syp
    let fx := Nat.mul w (absDiff sxp sxn); let fy := Nat.mul w (absDiff syp syn)
    let c1 := addCoef coef i (bnot xle) fx (bnot yle) fy
    let c2 := addCoef c1 j xle fx yle fy
    let pos := Nat.add L (Nat.add (prodPos ix0 ix1 jx0 jx1) (prodPos iy0 iy1 jy0 jy1))
    let neg := Nat.add (prodNeg ix0 ix1 jx0 jx1) (prodNeg iy0 iy1 jy0 jy1)
    ⟨c2, Nat.add rp (Nat.mul w neg), Nat.add rn (Nat.mul w pos)⟩

/-- Upper term (`t = 1`, `|p_i - p_j|² ≤ U²`) with weight `w`. -/
@[expose] public noncomputable def farkasUpper (U2 w i j : Nat) (bi bj : Box2) (acc : FAcc) : FAcc :=
  match bi, bj, acc with
  | ⟨ix0, ix1, iy0, iy1⟩, ⟨jx0, jx1, jy0, jy1⟩, ⟨coef, rp, rn⟩ =>
    let sxp := Nat.add ix0 ix1; let sxn := Nat.add jx0 jx1
    let syp := Nat.add iy0 iy1; let syn := Nat.add jy0 jy1
    let xle := Nat.ble sxn sxp; let yle := Nat.ble syn syp
    let ax := absDiff sxp sxn; let ay := absDiff syp syn
    let w4 := Nat.mul (nat_lit 4) w
    let fx := Nat.mul w4 ax; let fy := Nat.mul w4 ay
    let c1 := addCoef coef i xle fx yle fy
    let c2 := addCoef c1 j (bnot xle) fx (bnot yle) fy
    ⟨c2, Nat.add rp (Nat.mul w (Nat.add (Nat.mul (nat_lit 4) U2)
      (Nat.add (Nat.mul ax ax) (Nat.mul ay ay)))), rn⟩

/-- `FTERM`: fields `code(9) w(32)`, `code = 2·(i·n + j) + t`. -/
@[expose] public noncomputable def execFTerm (geo : Geo) (cur : State) (stack : List State)
    (deps : List Key) (acc : FAcc) (r : Nat) : VM :=
  match geo with
  | ⟨n, U2, L⟩ =>
    let code := Nat.mod r (nat_lit 512); let w := Nat.div r (nat_lit 512)
    let ed := Nat.div code (nat_lit 2)
    let i := Nat.div ed n; let j := Nat.mod ed n
    match band (nlt (nat_lit 0) w) (band (nlt w SH32) (band (nlt i j) (nlt j n))) with
    | false => VM.fail
    | true =>
      match Nat.beq (Nat.mod code (nat_lit 2)) (nat_lit 1) with
      | true =>
        VM.far cur stack deps (farkasUpper U2 w i j (getFast cur i) (getFast cur j) acc)
      | false =>
        VM.far cur stack deps (farkasLower L w i j (getFast cur i) (getFast cur j) acc)

public structure MinPair where
  mp : Nat
  mn : Nat

/-- Adds the box minimum of the two coefficients of one point to `(mp, mn)`. -/
@[expose] public def evalBoxMin (b c : Box2) (acc : MinPair) : MinPair :=
  match b, c, acc with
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

@[expose] public def evalGroupMin (g c : Group4) (acc : MinPair) : MinPair :=
  match g, c with
  | ⟨b0, b1, b2, b3⟩, ⟨c0, c1, c2, c3⟩ =>
    evalBoxMin b3 c3 (evalBoxMin b2 c2 (evalBoxMin b1 c1 (evalBoxMin b0 c0 acc)))

/-- `FFIN` test: `rp + mn < mp + rn` (unused slots carry zero coefficients). -/
@[expose] public def farkasOk (cur : State) (acc : FAcc) : Bool :=
  match cur, acc with
  | ⟨g0, g1, g2, g3⟩, ⟨⟨c0, c1, c2, c3⟩, rp, rn⟩ =>
    match evalGroupMin g3 c3 (evalGroupMin g2 c2 (evalGroupMin g1 c1
      (evalGroupMin g0 c0 ⟨nat_lit 0, nat_lit 0⟩))) with
    | ⟨mp, mn⟩ => nlt (Nat.add rp mn) (Nat.add mp rn)

/-- `FFIN`: no payload. -/
@[expose] public noncomputable def execFFin (cur : State) (stack : List State) (deps : List Key)
    (acc : FAcc) (r : Nat) : VM :=
  match band (Nat.beq r (nat_lit 0)) (farkasOk cur acc) with
  | true => closeLeaf stack deps
  | false => VM.fail

/-! ### `CONE` (ISA 4.7) -/

/-- A signed integer `pos - neg`. -/
public structure SProd where
  pos : Nat
  neg : Nat

/-- `(a - b)·h` with `h = ±hAbs`. -/
@[expose] public def signedProd (a b hAbs : Nat) (hNeg : Bool) : SProd :=
  match Nat.ble b a with
  | true =>
    match hNeg with
    | true => ⟨nat_lit 0, Nat.mul (Nat.sub a b) hAbs⟩
    | false => ⟨Nat.mul (Nat.sub a b) hAbs, nat_lit 0⟩
  | false =>
    match hNeg with
    | true => ⟨Nat.mul (Nat.sub b a) hAbs, nat_lit 0⟩
    | false => ⟨nat_lit 0, Nat.mul (Nat.sub b a) hAbs⟩

@[expose] public def spLess (x y : SProd) : Bool :=
  nlt (Nat.add x.pos y.neg) (Nat.add y.pos x.neg)

@[expose] public def spMin (x y : SProd) : SProd :=
  match spLess x y with | true => x | false => y

@[expose] public def spMax (x y : SProd) : SProd :=
  match spLess x y with | true => y | false => x

/-- The two tests of ISA 4.7 for one point box `bj` and anchor `(ax, ay)`. -/
@[expose] public def coneCheckPoint (U2 ax ay : Nat) (hxNeg : Bool) (hxAbs : Nat) (hyNeg : Bool)
    (hyAbs sMax : Nat) (bj : Box2) : Bool :=
  match bj with
  | ⟨bx0, bx1, by0, by1⟩ =>
    let px0 := signedProd ax bx0 hxAbs hxNeg
    let px1 := signedProd ax bx1 hxAbs hxNeg
    let py0 := signedProd ay by0 hyAbs hyNeg
    let py1 := signedProd ay by1 hyAbs hyNeg
    let dxMin := natGap ax ax bx0 bx1
    let dyMin := natGap ay ay by0 by1
    let unitOk :=
      match Nat.ble (Nat.add (Nat.mul dxMin dxMin) (Nat.mul dyMin dyMin)) sMax with
      | false => true
      | true =>
        let mx := spMin px0 px1
        let my := spMin py0 py1
        nlt (Nat.add mx.neg my.neg) (Nat.add mx.pos my.pos)
    let dxMax := natReach ax ax bx0 bx1
    let dyMax := natReach ay ay by0 by1
    let diamOk :=
      match Nat.ble U2 (Nat.add (Nat.mul dxMax dxMax) (Nat.mul dyMax dyMax)) with
      | false => true
      | true =>
        let mx := spMax px0 px1
        let my := spMax py0 py1
        nlt (Nat.add mx.pos my.pos) (Nat.add mx.neg my.neg)
    band unitOk diamOk

/-- Slot `j` passes when it is the moved anchor, is not a point (`j ≥ n`), or passes the test. -/
@[expose] public noncomputable def coneAt (n U2 a ax ay : Nat) (hxNeg : Bool) (hxAbs : Nat)
    (hyNeg : Bool) (hyAbs sMax : Nat) (cur : State) (j : Nat) : Bool :=
  match Nat.beq j a with
  | true => true
  | false =>
    match Nat.ble n j with
    | true => true
    | false => coneCheckPoint U2 ax ay hxNeg hxAbs hyNeg hyAbs sMax (getFast cur j)

/-- All `CONE` requirements of ISA 4.7 (`hxf`, `hyf` carry the offset `2^21`). -/
@[expose] public noncomputable def coneOk (env : Env) (cur : State) (a wi wj hxf hyf : Nat) : Bool :=
  let n := env.geo.n
  let hxNeg := nlt hxf CONE_OFF
  let hxAbs := absDiff hxf CONE_OFF
  let hyNeg := nlt hyf CONE_OFF
  let hyAbs := absDiff hyf CONE_OFF
  match band (box2Eq (getFast cur (nat_lit 0)) env.anchor0)
      (band (box2Eq (getFast cur (nat_lit 1)) env.anchor1)
        (band (nlt wi wj) (band (nlt wj n)
          (nlt (nat_lit 0) (Nat.add hxAbs hyAbs))))) with
  | false => false
  | true =>
    let sMax := boxReachSq (getFast cur wi) (getFast cur wj)
    let ax := match Nat.beq a (nat_lit 0) with | true => env.S | false => env.SU
    let ay := env.S
    let chk := coneAt n env.geo.U2 a ax ay hxNeg hxAbs hyNeg hyAbs sMax cur
    band (chk (nat_lit 0)) (band (chk (nat_lit 1)) (band (chk (nat_lit 2)) (band (chk (nat_lit 3))
    (band (chk (nat_lit 4)) (band (chk (nat_lit 5)) (band (chk (nat_lit 6)) (band (chk (nat_lit 7))
    (band (chk (nat_lit 8)) (band (chk (nat_lit 9)) (band (chk (nat_lit 10)) (band (chk (nat_lit 11))
    (band (chk (nat_lit 12)) (band (chk (nat_lit 13)) (band (chk (nat_lit 14))
      (chk (nat_lit 15))))))))))))))))

/-- `CONE`: fields `a wi(4) wj(4) hx(22) hy(22)`. -/
@[expose] public noncomputable def execCone (env : Env) (cur : State) (stack : List State)
    (deps : List Key) (r : Nat) : VM :=
  let a := Nat.mod r (nat_lit 2); let r1 := Nat.div r (nat_lit 2)
  let wi := Nat.mod r1 (nat_lit 16); let r2 := Nat.div r1 (nat_lit 16)
  let wj := Nat.mod r2 (nat_lit 16); let r3 := Nat.div r2 (nat_lit 16)
  let hxf := Nat.mod r3 SH22; let hyf := Nat.div r3 SH22
  match band (nlt hyf SH22) (coneOk env cur a wi wj hxf hyf) with
  | true => closeLeaf stack deps
  | false => VM.fail

/-! ### `LOCAL` (ISA 4.8) -/

/-- The first `k` base-16 digits of `r`, lowest first. -/
@[expose] public noncomputable def piList (k r : Nat) : List Nat :=
  @Nat.rec (fun _ => Nat → List Nat) (fun _ => [])
    (fun _ ih r => Nat.mod r (nat_lit 16) :: ih (Nat.div r (nat_lit 16))) k r

/-- `r / 16^k`. -/
@[expose] public noncomputable def piRest (k r : Nat) : Nat :=
  @Nat.rec (fun _ => Nat → Nat) (fun r => r) (fun _ ih r => ih (Nat.div r (nat_lit 16))) k r

@[expose] public noncomputable def allLt (k : Nat) (l : List Nat) : Bool :=
  @List.rec Nat (fun _ => Bool) true (fun x _ ih => band (nlt x k) ih) l

@[expose] public noncomputable def notIn (x : Nat) (l : List Nat) : Bool :=
  @List.rec Nat (fun _ => Bool) true (fun y _ ih => band (bnot (Nat.beq x y)) ih) l

@[expose] public noncomputable def allDistinct (l : List Nat) : Bool :=
  @List.rec Nat (fun _ => Bool) true (fun x xs ih => band (notIn x xs) ih) l

/-- Element `i` of a list (`none` past the end). -/
@[expose] public noncomputable def nth {α : Type} (l : List α) (i : Nat) : Option α :=
  @List.rec α (fun _ => Nat → Option α) (fun _ => none)
    (fun x _ ih i => match Nat.beq i (nat_lit 0) with
      | true => some x
      | false => ih (Nat.sub i (nat_lit 1))) l i

/-- `b ⊆ t` with `t = ⟨x_lo, x_hi, y_lo, y_hi⟩`. -/
@[expose] public def boxIn (b t : Box2) : Bool :=
  match b, t with
  | ⟨x0, x1, y0, y1⟩, ⟨xlo, xhi, ylo, yhi⟩ =>
    band (Nat.ble xlo x0) (band (Nat.ble x1 xhi) (band (Nat.ble ylo y0) (Nat.ble y1 yhi)))

/-- For `s = 0, 1, …`: the box of point `slot + s` lies in `tab[π_s]`. -/
@[expose] public noncomputable def localContain (cur : State) (tab : List Box2) (pis : List Nat)
    (slot : Nat) : Bool :=
  @List.rec Nat (fun _ => Nat → Bool) (fun _ => true)
    (fun p _ ih slot =>
      match nth tab p with
      | none => false
      | some t => band (boxIn (getFast cur slot) t) (ih (Nat.add slot (nat_lit 1)))) pis slot

@[expose] public def frameTab (fr : LocalFrame) (sx sy : Nat) : List Box2 :=
  match Nat.beq sx (nat_lit 0), Nat.beq sy (nat_lit 0) with
  | true, true => fr.t00
  | true, false => fr.t01
  | false, true => fr.t10
  | false, false => fr.t11

/-- All `LOCAL` requirements of ISA 4.8 (`pis` = the packed permutation, 4 bits per entry). -/
@[expose] public noncomputable def localOk (env : Env) (cur : State) (f sx sy pis : Nat) : Bool :=
  match band (box2Eq (getFast cur (nat_lit 0)) env.anchor0)
      (box2Eq (getFast cur (nat_lit 1)) env.anchor1) with
  | false => false
  | true =>
    match nth env.frames f with
    | none => false
    | some fr =>
      let pl := piList env.k pis
      band (Nat.beq (piRest env.k pis) (nat_lit 0))
        (band (allLt env.k pl) (band (allDistinct pl)
          (localContain cur (frameTab fr sx sy) pl (nat_lit 2))))

/-- `LOCAL`: fields `f(3) sx sy π_0(4) … π_{k-1}(4)`. -/
@[expose] public noncomputable def execLocal (env : Env) (cur : State) (stack : List State)
    (deps : List Key) (r : Nat) : VM :=
  let f := Nat.mod r (nat_lit 8); let r1 := Nat.div r (nat_lit 8)
  let sx := Nat.mod r1 (nat_lit 2); let r2 := Nat.div r1 (nat_lit 2)
  let sy := Nat.mod r2 (nat_lit 2); let pis := Nat.div r2 (nat_lit 2)
  match localOk env cur f sx sy pis with
  | true => closeLeaf stack deps
  | false => VM.fail

/-! ### One word -/

/-- Ops `1 … 7` with `fopen = false` (`op = 5`, `FFIN` without terms, rejects). -/
@[expose] public noncomputable def stepCold (env : Env) (geo : Geo) (cur : State)
    (stack : List State) (deps : List Key) (op r : Nat) : VM :=
  match Nat.beq op (nat_lit 3) with
  | true => execEmpty geo cur stack deps r
  | false =>
    match Nat.beq op (nat_lit 4) with
    | true => execFTerm geo cur stack deps FAcc.zero r
    | false =>
      match Nat.beq op (nat_lit 1) with
      | true => execSplit geo cur stack deps r
      | false =>
        match Nat.beq op (nat_lit 6) with
        | true => execCone env cur stack deps r
        | false =>
          match Nat.beq op (nat_lit 2) with
          | true => execDelegate env cur stack deps r
          | false =>
            match Nat.beq op (nat_lit 7) with
            | true => execLocal env cur stack deps r
            | false => VM.fail

/-- A word with `fopen = true`: only `FTERM` and `FFIN` are valid. -/
@[expose] public noncomputable def stepFar (geo : Geo) (cur : State) (stack : List State)
    (deps : List Key) (acc : FAcc) (w : Nat) : VM :=
  let op := Nat.mod w (nat_lit 8)
  let r := Nat.div w (nat_lit 8)
  match Nat.beq op (nat_lit 4) with
  | true => execFTerm geo cur stack deps acc r
  | false =>
    match Nat.beq op (nat_lit 5) with
    | true => execFFin cur stack deps acc r
    | false => VM.fail

/-- One word `w < 2^60` (`0` is `NOP`). -/
@[expose] public noncomputable def vmStep (env : Env) (geo : Geo) (vm : VM) (w : Nat) : VM :=
  @Bool.rec (fun _ => VM)
    (@VM.rec (fun _ => VM)
      VM.fail
      (fun _ => VM.fail)
      (fun cur snap stack deps =>
        let op := Nat.mod w (nat_lit 8)
        let r := Nat.div w (nat_lit 8)
        @Bool.rec (fun _ => VM)
          (stepCold env geo cur stack deps op r)
          (execNarrow geo cur snap stack deps r)
          (Nat.beq op (nat_lit 0)))
      (fun cur stack deps acc => stepFar geo cur stack deps acc w)
      vm)
    vm (Nat.beq w (nat_lit 0))

/-- ISA 4.9: `ok ∧ ¬active ∧ stack = [] ∧ deps = [] ∧ ¬fopen`. -/
@[expose] public noncomputable def vmAccepted (vm : VM) : Bool :=
  @VM.rec (fun _ => Bool) false
    (fun deps => @List.rec Key (fun _ => Bool) true (fun _ _ _ => false) deps)
    (fun _ _ _ _ => false) (fun _ _ _ _ => false) vm

/-! ### Packed word stream: 48 words per 2880-bit literal, first word lowest -/

@[expose] public noncomputable def runWord180 (env : Env) (geo : Geo) (vm : VM) (w : Nat) : VM :=
  @Bool.rec (fun _ => VM)
    (let r1 := Nat.div w SH60
     vmStep env geo (vmStep env geo (vmStep env geo vm (Nat.mod w SH60)) (Nat.mod r1 SH60))
       (Nat.div r1 SH60))
    vm (Nat.beq w (nat_lit 0))

@[expose] public noncomputable def runWord360 (env : Env) (geo : Geo) (vm : VM) (w : Nat) : VM :=
  @Bool.rec (fun _ => VM)
    (runWord180 env geo (runWord180 env geo vm (Nat.mod w SH180)) (Nat.div w SH180))
    vm (Nat.beq w (nat_lit 0))

@[expose] public noncomputable def runWord720 (env : Env) (geo : Geo) (vm : VM) (w : Nat) : VM :=
  @Bool.rec (fun _ => VM)
    (runWord360 env geo (runWord360 env geo vm (Nat.mod w SH360)) (Nat.div w SH360))
    vm (Nat.beq w (nat_lit 0))

@[expose] public noncomputable def runWord1440 (env : Env) (geo : Geo) (vm : VM) (w : Nat) : VM :=
  @Bool.rec (fun _ => VM)
    (runWord720 env geo (runWord720 env geo vm (Nat.mod w SH720)) (Nat.div w SH720))
    vm (Nat.beq w (nat_lit 0))

@[expose] public noncomputable def runWord2880 (env : Env) (geo : Geo) (vm : VM) (w : Nat) : VM :=
  @Bool.rec (fun _ => VM)
    (runWord1440 env geo (runWord1440 env geo vm (Nat.mod w SH1440)) (Nat.div w SH1440))
    vm (Nat.beq w (nat_lit 0))

/-- Balanced tree of 2880-bit literals. -/
public inductive Code where
  | empty : Code
  | lit1 (w0 : Nat) : Code
  | lit4 (w0 w1 w2 w3 : Nat) : Code
  | lit8 (w0 w1 w2 w3 w4 w5 w6 w7 : Nat) : Code
  | node2 (a b : Code) : Code
  | node4 (a b c d : Code) : Code

/-- Forces `v` to a constructor before `f` runs (bounds the kernel's evaluation depth). -/
@[expose] public noncomputable def vmSeq (v : VM) (f : VM → VM) : VM :=
  @VM.rec (fun _ => VM) VM.fail
    (fun deps => f (VM.done deps))
    (fun cur snap stack deps => f (VM.run cur snap stack deps))
    (fun cur stack deps acc => f (VM.far cur stack deps acc)) v

/-- Runs the words of `code` in order. -/
@[expose] public noncomputable def runCode (env : Env) (geo : Geo) (code : Code) (vm : VM) : VM :=
  @Code.rec (fun _ => VM → VM)
    (fun v => v)
    (fun w0 v => runWord2880 env geo v w0)
    (fun w0 w1 w2 w3 v =>
      vmSeq (runWord2880 env geo v w0) fun v1 =>
      vmSeq (runWord2880 env geo v1 w1) fun v2 =>
      vmSeq (runWord2880 env geo v2 w2) fun v3 => runWord2880 env geo v3 w3)
    (fun w0 w1 w2 w3 w4 w5 w6 w7 v =>
      vmSeq (runWord2880 env geo v w0) fun v1 =>
      vmSeq (runWord2880 env geo v1 w1) fun v2 =>
      vmSeq (runWord2880 env geo v2 w2) fun v3 =>
      vmSeq (runWord2880 env geo v3 w3) fun v4 =>
      vmSeq (runWord2880 env geo v4 w4) fun v5 =>
      vmSeq (runWord2880 env geo v5 w5) fun v6 =>
      vmSeq (runWord2880 env geo v6 w6) fun v7 => runWord2880 env geo v7 w7)
    (fun _ _ iha ihb v => vmSeq (iha v) ihb)
    (fun _ _ _ _ iha ihb ihc ihd v =>
      vmSeq (iha v) fun v1 =>
      vmSeq (ihb v1) fun v2 =>
      vmSeq (ihc v2) ihd)
    code vm

/-! ### Chunks and covering (ISA 4.1, 4.9, 5) -/

/-- Runs `code` from the box `st` (`cur = snap = st`, empty stack) and tests acceptance. -/
@[expose] public noncomputable def verifyFrom (env : Env) (st : State) (deps : List Key)
    (code : Code) : Bool :=
  @Env.rec (fun _ => Bool)
    (fun geo _ _ _ _ _ _ _ _ => vmAccepted (runCode env geo code (VM.run st st [] deps))) env

/-- A chunk `(root, deps, words)` is accepted. -/
@[expose] public noncomputable def verifyChunk (env : Env) (root : Key) (deps : List Key)
    (code : Code) : Bool :=
  verifyFrom env (env.rootState root) deps code

public inductive BoxListCovered (P : Key → Prop) : List Key → Prop where
  | nil : BoxListCovered P []
  | cons {k : Key} {ks : List Key} : P k → BoxListCovered P ks → BoxListCovered P (k :: ks)

/-- ISA section 5: an accepted chunk whose dependencies are covered covers its root. -/
public inductive BoxCovered (env : Env) : Key → Prop where
  | chunk (root : Key) (deps : List Key) (code : Code)
      (h_ok : verifyChunk env root deps code = true)
      (h_deps : BoxListCovered (BoxCovered env) deps) :
      BoxCovered env root

end

end N101213VM
