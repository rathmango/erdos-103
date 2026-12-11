module

public import N101213VM.Root

/-!
# `N101213CoreVM.Body`: core bodies (ISA section 4.10)

A **core** is a strictly increasing list of pool cells with a word list.  Its box has `q + 2`
points: both anchors and, as point `1 + t`, the box of the `t`-th cell.  The body is run by
the tree VM of `N101213VM.VM` with the changes of ISA 4.10 and nothing else:

* the point bound is `q + 2` instead of `n`: `NARROW`, `EMPTY`, `SPLIT` are the definitions of
  `N101213VM.VM` (`execNarrow`, `execEmpty`, `execSplit`), called with the scalars
  `⟨q + 2, U2, L⟩`;
* `FTERM` decodes its edge code with the size's `n` and requires `i < j < q + 2`
  (`execFTermQ`); `FFIN` is `execFFin` (slots `≥ q + 2` carry zero coefficients);
* `CONE`, `LOCAL` and every `CTRL` word reject (`coreStepCold`).

`coreOK env core` says that the core is **refuted**: its cell list is a non-empty sublist of
the pool of `env` with at most `k` cells, and its body is accepted (ISA 4.9) on its box.

Invariant for the later soundness proof: while a body runs, `cur ⊆ snap` pointwise and both
enclose every family of `q + 2` points (the anchors and one point in each cell of the core)
whose pairwise squared distances lie in `[L, U²]`.  Only pair constraints are used, so an
admissible `n`-point configuration with free points in all cells of the core restricts to
such a family; an accepted body leaves none.

No soundness statement is proved here.
-/

namespace N101213CoreVM

open N101213VM

public section

/-! ### One word of a core body -/

/-- `FTERM` in a core body: fields `code(9) w(32)`, `code = 2·(i·n + j) + t` with the size's
`n`; the point bound is `geo.n = q + 2`. -/
@[expose] public noncomputable def execFTermQ (n : Nat) (geo : Geo) (cur : State)
    (stack : List State) (deps : List Key) (acc : FAcc) (r : Nat) : VM :=
  match geo with
  | ⟨nq, U2, L⟩ =>
    let code := Nat.mod r (nat_lit 512); let w := Nat.div r (nat_lit 512)
    let ed := Nat.div code (nat_lit 2)
    let i := Nat.div ed n; let j := Nat.mod ed n
    match band (nlt (nat_lit 0) w) (band (nlt w SH32) (band (nlt i j) (nlt j nq))) with
    | false => VM.fail
    | true =>
      match Nat.beq (Nat.mod code (nat_lit 2)) (nat_lit 1) with
      | true =>
        VM.far cur stack deps (farkasUpper U2 w i j (getFast cur i) (getFast cur j) acc)
      | false =>
        VM.far cur stack deps (farkasLower L w i j (getFast cur i) (getFast cur j) acc)

/-- Ops `1 … 7` of a core body with `fopen = false`: `EMPTY`, `FTERM`, `SPLIT`; `CTRL`,
`CONE`, `LOCAL` and `FFIN` without terms reject. -/
@[expose] public noncomputable def coreStepCold (n : Nat) (geo : Geo) (cur : State)
    (stack : List State) (deps : List Key) (op r : Nat) : VM :=
  match Nat.beq op (nat_lit 3) with
  | true => execEmpty geo cur stack deps r
  | false =>
    match Nat.beq op (nat_lit 4) with
    | true => execFTermQ n geo cur stack deps FAcc.zero r
    | false =>
      match Nat.beq op (nat_lit 1) with
      | true => execSplit geo cur stack deps r
      | false => VM.fail

/-- A word of a core body with `fopen = true`: only `FTERM` and `FFIN` are valid. -/
@[expose] public noncomputable def coreStepFar (n : Nat) (geo : Geo) (cur : State)
    (stack : List State) (deps : List Key) (acc : FAcc) (w : Nat) : VM :=
  let op := Nat.mod w (nat_lit 8)
  let r := Nat.div w (nat_lit 8)
  match Nat.beq op (nat_lit 4) with
  | true => execFTermQ n geo cur stack deps acc r
  | false =>
    match Nat.beq op (nat_lit 5) with
    | true => execFFin cur stack deps acc r
    | false => VM.fail

/-- One word `w < 2^60` of a core body (`0` is `NOP`); `n` is the size, `geo.n = q + 2`. -/
@[expose] public noncomputable def coreStep (n : Nat) (geo : Geo) (vm : VM) (w : Nat) : VM :=
  @Bool.rec (fun _ => VM)
    (@VM.rec (fun _ => VM)
      VM.fail
      (fun _ => VM.fail)
      (fun cur snap stack deps =>
        let op := Nat.mod w (nat_lit 8)
        let r := Nat.div w (nat_lit 8)
        @Bool.rec (fun _ => VM)
          (coreStepCold n geo cur stack deps op r)
          (execNarrow geo cur snap stack deps r)
          (Nat.beq op (nat_lit 0)))
      (fun cur stack deps acc => coreStepFar n geo cur stack deps acc w)
      vm)
    vm (Nat.beq w (nat_lit 0))

/-! ### Packed word stream (the layout of `N101213VM.Code`) -/

@[expose] public noncomputable def coreWord180 (n : Nat) (geo : Geo) (vm : VM) (w : Nat) : VM :=
  @Bool.rec (fun _ => VM)
    (let r1 := Nat.div w SH60
     coreStep n geo (coreStep n geo (coreStep n geo vm (Nat.mod w SH60)) (Nat.mod r1 SH60))
       (Nat.div r1 SH60))
    vm (Nat.beq w (nat_lit 0))

@[expose] public noncomputable def coreWord360 (n : Nat) (geo : Geo) (vm : VM) (w : Nat) : VM :=
  @Bool.rec (fun _ => VM)
    (coreWord180 n geo (coreWord180 n geo vm (Nat.mod w SH180)) (Nat.div w SH180))
    vm (Nat.beq w (nat_lit 0))

@[expose] public noncomputable def coreWord720 (n : Nat) (geo : Geo) (vm : VM) (w : Nat) : VM :=
  @Bool.rec (fun _ => VM)
    (coreWord360 n geo (coreWord360 n geo vm (Nat.mod w SH360)) (Nat.div w SH360))
    vm (Nat.beq w (nat_lit 0))

@[expose] public noncomputable def coreWord1440 (n : Nat) (geo : Geo) (vm : VM) (w : Nat) : VM :=
  @Bool.rec (fun _ => VM)
    (coreWord720 n geo (coreWord720 n geo vm (Nat.mod w SH720)) (Nat.div w SH720))
    vm (Nat.beq w (nat_lit 0))

@[expose] public noncomputable def coreWord2880 (n : Nat) (geo : Geo) (vm : VM) (w : Nat) : VM :=
  @Bool.rec (fun _ => VM)
    (coreWord1440 n geo (coreWord1440 n geo vm (Nat.mod w SH1440)) (Nat.div w SH1440))
    vm (Nat.beq w (nat_lit 0))

/-- Runs the words of `code` in order as a core body. -/
@[expose] public noncomputable def runCoreCode (n : Nat) (geo : Geo) (code : Code) (vm : VM) : VM :=
  @Code.rec (fun _ => VM → VM)
    (fun v => v)
    (fun w0 v => coreWord2880 n geo v w0)
    (fun w0 w1 w2 w3 v =>
      vmSeq (coreWord2880 n geo v w0) fun v1 =>
      vmSeq (coreWord2880 n geo v1 w1) fun v2 =>
      vmSeq (coreWord2880 n geo v2 w2) fun v3 => coreWord2880 n geo v3 w3)
    (fun w0 w1 w2 w3 w4 w5 w6 w7 v =>
      vmSeq (coreWord2880 n geo v w0) fun v1 =>
      vmSeq (coreWord2880 n geo v1 w1) fun v2 =>
      vmSeq (coreWord2880 n geo v2 w2) fun v3 =>
      vmSeq (coreWord2880 n geo v3 w3) fun v4 =>
      vmSeq (coreWord2880 n geo v4 w4) fun v5 =>
      vmSeq (coreWord2880 n geo v5 w5) fun v6 =>
      vmSeq (coreWord2880 n geo v6 w6) fun v7 => coreWord2880 n geo v7 w7)
    (fun _ _ iha ihb v => vmSeq (iha v) ihb)
    (fun _ _ _ _ iha ihb ihc ihd v =>
      vmSeq (iha v) fun v1 =>
      vmSeq (ihb v1) fun v2 =>
      vmSeq (ihc v2) ihd)
    code vm

/-! ### Cores -/

/-- A core: its cells (records of the pool, increasing) and its refutation body. -/
public structure Core where
  cells : List Cell
  code : Code

/-- All ten fields of two cell records are equal. -/
@[expose] public def cellEq (a b : Cell) : Bool :=
  match a, b with
  | ⟨abox, aidx, abit, arow, arev, aw, arb, a1, a2, a3⟩,
    ⟨bbox, bidx, bbit, brow, brev, bw, brb, b1, b2, b3⟩ =>
    band (box2Eq abox bbox) (band (Nat.beq aidx bidx) (band (Nat.beq abit bbit)
      (band (Nat.beq arow brow) (band (Nat.beq arev brev) (band (Nat.beq aw bw)
        (band (Nat.beq arb brb) (band (Nat.beq a1 b1) (band (Nat.beq a2 b2)
          (Nat.beq a3 b3)))))))))

/-- `cells` is a sublist of `pool`: walking the pool in order, a pool record whose `idx` is
the `idx` of the next cell must be equal to that cell in every field.  (With the pool indexed
`0, 1, …` this makes `cells` strictly increasing, with every cell a pool record.) -/
@[expose] public noncomputable def cellsIn (pool : List Cell) (cells : List Cell) : Bool :=
  @List.rec Cell (fun _ => List Cell → Bool)
    (fun cells => @List.rec Cell (fun _ => Bool) true (fun _ _ _ => false) cells)
    (fun u _ ih cells =>
      @List.rec Cell (fun _ => Bool) true
        (fun c cs _ =>
          match Nat.beq c.idx u.idx with
          | true => band (cellEq u c) (ih cs)
          | false => ih (c :: cs))
        cells)
    pool cells

/-- The core box: both anchors, then the boxes of `cells` at the slots `slot, slot + 1, …`. -/
@[expose] public noncomputable def placeCells (cells : List Cell) (slot : Nat) (st : State) :
    State :=
  @List.rec Cell (fun _ => Nat → State → State) (fun _ st => st)
    (fun c _ ih slot st => ih (Nat.add slot (nat_lit 1)) (setFast st slot c.box)) cells slot st

/-- The box of a core with the cells `cells` (ISA 4.10): `q + 2` points. -/
@[expose] public noncomputable def coreState (env : Env) (cells : List Cell) : State :=
  placeCells cells (nat_lit 2)
    ⟨⟨env.anchor0, env.anchor1, Box2.zero, Box2.zero⟩, Group4.zero, Group4.zero, Group4.zero⟩

/-- The cell-list requirements of ISA 4.10 / 6.5: `1 ≤ q ≤ k`, cells of the pool, increasing. -/
@[expose] public noncomputable def coreCellsOk (env : Env) (cells : List Cell) : Bool :=
  band (Nat.ble (nat_lit 1) (lenC cells))
    (band (Nat.ble (lenC cells) env.k) (cellsIn env.pool cells))

/-- The body of a core is accepted on its box (ISA 4.9 with the changes of 4.10). -/
@[expose] public noncomputable def coreBodyOk (env : Env) (core : Core) : Bool :=
  match core with
  | ⟨cells, code⟩ =>
    match env.geo with
    | ⟨n, U2, L⟩ =>
      let st := coreState env cells
      vmAccepted (runCoreCode n ⟨Nat.add (lenC cells) (nat_lit 2), U2, L⟩ code
        (VM.run st st [] []))

/-- **The core is refuted** (ISA 4.10). -/
@[expose] public noncomputable def coreOK (env : Env) (core : Core) : Bool :=
  band (coreCellsOk env core.cells) (coreBodyOk env core)

end

end N101213CoreVM
