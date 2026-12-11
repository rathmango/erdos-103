module

public import N101213VM.VM

/-!
# `N101213VM.Root`: the root layer for `root_sweep = 0` (ISA section 6) and program acceptance

The prefix depth-first search of ISA 6.1 is run by the checker.  Sets of pool cells are never
bit masks (no `Nat.land`): the candidates of a frame are a `List Cell` in increasing order,
and the two pruning rules are arithmetic on per-cell constants.

* **count rule.** With `x = Σ_{u ∈ tmp} 32^u` and `rowRev(v) = Σ_{u ∈ compat(v)} 32^(m-1-u)`
  the digit `32^(m-1)` of `x · rowRev(v)` is `|tmp ∩ compat(v)|` (no carry: `m ≤ 31`).
* **irreparable symmetry rule.** With the reversed codes `code(A) = Σ_{c ∈ A} 2^(m-1-c)`,
  `M = P ∪ {v}` and `M_t = g_t(M)`: the rule of ISA 6.1 skips `v` iff the least element of
  `M △ M_t` exists, lies in `M_t` and is below `v`, i.e. iff `code(P) + 2^(m-v) ≤ code(M_t)`.

A **position** is the packed prefix of the last emitted leaf (`Σ c_t · 32^(k-t)`, never `0`
for a leaf); `0` is the start, and as a stop position it means "the search is exhausted".
A **segment** `(p, q, seg)` resumes after `p`, and for every leaf of `seg` advances the
search to the next root-layer leaf and runs that leaf's chunk on the leaf's raw cell box.
`ProgramAccepted env` chains segments from position `0` to exhaustion.

No soundness statement is proved here.
-/

namespace N101213VM

public section

/-- The part of a search frame that never changes: `need = k - d`, the reversed codes of the
prefix and of its three V4 images, the packed prefix, the slot of the next point and the box
with points `0 … 1 + d` placed. -/
public structure FS where
  need : Nat
  code : Nat
  i1 : Nat
  i2 : Nat
  i3 : Nat
  pc : Nat
  slot : Nat
  st : State

/-- A search frame: remaining candidates `tmp` (increasing), `cnt = |tmp|`,
`x = Σ_{u ∈ tmp} 32^u`. -/
public structure Frame where
  tmp : List Cell
  cnt : Nat
  x : Nat
  s : FS

public structure FL where
  l : List Cell
  x : Nat

/-- The cells of `l` whose digit in `row` is `1`, with their `Σ 32^u`. -/
@[expose] public noncomputable def filterRow (row : Nat) (l : List Cell) : FL :=
  @List.rec Cell (fun _ => FL) ⟨[], nat_lit 0⟩
    (fun u _ ih =>
      @Cell.rec (fun _ => FL) (fun _ _ bitB _ _ _ _ _ _ _ =>
        @Bool.rec (fun _ => FL) ih
          (@FL.rec (fun _ => FL) (fun l x => ⟨u :: l, Nat.add x bitB⟩) ih)
          (Nat.beq (Nat.mod (Nat.div row bitB) (nat_lit 2)) (nat_lit 1))) u) l

public inductive Adv where
  | fail : Adv
  | exhausted : Adv
  | leaf (stack : List Frame) (st : State) (pc : Nat) : Adv

/-- Result of one burst of the search: as `Adv`, or `more stack` when the burst ran out. -/
public inductive Burst where
  | fail : Burst
  | exhausted : Burst
  | leaf (stack : List Frame) (st : State) (pc : Nat) : Burst
  | more (stack : List Frame) : Burst

/-- Runs the search of ISA 6.1 from `stack` for at most `burst` steps (candidate evaluations
and frame pops), stopping at the next leaf (`bm = 32^(m-1)`). -/
@[expose] public noncomputable def advanceBurst (bm burst : Nat) (stack : List Frame) : Burst :=
  @Nat.rec (fun _ => List Frame → Burst) (fun stack => Burst.more stack)
    (fun _ ih stack =>
      @List.rec Frame (fun _ => Burst) Burst.exhausted
        (fun f rest _ =>
          @Frame.rec (fun _ => Burst) (fun tmp cnt x s =>
            @FS.rec (fun _ => Burst) (fun need code i1 i2 i3 pc slot st =>
              @Bool.rec (fun _ => Burst)
                (ih rest)
                (@List.rec Cell (fun _ => Burst) Burst.fail
                  (fun c tl _ =>
                    @Cell.rec (fun _ => Burst) (fun box idx bitB row rowRev w rbit g1 g2 g3 =>
                      let x' := Nat.sub x bitB
                      let f' : Frame := ⟨tl, Nat.sub cnt (nat_lit 1), x', s⟩
                      let next := ih (f' :: rest)
                      let lim := Nat.add code w
                      let c1 := Nat.add i1 g1
                      let c2 := Nat.add i2 g2
                      let c3 := Nat.add i3 g3
                      let symSkip : Bool :=
                        @Bool.rec (fun _ => Bool)
                          (@Bool.rec (fun _ => Bool) (Nat.ble lim c3) true (Nat.ble lim c2))
                          true (Nat.ble lim c1)
                      @Bool.rec (fun _ => Burst)
                        (let nc := Nat.mod (Nat.div (Nat.mul x' rowRev) bm) (nat_lit 32)
                         @Bool.rec (fun _ => Burst) next
                           (@Bool.rec (fun _ => Burst)
                             (@FL.rec (fun _ => Burst) (fun nl nx =>
                               ih (⟨nl, nc, nx,
                                 ⟨Nat.sub need (nat_lit 1), Nat.add code rbit, c1, c2, c3,
                                  Nat.add (Nat.mul pc (nat_lit 32)) idx,
                                  Nat.add slot (nat_lit 1), setFast st slot box⟩⟩ :: f' :: rest))
                               (filterRow row tl))
                             next symSkip)
                           (Nat.ble (Nat.sub need (nat_lit 1)) nc))
                        (@Bool.rec (fun _ => Burst)
                          (Burst.leaf (f' :: rest) (setFast st slot box)
                            (Nat.add (Nat.mul pc (nat_lit 32)) idx))
                          next symSkip)
                        (Nat.beq need (nat_lit 1))) c)
                  tmp)
                (Nat.ble need cnt)) s) f)
        stack)
    burst stack

/-- Steps per burst.  The kernel evaluates one burst as a single chain of reductions and
returns to the caller between bursts, which bounds its evaluation depth: the search can run
thousands of steps without reaching a leaf (3118 after the last leaf of `n = 12`). -/
@[expose] public def WALK_BURST : Nat := nat_lit 48

/-- Runs the search of ISA 6.1 from `stack` to the next leaf (`fuel` bounds the number of
bursts of `WALK_BURST` steps). -/
@[expose] public noncomputable def advance (bm fuel : Nat) (stack : List Frame) : Adv :=
  @Nat.rec (fun _ => List Frame → Adv) (fun _ => Adv.fail)
    (fun _ ih stack =>
      @Burst.rec (fun _ => Adv) Adv.fail Adv.exhausted
        (fun stack' st pc => Adv.leaf stack' st pc)
        (fun stack' => ih stack')
        (advanceBurst bm WALK_BURST stack))
    fuel stack

/-- Upper bound on the number of bursts of one whole search. -/
@[expose] public def WALK_FUEL : Nat := nat_lit 100000000

/-! ### Positions -/

public inductive RS where
  | fail : RS
  | pos (stack : List Frame) (last : Nat) : RS

public structure CellSplit where
  c : Cell
  tl : List Cell

/-- The cell of `l` with pool index `c` and the cells after it. -/
@[expose] public noncomputable def findCell (c : Nat) (l : List Cell) : Option CellSplit :=
  @List.rec Cell (fun _ => Option CellSplit) none
    (fun u tl ih => match Nat.beq u.idx c with | true => some ⟨u, tl⟩ | false => ih) l

@[expose] public noncomputable def sumX (l : List Cell) : Nat :=
  @List.rec Cell (fun _ => Nat) (nat_lit 0) (fun u _ ih => Nat.add u.bitB ih) l

@[expose] public noncomputable def lenC (l : List Cell) : Nat :=
  @List.rec Cell (fun _ => Nat) (nat_lit 0) (fun _ _ ih => Nat.add ih (nat_lit 1)) l

@[expose] public noncomputable def pow32 (e : Nat) : Nat :=
  @Nat.rec (fun _ => Nat) (nat_lit 1) (fun _ ih => Nat.mul ih (nat_lit 32)) e

/-- The frame of the empty prefix: the whole pool, both anchors placed. -/
@[expose] public noncomputable def rootFrame (env : Env) : Frame :=
  ⟨env.pool, lenC env.pool, sumX env.pool,
   ⟨env.k, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 2,
    ⟨⟨env.anchor0, env.anchor1, Box2.zero, Box2.zero⟩, Group4.zero, Group4.zero, Group4.zero⟩⟩⟩

/-- Rebuilds the frames as they are right after the leaf with packed prefix `p` was emitted:
at each level the digit of `p` selects the cell, the frame keeps the candidates after it.
`div = 32^(levels-1)`. -/
@[expose] public noncomputable def resumeGo (levels : Nat) (div p : Nat) (f : Frame)
    (below : List Frame) : RS :=
  @Nat.rec (fun _ => Nat → Frame → List Frame → RS) (fun _ _ _ => RS.fail)
    (fun _ ih div f below =>
      match f with
      | ⟨tmp, _, _, s⟩ =>
        match findCell (Nat.mod (Nat.div p div) (nat_lit 32)) tmp with
        | none => RS.fail
        | some ⟨c, tl⟩ =>
          let f' : Frame := ⟨tl, lenC tl, sumX tl, s⟩
          match Nat.beq s.need (nat_lit 1) with
          | true => RS.pos (f' :: below) p
          | false =>
            match filterRow c.row tl with
            | ⟨nl, nx⟩ =>
              ih (Nat.div div (nat_lit 32))
                ⟨nl, lenC nl, nx,
                 ⟨Nat.sub s.need (nat_lit 1), Nat.add s.code c.rbit, Nat.add s.i1 c.g1,
                  Nat.add s.i2 c.g2, Nat.add s.i3 c.g3,
                  Nat.add (Nat.mul s.pc (nat_lit 32)) c.idx, Nat.add s.slot (nat_lit 1),
                  setFast s.st s.slot c.box⟩⟩
                (f' :: below))
    levels div f below

/-- The search state after position `p` (`0` = nothing emitted yet). -/
@[expose] public noncomputable def resume (env : Env) (p : Nat) : RS :=
  match Nat.beq p (nat_lit 0) with
  | true => RS.pos [rootFrame env] (nat_lit 0)
  | false => resumeGo env.k (pow32 (Nat.sub env.k (nat_lit 1))) p (rootFrame env) []

/-! ### Segments -/

/-- The chunks of consecutive root-layer leaves. -/
public inductive Seg where
  | leaf (deps : List Key) (code : Code) : Seg
  | node (a b : Seg) : Seg

/-- For every leaf of `seg`: advance to the next root-layer leaf and accept its chunk there. -/
@[expose] public noncomputable def runSeg (env : Env) (geo : Geo) (bm : Nat) (seg : Seg)
    (rs : RS) : RS :=
  @Seg.rec (fun _ => RS → RS)
    (fun deps code rs =>
      @RS.rec (fun _ => RS) RS.fail
        (fun stack _ =>
          @Adv.rec (fun _ => RS) RS.fail RS.fail
            (fun stack' st pc =>
              @Bool.rec (fun _ => RS) RS.fail (RS.pos stack' pc)
                (vmAccepted (runCode env geo code (VM.run st st [] deps))))
            (advance bm WALK_FUEL stack))
        rs)
    (fun _ _ iha ihb rs => ihb (iha rs))
    seg rs

/-- Stop test: `q = 0` demands an exhausted search, otherwise the last leaf must be `q`. -/
@[expose] public noncomputable def segDone (bm q : Nat) (rs : RS) : Bool :=
  @RS.rec (fun _ => Bool) false
    (fun stack last =>
      match Nat.beq q (nat_lit 0) with
      | true =>
        @Adv.rec (fun _ => Bool) false true (fun _ _ _ => false) (advance bm WALK_FUEL stack)
      | false => Nat.beq last q)
    rs

/-- The segment `(p, q, seg)` is accepted. -/
@[expose] public noncomputable def segOK (env : Env) (p q : Nat) (seg : Seg) : Bool :=
  @Env.rec (fun _ => Bool)
    (fun geo _ _ _ _ _ _ bm _ => segDone bm q (runSeg env geo bm seg (resume env p))) env

@[expose] public noncomputable def appendKeys (a b : List Key) : List Key :=
  @List.rec Key (fun _ => List Key) b (fun x _ ih => x :: ih) a

/-- All dependency keys of a segment, in leaf order. -/
@[expose] public noncomputable def segDeps (seg : Seg) : List Key :=
  @Seg.rec (fun _ => List Key) (fun deps _ => deps) (fun _ _ da db => appendKeys da db) seg

/-- `RootCovered env p`: accepted segments chain from position `p` to exhaustion, and every
dependency key they delegate to is covered. -/
public inductive RootCovered (env : Env) : Nat → Prop where
  | last (p : Nat) (seg : Seg) (h_ok : segOK env p (nat_lit 0) seg = true)
      (h_deps : BoxListCovered (BoxCovered env) (segDeps seg)) : RootCovered env p
  | seg (p q : Nat) (seg : Seg) (h_ok : segOK env p q seg = true)
      (h_deps : BoxListCovered (BoxCovered env) (segDeps seg))
      (h_rest : RootCovered env q) : RootCovered env p

/-- The whole program (root layer and all chunks) of `env` is accepted. -/
@[expose] public def ProgramAccepted (env : Env) : Prop := RootCovered env (nat_lit 0)

/-! ### Search-only walks (measurements and differential checks) -/

/-- Folds `f` over the 60-bit words of a 2880-bit literal, lowest first (`0` halves skipped). -/
@[expose] public noncomputable def foldWord180 {α : Type} (f : α → Nat → α) (a : α) (w : Nat) : α :=
  @Bool.rec (fun _ => α)
    (let r1 := Nat.div w SH60
     f (f (f a (Nat.mod w SH60)) (Nat.mod r1 SH60)) (Nat.div r1 SH60))
    a (Nat.beq w (nat_lit 0))

@[expose] public noncomputable def foldWord360 {α : Type} (f : α → Nat → α) (a : α) (w : Nat) : α :=
  @Bool.rec (fun _ => α)
    (foldWord180 f (foldWord180 f a (Nat.mod w SH180)) (Nat.div w SH180)) a (Nat.beq w (nat_lit 0))

@[expose] public noncomputable def foldWord720 {α : Type} (f : α → Nat → α) (a : α) (w : Nat) : α :=
  @Bool.rec (fun _ => α)
    (foldWord360 f (foldWord360 f a (Nat.mod w SH360)) (Nat.div w SH360)) a (Nat.beq w (nat_lit 0))

@[expose] public noncomputable def foldWord1440 {α : Type} (f : α → Nat → α) (a : α) (w : Nat) : α :=
  @Bool.rec (fun _ => α)
    (foldWord720 f (foldWord720 f a (Nat.mod w SH720)) (Nat.div w SH720)) a (Nat.beq w (nat_lit 0))

@[expose] public noncomputable def foldWord2880 {α : Type} (f : α → Nat → α) (a : α) (w : Nat) : α :=
  @Bool.rec (fun _ => α)
    (foldWord1440 f (foldWord1440 f a (Nat.mod w SH1440)) (Nat.div w SH1440)) a
    (Nat.beq w (nat_lit 0))

@[expose] public noncomputable def foldCode {α : Type} (f : α → Nat → α) (code : Code) (a : α) : α :=
  @Code.rec (fun _ => α → α)
    (fun a => a)
    (fun w0 a => foldWord2880 f a w0)
    (fun w0 w1 w2 w3 a =>
      foldWord2880 f (foldWord2880 f (foldWord2880 f (foldWord2880 f a w0) w1) w2) w3)
    (fun w0 w1 w2 w3 w4 w5 w6 w7 a =>
      foldWord2880 f (foldWord2880 f (foldWord2880 f (foldWord2880 f
        (foldWord2880 f (foldWord2880 f (foldWord2880 f (foldWord2880 f a w0) w1) w2) w3)
        w4) w5) w6) w7)
    (fun _ _ iha ihb a => ihb (iha a))
    (fun _ _ _ _ iha ihb ihc ihd a => ihd (ihc (ihb (iha a))))
    code a

/-- Advances to the next leaf, forces its box, and requires its packed prefix to be `w`
(`w = 0` is padding). -/
@[expose] public noncomputable def walkStep (bm : Nat) (rs : RS) (w : Nat) : RS :=
  @Bool.rec (fun _ => RS)
    (@RS.rec (fun _ => RS) RS.fail
      (fun stack _ =>
        @Adv.rec (fun _ => RS) RS.fail RS.fail
          (fun stack' st pc =>
            @State.rec (fun _ => RS) (fun _ _ _ _ =>
              @Bool.rec (fun _ => RS) RS.fail (RS.pos stack' pc) (Nat.beq pc w)) st)
          (advance bm WALK_FUEL stack))
      rs)
    rs (Nat.beq w (nat_lit 0))

/-- Search only: the leaves after `p` are exactly the packed prefixes listed in `codes`, the
last one is `q` (or the search is exhausted when `q = 0`). -/
@[expose] public noncomputable def walkOK (env : Env) (p q : Nat) (codes : Code) : Bool :=
  segDone env.bm q (foldCode (walkStep env.bm) codes (resume env p))

end

end N101213VM
