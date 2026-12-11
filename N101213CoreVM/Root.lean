module

public import N101213CoreVM.Table

/-!
# `N101213CoreVM.Root`: the core-table root layer (`root_sweep = 2`, ISA sections 6.5, 6.6)

The prefix search is the search of `N101213VM.Root` (ISA 6.1: count rule and irreparable
symmetry rule, evaluated arithmetically on the per-cell constants; frames are
`N101213VM.Frame`), without any narrowing.  The only addition is at a **reached child** `v`
of a prefix `P` (after both rules): `coreHit` tests the next word of the stream against the
mask `M` of `P ∪ {v}`.

* `closed`: the word is consumed, the subtree of `P ∪ {v}` is skipped (**close event**);
* `miss`: nothing is consumed; the search recurses, or at depth `k` emits the raw box
  (**leaf event**);
* `bad`: reject.

Layout (ISA 6.6): one **item** per event, `CSeg.close w` or `CSeg.leaf w deps code`.  For
each item the search continues to the next event with `w` as the only word it may consume
(`cadvance`); a `close` item needs a close event, a `leaf` item a leaf event whose raw box is
accepted by the item's chunk.  **Positions** are `16 · (packed prefix) + depth` of the last
event; `cresume` rebuilds the frames after a position.  A segment `(p, h, q, h', seg)` runs
from position `p` with hold `h` to position `q` with hold `h'` (`q = 0`: to exhaustion);
`CRootCovered` chains segments, `CoreProgramAccepted` adds that every core is refuted.

Invariants for the later soundness proof (the frame part is `N101213RootSound.Inv`):

* stack: `specs = (Pr, Tl) :: belowR g Pr` with `Tl` a suffix of the candidates of `Pr`; the
  `mask` of a `CFrame` is `Σ_{c ∈ Pr} 2^c` and is never used for a decision other than
  `coreMatch`;
* step: a pending valid path of length `k` through the stack stays pending, or is the
  emitted leaf, or runs through a closed prefix `v :: Pr` (then `coreClose` holds for a
  refuted core, so no admissible configuration has its free points in the cells of the path);
* `cresume env tm (pos of the event at Qr)` is the stack `belowR g Qr` the live search has
  right after the event at `Qr`, for close events (`|Qr| ≤ k`) as for leaves (`|Qr| = k`);
* the hold of ISA 6.6 is not needed for soundness.

No soundness statement is proved here.
-/

namespace N101213CoreVM

open N101213VM

public section

/-- A search frame of `N101213VM.Root` with the mask `Σ_{c ∈ P} 2^c` of its prefix. -/
public structure CFrame where
  mask : Nat
  f : Frame

/-- Result of a search continued to the next event. -/
public inductive CAdv where
  | fail : CAdv
  | exhausted : CAdv
  | leaf (stack : List CFrame) (st : State) (pos : Nat) : CAdv
  | closed (stack : List CFrame) (pos : Nat) : CAdv

/-- Result of one burst: as `CAdv`, or `more stack` when the burst ran out. -/
public inductive CBurst where
  | fail : CBurst
  | exhausted : CBurst
  | leaf (stack : List CFrame) (st : State) (pos : Nat) : CBurst
  | closed (stack : List CFrame) (pos : Nat) : CBurst
  | more (stack : List CFrame) : CBurst

/-- Runs the search of ISA 6.1 / 6.5 from `stack` for at most `burst` steps (candidate
evaluations and frame pops), stopping at the next event.  `bm = 32^(m-1)`, `tm = 2^m`, `pk`
is the next word of the stream (`0`: none).  At a reached child (`reach`): `m'` is its mask,
`code'` its reversed code, `pos` its position. -/
@[expose] public noncomputable def cadvanceBurst (bm tm : Nat) (tree : CoreTree) (pk burst : Nat)
    (stack : List CFrame) : CBurst :=
  @Nat.rec (fun _ => List CFrame → CBurst) (fun stack => CBurst.more stack)
    (fun _ ih stack =>
      @List.rec CFrame (fun _ => CBurst) CBurst.exhausted
        (fun cf rest _ =>
          @CFrame.rec (fun _ => CBurst) (fun mask f =>
            @Frame.rec (fun _ => CBurst) (fun tmp cnt x s =>
              @FS.rec (fun _ => CBurst) (fun need code i1 i2 i3 pc slot st =>
                @Bool.rec (fun _ => CBurst)
                  (ih rest)
                  (@List.rec Cell (fun _ => CBurst) CBurst.fail
                    (fun c tl _ =>
                      @Cell.rec (fun _ => CBurst) (fun box idx bitB row rowRev w rbit g1 g2 g3 =>
                        let x' := Nat.sub x bitB
                        let f' : CFrame := ⟨mask, ⟨tl, Nat.sub cnt (nat_lit 1), x', s⟩⟩
                        let next := ih (f' :: rest)
                        let lim := Nat.add code w
                        let c1 := Nat.add i1 g1
                        let c2 := Nat.add i2 g2
                        let c3 := Nat.add i3 g3
                        let symSkip : Bool :=
                          @Bool.rec (fun _ => Bool)
                            (@Bool.rec (fun _ => Bool) (Nat.ble lim c3) true (Nat.ble lim c2))
                            true (Nat.ble lim c1)
                        let m' := Nat.add mask (Nat.div tm w)
                        let code' := Nat.add code rbit
                        let pc' := Nat.add (Nat.mul pc (nat_lit 32)) idx
                        let pos := Nat.add (Nat.mul pc' (nat_lit 16)) (Nat.sub slot (nat_lit 1))
                        let hit := coreHit tree pk m' code'
                        @Bool.rec (fun _ => CBurst)
                          (let nc := Nat.mod (Nat.div (Nat.mul x' rowRev) bm) (nat_lit 32)
                           @Bool.rec (fun _ => CBurst) next
                             (@Bool.rec (fun _ => CBurst)
                               (@Hit.rec (fun _ => CBurst)
                                 (@FL.rec (fun _ => CBurst) (fun nl nx =>
                                   ih (⟨m', ⟨nl, nc, nx,
                                     ⟨Nat.sub need (nat_lit 1), code', c1, c2, c3, pc',
                                      Nat.add slot (nat_lit 1), setFast st slot box⟩⟩⟩ ::
                                     f' :: rest))
                                   (filterRow row tl))
                                 CBurst.fail
                                 (CBurst.closed (f' :: rest) pos)
                                 hit)
                               next symSkip)
                             (Nat.ble (Nat.sub need (nat_lit 1)) nc))
                          (@Bool.rec (fun _ => CBurst)
                            (@Hit.rec (fun _ => CBurst)
                              (CBurst.leaf (f' :: rest) (setFast st slot box) pos)
                              CBurst.fail
                              (CBurst.closed (f' :: rest) pos)
                              hit)
                            next symSkip)
                          (Nat.beq need (nat_lit 1))) c)
                    tmp)
                  (Nat.ble need cnt)) s) f) cf)
        stack)
    burst stack

/-- Runs the search from `stack` to the next event (`fuel` bounds the number of bursts of
`WALK_BURST` steps; see `N101213VM.WALK_BURST` for why bursts). -/
@[expose] public noncomputable def cadvance (bm tm : Nat) (tree : CoreTree) (pk fuel : Nat)
    (stack : List CFrame) : CAdv :=
  @Nat.rec (fun _ => List CFrame → CAdv) (fun _ => CAdv.fail)
    (fun _ ih stack =>
      @CBurst.rec (fun _ => CAdv) CAdv.fail CAdv.exhausted
        (fun stack' st pos => CAdv.leaf stack' st pos)
        (fun stack' pos => CAdv.closed stack' pos)
        (fun stack' => ih stack')
        (cadvanceBurst bm tm tree pk WALK_BURST stack))
    fuel stack

/-! ### Positions (ISA 6.6) -/

/-- Rebuilds the frames as they are right after the event whose packed prefix is `p` and
whose depth is `levels`: at each level the digit of `p` selects the cell, the frame keeps the
candidates after it.  `div = 32^(levels-1)`. -/
@[expose] public noncomputable def cresumeGo (tm levels div p : Nat) (cf : CFrame)
    (below : List CFrame) : Option (List CFrame) :=
  @Nat.rec (fun _ => Nat → CFrame → List CFrame → Option (List CFrame)) (fun _ _ _ => none)
    (fun n ih div cf below =>
      match cf with
      | ⟨mask, ⟨tmp, _, _, s⟩⟩ =>
        match findCell (Nat.mod (Nat.div p div) (nat_lit 32)) tmp with
        | none => none
        | some ⟨c, tl⟩ =>
          let f' : CFrame := ⟨mask, ⟨tl, lenC tl, sumX tl, s⟩⟩
          match Nat.beq n (nat_lit 0) with
          | true => some (f' :: below)
          | false =>
            match Nat.beq s.need (nat_lit 1) with
            | true => none
            | false =>
              match filterRow c.row tl with
              | ⟨nl, nx⟩ =>
                ih (Nat.div div (nat_lit 32))
                  ⟨Nat.add mask (Nat.div tm c.w), ⟨nl, lenC nl, nx,
                   ⟨Nat.sub s.need (nat_lit 1), Nat.add s.code c.rbit, Nat.add s.i1 c.g1,
                    Nat.add s.i2 c.g2, Nat.add s.i3 c.g3,
                    Nat.add (Nat.mul s.pc (nat_lit 32)) c.idx, Nat.add s.slot (nat_lit 1),
                    setFast s.st s.slot c.box⟩⟩⟩
                  (f' :: below))
    levels div cf below

/-- The search state after position `p = 16 · (packed prefix) + depth` (`0`: the start). -/
@[expose] public noncomputable def cresume (env : Env) (tm p : Nat) : Option (List CFrame) :=
  match Nat.beq p (nat_lit 0) with
  | true => some [⟨nat_lit 0, rootFrame env⟩]
  | false =>
    let d := Nat.mod p (nat_lit 16)
    cresumeGo tm d (pow32 (Nat.sub d (nat_lit 1))) (Nat.div p (nat_lit 16))
      ⟨nat_lit 0, rootFrame env⟩ []

/-! ### Items and segments (ISA 6.6) -/

/-- The items of consecutive events: `close w` consumes the word `w`; `leaf w deps code` is
an emitted root with peek word `w` and its chunk. -/
public inductive CSeg where
  | close (w : Nat) : CSeg
  | leaf (w : Nat) (deps : List Key) (code : Code) : CSeg
  | node (a b : CSeg) : CSeg

/-- State between items: the stack, the position of the last event and the hold. -/
public inductive CRS where
  | fail : CRS
  | pos (stack : List CFrame) (last hold : Nat) : CRS

/-- Rule 1 of ISA 6.6: `hold = 0` or `hold = w + 1`. -/
@[expose] public noncomputable def holdOk (hold w : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) (Nat.beq hold (Nat.add w (nat_lit 1))) true
    (Nat.beq hold (nat_lit 0))

/-- A `close w` item: the next event must be a close event (it consumed `w`). -/
@[expose] public noncomputable def runClose (bm tm : Nat) (tree : CoreTree) (w : Nat) (rs : CRS) :
    CRS :=
  @CRS.rec (fun _ => CRS) CRS.fail
    (fun stack _ hold =>
      @Bool.rec (fun _ => CRS) CRS.fail
        (@CAdv.rec (fun _ => CRS) CRS.fail CRS.fail (fun _ _ _ => CRS.fail)
          (fun stack' pos => CRS.pos stack' pos (nat_lit 0))
          (cadvance bm tm tree w WALK_FUEL stack))
        (holdOk hold w))
    rs

/-- A `leaf w deps code` item: the next event must be a leaf event, and the chunk must be
accepted on the emitted raw box. -/
@[expose] public noncomputable def runLeaf (env : Env) (geo : Geo) (bm tm : Nat) (tree : CoreTree)
    (w : Nat) (deps : List Key) (code : Code) (rs : CRS) : CRS :=
  @CRS.rec (fun _ => CRS) CRS.fail
    (fun stack _ hold =>
      @Bool.rec (fun _ => CRS) CRS.fail
        (@CAdv.rec (fun _ => CRS) CRS.fail CRS.fail
          (fun stack' st pos =>
            @Bool.rec (fun _ => CRS) CRS.fail (CRS.pos stack' pos (Nat.add w (nat_lit 1)))
              (vmAccepted (runCode env geo code (VM.run st st [] deps))))
          (fun _ _ => CRS.fail)
          (cadvance bm tm tree w WALK_FUEL stack))
        (holdOk hold w))
    rs

/-- Runs the items of `seg` in order. -/
@[expose] public noncomputable def runCSeg (env : Env) (geo : Geo) (bm tm : Nat) (tree : CoreTree)
    (seg : CSeg) (rs : CRS) : CRS :=
  @CSeg.rec (fun _ => CRS → CRS)
    (fun w rs => runClose bm tm tree w rs)
    (fun w deps code rs => runLeaf env geo bm tm tree w deps code rs)
    (fun _ _ iha ihb rs => ihb (iha rs))
    seg rs

/-- Stop test: `q = 0` demands `hold ≤ 1`, `h' = 0` and an exhausted search without a further
event (empty stream); otherwise the last event must be `q` and the hold `h'`. -/
@[expose] public noncomputable def csegDone (bm tm : Nat) (tree : CoreTree) (q h' : Nat)
    (rs : CRS) : Bool :=
  @CRS.rec (fun _ => Bool) false
    (fun stack last hold =>
      match Nat.beq q (nat_lit 0) with
      | true =>
        band (Nat.ble hold (nat_lit 1)) (band (Nat.beq h' (nat_lit 0))
          (@CAdv.rec (fun _ => Bool) false true (fun _ _ _ => false) (fun _ _ => false)
            (cadvance bm tm tree (nat_lit 0) WALK_FUEL stack)))
      | false => band (Nat.beq last q) (Nat.beq hold h'))
    rs

/-- The segment `(p, h, q, h', seg)` is accepted (ISA 6.6). -/
@[expose] public noncomputable def csegOK (env : Env) (tab : CoreTab) (p h q h' : Nat)
    (seg : CSeg) : Bool :=
  @Env.rec (fun _ => Bool)
    (fun geo _ _ _ _ _ _ bm _ =>
      @CoreTab.rec (fun _ => Bool)
        (fun tm tree =>
          @Option.rec (List CFrame) (fun _ => Bool) false
            (fun stack =>
              csegDone bm tm tree q h' (runCSeg env geo bm tm tree seg (CRS.pos stack p h)))
            (cresume env tm p))
        tab)
    env

/-- All dependency keys of the chunks of a segment, in item order. -/
@[expose] public noncomputable def csegDeps (seg : CSeg) : List Key :=
  @CSeg.rec (fun _ => List Key) (fun _ => []) (fun _ deps _ => deps)
    (fun _ _ da db => appendKeys da db) seg

/-- `CRootCovered env tab p h`: accepted segments chain from position `p` with hold `h` to
exhaustion, and every dependency key they delegate to is covered. -/
public inductive CRootCovered (env : Env) (tab : CoreTab) : Nat → Nat → Prop where
  | last (p h : Nat) (seg : CSeg) (h_ok : csegOK env tab p h (nat_lit 0) (nat_lit 0) seg = true)
      (h_deps : BoxListCovered (BoxCovered env) (csegDeps seg)) : CRootCovered env tab p h
  | seg (p h q h' : Nat) (seg : CSeg) (h_ok : csegOK env tab p h q h' seg = true)
      (h_deps : BoxListCovered (BoxCovered env) (csegDeps seg))
      (h_rest : CRootCovered env tab q h') : CRootCovered env tab p h

/-- **The whole program of a core-table size is accepted** (ISA 6.5 in the layout of 6.6):
every core of the table is refuted, and segments chain from the start to exhaustion with
every word consumed and every emitted root covered by an accepted chunk whose `DELEGATE`
dependencies are covered. -/
@[expose] public def CoreProgramAccepted (env : Env) (tab : CoreTab) : Prop :=
  TreeRefuted env tab.tree ∧ CRootCovered env tab (nat_lit 0) (nat_lit 0)

end

end N101213CoreVM
