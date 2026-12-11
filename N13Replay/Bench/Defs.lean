module

public import N101213CoreVM

/-!
# `N13Replay.Bench.Defs`: the core-table root layer without chunks (measurement only)

Not part of the default build of `N13Replay` (nothing imports `N13Replay.Bench.*`).

* `wsegOK env tab p h q h' seg`: `N101213CoreVM.csegOK` with the chunk test of a `leaf` item
  replaced by forcing the emitted raw box to a constructor: resume at `p`, run the items
  (`close w`: the next event is a close event; `leaf w _ _`: the next event is a leaf event),
  stop at `q` (ISA 6.6).  The segments of `N13Replay.Bench.Walk*` are the segments of the
  program with every chunk replaced by `Code.empty`, so the sum of these theorems is the whole
  root layer of `n = 13`: search, `CORE` words and resumes, no tree word.
* `hitsOK tree l`: `N101213CoreVM.coreHit` alone on a tree of `(word, mask, reversed code)`
  triples, each of which must close (the price of the test on a `CORE` word without search).
-/

namespace N13Replay.Bench

open N101213VM N101213CoreVM

public section

/-- A `leaf` item without its chunk: the next event must be a leaf event; its raw box is
forced to a constructor. -/
@[expose] public noncomputable def runLeafW (bm tm : Nat) (tree : CoreTree) (w : Nat) (rs : CRS) :
    CRS :=
  @CRS.rec (fun _ => CRS) CRS.fail
    (fun stack _ hold =>
      @Bool.rec (fun _ => CRS) CRS.fail
        (@CAdv.rec (fun _ => CRS) CRS.fail CRS.fail
          (fun stack' st pos =>
            @State.rec (fun _ => CRS) (fun _ _ _ _ => CRS.pos stack' pos (Nat.add w (nat_lit 1))) st)
          (fun _ _ => CRS.fail)
          (cadvance bm tm tree w WALK_FUEL stack))
        (holdOk hold w))
    rs

/-- Runs the items of `seg` in order, ignoring the chunks. -/
@[expose] public noncomputable def runWSeg (bm tm : Nat) (tree : CoreTree) (seg : CSeg) (rs : CRS) :
    CRS :=
  @CSeg.rec (fun _ => CRS → CRS)
    (fun w rs => runClose bm tm tree w rs)
    (fun w _ _ rs => runLeafW bm tm tree w rs)
    (fun _ _ iha ihb rs => ihb (iha rs))
    seg rs

/-- `csegOK` without chunks. -/
@[expose] public noncomputable def wsegOK (env : Env) (tab : CoreTab) (p h q h' : Nat) (seg : CSeg) :
    Bool :=
  @Env.rec (fun _ => Bool)
    (fun _ _ _ _ _ _ _ bm _ =>
      @CoreTab.rec (fun _ => Bool)
        (fun tm tree =>
          @Option.rec (List CFrame) (fun _ => Bool) false
            (fun stack => csegDone bm tm tree q h' (runWSeg bm tm tree seg (CRS.pos stack p h)))
            (cresume env tm p))
        tab)
    env

/-- A balanced tree of `(word, mask, reversed code)` triples. -/
public inductive Hits where
  | one (pk M mrev : Nat) : Hits
  | node (a b : Hits) : Hits

/-- Every triple closes under `coreHit` (left to right). -/
@[expose] public noncomputable def hitsOK (tree : CoreTree) (l : Hits) : Bool :=
  @Hits.rec (fun _ => Bool)
    (fun pk M mrev => @Hit.rec (fun _ => Bool) false false true (coreHit tree pk M mrev))
    (fun _ _ iha ihb => @Bool.rec (fun _ => Bool) false ihb iha)
    l

end

end N13Replay.Bench
