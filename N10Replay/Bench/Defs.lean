module

public import N101213VM

/-!
# `N10Replay.Bench.Defs`: search-only walks (measurement and differential check)

Not part of the default build of `N10Replay` (nothing imports `N10Replay.Bench.*`).

* `walkN env p q ls`: resume the prefix search after position `p`, advance to the next leaf
  `Σ_{l ∈ ls} 2^l` times (forcing each leaf box to a constructor), and stop exactly at position
  `q` (`q = 0`: the search is exhausted).  This is the root layer without any chunk.
* `walkFp env p q ls a b`: the same walk, folding every leaf box (all 16 slots, both anchors
  included) into the fingerprint `acc ↦ (acc * FP_M + stateKey box) mod FP_P`, from `a` to `b`.
  `gen_n10_12_13/emit_lean.py bench` computes the expected values from the root list written
  by the independent emulator (`roots.bin`), so an accepted chain of `walkFp` theorems says
  that the Lean search visits the emulator's leaf boxes, in the emulator's order.
-/

namespace N10Replay.Bench

open N101213VM

public section

@[expose] public def SH512 : Nat := hex_pack![
  "1000000000000000000000000000000000000000000000000000000000000000",
  "0000000000000000000000000000000000000000000000000000000000000000",
  "0"]

/-- `2^255 - 19`. -/
@[expose] public def FP_P : Nat :=
  nat_lit 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffed

/-- `2^64 + 13`. -/
@[expose] public def FP_M : Nat := nat_lit 0x1000000000000000d

@[expose] public noncomputable def boxKey (b : Box2) : Nat :=
  @Box2.rec (fun _ => Nat) (fun x0 x1 y0 y1 =>
    Nat.add x0 (Nat.mul SH32 (Nat.add x1 (Nat.mul SH32 (Nat.add y0 (Nat.mul SH32 y1)))))) b

@[expose] public noncomputable def groupKey (g : Group4) : Nat :=
  @Group4.rec (fun _ => Nat) (fun b0 b1 b2 b3 =>
    Nat.add (boxKey b0) (Nat.mul SH128 (Nat.add (boxKey b1) (Nat.mul SH128
      (Nat.add (boxKey b2) (Nat.mul SH128 (boxKey b3))))))) g

/-- `Σ_slot pack(box_slot) · 2^(128·slot)` with `pack ⟨x0, x1, y0, y1⟩ = Σ coordinate · 2^(32·t)`. -/
@[expose] public noncomputable def stateKey (st : State) : Nat :=
  @State.rec (fun _ => Nat) (fun g0 g1 g2 g3 =>
    Nat.add (groupKey g0) (Nat.mul SH512 (Nat.add (groupKey g1) (Nat.mul SH512
      (Nat.add (groupKey g2) (Nat.mul SH512 (groupKey g3))))))) st

/-- `f` applied `2^levels` times.  `seq v g` must force `v` to a constructor and then run `g`
on it: the kernel's evaluation depth is then `O(levels)`. -/
@[expose] public noncomputable def iterPow {α : Type} (seq : α → (α → α) → α) (levels : Nat)
    (f : α → α) (x : α) : α :=
  @Nat.rec (fun _ => α → α) f (fun _ ih x => seq (ih x) ih) levels x

/-- `f` applied `Σ_{l ∈ ls} 2^l` times. -/
@[expose] public noncomputable def iterList {α : Type} (seq : α → (α → α) → α) (ls : List Nat)
    (f : α → α) (x : α) : α :=
  @List.rec Nat (fun _ => α → α) (fun x => x) (fun l _ ih x => seq (iterPow seq l f x) ih) ls x

@[expose] public noncomputable def rsSeq (v : RS) (g : RS → RS) : RS :=
  @RS.rec (fun _ => RS) RS.fail (fun stack last => g (RS.pos stack last)) v

/-- Advances to the next leaf and forces its box to a constructor. -/
@[expose] public noncomputable def walkStepN (bm : Nat) (rs : RS) : RS :=
  @RS.rec (fun _ => RS) RS.fail
    (fun stack _ =>
      @Adv.rec (fun _ => RS) RS.fail RS.fail
        (fun stack' st pc => @State.rec (fun _ => RS) (fun _ _ _ _ => RS.pos stack' pc) st)
        (advance bm WALK_FUEL stack))
    rs

/-- Search only: exactly `Σ_{l ∈ ls} 2^l` leaves follow `p`, the last one is `q` (`q = 0`: the
search is exhausted after them). -/
@[expose] public noncomputable def walkN (env : Env) (p q : Nat) (ls : List Nat) : Bool :=
  segDone env.bm q (iterList rsSeq ls (walkStepN env.bm) (resume env p))

public inductive WS where
  | fail : WS
  | pos (stack : List Frame) (last acc : Nat) : WS

@[expose] public noncomputable def wsSeq (v : WS) (g : WS → WS) : WS :=
  @WS.rec (fun _ => WS) WS.fail (fun stack last acc => g (WS.pos stack last acc)) v

/-- Advances to the next leaf and folds its box into the fingerprint (the `Nat.rec` forces the
new accumulator to a literal). -/
@[expose] public noncomputable def walkStepFp (bm : Nat) (ws : WS) : WS :=
  @WS.rec (fun _ => WS) WS.fail
    (fun stack _ acc =>
      @Adv.rec (fun _ => WS) WS.fail WS.fail
        (fun stack' st pc =>
          @Nat.rec (fun _ => WS) (WS.pos stack' pc (nat_lit 0))
            (fun m _ => WS.pos stack' pc (Nat.succ m))
            (Nat.mod (Nat.add (Nat.mul acc FP_M) (stateKey st)) FP_P))
        (advance bm WALK_FUEL stack))
    ws

/-- Search with the leaf-box fingerprint, from accumulator `a` to accumulator `b`. -/
@[expose] public noncomputable def walkFp (env : Env) (p q : Nat) (ls : List Nat) (a b : Nat) :
    Bool :=
  @WS.rec (fun _ => Bool) false
    (fun stack last acc => band (Nat.beq acc b) (segDone env.bm q (RS.pos stack last)))
    (iterList wsSeq ls (walkStepFp env.bm)
      (@RS.rec (fun _ => WS) WS.fail (fun stack last => WS.pos stack last a) (resume env p)))

end

end N10Replay.Bench
