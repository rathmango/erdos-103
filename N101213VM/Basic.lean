module

/-!
# `N101213VM.Basic`: literals, boxes and the 16-slot point tree

Replay VM for Erdős Problem #103 at `n = 10, 12, 13` (`gen_n10_12_13/ISA.md`, sections 3–6).
Everything is a natural number; the only arithmetic primitives are `Nat.add`, `Nat.sub`
(truncated), `Nat.mul`, `Nat.div`, `Nat.mod`, `Nat.beq`, `Nat.ble`.  Hot paths dispatch with
recursors (`@Bool.rec`, `@Box2.rec`, ...), never with `match`.
-/

namespace N101213VM

public section

/-- Multi-line hexadecimal literal: expands to one raw `nat_lit` before elaboration. -/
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

/-! ### Powers of two used for field extraction -/

@[expose] public def SH22 : Nat := nat_lit 4194304
@[expose] public def CONE_OFF : Nat := nat_lit 2097152
@[expose] public def SH32 : Nat := nat_lit 4294967296
@[expose] public def SH60 : Nat := nat_lit 1152921504606846976
@[expose] public def SH64 : Nat := nat_lit 18446744073709551616
@[expose] public def SH96 : Nat := nat_lit 79228162514264337593543950336
@[expose] public def SH128 : Nat := nat_lit 340282366920938463463374607431768211456
@[expose] public def SH180 : Nat :=
  nat_lit 0x1000000000000000000000000000000000000000000000
@[expose] public def SH256 : Nat :=
  nat_lit 0x10000000000000000000000000000000000000000000000000000000000000000
@[expose] public def SH384 : Nat := hex_pack![
  "1000000000000000000000000000000000000000000000000",
  "000000000000000000000000000000000000000000000000"]
@[expose] public def SH360 : Nat := hex_pack![
  "1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"]
@[expose] public def SH720 : Nat := hex_pack![
  "1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000",
  "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"]
@[expose] public def SH1440 : Nat := hex_pack![
  "1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000",
  "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000",
  "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000",
  "000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000"]

/-! ### Small Boolean / Nat helpers (cold paths) -/

@[expose] public def band (a b : Bool) : Bool :=
  match a with | true => b | false => false

@[expose] public def nlt (a b : Nat) : Bool :=
  match Nat.ble b a with | true => false | false => true

@[expose] public def nmax (a b : Nat) : Nat :=
  match Nat.ble a b with | true => b | false => a

/-- `gap(a,b,c,d) = max(a ∸ d, c ∸ b)`: least `|p - q|` for `p ∈ [a,b]`, `q ∈ [c,d]`. -/
@[expose] public def natGap (a b c d : Nat) : Nat :=
  nmax (Nat.sub a d) (Nat.sub c b)

/-- `reach(a,b,c,d) = max(b ∸ c, d ∸ a)`: greatest `|p - q|` for `p ∈ [a,b]`, `q ∈ [c,d]`. -/
@[expose] public def natReach (a b c d : Nat) : Nat :=
  nmax (Nat.sub b c) (Nat.sub d a)

/-- Recursor form of `natGap` (hot path). -/
@[expose] public noncomputable def gapFast (a b c d : Nat) : Nat :=
  let d1 := Nat.sub a d
  let d2 := Nat.sub c b
  @Bool.rec (fun _ => Nat) d1 d2 (Nat.ble d1 d2)

/-- Recursor form of `natReach` (hot path). -/
@[expose] public noncomputable def reachFast (a b c d : Nat) : Nat :=
  let d1 := Nat.sub b c
  let d2 := Nat.sub d a
  @Bool.rec (fun _ => Nat) d1 d2 (Nat.ble d1 d2)

/-! ### Boxes and the 16-slot point tree

A point box is four shifted naturals.  A `State` holds 16 slots (4 groups of 4); slots
`0 … n-1` are the points of the configuration, slots `≥ n` stay `⟨0,0,0,0⟩` forever (every
index read from a word is checked against `n`).  The same tree shape is reused for the
Farkas coefficient accumulator (`x0 = x⁺`, `x1 = x⁻`, `y0 = y⁺`, `y1 = y⁻`). -/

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

public structure State where
  g0 : Group4
  g1 : Group4
  g2 : Group4
  g3 : Group4

@[expose] public def Box2.zero : Box2 := ⟨nat_lit 0, nat_lit 0, nat_lit 0, nat_lit 0⟩
@[expose] public def Group4.zero : Group4 := ⟨.zero, .zero, .zero, .zero⟩
@[expose] public def State.zero : State := ⟨.zero, .zero, .zero, .zero⟩

@[expose] public def box2Eq (a b : Box2) : Bool :=
  match a, b with
  | ⟨ax0, ax1, ay0, ay1⟩, ⟨bx0, bx1, by0, by1⟩ =>
    band (Nat.beq ax0 bx0)
      (band (Nat.beq ax1 bx1) (band (Nat.beq ay0 by0) (Nat.beq ay1 by1)))

@[expose] public def group4Eq (a b : Group4) : Bool :=
  match a, b with
  | ⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩ =>
    band (box2Eq a0 b0) (band (box2Eq a1 b1) (band (box2Eq a2 b2) (box2Eq a3 b3)))

/-- All `64` naturals equal. -/
@[expose] public def stateEq (a b : State) : Bool :=
  match a, b with
  | ⟨a0, a1, a2, a3⟩, ⟨b0, b1, b2, b3⟩ =>
    band (group4Eq a0 b0) (band (group4Eq a1 b1) (band (group4Eq a2 b2) (group4Eq a3 b3)))

/-- Slot `i` of the tree (`i ≥ 15` reads slot 15). -/
@[expose] public noncomputable def getFast (s : State) (i : Nat) : Box2 :=
  @State.rec (fun _ => Box2) (fun g0 g1 g2 g3 =>
    @Bool.rec (fun _ => Box2)
      (@Bool.rec (fun _ => Box2)
        (@Group4.rec (fun _ => Box2) (fun b12 b13 b14 b15 =>
          @Bool.rec (fun _ => Box2)
            (@Bool.rec (fun _ => Box2) b15 b14 (Nat.beq i (nat_lit 14)))
            (@Bool.rec (fun _ => Box2) b13 b12 (Nat.beq i (nat_lit 12)))
            (Nat.ble i (nat_lit 13))) g3)
        (@Group4.rec (fun _ => Box2) (fun b8 b9 b10 b11 =>
          @Bool.rec (fun _ => Box2)
            (@Bool.rec (fun _ => Box2) b11 b10 (Nat.beq i (nat_lit 10)))
            (@Bool.rec (fun _ => Box2) b9 b8 (Nat.beq i (nat_lit 8)))
            (Nat.ble i (nat_lit 9))) g2)
        (Nat.ble i (nat_lit 11)))
      (@Bool.rec (fun _ => Box2)
        (@Group4.rec (fun _ => Box2) (fun b4 b5 b6 b7 =>
          @Bool.rec (fun _ => Box2)
            (@Bool.rec (fun _ => Box2) b7 b6 (Nat.beq i (nat_lit 6)))
            (@Bool.rec (fun _ => Box2) b5 b4 (Nat.beq i (nat_lit 4)))
            (Nat.ble i (nat_lit 5))) g1)
        (@Group4.rec (fun _ => Box2) (fun b0 b1 b2 b3 =>
          @Bool.rec (fun _ => Box2)
            (@Bool.rec (fun _ => Box2) b3 b2 (Nat.beq i (nat_lit 2)))
            (@Bool.rec (fun _ => Box2) b1 b0 (Nat.beq i (nat_lit 0)))
            (Nat.ble i (nat_lit 1))) g0)
        (Nat.ble i (nat_lit 3)))
      (Nat.ble i (nat_lit 7))) s

/-- Replace slot `i` of the tree (`i ≥ 15` writes slot 15). -/
@[expose] public noncomputable def setFast (s : State) (i : Nat) (b : Box2) : State :=
  @State.rec (fun _ => State) (fun g0 g1 g2 g3 =>
    @Bool.rec (fun _ => State)
      (@Bool.rec (fun _ => State)
        (@Group4.rec (fun _ => State) (fun b12 b13 b14 b15 =>
          @Bool.rec (fun _ => State)
            (@Bool.rec (fun _ => State)
              ⟨g0, g1, g2, ⟨b12, b13, b14, b⟩⟩
              ⟨g0, g1, g2, ⟨b12, b13, b, b15⟩⟩
              (Nat.beq i (nat_lit 14)))
            (@Bool.rec (fun _ => State)
              ⟨g0, g1, g2, ⟨b12, b, b14, b15⟩⟩
              ⟨g0, g1, g2, ⟨b, b13, b14, b15⟩⟩
              (Nat.beq i (nat_lit 12)))
            (Nat.ble i (nat_lit 13))) g3)
        (@Group4.rec (fun _ => State) (fun b8 b9 b10 b11 =>
          @Bool.rec (fun _ => State)
            (@Bool.rec (fun _ => State)
              ⟨g0, g1, ⟨b8, b9, b10, b⟩, g3⟩
              ⟨g0, g1, ⟨b8, b9, b, b11⟩, g3⟩
              (Nat.beq i (nat_lit 10)))
            (@Bool.rec (fun _ => State)
              ⟨g0, g1, ⟨b8, b, b10, b11⟩, g3⟩
              ⟨g0, g1, ⟨b, b9, b10, b11⟩, g3⟩
              (Nat.beq i (nat_lit 8)))
            (Nat.ble i (nat_lit 9))) g2)
        (Nat.ble i (nat_lit 11)))
      (@Bool.rec (fun _ => State)
        (@Group4.rec (fun _ => State) (fun b4 b5 b6 b7 =>
          @Bool.rec (fun _ => State)
            (@Bool.rec (fun _ => State)
              ⟨g0, ⟨b4, b5, b6, b⟩, g2, g3⟩
              ⟨g0, ⟨b4, b5, b, b7⟩, g2, g3⟩
              (Nat.beq i (nat_lit 6)))
            (@Bool.rec (fun _ => State)
              ⟨g0, ⟨b4, b, b6, b7⟩, g2, g3⟩
              ⟨g0, ⟨b, b5, b6, b7⟩, g2, g3⟩
              (Nat.beq i (nat_lit 4)))
            (Nat.ble i (nat_lit 5))) g1)
        (@Group4.rec (fun _ => State) (fun b0 b1 b2 b3 =>
          @Bool.rec (fun _ => State)
            (@Bool.rec (fun _ => State)
              ⟨⟨b0, b1, b2, b⟩, g1, g2, g3⟩
              ⟨⟨b0, b1, b, b3⟩, g1, g2, g3⟩
              (Nat.beq i (nat_lit 2)))
            (@Bool.rec (fun _ => State)
              ⟨⟨b0, b, b2, b3⟩, g1, g2, g3⟩
              ⟨⟨b, b1, b2, b3⟩, g1, g2, g3⟩
              (Nat.beq i (nat_lit 0)))
            (Nat.ble i (nat_lit 1))) g0)
        (Nat.ble i (nat_lit 3)))
      (Nat.ble i (nat_lit 7))) s

/-! ### Packed root keys

A key is the box of the free points `2 … n-1`, `128` bits per point (four `32`-bit shifted
coordinates, `x0` lowest).  `k0` holds points 2–3, `k1` points 4–7, `k2` points 8–11, `k3`
points 12–15 (absent points are `0`). -/

public structure Key where
  k0 : Nat
  k1 : Nat
  k2 : Nat
  k3 : Nat

@[expose] public def unpackBox (w : Nat) : Box2 :=
  ⟨Nat.mod w SH32, Nat.mod (Nat.div w SH32) SH32, Nat.mod (Nat.div w SH64) SH32,
   Nat.div w SH96⟩

@[expose] public def unpackGroup (w : Nat) : Group4 :=
  ⟨unpackBox (Nat.mod w SH128), unpackBox (Nat.mod (Nat.div w SH128) SH128),
   unpackBox (Nat.mod (Nat.div w SH256) SH128), unpackBox (Nat.div w SH384)⟩

/-- `unpack(key)` of ISA 4.1: the two anchors `a0`, `a1` followed by the free points. -/
@[expose] public def unpackKey (a0 a1 : Box2) (key : Key) : State :=
  match key with
  | ⟨k0, k1, k2, k3⟩ =>
    ⟨⟨a0, a1, unpackBox (Nat.mod k0 SH128), unpackBox (Nat.div k0 SH128)⟩,
     unpackGroup k1, unpackGroup k2, unpackGroup k3⟩

end

end N101213VM
