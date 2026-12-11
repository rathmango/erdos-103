import L3Chal
open Lean
#eval show CoreM Unit from do
  for n in [`Nat, `Nat.zero, `Nat.succ, `Nat.add, `Nat.sub, `Nat.mul, `Nat.div, `Nat.mod, `Nat.gcd,
      `Nat.beq, `Nat.ble, `Nat.land, `Nat.lor, `Nat.xor, `Nat.shiftLeft, `Nat.shiftRight, `Nat.pow,
      `Nat.log2, `String, `String.mk, `String.ofList, `Char, `Char.ofNat, `List, `List.nil,
      `List.cons, `Bool, `Bool.true, `Bool.false, `Eq, `Eq.refl, `String.Internal.append] do
    IO.println s!"{n} {(← getEnv).contains n}"
