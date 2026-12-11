import N12Final
import Lean

open Lean Elab Command

def projRoots2 : List String :=
  ["Erdos103", "N101213Core", "N12Cert", "N10Cert", "N13Cert", "N101213VM", "N12Replay",
   "N101213RootSound", "N101213Sound", "N12Final"]

/-- Non-memoised: `Lean.collectAxioms` on every theorem constant of every project module in the
environment of `N12Final`, plus the module list. -/
elab "#l3_sweep2" : command => do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mods := env.header.moduleNames.filter fun m => projRoots2.any (m.getRoot.toString == ·)
  logInfo m!"project modules imported by N12Final (transitively): {mods.size}"
  let mut perRoot : Std.HashMap String Nat := ({} : Std.HashMap String Nat)
  for m in mods do perRoot := perRoot.insert m.getRoot.toString ((perRoot.getD m.getRoot.toString (0 : Nat)) + 1)
  logInfo m!"per library: {perRoot.toList}"
  let mut nThm : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  let mut hist : Std.HashMap String Nat := ({} : Std.HashMap String Nat)
  let mut shardThms : Nat := 0
  for (c, ci) in env.constants.toList do
    let some midx := env.getModuleIdxFor? c | continue
    let m := env.header.moduleNames[midx.toNat]!
    unless projRoots2.any (m.getRoot.toString == ·) do continue
    match ci with
    | .thmInfo _ =>
      nThm := nThm + 1
      if m.getRoot.toString == "N12Replay" then shardThms := shardThms + 1
      let axs ← liftCoreM <| Lean.collectAxioms c
      let key := toString (axs.qsort (·.toString < ·.toString)).toList
      hist := hist.insert key ((hist.getD key (0 : Nat)) + 1)
      if axs.any (fun a => !allowed.contains a) then bad := bad.push (c, axs)
    | _ => pure ()
  logInfo m!"theorems swept with Lean.collectAxioms: {nThm} (of which in N12Replay: {shardThms})"
  logInfo m!"histogram: {hist.toList}"
  logInfo m!"theorems with an axiom outside [propext, Classical.choice, Quot.sound]: {bad.size} {bad.toList.take 20}"

#l3_sweep2
