import N13Cert
import Lean
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut thms := 0
  let mut defs := 0
  let mut other := 0
  let mut sets : Std.HashMap String Nat := {}
  let mut bad : Array String := #[]
  let mut names : Array String := #[]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for (nm, ci) in env.constants.toList do
    match env.getModuleIdxFor? nm with
    | none => pure ()
    | some idx =>
      let mod := env.header.moduleNames[idx.toNat]!
      if (`N13Cert).isPrefixOf mod then
        if ci.isUnsafe then bad := bad.push s!"UNSAFE {nm}"
        if ci.isPartial then bad := bad.push s!"PARTIAL {nm}"
        match ci with
        | .axiomInfo _ => bad := bad.push s!"AXIOM DECL {nm}"
        | .opaqueInfo _ => bad := bad.push s!"OPAQUE {nm}"
        | _ => pure ()
        let axs ← liftCoreM <| collectAxioms nm
        let key := toString (axs.qsort (fun a b => a.toString < b.toString)).toList
        if ci matches .thmInfo _ then
          thms := thms + 1
          sets := sets.insert key ((sets.getD key 0) + 1)
          names := names.push s!"{nm} : {key}"
        else if ci matches .defnInfo _ then defs := defs + 1 else other := other + 1
        for a in axs do
          if !(allowed.contains a) then bad := bad.push s!"NONSTD AXIOM {a} in {nm}"
  logInfo m!"theorems in N13Cert modules: {thms}; defs: {defs}; other consts: {other}"
  for (k, v) in sets.toList do
    logInfo m!"axiom set {k}: {v} theorems"
  logInfo m!"violations: {bad}"
  let sorted := names.qsort (· < ·)
  logInfo m!"{String.intercalate "\n" sorted.toList}"
