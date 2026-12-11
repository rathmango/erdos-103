import N13Final
open Lean Elab Command

set_option pp.fullNames true in
#check @N13Final.n13_main
set_option pp.fullNames true in
#check @N13Final.n13_main_existsUnique
set_option pp.fullNames true in
#check @N13Final.n13_main_seal
#print axioms N13Final.n13_main
#print axioms N13Final.n13_main_existsUnique
#print axioms N13Final.n13_main_seal
#print axioms N13Replay.n13_program_accepted

def projRoots : List Name := [`Erdos103, `N101213Core, `N12Cert, `N10Cert, `N13Cert, `N101213VM,
  `N101213RootSound, `N101213Sound, `N13Bridge, `N101213CoreVM, `N13Replay, `N101213CoreSound,
  `N101213CoreRootSound, `N13Final]

run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut projIdx : Std.HashSet Nat := {}
  let mut nmods := 0
  for i in [0:mods.size] do
    let m := mods[i]!
    if projRoots.any (fun r => r == m || r.isPrefixOf m) then
      projIdx := projIdx.insert i
      nmods := nmods + 1
  let mut nthm := 0
  let mut nconst := 0
  let mut bad : Array (Name × Array Name) := #[]
  let mut union : Std.HashSet Name := {}
  let mut axiomsDecl : Array Name := #[]
  let mut opaques : Array Name := #[]
  let mut unsafes : Array Name := #[]
  let mut partials : Array Name := #[]
  for (n, ci) in env.constants.toList do
    match env.getModuleIdxFor? n with
    | some idx =>
      if projIdx.contains idx.toNat then
        nconst := nconst + 1
        match ci with
        | .axiomInfo _ => axiomsDecl := axiomsDecl.push n
        | .opaqueInfo _ => opaques := opaques.push n
        | _ => pure ()
        if ci.isUnsafe then unsafes := unsafes.push n
        if ci.isPartial then partials := partials.push n
        if ci matches .thmInfo _ then
          nthm := nthm + 1
        let axs ← Lean.collectAxioms n
        for a in axs do union := union.insert a
        if axs.any (fun a => a != ``propext && a != ``Classical.choice && a != ``Quot.sound) then
          bad := bad.push (n, axs)
    | none => pure ()
  logInfo m!"project modules: {nmods}, constants: {nconst}, theorems: {nthm}"
  logInfo m!"axiom union: {union.toList}"
  logInfo m!"constants with other axioms: {bad.size} {bad.toList.take 10}"
  logInfo m!"axiom decls: {axiomsDecl}, opaque decls: {opaques.size} {opaques.toList.take 10}, unsafe: {unsafes.size} {unsafes.toList.take 5}, partial: {partials.size}"
