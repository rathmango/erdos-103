import N10Final

open Lean Elab Command Meta

set_option pp.fullNames true in
#check @N10Final.n10_main
set_option pp.fullNames true in
#check @N10Final.n10_main_existsUnique
set_option pp.fullNames true in
#check @N10Final.n10_main_seal
set_option pp.fullNames true in
#print N10Cert.P10
set_option pp.fullNames true in
#print N10Cert.zSealLo
set_option pp.fullNames true in
#print N10Cert.zSealHi
set_option pp.fullNames true in
#print Erdos103.minDiam
set_option pp.fullNames true in
#print Erdos103.h

#print axioms N10Final.n10_main
#print axioms N10Final.n10_main_existsUnique
#print axioms N10Final.n10_main_seal
#print axioms N10Replay.n10_program_accepted
#print axioms N101213Sound.cover10_of_accepted

/-- Environment-wide sweep: every constant of a project module imported here. -/
def projPrefixes : List String :=
  ["Erdos103", "N101213Core", "N10Cert", "N12Cert", "N13Cert", "N101213VM", "N10Replay",
   "N101213RootSound", "N101213Sound", "N10Final"]

/-- Memoized axiom closure over type and value (opaque values included). -/
def axiomClosure (env : Environment) (roots : Array Name) : Std.HashMap Name (Array Name) := Id.run do
  let mut memo : Std.HashMap Name (Array Name) := {}
  let mut expanded : Std.HashSet Name := {}
  for r in roots do
    let mut stack : Array (Name × Bool) := #[(r, false)]
    while stack.size > 0 do
      let (n, done) := stack.back!
      stack := stack.pop
      if memo.contains n then continue
      if !done && expanded.contains n then continue
      if !done then expanded := expanded.insert n
      match env.find? n with
      | none => memo := memo.insert n #[n.appendAfter "?MISSING"]
      | some ci =>
        let deps := ci.type.getUsedConstants ++
          ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[])
        if done then
          let mut acc : Array Name := if ci matches .axiomInfo _ then #[n] else #[]
          for d in deps do
            for a in memo.getD d #[] do
              unless acc.contains a do acc := acc.push a
          memo := memo.insert n acc
        else
          stack := stack.push (n, true)
          for d in deps do
            unless memo.contains d do stack := stack.push (d, false)
  return memo

#eval show CommandElabM Unit from do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut roots : Array Name := #[]
  let mut nThm : Nat := 0
  let mut axiomDecls : Array Name := #[]
  let mut opaqueDecls : Array Name := #[]
  let mut unsafeDecls : Array Name := #[]
  let mut mods : Std.HashSet Name := {}
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless projPrefixes.contains modName.getRoot.toString do continue
    mods := mods.insert modName
    roots := roots.push n
    match ci with
    | .axiomInfo _ => axiomDecls := axiomDecls.push n
    | .opaqueInfo _ => opaqueDecls := opaqueDecls.push n
    | .thmInfo _ => nThm := nThm + 1
    | _ => pure ()
    if ci.isUnsafe then unsafeDecls := unsafeDecls.push n
  let memo := axiomClosure env roots
  let mut bad : Array (Name × Array Name) := #[]
  let mut used : Std.HashSet Name := {}
  for n in roots do
    let axs := memo.getD n #[]
    for a in axs do used := used.insert a
    let extra := axs.filter (fun a => !std.contains a)
    if extra.size > 0 then bad := bad.push (n, extra)
  logInfo m!"project modules: {mods.size}; project constants: {roots.size}; theorems: {nThm}"
  logInfo m!"axiom decls in project: {axiomDecls}; opaque decls: {opaqueDecls.size} {opaqueDecls.toList.take 20}"
  logInfo m!"unsafe decls: {unsafeDecls.size} {unsafeDecls.toList.take 20}"
  logInfo m!"axioms used anywhere in project constants: {used.toList}"
  logInfo m!"constants with axioms outside the standard three: {bad.size} {bad.toList.take 20}"
  let main := memo.getD ``N10Final.n10_main #[]
  logInfo m!"memo axioms of n10_main: {main}"
