import N12Final
import Lean

open Lean Elab Command

set_option pp.fullNames true in
#check @N12Final.n12_main

set_option pp.fullNames true in
set_option pp.explicit true in
set_option pp.fieldNotation false in
#print N12Final.n12_main

#print axioms N12Final.n12_main

def projRoots : List String :=
  ["Erdos103", "N101213Core", "N12Cert", "N10Cert", "N13Cert", "N101213VM", "N12Replay",
   "N101213RootSound", "N101213Sound", "N12Final"]

def isProjModule (m : Name) : Bool :=
  projRoots.any fun r => m.getRoot.toString == r

/-- Memoised axiom collection over the whole environment. -/
partial def axOf (env : Environment) (cache : IO.Ref (Std.HashMap Name (Array Name)))
    (c : Name) : IO (Array Name) := do
  if let some r := (← cache.get).get? c then return r
  -- mark in-progress (cycles are impossible for kernel decls except via recursors referencing
  -- their inductive; use empty to break)
  cache.modify (·.insert c #[])
  let some ci := env.find? c | return #[]
  let mut acc : Array Name := #[]
  match ci with
  | .axiomInfo _ => acc := #[c]
  | _ => pure ()
  let used := ci.getUsedConstantsAsSet
  for d in used do
    for a in (← axOf env cache d) do
      unless acc.contains a do acc := acc.push a
  cache.modify (·.insert c acc)
  return acc

elab "#l3_sweep" : command => do
  let env ← getEnv
  let cache ← IO.mkRef ({} : Std.HashMap Name (Array Name))
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut nThm : Nat := 0
  let mut nDef : Nat := 0
  let mut nOther : Nat := 0
  let mut nProj : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  let mut hist : Std.HashMap String Nat := {}
  let mut allAx : Array Name := #[]
  let mut nTotal : Nat := 0
  let mut axiomDecls : Array (Name × Name) := #[]
  for (c, ci) in env.constants.toList do
    nTotal := nTotal + 1
    let some midx := env.getModuleIdxFor? c | continue
    let m := env.header.moduleNames[midx.toNat]!
    -- record every axiom declaration anywhere in the environment
    if let .axiomInfo _ := ci then axiomDecls := axiomDecls.push (c, m)
    unless isProjModule m do continue
    nProj := nProj + 1
    match ci with
    | .thmInfo _ => nThm := nThm + 1
    | .defnInfo _ => nDef := nDef + 1
    | _ => nOther := nOther + 1
    let axs ← axOf env cache c
    let key := toString (axs.qsort (·.toString < ·.toString)).toList
    hist := hist.insert key ((hist.getD key 0) + 1)
    for a in axs do
      unless allAx.contains a do allAx := allAx.push a
    if axs.any (fun a => !allowed.contains a) then bad := bad.push (c, axs)
  logInfo m!"env constants: {nTotal}; project constants: {nProj} (theorems {nThm}, defs {nDef}, other {nOther})"
  logInfo m!"axiom-set histogram over project constants: {hist.toList}"
  logInfo m!"union of axioms reached from project constants: {allAx}"
  logInfo m!"constants with a non-standard axiom: {bad.size} {bad.toList.take 20}"
  let projAx := axiomDecls.filter fun (_, m) => isProjModule m
  logInfo m!"axiom declarations in project modules: {projAx}"
  logInfo m!"all axiom declarations in the environment ({axiomDecls.size}): {axiomDecls.toList.map (·.1)}"

#l3_sweep
