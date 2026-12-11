import N101213Core
import N12Cert
import N10Cert
import N13Cert

open Lean Elab Command

/-- Auditor's environment-wide axiom sweep over every constant declared in a module of the four
libraries. (1) official `collectAxioms` for every constant; (2) an independent full-body walk
(no precomputed per-module data) with a shared cache, reporting missing bodies. -/
partial def walk (env : Environment) (c : Name) (seen : IO.Ref NameSet) (axs : IO.Ref NameSet)
    (noBody : IO.Ref (Array Name)) : IO Unit := do
  if (← seen.get).contains c then return
  seen.modify (·.insert c)
  let go (e : Expr) : IO Unit := e.getUsedConstants.forM fun d => walk env d seen axs noBody
  match env.find? c with
  | some (.axiomInfo v) => axs.modify (·.insert c); go v.type
  | some (.defnInfo v) => go v.type; go v.value
  | some (.thmInfo v) => go v.type; go v.value
  | some (.opaqueInfo v) => go v.type; go v.value
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo v) => go v.type
  | some (.recInfo v) => go v.type
  | some (.inductInfo v) => go v.type; v.ctors.forM fun d => walk env d seen axs noBody
  | none => noBody.modify (·.push c)

#eval show CommandElabM Unit from do
  let env ← getEnv
  let libs : List Name := [`N101213Core, `N12Cert, `N10Cert, `N13Cert]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut nAll := 0
  let mut nThm := 0
  let mut bad : Array (Name × Array Name) := #[]
  let mut union : NameSet := {}
  let mut perMod : Std.HashMap Name Nat := {}
  let mut roots : Array Name := #[]
  let mut m3bThm := 0
  let mut m3bHist : Std.HashMap String Nat := {}
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless libs.any (fun l => l == mod || l.isPrefixOf mod) do continue
    nAll := nAll + 1
    roots := roots.push n
    perMod := perMod.insert mod (perMod.getD mod 0 + 1)
    let axs ← collectAxioms n
    for a in axs do union := union.insert a
    if axs.any (fun a => !allowed.contains a) then bad := bad.push (n, axs)
    if ci matches .thmInfo _ then
      nThm := nThm + 1
      if [`N101213Core.Cells, `N101213Core.DFSRules, `N101213Core.RootCover,
          `N12Cert.RootCover, `N10Cert.RootCover, `N13Cert.RootCover].contains mod then
        m3bThm := m3bThm + 1
        let key := toString (axs.toList)
        m3bHist := m3bHist.insert key (m3bHist.getD key 0 + 1)
  logInfo m!"constants in the four libraries: {nAll}; theorems: {nThm}; modules: {perMod.size}"
  logInfo m!"union of axioms (official collectAxioms): {union.toList}"
  logInfo m!"constants outside allowed set: {bad.size} {bad.toList.take 20}"
  logInfo m!"M3b-module theorems: {m3bThm}; axiom-set histogram: {m3bHist.toList}"
  -- independent full walk
  let seen ← IO.mkRef ({} : NameSet)
  let axs ← IO.mkRef ({} : NameSet)
  let noBody ← IO.mkRef (#[] : Array Name)
  for r in roots do walk env r seen axs noBody
  logInfo m!"independent walk: reached {(← seen.get).size} constants; axioms {(← axs.get).toList}; constants not found: {(← noBody.get).size} {(← noBody.get).toList.take 10}"
