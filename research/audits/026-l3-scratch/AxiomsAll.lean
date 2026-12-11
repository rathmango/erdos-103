import N10Cert
import N101213Core
import N12Cert

open Lean Elab Command

/-- L3 axiom sweep: every constant declared in a module of `N10Cert` or in the three new
core files, all axioms it depends on. -/
def l3Mods : List Name :=
  [`N101213Core.LPoly, `N101213Core.QIvArith, `N101213Core.RUR]

def l3InScope (m : Name) : Bool :=
  (`N10Cert).isPrefixOf m || (`N101213Core).isPrefixOf m || (`N12Cert).isPrefixOf m || (`Erdos103).isPrefixOf m

#eval show CommandElabM Unit from do
  let env ← getEnv
  let std : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut nThm : Nat := 0
  let mut nDef : Nat := 0
  let mut nOther : Nat := 0
  let mut bad : Array (Name × Array Name) := #[]
  let mut hist : Std.HashMap String Nat := {}
  for (c, ci) in env.constants.toList do
    match env.getModuleIdxFor? c with
    | none => pure ()
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      if l3InScope m then
        match ci with
        | .thmInfo _ => nThm := nThm + 1
        | .defnInfo _ => nDef := nDef + 1
        | _ => nOther := nOther + 1
        let axs ← liftCoreM (Lean.collectAxioms c)
        let key := toString (axs.qsort Name.lt)
        hist := hist.insert key (hist.getD key 0 + 1)
        if axs.any (fun a => !std.contains a) then
          bad := bad.push (c, axs)
  logInfo m!"constants in scope: theorems {nThm}, definitions {nDef}, other {nOther}"
  for (k, v) in hist.toList do
    logInfo m!"axiom set {k}: {v} constants"
  logInfo m!"constants with a non-standard axiom: {bad.size} {bad}"

-- harness sanity: bodies of imported theorems are visible (Classical.choice must appear)
#print axioms N10Cert.z10_root
#print axioms N10Cert.n10_conditional
#print axioms N10Cert.n10_conditional_existsUnique
#print axioms N10Cert.n10_conditional_of_bracket
#print axioms N10Cert.n10_conditional_cert
#print axioms N10Cert.n10_conditional_seal
#print axioms N10Cert.n10_conditional_of_cover
#print axioms N10Cert.n10_global
#print axioms N10Cert.boxClosed_local_n10
#print axioms N10Cert.rurEdges10_check
#print axioms N10Cert.enclosureCheck10_true
#print axioms N10Cert.Z10_0_check
#print axioms N10Cert.pairs10

-- harness sanity: a planted axiom is detected
axiom l3PlantedAxiom : (1 : Nat) = 2
theorem l3UsesPlanted : (1 : Nat) = 2 := l3PlantedAxiom
#eval show CommandElabM Unit from do
  let axs ← liftCoreM (Lean.collectAxioms ``l3UsesPlanted)
  logInfo m!"planted: {axs}"
