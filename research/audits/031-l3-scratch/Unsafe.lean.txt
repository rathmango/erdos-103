import N13Final
open Lean Elab Command
def projRoots : List Name := [`Erdos103, `N101213Core, `N12Cert, `N10Cert, `N13Cert, `N101213VM,
  `N101213RootSound, `N101213Sound, `N13Bridge, `N101213CoreVM, `N13Replay, `N101213CoreSound,
  `N101213CoreRootSound, `N13Final]
run_cmd do
  let env ← getEnv
  for (n, ci) in env.constants.toList do
    match env.getModuleIdxFor? n with
    | some idx =>
      let m := env.header.moduleNames[idx.toNat]!
      if projRoots.any (fun r => r == m || r.isPrefixOf m) then
        if ci.isUnsafe || ci.isPartial then
          logInfo m!"{n} unsafe={ci.isUnsafe} partial={ci.isPartial} kind={ci.isThm} mod={m}"
    | none => pure ()
