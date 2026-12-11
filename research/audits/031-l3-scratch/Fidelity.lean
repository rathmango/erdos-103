import N13Final
open Lean Elab Command
run_cmd do
  let env ← getEnv
  for n in [``Erdos103.minDiam, ``Erdos103.h, ``Erdos103.diamImage, ``Erdos103.separatedSets,
            ``Erdos103.IsMinimiser, ``Erdos103.Congruent, ``Erdos103.IsSeparated', ``Erdos103.Plane,
            ``N13Cert.P13, ``N13Final.n13_main, ``N13Replay.coreTab, ``N101213VM.env13] do
    let some idx := env.getModuleIdxFor? n | logInfo m!"{n}: no module"
    logInfo m!"{n} defined in {env.header.moduleNames[idx.toNat]!}"
set_option pp.fullNames true in
#print N13Cert.P13
set_option pp.fullNames true in
#print Erdos103.minDiam
set_option pp.fullNames true in
#print Erdos103.h
