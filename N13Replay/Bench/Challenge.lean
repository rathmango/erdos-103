module

public import N13Replay.Tab

/-!
# `N13Replay.Bench.Challenge`: measurement-only comparator challenge (Milestone M5b)

`lake comparator --config N13Replay/comparator_n13_m5b.json --paranoid` compares this statement
with `N13Replay.n13_program_accepted` (module `N13Replay.Top`) and replays the solution in six
kernels.  The `sorry` below is the comparator's placeholder for the challenge proof; this module
is not imported by anything and is not part of the default build.  The statement mentions the
core table `coreTab`, so the module imports `N13Replay.Tab` (the cores as data; the comparator
checks that the solution uses the same constants).  The statement is about the replay VM only
(`N101213VM`, `N101213CoreVM`): it is a resource measurement, not a mathematical claim about
Erdős Problem #103.
-/

namespace N13Replay

open N101213VM N101213CoreVM

public section

public theorem n13_program_accepted : CoreProgramAccepted env13 coreTab := sorry

end

end N13Replay
