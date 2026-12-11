module

public import N101213VM

/-!
# `N10Replay.Bench.Challenge`: measurement-only comparator challenge (Milestone M4b)

`lake comparator --config N10Replay/comparator_n10_m4b.json --paranoid` compares this statement
with `N10Replay.n10_program_accepted` (module `N10Replay.Top`) and replays the solution in six
kernels.  The `sorry` below is the comparator's placeholder for the challenge proof; this module
is not imported by anything and is not part of the default build.  The statement is about the
replay VM only (`N101213VM`): it is a resource measurement, not a mathematical claim about
Erdős Problem #103.
-/

namespace N10Replay

open N101213VM

public section

public theorem n10_program_accepted : ProgramAccepted env10 := sorry

end

end N10Replay
