module

public import N101213VM

/-!
# `N12Replay.Bench.Challenge`: measurement-only comparator challenge (Milestone M1)

`lake comparator --config N12Replay/comparator_n12_m1.json --paranoid` compares this statement
with `N12Replay.n12_program_accepted` (module `N12Replay.Top`) and replays the solution in six
kernels.  The `sorry` below is the comparator's placeholder for the challenge proof; this module
is not imported by anything and is not part of the default build.  The statement is about the
replay VM only (`N101213VM`): it is a resource measurement, not a mathematical claim about
Erdős Problem #103.
-/

namespace N12Replay

open N101213VM

public section

public theorem n12_program_accepted : ProgramAccepted env12 := sorry

end

end N12Replay
