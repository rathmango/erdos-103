import N13Cert
import Lean
open Lean Elab Command
axiom l3_bad : (1 : Nat) = 2
theorem l3_t : (1 : Nat) = 2 := l3_bad
theorem l3_nd : (2 : Nat) + 2 = 4 := by native_decide
run_cmd do
  logInfo m!"{← liftCoreM <| collectAxioms ``l3_t} / {← liftCoreM <| collectAxioms ``l3_nd} / {← liftCoreM <| collectAxioms ``N13Cert.n13_conditional}"
