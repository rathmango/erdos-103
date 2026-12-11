import N10Cert
open N101213Core N10Cert
-- harness sanity: these MUST fail (wrong expectations)
example : edgeCheck10 (rurEdges10.getD 1 ((0, 0, false), [])) = false := by decide +kernel
example : enclosureCheck10 = false := by decide +kernel
example : decide (Bracket10 zTightLo zTightHi) = false := by decide +kernel
