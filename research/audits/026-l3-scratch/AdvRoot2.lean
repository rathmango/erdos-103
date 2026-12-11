import N10Cert
open N101213Core N10Cert
example : LPoly.posOnCheck (dP10c.map (Int.castRingHom ℚ)) (1543 / 200) 1 = false := by decide +kernel
example : LPoly.posOnCheck (dP10c.map (Int.castRingHom ℚ)) (1543 / 200) (1 / 200) = true := by decide +kernel
