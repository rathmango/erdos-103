import N10Cert
open N101213Core N10Cert
-- MUST FAIL: explicit polynomial with constant term 3242 instead of 3241 vs the coefficient list
example (z : ℝ) : z ^ 22 - 16 * z ^ 21 + 83 * z ^ 20 - 132 * z ^ 19 + 240 * z ^ 18 - 8260 * z ^ 17
    + 72477 * z ^ 16 - 328324 * z ^ 15 + 971449 * z ^ 14 - 2184966 * z ^ 13 + 4394183 * z ^ 12
    - 8779564 * z ^ 11 + 16603299 * z ^ 10 - 26716230 * z ^ 9 + 34351525 * z ^ 8
    - 34449092 * z ^ 7 + 26633235 * z ^ 6 - 15671358 * z ^ 5 + 6869635 * z ^ 4
    - 2160096 * z ^ 3 + 456488 * z ^ 2 - 57530 * z + 3242 =
    LPoly.eval₂ (Int.castRingHom ℝ) P10c z := by
  simp only [P10c, LPoly.eval₂_cons, LPoly.eval₂_nil, eq_intCast]
  push_cast
  ring
-- MUST FAIL: Taylor positivity test on a bracket containing a root of P10' (radius too large)
example : LPoly.posOnCheck (dP10c.map (Int.castRingHom ℚ)) (1543 / 200) 1 = true := by decide +kernel
