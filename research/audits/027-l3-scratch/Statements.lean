import N13Cert
set_option pp.fullNames true
set_option pp.funBinderTypes true
#check @N13Cert.n13_conditional
#check @N13Cert.n13_conditional_existsUnique
#check @N13Cert.n13_conditional_cert
#print N13Cert.Cover13
#print N13Cert.P13
#check @N101213Core.global_soundness_of_boxCover
#print N13Cert.z13
#print N13Cert.S13
#print axioms N13Cert.n13_conditional
-- the closing statement re-stated purely over canonical definitions + explicit polynomial
example (hc : N13Cert.Cover13) :
    (∃ z : ℝ, z ^ 18 - 22 * z ^ 17 + 182 * z ^ 16 - 882 * z ^ 15 + 2638 * z ^ 14 + 2513 * z ^ 13
    + 8477 * z ^ 12 - 498360 * z ^ 11 + 1369615 * z ^ 10 + 3837571 * z ^ 9 - 19128796 * z ^ 8
    + 12844442 * z ^ 7 + 45552497 * z ^ 6 - 97943616 * z ^ 5 + 79165406 * z ^ 4
    - 30073926 * z ^ 3 + 5748313 * z ^ 2 - 1191972 * z + 218439 = 0 ∧
      (993 / 100 : ℝ) ≤ z ∧ z ≤ 994 / 100 ∧
      (∀ w : ℝ, (993 / 100 : ℝ) ≤ w → w ≤ 994 / 100 → N13Cert.P13 w = 0 → w = z) ∧
      Erdos103.minDiam 13 = Real.sqrt z) ∧ Erdos103.h 13 = 1 :=
  N13Cert.n13_conditional hc
