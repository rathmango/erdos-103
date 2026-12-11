module

public import Erdos103.Defs
public import N10Final
public import N12Final
public import N13Final

/-!
# Erdős Problem #103 at `n = 10, 12, 13`: exact minimum diameters and congruence uniqueness (Solution)

Proofs of the five Challenge statements of `N101213Release/Challenge.lean`, with the core
definitions taken from `Erdos103.Defs`. Each theorem is one of the final theorems
`N10Final.n10_main`, `N10Final.n10_main_seal`, `N12Final.n12_main`, `N13Final.n13_main`,
`N13Final.n13_main_seal`, with the polynomials `N10Cert.P10`, `N13Cert.P13` unfolded and, for the
`_seal` forms, the rational bracket ends `zSealLo`, `zSealHi` written as decimals over `10 ^ 50`.
-/

namespace N101213Release

public section

public theorem erdos103_n10 :
    (∃ z : ℝ,
        (z ^ 22 - 16 * z ^ 21 + 83 * z ^ 20 - 132 * z ^ 19 + 240 * z ^ 18 - 8260 * z ^ 17
            + 72477 * z ^ 16 - 328324 * z ^ 15 + 971449 * z ^ 14 - 2184966 * z ^ 13 + 4394183 * z ^ 12
            - 8779564 * z ^ 11 + 16603299 * z ^ 10 - 26716230 * z ^ 9 + 34351525 * z ^ 8
            - 34449092 * z ^ 7 + 26633235 * z ^ 6 - 15671358 * z ^ 5 + 6869635 * z ^ 4
            - 2160096 * z ^ 3 + 456488 * z ^ 2 - 57530 * z + 3241) = 0 ∧
        771 / 100 ≤ z ∧ z ≤ 772 / 100 ∧
        (∀ w : ℝ, 771 / 100 ≤ w → w ≤ 772 / 100 →
          (w ^ 22 - 16 * w ^ 21 + 83 * w ^ 20 - 132 * w ^ 19 + 240 * w ^ 18 - 8260 * w ^ 17
            + 72477 * w ^ 16 - 328324 * w ^ 15 + 971449 * w ^ 14 - 2184966 * w ^ 13 + 4394183 * w ^ 12
            - 8779564 * w ^ 11 + 16603299 * w ^ 10 - 26716230 * w ^ 9 + 34351525 * w ^ 8
            - 34449092 * w ^ 7 + 26633235 * w ^ 6 - 15671358 * w ^ 5 + 6869635 * w ^ 4
            - 2160096 * w ^ 3 + 456488 * w ^ 2 - 57530 * w + 3241) = 0 → w = z) ∧
        Erdos103.minDiam 10 = Real.sqrt z) ∧
      Erdos103.h 10 = 1 :=
  N10Final.n10_main

public theorem erdos103_n10_seal :
    (∃ z : ℝ,
        (z ^ 22 - 16 * z ^ 21 + 83 * z ^ 20 - 132 * z ^ 19 + 240 * z ^ 18 - 8260 * z ^ 17
            + 72477 * z ^ 16 - 328324 * z ^ 15 + 971449 * z ^ 14 - 2184966 * z ^ 13 + 4394183 * z ^ 12
            - 8779564 * z ^ 11 + 16603299 * z ^ 10 - 26716230 * z ^ 9 + 34351525 * z ^ 8
            - 34449092 * z ^ 7 + 26633235 * z ^ 6 - 15671358 * z ^ 5 + 6869635 * z ^ 4
            - 2160096 * z ^ 3 + 456488 * z ^ 2 - 57530 * z + 3241) = 0 ∧
        (771345516415620188759045662664676161537345489159702 : ℝ) / 10 ^ 50 ≤ z ∧ z ≤ (771345516415620188759045662664676173436823603049299 : ℝ) / 10 ^ 50 ∧
        (∀ w : ℝ, (771345516415620188759045662664676161537345489159702 : ℝ) / 10 ^ 50 ≤ w → w ≤ (771345516415620188759045662664676173436823603049299 : ℝ) / 10 ^ 50 →
          (w ^ 22 - 16 * w ^ 21 + 83 * w ^ 20 - 132 * w ^ 19 + 240 * w ^ 18 - 8260 * w ^ 17
            + 72477 * w ^ 16 - 328324 * w ^ 15 + 971449 * w ^ 14 - 2184966 * w ^ 13 + 4394183 * w ^ 12
            - 8779564 * w ^ 11 + 16603299 * w ^ 10 - 26716230 * w ^ 9 + 34351525 * w ^ 8
            - 34449092 * w ^ 7 + 26633235 * w ^ 6 - 15671358 * w ^ 5 + 6869635 * w ^ 4
            - 2160096 * w ^ 3 + 456488 * w ^ 2 - 57530 * w + 3241) = 0 → w = z) ∧
        Erdos103.minDiam 10 = Real.sqrt z) ∧
      Erdos103.h 10 = 1 := by
  have hlo : ((N10Cert.zSealLo : ℚ) : ℝ) = (771345516415620188759045662664676161537345489159702 : ℝ) / 10 ^ 50 := by
    rw [N10Cert.zSealLo, Rat.mkRat_eq_div]; push_cast; norm_num
  have hhi : ((N10Cert.zSealHi : ℚ) : ℝ) = (771345516415620188759045662664676173436823603049299 : ℝ) / 10 ^ 50 := by
    rw [N10Cert.zSealHi, Rat.mkRat_eq_div]; push_cast; norm_num
  have h := N10Final.n10_main_seal
  rw [hlo, hhi] at h
  exact h

public theorem erdos103_n12 :
    Erdos103.minDiam 12 = Real.sqrt (5 + 2 * Real.sqrt 3) ∧ Erdos103.h 12 = 1 :=
  N12Final.n12_main

public theorem erdos103_n13 :
    (∃ z : ℝ,
        (z ^ 18 - 22 * z ^ 17 + 182 * z ^ 16 - 882 * z ^ 15 + 2638 * z ^ 14 + 2513 * z ^ 13
            + 8477 * z ^ 12 - 498360 * z ^ 11 + 1369615 * z ^ 10 + 3837571 * z ^ 9 - 19128796 * z ^ 8
            + 12844442 * z ^ 7 + 45552497 * z ^ 6 - 97943616 * z ^ 5 + 79165406 * z ^ 4
            - 30073926 * z ^ 3 + 5748313 * z ^ 2 - 1191972 * z + 218439) = 0 ∧
        993 / 100 ≤ z ∧ z ≤ 994 / 100 ∧
        (∀ w : ℝ, 993 / 100 ≤ w → w ≤ 994 / 100 →
          (w ^ 18 - 22 * w ^ 17 + 182 * w ^ 16 - 882 * w ^ 15 + 2638 * w ^ 14 + 2513 * w ^ 13
            + 8477 * w ^ 12 - 498360 * w ^ 11 + 1369615 * w ^ 10 + 3837571 * w ^ 9 - 19128796 * w ^ 8
            + 12844442 * w ^ 7 + 45552497 * w ^ 6 - 97943616 * w ^ 5 + 79165406 * w ^ 4
            - 30073926 * w ^ 3 + 5748313 * w ^ 2 - 1191972 * w + 218439) = 0 → w = z) ∧
        Erdos103.minDiam 13 = Real.sqrt z) ∧
      Erdos103.h 13 = 1 :=
  N13Final.n13_main

public theorem erdos103_n13_seal :
    (∃ z : ℝ,
        (z ^ 18 - 22 * z ^ 17 + 182 * z ^ 16 - 882 * z ^ 15 + 2638 * z ^ 14 + 2513 * z ^ 13
            + 8477 * z ^ 12 - 498360 * z ^ 11 + 1369615 * z ^ 10 + 3837571 * z ^ 9 - 19128796 * z ^ 8
            + 12844442 * z ^ 7 + 45552497 * z ^ 6 - 97943616 * z ^ 5 + 79165406 * z ^ 4
            - 30073926 * z ^ 3 + 5748313 * z ^ 2 - 1191972 * z + 218439) = 0 ∧
        (993003578877303090506449538089586082833212207330992 : ℝ) / 10 ^ 50 ≤ z ∧ z ≤ (993003578877303090506449538089586082835212207330993 : ℝ) / 10 ^ 50 ∧
        (∀ w : ℝ, (993003578877303090506449538089586082833212207330992 : ℝ) / 10 ^ 50 ≤ w → w ≤ (993003578877303090506449538089586082835212207330993 : ℝ) / 10 ^ 50 →
          (w ^ 18 - 22 * w ^ 17 + 182 * w ^ 16 - 882 * w ^ 15 + 2638 * w ^ 14 + 2513 * w ^ 13
            + 8477 * w ^ 12 - 498360 * w ^ 11 + 1369615 * w ^ 10 + 3837571 * w ^ 9 - 19128796 * w ^ 8
            + 12844442 * w ^ 7 + 45552497 * w ^ 6 - 97943616 * w ^ 5 + 79165406 * w ^ 4
            - 30073926 * w ^ 3 + 5748313 * w ^ 2 - 1191972 * w + 218439) = 0 → w = z) ∧
        Erdos103.minDiam 13 = Real.sqrt z) ∧
      Erdos103.h 13 = 1 := by
  have hlo : ((N13Cert.zSealLo : ℚ) : ℝ) = (993003578877303090506449538089586082833212207330992 : ℝ) / 10 ^ 50 := by
    rw [N13Cert.zSealLo, Rat.mkRat_eq_div]; push_cast; norm_num
  have hhi : ((N13Cert.zSealHi : ℚ) : ℝ) = (993003578877303090506449538089586082835212207330993 : ℝ) / 10 ^ 50 := by
    rw [N13Cert.zSealHi, Rat.mkRat_eq_div]; push_cast; norm_num
  have h := N13Final.n13_main_seal
  rw [hlo, hhi] at h
  exact h

end

end N101213Release
