module

public import N11Gate2.CoreData
public import N11Gate2.M1MathlibHeader
public import N11Gate2.VMSoundnessBase
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Gate 2A M3 (Part 1): Exact Algebraic Core `B₁₀*`, Root `z₁₁*`, and Upper Bound `minDiam 11 ≤ D₁₁*`

Proves `sorry`-free over `ℝ`:
- Exact polynomial evaluation `evalZ` and cubic interval enclosure `evalZ_cubic_abs_sub_le`
- Strict monotonicity of `P₁₁(z) = 9z⁴ - 90z³ + 132z² - 6z + 19` on `[8, ∞)`
- Existence & uniqueness of `z11 ∈ [zLoR, zHiR]` with `P11 z11 = 0`, `D11 = √z11`, and `L11 ≤ U² / z11`
- Exact unit-edge (`distSq = 1`) and diameter-edge (`distSq = z11`) identities for `corePtR`
- Explicit 11-point witness (`B₁₀* ∪ {rattler}`) establishing `minDiam 11 ≤ D11`.
-/

namespace N11Gate2

public section

/-! ### Exact Real Evaluation of `ℤ[z]` Polynomials & Cubic Enclosure -/

@[expose] public def evalZ : List Int → ℝ → ℝ
  | [], _ => 0
  | a :: as, z => (a : ℝ) + z * evalZ as z

public theorem evalZ_add (p q : List Int) (z : ℝ) :
    evalZ (polyAddZ p q) z = evalZ p z + evalZ q z := by
  induction p generalizing q with
  | nil => simp [polyAddZ, evalZ]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAddZ, evalZ]
    | cons b bs =>
      simp only [polyAddZ, evalZ, Int.cast_add, ih bs]
      ring

public theorem evalZ_scale (c : Int) (p : List Int) (z : ℝ) :
    evalZ (polyScaleZ c p) z = (c : ℝ) * evalZ p z := by
  induction p with
  | nil => simp [polyScaleZ, evalZ]
  | cons a as ih =>
    simp only [polyScaleZ, evalZ, Int.cast_mul, ih]
    ring

public theorem evalZ_sub (p q : List Int) (z : ℝ) :
    evalZ (polySubZ p q) z = evalZ p z - evalZ q z := by
  unfold polySubZ
  rw [evalZ_add, evalZ_scale]
  push_cast
  ring

public theorem evalZ_mul (p q : List Int) (z : ℝ) :
    evalZ (polyMulZ p q) z = evalZ p z * evalZ q z := by
  induction p with
  | nil => simp [polyMulZ, evalZ]
  | cons a as ih =>
    simp only [polyMulZ, evalZ, evalZ_add, evalZ_scale, ih]
    push_cast
    ring

public theorem evalZ_zero_of_isZero {p : List Int} (h : polyIsZeroZ p = true) (z : ℝ) :
    evalZ p z = 0 := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [polyIsZeroZ, Bool.and_eq_true, beq_iff_eq] at h
    simp [evalZ, h.1, ih h.2]

public theorem evalZ_eq_of_polyEqZ {p q : List Int} (h : polyEqZ p q = true) (z : ℝ) :
    evalZ p z = evalZ q z := by
  have h0 : evalZ (polySubZ p q) z = 0 := evalZ_zero_of_isZero h z
  rw [evalZ_sub] at h0
  linarith

private theorem natAbs_cast_eq_abs (a : Int) : ((Int.natAbs a : Nat) : ℝ) = |(a : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

public theorem evalZ_cubic_abs_sub_le {p : List Int} (hlen : p.length ≤ 4)
    {zLo zHi zd : Int} (hzd : (0 : ℝ) < (zd : ℝ))
    {z : ℝ} (hlo : (zLo : ℝ) / (zd : ℝ) ≤ z) (hhi : z ≤ (zHi : ℝ) / (zd : ℝ))
    (hzLo0 : (0 : ℝ) ≤ (zLo : ℝ)) :
    |evalZ p z * (zd : ℝ) ^ 3 - (evalCubicNum p zLo zd : ℝ)| ≤
      (cubicErrNum p zLo zHi zd : ℝ) := by
  have h1lo : (zLo : ℝ) ≤ z * (zd : ℝ) := by
    have := mul_le_mul_of_nonneg_right hlo (le_of_lt hzd)
    rwa [div_mul_cancel₀ _ (ne_of_gt hzd)] at this
  have h1hi : z * (zd : ℝ) ≤ (zHi : ℝ) := by
    have := mul_le_mul_of_nonneg_right hhi (le_of_lt hzd)
    rwa [div_mul_cancel₀ _ (ne_of_gt hzd)] at this
  have hz0 : (0 : ℝ) ≤ z * (zd : ℝ) := le_trans hzLo0 h1lo
  have h2lo : (zLo : ℝ) ^ 2 ≤ (z * (zd : ℝ)) ^ 2 := by nlinarith
  have h2hi : (z * (zd : ℝ)) ^ 2 ≤ (zHi : ℝ) ^ 2 := by nlinarith
  have h3lo : (zLo : ℝ) ^ 3 ≤ (z * (zd : ℝ)) ^ 3 := by nlinarith
  have h3hi : (z * (zd : ℝ)) ^ 3 ≤ (zHi : ℝ) ^ 3 := by nlinarith
  have hd1 : |z * (zd : ℝ) - (zLo : ℝ)| ≤ (zHi : ℝ) - (zLo : ℝ) := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hd2 : |(z * (zd : ℝ)) ^ 2 - (zLo : ℝ) ^ 2| ≤ (zHi : ℝ) ^ 2 - (zLo : ℝ) ^ 2 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hd3 : |(z * (zd : ℝ)) ^ 3 - (zLo : ℝ) ^ 3| ≤ (zHi : ℝ) ^ 3 - (zLo : ℝ) ^ 3 := by
    rw [abs_of_nonneg (by linarith)]; linarith
  match p with
  | [] => simp [evalZ, evalCubicNum, cubicErrNum]
  | [a0] =>
    simp only [evalZ, evalCubicNum, cubicErrNum]
    have hEq : ((a0 : ℝ) + z * 0) * (zd : ℝ) ^ 3 -
        ((a0 * zd * zd * zd : Int) : ℝ) = 0 := by push_cast; ring
    rw [hEq, abs_zero]; norm_num
  | [a0, a1] =>
    simp only [evalZ, evalCubicNum, cubicErrNum]
    have hEq : ((a0 : ℝ) + z * ((a1 : ℝ) + z * 0)) * (zd : ℝ) ^ 3 -
        ((a0 * zd * zd * zd + a1 * zLo * zd * zd : Int) : ℝ) =
        (a1 : ℝ) * (z * (zd : ℝ) - (zLo : ℝ)) * (zd : ℝ) ^ 2 := by push_cast; ring
    rw [hEq, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (zd : ℝ))]
    push_cast
    have h0 : 0 ≤ |(a1 : ℝ)| * (zd : ℝ) ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
    nlinarith
  | [a0, a1, a2] =>
    simp only [evalZ, evalCubicNum, cubicErrNum]
    have hEq : ((a0 : ℝ) + z * ((a1 : ℝ) + z * ((a2 : ℝ) + z * 0))) * (zd : ℝ) ^ 3 -
        ((a0 * zd * zd * zd + a1 * zLo * zd * zd + a2 * zLo * zLo * zd : Int) : ℝ) =
        (a1 : ℝ) * (z * (zd : ℝ) - (zLo : ℝ)) * (zd : ℝ) ^ 2 +
        (a2 : ℝ) * ((z * (zd : ℝ)) ^ 2 - (zLo : ℝ) ^ 2) * (zd : ℝ) := by push_cast; ring
    rw [hEq]
    calc |(a1 : ℝ) * (z * (zd : ℝ) - (zLo : ℝ)) * (zd : ℝ) ^ 2 +
          (a2 : ℝ) * ((z * (zd : ℝ)) ^ 2 - (zLo : ℝ) ^ 2) * (zd : ℝ)|
      _ ≤ |(a1 : ℝ) * (z * (zd : ℝ) - (zLo : ℝ)) * (zd : ℝ) ^ 2| +
          |(a2 : ℝ) * ((z * (zd : ℝ)) ^ 2 - (zLo : ℝ) ^ 2) * (zd : ℝ)| := abs_add_le _ _
      _ = |(a1 : ℝ)| * |z * (zd : ℝ) - (zLo : ℝ)| * (zd : ℝ) ^ 2 +
          |(a2 : ℝ)| * |(z * (zd : ℝ)) ^ 2 - (zLo : ℝ) ^ 2| * (zd : ℝ) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (zd : ℝ)),
                abs_mul, abs_mul, abs_of_nonneg (le_of_lt hzd)]
      _ ≤ |(a1 : ℝ)| * ((zHi : ℝ) - (zLo : ℝ)) * (zd : ℝ) ^ 2 +
          |(a2 : ℝ)| * ((zHi : ℝ) ^ 2 - (zLo : ℝ) ^ 2) * (zd : ℝ) := by
            have hA : 0 ≤ |(a1 : ℝ)| * (zd : ℝ) ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
            have hB : 0 ≤ |(a2 : ℝ)| * (zd : ℝ) := mul_nonneg (abs_nonneg _) (le_of_lt hzd)
            nlinarith
      _ = _ := by push_cast; ring
  | [a0, a1, a2, a3] =>
    simp only [evalZ, evalCubicNum, cubicErrNum]
    have hEq : ((a0 : ℝ) + z * ((a1 : ℝ) + z * ((a2 : ℝ) + z * ((a3 : ℝ) + z * 0)))) *
          (zd : ℝ) ^ 3 -
        ((a0 * zd * zd * zd + a1 * zLo * zd * zd +
          a2 * zLo * zLo * zd + a3 * zLo * zLo * zLo : Int) : ℝ) =
        ((a1 : ℝ) * (z * (zd : ℝ) - (zLo : ℝ)) * (zd : ℝ) ^ 2 +
         (a2 : ℝ) * ((z * (zd : ℝ)) ^ 2 - (zLo : ℝ) ^ 2) * (zd : ℝ)) +
        (a3 : ℝ) * ((z * (zd : ℝ)) ^ 3 - (zLo : ℝ) ^ 3) := by push_cast; ring
    rw [hEq]
    calc |((a1 : ℝ) * (z * (zd : ℝ) - (zLo : ℝ)) * (zd : ℝ) ^ 2 +
           (a2 : ℝ) * ((z * (zd : ℝ)) ^ 2 - (zLo : ℝ) ^ 2) * (zd : ℝ)) +
          (a3 : ℝ) * ((z * (zd : ℝ)) ^ 3 - (zLo : ℝ) ^ 3)|
      _ ≤ |(a1 : ℝ) * (z * (zd : ℝ) - (zLo : ℝ)) * (zd : ℝ) ^ 2| +
          |(a2 : ℝ) * ((z * (zd : ℝ)) ^ 2 - (zLo : ℝ) ^ 2) * (zd : ℝ)| +
          |(a3 : ℝ) * ((z * (zd : ℝ)) ^ 3 - (zLo : ℝ) ^ 3)| := by
            linarith [abs_add_le
              ((a1 : ℝ) * (z * (zd : ℝ) - (zLo : ℝ)) * (zd : ℝ) ^ 2 +
               (a2 : ℝ) * ((z * (zd : ℝ)) ^ 2 - (zLo : ℝ) ^ 2) * (zd : ℝ))
              ((a3 : ℝ) * ((z * (zd : ℝ)) ^ 3 - (zLo : ℝ) ^ 3)),
              abs_add_le ((a1 : ℝ) * (z * (zd : ℝ) - (zLo : ℝ)) * (zd : ℝ) ^ 2)
                ((a2 : ℝ) * ((z * (zd : ℝ)) ^ 2 - (zLo : ℝ) ^ 2) * (zd : ℝ))]
      _ = |(a1 : ℝ)| * |z * (zd : ℝ) - (zLo : ℝ)| * (zd : ℝ) ^ 2 +
          |(a2 : ℝ)| * |(z * (zd : ℝ)) ^ 2 - (zLo : ℝ) ^ 2| * (zd : ℝ) +
          |(a3 : ℝ)| * |(z * (zd : ℝ)) ^ 3 - (zLo : ℝ) ^ 3| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (zd : ℝ)),
                abs_mul, abs_mul, abs_of_nonneg (le_of_lt hzd), abs_mul]
      _ ≤ |(a1 : ℝ)| * ((zHi : ℝ) - (zLo : ℝ)) * (zd : ℝ) ^ 2 +
          |(a2 : ℝ)| * ((zHi : ℝ) ^ 2 - (zLo : ℝ) ^ 2) * (zd : ℝ) +
          |(a3 : ℝ)| * ((zHi : ℝ) ^ 3 - (zLo : ℝ) ^ 3) := by
            have hA : 0 ≤ |(a1 : ℝ)| * (zd : ℝ) ^ 2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
            have hB : 0 ≤ |(a2 : ℝ)| * (zd : ℝ) := mul_nonneg (abs_nonneg _) (le_of_lt hzd)
            have hC : 0 ≤ |(a3 : ℝ)| := abs_nonneg _
            nlinarith
      _ = _ := by push_cast; ring
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hlen; omega

/-! ### Exact Algebraic Root `z11` of `P11` and Diameter `D11 = √z11` -/

@[expose] public def P11 (z : ℝ) : ℝ := evalZ P11Z z

public theorem P11_formula (z : ℝ) :
    P11 z = 19 - 6 * z + 132 * z ^ 2 - 90 * z ^ 3 + 9 * z ^ 4 := by
  simp only [P11, P11Z, evalZ]
  push_cast
  ring

public theorem P11_strictMono_ge8 {a b : ℝ} (ha : 8 ≤ a) (hab : a < b) :
    P11 a < P11 b := by
  set u := a - 8
  set d := b - a
  have hu : 0 ≤ u := by linarith
  have hd : 0 < d := by linarith
  have hdiff : P11 b - P11 a =
      d * (3258 + 2856 * u + 1428 * d + 594 * u ^ 2 + 594 * u * d + 198 * d ^ 2 +
           36 * u ^ 3 + 54 * u ^ 2 * d + 36 * u * d ^ 2 + 9 * d ^ 3) := by
    rw [P11_formula, P11_formula]
    dsimp only [u, d]
    ring
  have hpos : 0 < 3258 + 2856 * u + 1428 * d + 594 * u ^ 2 + 594 * u * d + 198 * d ^ 2 +
      36 * u ^ 3 + 54 * u ^ 2 * d + 36 * u * d ^ 2 + 9 * d ^ 3 := by
    nlinarith [sq_nonneg u, sq_nonneg d, mul_nonneg hu (sq_nonneg u),
               mul_nonneg hu (le_of_lt hd), mul_nonneg (sq_nonneg u) (le_of_lt hd),
               mul_nonneg hu (sq_nonneg d), mul_nonneg (le_of_lt hd) (sq_nonneg d)]
  linarith [mul_pos hd hpos]

@[expose] public noncomputable def zLoR : ℝ := (Z_LO_N : ℝ) / (Z_DEN : ℝ)
@[expose] public noncomputable def zHiR : ℝ := (Z_HI_N : ℝ) / (Z_DEN : ℝ)
@[expose] public noncomputable def s3LoR : ℝ := (S3_LO_N : ℝ) / (S3_DEN : ℝ)
@[expose] public noncomputable def s3HiR : ℝ := (S3_HI_N : ℝ) / (S3_DEN : ℝ)

public theorem zLoR_lt_zHiR : zLoR < zHiR := by
  unfold zLoR zHiR Z_LO_N Z_HI_N Z_DEN; norm_num

public theorem P11_zLoR_neg : P11 zLoR < 0 := by
  rw [P11_formula]; unfold zLoR Z_LO_N Z_DEN; norm_num

public theorem P11_zHiR_pos : 0 < P11 zHiR := by
  rw [P11_formula]; unfold zHiR Z_HI_N Z_DEN; norm_num

public theorem exists_z11_in_bracket : ∃ z ∈ Set.Icc zLoR zHiR, P11 z = 0 := by
  have hcont : ContinuousOn P11 (Set.Icc zLoR zHiR) := by
    have hc : Continuous P11 := by
      have : P11 = fun z : ℝ => 19 - 6 * z + 132 * z ^ 2 - 90 * z ^ 3 + 9 * z ^ 4 :=
        funext P11_formula
      rw [this]
      fun_prop
    exact hc.continuousOn
  have hmem : (0 : ℝ) ∈ Set.Icc (P11 zLoR) (P11 zHiR) :=
    ⟨le_of_lt P11_zLoR_neg, le_of_lt P11_zHiR_pos⟩
  exact intermediate_value_Icc (le_of_lt zLoR_lt_zHiR) hcont hmem

public noncomputable def z11 : ℝ := Classical.choose exists_z11_in_bracket

public theorem z11_mem : z11 ∈ Set.Icc zLoR zHiR :=
  (Classical.choose_spec exists_z11_in_bracket).1

public theorem P11_z11 : P11 z11 = 0 :=
  (Classical.choose_spec exists_z11_in_bracket).2

public theorem z11_unique_ge8 {z : ℝ} (h8 : 8 ≤ z) (h0 : P11 z = 0) : z = z11 := by
  have hz11_8 : 8 ≤ z11 := by
    have hlo : 8 ≤ zLoR := by unfold zLoR Z_LO_N Z_DEN; norm_num
    exact le_trans hlo z11_mem.1
  rcases lt_trichotomy z z11 with hlt | heq | hgt
  · exfalso; linarith [P11_strictMono_ge8 h8 hlt, P11_z11]
  · exact heq
  · exfalso; linarith [P11_strictMono_ge8 hz11_8 hgt, P11_z11]

public theorem z11_pos : 0 < z11 := by
  have h0 : (0 : ℝ) < zLoR := by unfold zLoR Z_LO_N Z_DEN; norm_num
  exact lt_of_lt_of_le h0 z11_mem.1

public noncomputable def D11 : ℝ := Real.sqrt z11

public theorem D11_pos : 0 < D11 := Real.sqrt_pos.mpr z11_pos

public theorem D11_sq : D11 ^ 2 = z11 := Real.sq_sqrt (le_of_lt z11_pos)

public theorem L11_le_U2_div_z11 : (L11 : ℝ) ≤ (U2 : ℝ) / z11 := by
  rw [le_div_iff₀ z11_pos]
  have h1 : (L11 : ℝ) * zHiR ≤ (U2 : ℝ) := by
    unfold L11 U2 zHiR Z_HI_N Z_DEN; norm_num
  have hL0 : (0 : ℝ) ≤ (L11 : ℝ) := by positivity
  nlinarith [z11_mem.2]

public theorem sqrt3_mem : s3LoR ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ s3HiR := by
  have hlo0 : 0 ≤ s3LoR := by unfold s3LoR S3_LO_N S3_DEN; norm_num
  have hhi0 : 0 ≤ s3HiR := by unfold s3HiR S3_HI_N S3_DEN; norm_num
  have hlo2 : s3LoR ^ 2 ≤ 3 := by unfold s3LoR S3_LO_N S3_DEN; norm_num
  have hhi2 : 3 ≤ s3HiR ^ 2 := by unfold s3HiR S3_HI_N S3_DEN; norm_num
  constructor
  · exact (Real.le_sqrt hlo0 (by norm_num)).mpr hlo2
  · exact Real.sqrt_le_iff.mpr ⟨hhi0, hhi2⟩

/-! ### Exact 10-Point Rigid Core `B₁₀*` & Edge Identities -/

@[expose] public noncomputable def corePtR (i : Nat) : ℝ × ℝ :=
  ((2 * evalZ (coreU96 i) z11 + evalZ (coreV96 i) z11) / 192,
   evalZ (coreV96 i) z11 * Real.sqrt 3 / 192)

public theorem distSq_corePtR (i j : Nat) :
    distSq (corePtR i) (corePtR j) = evalZ (eisenDistSq96 i j) z11 / 9216 := by
  unfold distSq corePtR eisenDistSq96
  simp only [evalZ_add, evalZ_mul, evalZ_sub]
  set du := evalZ (coreU96 i) z11 - evalZ (coreU96 j) z11
  set dv := evalZ (coreV96 i) z11 - evalZ (coreV96 j) z11
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : ((2 * evalZ (coreU96 i) z11 + evalZ (coreV96 i) z11) / 192 -
      (2 * evalZ (coreU96 j) z11 + evalZ (coreV96 j) z11) / 192) ^ 2 +
      (evalZ (coreV96 i) z11 * Real.sqrt 3 / 192 -
       evalZ (coreV96 j) z11 * Real.sqrt 3 / 192) ^ 2 =
      ((2 * du + dv) ^ 2 + dv ^ 2 * Real.sqrt 3 ^ 2) / 36864 := by
    dsimp only [du, dv]; ring
  rw [h1, hs3]
  ring

public theorem distSq_comm (p q : ℝ × ℝ) : distSq p q = distSq q p := by
  unfold distSq; ring

public theorem checkUnitCert_sound {c : EdgeCert} (h : checkUnitCert c = true) :
    distSq (corePtR c.i) (corePtR c.j) = 1 := by
  unfold checkUnitCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hd_pos : (0 : ℝ) < (c.d : ℝ) := by exact_mod_cast h.1
  have heq := evalZ_eq_of_polyEqZ h.2 z11
  rw [evalZ_scale, evalZ_sub, evalZ_mul] at heq
  have hp11 : evalZ P11Z z11 = 0 := P11_z11
  rw [hp11, mul_zero] at heq
  have hsub : evalZ (eisenDistSq96 c.i c.j) z11 - evalZ [9216] z11 = 0 := by
    rcases mul_eq_zero.mp heq with h0 | h0
    · linarith
    · exact h0
  have hval : evalZ (eisenDistSq96 c.i c.j) z11 = 9216 := by
    simp [evalZ] at hsub; linarith
  rw [distSq_corePtR, hval]; norm_num

public theorem checkDiamCert_sound {c : EdgeCert} (h : checkDiamCert c = true) :
    distSq (corePtR c.i) (corePtR c.j) = z11 := by
  unfold checkDiamCert at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hd_pos : (0 : ℝ) < (c.d : ℝ) := by exact_mod_cast h.1
  have heq := evalZ_eq_of_polyEqZ h.2 z11
  rw [evalZ_scale, evalZ_sub, evalZ_mul] at heq
  have hp11 : evalZ P11Z z11 = 0 := P11_z11
  rw [hp11, mul_zero] at heq
  have hsub : evalZ (eisenDistSq96 c.i c.j) z11 - evalZ [0, 9216] z11 = 0 := by
    rcases mul_eq_zero.mp heq with h0 | h0
    · linarith
    · exact h0
  have hval : evalZ (eisenDistSq96 c.i c.j) z11 = 9216 * z11 := by
    simp [evalZ] at hsub; linarith
  rw [distSq_corePtR, hval]; ring

private theorem unitEdge_has_cert :
    ∀ p ∈ unitEdges, ∃ c ∈ unitEdgeCerts, c.i = p.1 ∧ c.j = p.2 := by decide

private theorem diamEdge_has_cert :
    ∀ p ∈ diamEdges, ∃ c ∈ diamEdgeCerts, c.i = p.1 ∧ c.j = p.2 := by decide

public theorem corePtR_unit_edge {i j : Nat} (h : (i, j) ∈ unitEdges) :
    distSq (corePtR i) (corePtR j) = 1 := by
  rcases unitEdge_has_cert (i, j) h with ⟨c, hc, rfl, rfl⟩
  exact checkUnitCert_sound (List.all_eq_true.mp all_unit_edge_certs_ok c hc)

public theorem corePtR_diam_edge {i j : Nat} (h : (i, j) ∈ diamEdges) :
    distSq (corePtR i) (corePtR j) = z11 := by
  rcases diamEdge_has_cert (i, j) h with ⟨c, hc, rfl, rfl⟩
  exact checkDiamCert_sound (List.all_eq_true.mp all_diam_edge_certs_ok c hc)

/-! ### Explicit 11-Point Witness (`B₁₀* ∪ {rattler}`) and `minDiam 11 ≤ D11` -/

@[expose] public noncomputable def witnessPtR (i : Fin 11) : ℝ × ℝ :=
  if i.1 < 10 then corePtR i.1
  else ((RATTLER_X : ℝ) / (CORE_BOX_SCALE : ℝ), (RATTLER_Y : ℝ) / (CORE_BOX_SCALE : ℝ))

private theorem prod_mem_bounds {v lo hi s sLo sHi : ℝ}
    (hv : lo ≤ v ∧ v ≤ hi) (hs : sLo ≤ s ∧ s ≤ sHi) {B : ℝ}
    (h1 : lo * sLo ≤ B) (h2 : lo * sHi ≤ B) (h3 : hi * sLo ≤ B) (h4 : hi * sHi ≤ B) :
    v * s ≤ B := by
  have h_lo : lo * s ≤ B := by
    by_cases h : 0 ≤ lo
    · nlinarith
    · nlinarith
  have h_hi : hi * s ≤ B := by
    by_cases h : 0 ≤ hi
    · nlinarith
    · nlinarith
  by_cases h : 0 ≤ s
  · nlinarith
  · nlinarith

private theorem bounds_le_prod {v lo hi s sLo sHi : ℝ}
    (hv : lo ≤ v ∧ v ≤ hi) (hs : sLo ≤ s ∧ s ≤ sHi) {A : ℝ}
    (h1 : A ≤ lo * sLo) (h2 : A ≤ lo * sHi) (h3 : A ≤ hi * sLo) (h4 : A ≤ hi * sHi) :
    A ≤ v * s := by
  have := prod_mem_bounds (v := v) (lo := lo) (hi := hi) (s := -s) (sLo := -sHi) (sHi := -sLo)
    hv ⟨by linarith, by linarith⟩ (B := -A) (by linarith) (by linarith) (by linarith) (by linarith)
  linarith

public theorem corePtR_in_coreBox {i : Nat} (hi : i < 10) :
    let b := coreBoxAt i
    (b.xLo : ℝ) / (CORE_BOX_SCALE : ℝ) ≤ (corePtR i).1 ∧
    (corePtR i).1 ≤ (b.xHi : ℝ) / (CORE_BOX_SCALE : ℝ) ∧
    (b.yLo : ℝ) / (CORE_BOX_SCALE : ℝ) ≤ (corePtR i).2 ∧
    (corePtR i).2 ≤ (b.yHi : ℝ) / (CORE_BOX_SCALE : ℝ) := by
  have hchk : checkCoreBox10 i = true :=
    List.all_eq_true.mp all_core_boxes_ok i (List.mem_range.mpr hi)
  unfold checkCoreBox10 at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨hxl, hvl⟩, ⟨hxLo, hxHi⟩⟩,
    ⟨⟨⟨⟨⟨⟨⟨hyL1, hyL2⟩, hyL3⟩, hyL4⟩, hyH1⟩, hyH2⟩, hyH3⟩, hyH4⟩⟩
  set xp := polyAddZ (polyScaleZ 2 (coreU96 i)) (coreV96 i)
  set vp := coreV96 i
  have hzd : (0 : ℝ) < ((Z_DEN : Int) : ℝ) := by unfold Z_DEN; norm_num
  have hsd : (0 : ℝ) < (S3_DEN : ℝ) := by unfold S3_DEN; norm_num
  have hsc : (0 : ℝ) < (CORE_BOX_SCALE : ℝ) := by unfold CORE_BOX_SCALE; norm_num
  have hzLo0 : (0 : ℝ) ≤ ((Z_LO_N : Int) : ℝ) := by unfold Z_LO_N; norm_num
  have hz11_lo : ((Z_LO_N : Int) : ℝ) / ((Z_DEN : Int) : ℝ) ≤ z11 := by
    simp only [Int.cast_natCast]; exact z11_mem.1
  have hz11_hi : z11 ≤ ((Z_HI_N : Int) : ℝ) / ((Z_DEN : Int) : ℝ) := by
    simp only [Int.cast_natCast]; exact z11_mem.2
  have hbx := evalZ_cubic_abs_sub_le hxl hzd hz11_lo hz11_hi hzLo0
  have hbv := evalZ_cubic_abs_sub_le hvl hzd hz11_lo hz11_hi hzLo0
  simp only [Int.cast_natCast] at hzd hbx hbv
  rw [abs_le] at hbx hbv
  have hxp_eq : evalZ xp z11 = 2 * evalZ (coreU96 i) z11 + evalZ (coreV96 i) z11 := by
    dsimp only [xp]; rw [evalZ_add, evalZ_scale]; norm_num
  have hzd3 : (0 : ℝ) < (Z_DEN : ℝ) ^ 3 := pow_pos hzd 3
  have hxLoR : ((coreBoxAt i).xLo : ℝ) * 192 * (Z_DEN : ℝ) ^ 3 ≤
      ((evalCubicNum xp Z_LO_N Z_DEN : ℝ) - (cubicErrNum xp Z_LO_N Z_HI_N Z_DEN : ℝ)) *
        (CORE_BOX_SCALE : ℝ) := by
    have h' : (((coreBoxAt i).xLo * 192 * ((Z_DEN : Int) * Z_DEN * Z_DEN) : Int) : ℝ) ≤
        ((((evalCubicNum xp Z_LO_N Z_DEN - cubicErrNum xp Z_LO_N Z_HI_N Z_DEN) *
          (CORE_BOX_SCALE : Int)) : Int) : ℝ) := by exact_mod_cast hxLo
    push_cast at h'
    have hpow : (Z_DEN : ℝ) * (Z_DEN : ℝ) * (Z_DEN : ℝ) = (Z_DEN : ℝ) ^ 3 := by ring
    nlinarith
  have hxHiR : ((evalCubicNum xp Z_LO_N Z_DEN : ℝ) + (cubicErrNum xp Z_LO_N Z_HI_N Z_DEN : ℝ)) *
        (CORE_BOX_SCALE : ℝ) ≤
      ((coreBoxAt i).xHi : ℝ) * 192 * (Z_DEN : ℝ) ^ 3 := by
    have h' : ((((evalCubicNum xp Z_LO_N Z_DEN + cubicErrNum xp Z_LO_N Z_HI_N Z_DEN) *
          (CORE_BOX_SCALE : Int)) : Int) : ℝ) ≤
        (((coreBoxAt i).xHi * 192 * ((Z_DEN : Int) * Z_DEN * Z_DEN) : Int) : ℝ) := by
      exact_mod_cast hxHi
    push_cast at h'
    have hpow : (Z_DEN : ℝ) * (Z_DEN : ℝ) * (Z_DEN : ℝ) = (Z_DEN : ℝ) ^ 3 := by ring
    nlinarith
  have h192d : (0 : ℝ) < 192 * (Z_DEN : ℝ) ^ 3 := by positivity
  have hx_lo : ((coreBoxAt i).xLo : ℝ) / (CORE_BOX_SCALE : ℝ) ≤ (corePtR i).1 := by
    rw [div_le_iff₀ hsc]
    unfold corePtR; dsimp only; rw [← hxp_eq]
    have h1 : ((coreBoxAt i).xLo : ℝ) * (192 * (Z_DEN : ℝ) ^ 3) ≤
        evalZ xp z11 * (Z_DEN : ℝ) ^ 3 * (CORE_BOX_SCALE : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hbx.1 (le_of_lt hsc)
      linarith
    have h2 : evalZ xp z11 / 192 * (CORE_BOX_SCALE : ℝ) * (192 * (Z_DEN : ℝ) ^ 3) =
        evalZ xp z11 * (Z_DEN : ℝ) ^ 3 * (CORE_BOX_SCALE : ℝ) := by ring
    exact le_of_mul_le_mul_right (by linarith) h192d
  have hx_hi : (corePtR i).1 ≤ ((coreBoxAt i).xHi : ℝ) / (CORE_BOX_SCALE : ℝ) := by
    rw [le_div_iff₀ hsc]
    unfold corePtR; dsimp only; rw [← hxp_eq]
    have h1 : evalZ xp z11 * (Z_DEN : ℝ) ^ 3 * (CORE_BOX_SCALE : ℝ) ≤
        ((coreBoxAt i).xHi : ℝ) * (192 * (Z_DEN : ℝ) ^ 3) := by
      have hm := mul_le_mul_of_nonneg_right hbx.2 (le_of_lt hsc)
      linarith
    have h2 : evalZ xp z11 / 192 * (CORE_BOX_SCALE : ℝ) * (192 * (Z_DEN : ℝ) ^ 3) =
        evalZ xp z11 * (Z_DEN : ℝ) ^ 3 * (CORE_BOX_SCALE : ℝ) := by ring
    exact le_of_mul_le_mul_right (by linarith) h192d
  set vScaled := evalZ vp z11 * (Z_DEN : ℝ) ^ 3
  set sScaled := Real.sqrt 3 * (S3_DEN : ℝ)
  have hsScaled : (S3_LO_N : ℝ) ≤ sScaled ∧ sScaled ≤ (S3_HI_N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right sqrt3_mem.1 (le_of_lt hsd)
    have h2 := mul_le_mul_of_nonneg_right sqrt3_mem.2 (le_of_lt hsd)
    unfold s3LoR at h1
    unfold s3HiR at h2
    have hne : (S3_DEN : ℝ) ≠ 0 := by unfold S3_DEN; norm_num
    rw [div_mul_cancel₀ _ hne] at h1 h2
    exact ⟨h1, h2⟩
  have hvBounds : (evalCubicNum vp Z_LO_N Z_DEN : ℝ) - (cubicErrNum vp Z_LO_N Z_HI_N Z_DEN : ℝ) ≤
      vScaled ∧ vScaled ≤
      (evalCubicNum vp Z_LO_N Z_DEN : ℝ) + (cubicErrNum vp Z_LO_N Z_HI_N Z_DEN : ℝ) :=
    ⟨by linarith, by linarith⟩
  have hdenY : (0 : ℝ) < 192 * (Z_DEN : ℝ) ^ 3 * (S3_DEN : ℝ) := by positivity
  have castL : ∀ {a b : Int},
      (coreBoxAt i).yLo * (192 * ((Z_DEN : Int) * Z_DEN * Z_DEN) * (S3_DEN : Int)) ≤
        a * b * (CORE_BOX_SCALE : Int) →
      ((coreBoxAt i).yLo : ℝ) * (192 * (Z_DEN : ℝ) ^ 3 * (S3_DEN : ℝ)) /
        (CORE_BOX_SCALE : ℝ) ≤ (a : ℝ) * (b : ℝ) := by
    intro a b hle
    rw [div_le_iff₀ hsc]
    have h' : (((coreBoxAt i).yLo * (192 * ((Z_DEN : Int) * Z_DEN * Z_DEN) * (S3_DEN : Int)) : Int) : ℝ) ≤
        (((a * b * (CORE_BOX_SCALE : Int)) : Int) : ℝ) := by exact_mod_cast hle
    push_cast at h'
    have hpow : (Z_DEN : ℝ) * (Z_DEN : ℝ) * (Z_DEN : ℝ) = (Z_DEN : ℝ) ^ 3 := by ring
    rw [hpow] at h'
    linarith
  have castH : ∀ {a b : Int},
      a * b * (CORE_BOX_SCALE : Int) ≤
        (coreBoxAt i).yHi * (192 * ((Z_DEN : Int) * Z_DEN * Z_DEN) * (S3_DEN : Int)) →
      (a : ℝ) * (b : ℝ) ≤
        ((coreBoxAt i).yHi : ℝ) * (192 * (Z_DEN : ℝ) ^ 3 * (S3_DEN : ℝ)) /
        (CORE_BOX_SCALE : ℝ) := by
    intro a b hle
    rw [le_div_iff₀ hsc]
    have h' : (((a * b * (CORE_BOX_SCALE : Int)) : Int) : ℝ) ≤
        (((coreBoxAt i).yHi * (192 * ((Z_DEN : Int) * Z_DEN * Z_DEN) * (S3_DEN : Int)) : Int) : ℝ) := by
      exact_mod_cast hle
    push_cast at h'
    have hpow : (Z_DEN : ℝ) * (Z_DEN : ℝ) * (Z_DEN : ℝ) = (Z_DEN : ℝ) ^ 3 := by ring
    rw [hpow] at h'
    linarith
  have hvsLo := bounds_le_prod hvBounds hsScaled
    (by simpa [Int.cast_sub] using castL hyL1) (by simpa [Int.cast_sub] using castL hyL2)
    (by simpa [Int.cast_add] using castL hyL3) (by simpa [Int.cast_add] using castL hyL4)
  have hvsHi := prod_mem_bounds hvBounds hsScaled
    (by simpa [Int.cast_sub] using castH hyH1) (by simpa [Int.cast_sub] using castH hyH2)
    (by simpa [Int.cast_add] using castH hyH3) (by simpa [Int.cast_add] using castH hyH4)
  have hy_lo : ((coreBoxAt i).yLo : ℝ) / (CORE_BOX_SCALE : ℝ) ≤ (corePtR i).2 := by
    unfold corePtR; dsimp only
    have hEq : evalZ vp z11 * Real.sqrt 3 / 192 *
        (192 * (Z_DEN : ℝ) ^ 3 * (S3_DEN : ℝ)) = vScaled * sScaled := by
      dsimp only [vScaled, sScaled]; ring
    have hL : ((coreBoxAt i).yLo : ℝ) / (CORE_BOX_SCALE : ℝ) *
        (192 * (Z_DEN : ℝ) ^ 3 * (S3_DEN : ℝ)) =
        ((coreBoxAt i).yLo : ℝ) * (192 * (Z_DEN : ℝ) ^ 3 * (S3_DEN : ℝ)) /
        (CORE_BOX_SCALE : ℝ) := by ring
    exact le_of_mul_le_mul_right (by linarith) hdenY
  have hy_hi : (corePtR i).2 ≤ ((coreBoxAt i).yHi : ℝ) / (CORE_BOX_SCALE : ℝ) := by
    unfold corePtR; dsimp only
    have hEq : evalZ vp z11 * Real.sqrt 3 / 192 *
        (192 * (Z_DEN : ℝ) ^ 3 * (S3_DEN : ℝ)) = vScaled * sScaled := by
      dsimp only [vScaled, sScaled]; ring
    have hH : ((coreBoxAt i).yHi : ℝ) / (CORE_BOX_SCALE : ℝ) *
        (192 * (Z_DEN : ℝ) ^ 3 * (S3_DEN : ℝ)) =
        ((coreBoxAt i).yHi : ℝ) * (192 * (Z_DEN : ℝ) ^ 3 * (S3_DEN : ℝ)) /
        (CORE_BOX_SCALE : ℝ) := by ring
    exact le_of_mul_le_mul_right (by linarith) hdenY
  exact ⟨hx_lo, hx_hi, hy_lo, hy_hi⟩

public theorem witnessPtR_in_coreBox (i : Fin 11) :
    let b := coreBoxAt i.1
    (b.xLo : ℝ) / (CORE_BOX_SCALE : ℝ) ≤ (witnessPtR i).1 ∧
    (witnessPtR i).1 ≤ (b.xHi : ℝ) / (CORE_BOX_SCALE : ℝ) ∧
    (b.yLo : ℝ) / (CORE_BOX_SCALE : ℝ) ≤ (witnessPtR i).2 ∧
    (witnessPtR i).2 ≤ (b.yHi : ℝ) / (CORE_BOX_SCALE : ℝ) := by
  by_cases hi : i.1 < 10
  · simp only [witnessPtR, hi, ↓reduceIte]
    exact corePtR_in_coreBox hi
  · have h10 : i.1 = 10 := by omega
    simp only [witnessPtR, h10, coreBoxAt, RATTLER_X, RATTLER_Y]
    exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

private theorem intMax_cast (a b : Int) : ((intMax a b : Int) : ℝ) = max (a : ℝ) (b : ℝ) := by
  unfold intMax
  split_ifs with h
  · have hR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
    rw [max_eq_right hR]
  · have hR : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast (le_of_not_ge h)
    rw [max_eq_left hR]

private theorem intGap_sq_le {x y a0 a1 b0 b1 : ℝ}
    (hx : a0 ≤ x ∧ x ≤ a1) (hy : b0 ≤ y ∧ y ≤ b1) :
    (max 0 (max (a0 - b1) (b0 - a1))) ^ 2 ≤ (x - y) ^ 2 := by
  by_cases h1 : 0 ≤ a0 - b1
  · have h2 : b0 - a1 ≤ a0 - b1 := by linarith
    have hm : max 0 (max (a0 - b1) (b0 - a1)) = a0 - b1 := by
      rw [max_eq_left h2, max_eq_right h1]
    rw [hm]; nlinarith
  · by_cases h2 : 0 ≤ b0 - a1
    · have hm : max 0 (max (a0 - b1) (b0 - a1)) = b0 - a1 := by
        rw [max_eq_right (by linarith : a0 - b1 ≤ b0 - a1), max_eq_right h2]
      rw [hm]; nlinarith
    · have hm : max 0 (max (a0 - b1) (b0 - a1)) = 0 :=
        max_eq_left (max_le (le_of_not_ge h1) (le_of_not_ge h2))
      rw [hm]; simpa using sq_nonneg (x - y)

private theorem sq_le_intReach_sq {x y a0 a1 b0 b1 : ℝ}
    (hx : a0 ≤ x ∧ x ≤ a1) (hy : b0 ≤ y ∧ y ≤ b1) :
    (x - y) ^ 2 ≤ (max |a1 - b0| |b1 - a0|) ^ 2 := by
  have h1 : x - y ≤ a1 - b0 := by linarith
  have h2 : y - x ≤ b1 - a0 := by linarith
  have h3 : |x - y| ≤ max |a1 - b0| |b1 - a0| := by
    rw [abs_le]
    have ha : a1 - b0 ≤ max |a1 - b0| |b1 - a0| := le_trans (le_abs_self _) (le_max_left _ _)
    have hb : b1 - a0 ≤ max |a1 - b0| |b1 - a0| := le_trans (le_abs_self _) (le_max_right _ _)
    exact ⟨by linarith, by linarith⟩
  nlinarith [sq_abs (x - y), abs_nonneg (x - y)]

public theorem witnessPtR_bounds (i j : Fin 11) (hij : i ≠ j) :
    1 ≤ distSq (witnessPtR i) (witnessPtR j) ∧
    distSq (witnessPtR i) (witnessPtR j) ≤ z11 := by
  suffices hlt : ∀ a b : Fin 11, a.1 < b.1 →
      1 ≤ distSq (witnessPtR a) (witnessPtR b) ∧
      distSq (witnessPtR a) (witnessPtR b) ≤ z11 by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · exact hlt i j h
    · rw [distSq_comm]; exact hlt j i h
  intro a b hab
  have hchk0 : checkInactivePair a.1 b.1 = true := by
    have h1 := List.all_eq_true.mp all_inactive_pairs_ok a.1 (List.mem_range.mpr a.2)
    have h2 := List.all_eq_true.mp h1 b.1 (List.mem_range.mpr b.2)
    simpa [hab] using h2
  by_cases hu : isEdgeIn unitEdges a.1 b.1 = true
  · have hmem : (a.1, b.1) ∈ unitEdges := by
      unfold isEdgeIn at hu
      rcases List.any_eq_true.mp hu with ⟨⟨u, v⟩, hmem, heq⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rwa [heq.1, heq.2] at hmem
    have ha10 : a.1 < 10 := by
      have : ∀ p ∈ unitEdges, p.1 < 10 ∧ p.2 < 10 := by decide
      exact (this _ hmem).1
    have hb10 : b.1 < 10 := by
      have : ∀ p ∈ unitEdges, p.1 < 10 ∧ p.2 < 10 := by decide
      exact (this _ hmem).2
    simp only [witnessPtR, ha10, hb10, ↓reduceIte]
    rw [corePtR_unit_edge hmem]
    have hz1 : (1 : ℝ) ≤ z11 := le_trans (by unfold zLoR Z_LO_N Z_DEN; norm_num) z11_mem.1
    exact ⟨le_rfl, hz1⟩
  · by_cases hd : isEdgeIn diamEdges a.1 b.1 = true
    · have hmem : (a.1, b.1) ∈ diamEdges := by
        unfold isEdgeIn at hd
        rcases List.any_eq_true.mp hd with ⟨⟨u, v⟩, hmem, heq⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at heq
        rwa [heq.1, heq.2] at hmem
      have ha10 : a.1 < 10 := by
        have : ∀ p ∈ diamEdges, p.1 < 10 ∧ p.2 < 10 := by decide
        exact (this _ hmem).1
      have hb10 : b.1 < 10 := by
        have : ∀ p ∈ diamEdges, p.1 < 10 ∧ p.2 < 10 := by decide
        exact (this _ hmem).2
      simp only [witnessPtR, ha10, hb10, ↓reduceIte]
      rw [corePtR_diam_edge hmem]
      have hz1 : (1 : ℝ) ≤ z11 := le_trans (by unfold zLoR Z_LO_N Z_DEN; norm_num) z11_mem.1
      exact ⟨hz1, le_rfl⟩
    · unfold checkInactivePair at hchk0
      simp only [hu, hd, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
                 Bool.and_eq_true, decide_eq_true_eq] at hchk0
      rcases hchk0 with ⟨hsep, hdiam⟩
      have haB := witnessPtR_in_coreBox a
      have hbB := witnessPtR_in_coreBox b
      have hsc : (0 : ℝ) < (CORE_BOX_SCALE : ℝ) := by unfold CORE_BOX_SCALE; norm_num
      have hsc2 : (0 : ℝ) < (CORE_BOX_SCALE : ℝ) ^ 2 := pow_pos hsc 2
      have hxa : ((coreBoxAt a.1).xLo : ℝ) ≤ (witnessPtR a).1 * (CORE_BOX_SCALE : ℝ) ∧
          (witnessPtR a).1 * (CORE_BOX_SCALE : ℝ) ≤ ((coreBoxAt a.1).xHi : ℝ) :=
        ⟨(div_le_iff₀ hsc).mp haB.1, (le_div_iff₀ hsc).mp haB.2.1⟩
      have hya : ((coreBoxAt a.1).yLo : ℝ) ≤ (witnessPtR a).2 * (CORE_BOX_SCALE : ℝ) ∧
          (witnessPtR a).2 * (CORE_BOX_SCALE : ℝ) ≤ ((coreBoxAt a.1).yHi : ℝ) :=
        ⟨(div_le_iff₀ hsc).mp haB.2.2.1, (le_div_iff₀ hsc).mp haB.2.2.2⟩
      have hxb : ((coreBoxAt b.1).xLo : ℝ) ≤ (witnessPtR b).1 * (CORE_BOX_SCALE : ℝ) ∧
          (witnessPtR b).1 * (CORE_BOX_SCALE : ℝ) ≤ ((coreBoxAt b.1).xHi : ℝ) :=
        ⟨(div_le_iff₀ hsc).mp hbB.1, (le_div_iff₀ hsc).mp hbB.2.1⟩
      have hyb : ((coreBoxAt b.1).yLo : ℝ) ≤ (witnessPtR b).2 * (CORE_BOX_SCALE : ℝ) ∧
          (witnessPtR b).2 * (CORE_BOX_SCALE : ℝ) ≤ ((coreBoxAt b.1).yHi : ℝ) :=
        ⟨(div_le_iff₀ hsc).mp hbB.2.2.1, (le_div_iff₀ hsc).mp hbB.2.2.2⟩
      have hgx := intGap_sq_le hxa hxb
      have hgy := intGap_sq_le hya hyb
      have hrx := sq_le_intReach_sq hxa hxb
      have hry := sq_le_intReach_sq hya hyb
      have hsepR : (CORE_BOX_SCALE : ℝ) ^ 2 ≤
          (max 0 (max (((coreBoxAt a.1).xLo : ℝ) - ((coreBoxAt b.1).xHi : ℝ))
                      (((coreBoxAt b.1).xLo : ℝ) - ((coreBoxAt a.1).xHi : ℝ)))) ^ 2 +
          (max 0 (max (((coreBoxAt a.1).yLo : ℝ) - ((coreBoxAt b.1).yHi : ℝ))
                      (((coreBoxAt b.1).yLo : ℝ) - ((coreBoxAt a.1).yHi : ℝ)))) ^ 2 := by
        have h' : (((CORE_BOX_SCALE : Int) * CORE_BOX_SCALE : Int) : ℝ) ≤
            (((intMax 0 (intMax ((coreBoxAt a.1).xLo - (coreBoxAt b.1).xHi)
                ((coreBoxAt b.1).xLo - (coreBoxAt a.1).xHi))) *
              (intMax 0 (intMax ((coreBoxAt a.1).xLo - (coreBoxAt b.1).xHi)
                ((coreBoxAt b.1).xLo - (coreBoxAt a.1).xHi))) +
              (intMax 0 (intMax ((coreBoxAt a.1).yLo - (coreBoxAt b.1).yHi)
                ((coreBoxAt b.1).yLo - (coreBoxAt a.1).yHi))) *
              (intMax 0 (intMax ((coreBoxAt a.1).yLo - (coreBoxAt b.1).yHi)
                ((coreBoxAt b.1).yLo - (coreBoxAt a.1).yHi))) : Int) : ℝ) := by
          exact_mod_cast hsep
        simp only [Int.cast_add, Int.cast_mul, intMax_cast, Int.cast_sub, Int.cast_zero,
          Int.cast_natCast] at h'
        nlinarith
      have hdiamR : ((max |((coreBoxAt a.1).xHi : ℝ) - ((coreBoxAt b.1).xLo : ℝ)|
                          |((coreBoxAt b.1).xHi : ℝ) - ((coreBoxAt a.1).xLo : ℝ)|) ^ 2 +
                     (max |((coreBoxAt a.1).yHi : ℝ) - ((coreBoxAt b.1).yLo : ℝ)|
                          |((coreBoxAt b.1).yHi : ℝ) - ((coreBoxAt a.1).yLo : ℝ)|) ^ 2) *
                    (Z_DEN : ℝ) ≤ (Z_LO_N : ℝ) * (CORE_BOX_SCALE : ℝ) ^ 2 := by
        have h' : (((((intMax (Int.natAbs ((coreBoxAt a.1).xHi - (coreBoxAt b.1).xLo) : Int)
              (Int.natAbs ((coreBoxAt b.1).xHi - (coreBoxAt a.1).xLo) : Int)) *
            (intMax (Int.natAbs ((coreBoxAt a.1).xHi - (coreBoxAt b.1).xLo) : Int)
              (Int.natAbs ((coreBoxAt b.1).xHi - (coreBoxAt a.1).xLo) : Int)) +
            (intMax (Int.natAbs ((coreBoxAt a.1).yHi - (coreBoxAt b.1).yLo) : Int)
              (Int.natAbs ((coreBoxAt b.1).yHi - (coreBoxAt a.1).yLo) : Int)) *
            (intMax (Int.natAbs ((coreBoxAt a.1).yHi - (coreBoxAt b.1).yLo) : Int)
              (Int.natAbs ((coreBoxAt b.1).yHi - (coreBoxAt a.1).yLo) : Int))) *
            (Z_DEN : Int)) : Int) : ℝ) ≤
            ((((Z_LO_N : Int) * ((CORE_BOX_SCALE : Int) * CORE_BOX_SCALE)) : Int) : ℝ) := by
          exact_mod_cast hdiam
        simp only [Int.cast_add, Int.cast_mul, intMax_cast, Int.cast_natCast,
          natAbs_cast_eq_abs, Int.cast_sub] at h'
        nlinarith
      have hdsEq : distSq (witnessPtR a) (witnessPtR b) * (CORE_BOX_SCALE : ℝ) ^ 2 =
          ((witnessPtR a).1 * (CORE_BOX_SCALE : ℝ) - (witnessPtR b).1 * (CORE_BOX_SCALE : ℝ)) ^ 2 +
          ((witnessPtR a).2 * (CORE_BOX_SCALE : ℝ) - (witnessPtR b).2 * (CORE_BOX_SCALE : ℝ)) ^ 2 := by
        unfold distSq; ring
      constructor
      · nlinarith
      · have hzd : (0 : ℝ) < (Z_DEN : ℝ) := by unfold Z_DEN; norm_num
        have hzLo : (Z_LO_N : ℝ) ≤ z11 * (Z_DEN : ℝ) := by
          have := mul_le_mul_of_nonneg_right z11_mem.1 (le_of_lt hzd)
          unfold zLoR at this
          rwa [div_mul_cancel₀ _ (ne_of_gt hzd)] at this
        have hprod : distSq (witnessPtR a) (witnessPtR b) * (CORE_BOX_SCALE : ℝ) ^ 2 * (Z_DEN : ℝ) ≤
            z11 * (CORE_BOX_SCALE : ℝ) ^ 2 * (Z_DEN : ℝ) := by nlinarith
        have hpos : (0 : ℝ) < (CORE_BOX_SCALE : ℝ) ^ 2 * (Z_DEN : ℝ) := mul_pos hsc2 hzd
        nlinarith

@[expose] public noncomputable def toPlane (p : ℝ × ℝ) : Plane :=
  WithLp.toLp 2 ![p.1, p.2]

public theorem dist_toPlane (p q : ℝ × ℝ) :
    dist (toPlane p) (toPlane q) = Real.sqrt (distSq p q) := by
  rw [EuclideanSpace.dist_eq]
  simp only [toPlane, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sq_abs, distSq]

public theorem minDiam_11_le_D11 : minDiam 11 ≤ D11 := by
  let f : Fin 11 → Plane := fun i => toPlane (witnessPtR i)
  have hdist_ge : ∀ i j : Fin 11, i ≠ j → 1 ≤ dist (f i) (f j) := by
    intro i j hij
    dsimp only [f]; rw [dist_toPlane]
    have h1 := (witnessPtR_bounds i j hij).1
    exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hdist_le : ∀ i j : Fin 11, dist (f i) (f j) ≤ D11 := by
    intro i j
    by_cases hij : i = j
    · subst hij; simp [le_of_lt D11_pos]
    · dsimp only [f]; rw [dist_toPlane]
      exact Real.sqrt_le_sqrt (witnessPtR_bounds i j hij).2
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have h1 := hdist_ge i j hne
    rw [hij, dist_self] at h1
    linarith
  let B : Finset Plane := Finset.univ.image f
  have hB_card : B.card = 11 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hB_sep : IsSeparated' 1 (B : Set Plane) := by
    intro x hx y hy hxy
    simp only [B, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    rcases hx with ⟨i, rfl⟩
    rcases hy with ⟨j, rfl⟩
    have hij : i ≠ j := fun h => hxy (congrArg f h)
    rw [edist_dist]
    have h1 := hdist_ge i j hij
    calc (1 : ENNReal) = ENNReal.ofReal 1 := by simp
      _ ≤ ENNReal.ofReal (dist (f i) (f j)) := ENNReal.ofReal_le_ofReal h1
  have hB_mem : B ∈ separatedSets 11 := ⟨hB_card, hB_sep⟩
  have hB_diam : Metric.diam (B : Set Plane) ≤ D11 := by
    apply Metric.diam_le_of_forall_dist_le (le_of_lt D11_pos)
    intro x hx y hy
    simp only [B, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    rcases hx with ⟨i, rfl⟩
    rcases hy with ⟨j, rfl⟩
    exact hdist_le i j
  have hbdd : BddBelow (diamImage 11) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨S, _, rfl⟩
    exact Metric.diam_nonneg
  exact le_trans (csInf_le hbdd ⟨B, hB_mem, rfl⟩) hB_diam

end

end N11Gate2
