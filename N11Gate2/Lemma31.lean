module

public import N11Gate2.CoreAlgebra

/-!
# Gate 2A M3 (Part 2): Universal Huang `Lemma 3.1` Local Rigidity Across All 6 Frames

Proves `sorry`-free over `ℝ` that ANY configuration `P : Fin 11 → ℝ × ℝ` satisfying:
- `P 0 = (OFFSET, OFFSET)`, `P 1 = (OFFSET_PLUS_U, OFFSET)`
- `sStar ≤ distSq (P i) (P j) ≤ U2` for all `i ≠ j`
- strict minimum-distance excess `U2 / z11 < sStar` (corresponding to `diam < D11`)
satisfies `LocalFramesRefuted P` across ALL 6 diameter frames (`fIdx ∈ 0..5`) and ALL 4
Klein-4 reflections (`sx, sy ∈ {0, 1}`), discharging `Admissible11.hlocal` unconditionally!
-/

namespace N11Gate2

public section

/-! ### Similarity-Normalized Ideal Frame Coordinates `frameIdeal` -/

@[expose] public noncomputable def frameIdeal (fr : Frame10) (i : Nat) : ℝ × ℝ :=
  let pa := corePtR fr.fa
  let pb := corePtR fr.fb
  let vx := pb.1 - pa.1
  let vy := pb.2 - pa.2
  let dx := (corePtR i).1 - pa.1
  let dy := (corePtR i).2 - pa.2
  ((U : ℝ) * (dx * vx + dy * vy) / z11, (U : ℝ) * (dy * vx - dx * vy) / z11)

public theorem U_sq_eq_U2 : (U : ℝ) ^ 2 = (U2 : ℝ) := by
  unfold U U2; norm_num

public theorem frameIdeal_fa (fr : Frame10) : frameIdeal fr fr.fa = (0, 0) := by
  unfold frameIdeal; simp

public theorem frameIdeal_fb {fr : Frame10} (hd : (fr.fa, fr.fb) ∈ diamEdges) :
    frameIdeal fr fr.fb = ((U : ℝ), 0) := by
  have hds : distSq (corePtR fr.fa) (corePtR fr.fb) = z11 := corePtR_diam_edge hd
  have hv : ((corePtR fr.fb).1 - (corePtR fr.fa).1) ^ 2 +
      ((corePtR fr.fb).2 - (corePtR fr.fa).2) ^ 2 = z11 := by
    unfold distSq at hds; linarith
  have hz : z11 ≠ 0 := ne_of_gt z11_pos
  unfold frameIdeal
  ext <;> dsimp only
  · have hmul : ((corePtR fr.fb).1 - (corePtR fr.fa).1) * ((corePtR fr.fb).1 - (corePtR fr.fa).1) +
        ((corePtR fr.fb).2 - (corePtR fr.fa).2) * ((corePtR fr.fb).2 - (corePtR fr.fa).2) = z11 := by
      linarith
    rw [hmul, mul_div_cancel_right₀ _ hz]
  · ring

private theorem distSq_frameIdeal_alg {u z dx dy vx vy : ℝ} (hz : z ≠ 0) (hv : vx ^ 2 + vy ^ 2 = z) :
    (u * (dx * vx + dy * vy) / z) ^ 2 + (u * (dy * vx - dx * vy) / z) ^ 2 =
      u ^ 2 / z * (dx ^ 2 + dy ^ 2) := by
  have h1 : (dx * vx + dy * vy) ^ 2 + (dy * vx - dx * vy) ^ 2 = (dx ^ 2 + dy ^ 2) * (vx ^ 2 + vy ^ 2) := by
    ring
  rw [div_pow, div_pow, ← add_div, mul_pow, mul_pow, ← mul_add, h1, hv]
  have hz2 : z ^ 2 = z * z := sq z
  rw [hz2, ← mul_assoc, mul_div_mul_right _ _ hz]
  ring

public theorem distSq_frameIdeal {fr : Frame10} (hd : (fr.fa, fr.fb) ∈ diamEdges) (i j : Nat) :
    distSq (frameIdeal fr i) (frameIdeal fr j) =
      (U2 : ℝ) / z11 * distSq (corePtR i) (corePtR j) := by
  have hds : distSq (corePtR fr.fa) (corePtR fr.fb) = z11 := corePtR_diam_edge hd
  have hv : ((corePtR fr.fb).1 - (corePtR fr.fa).1) ^ 2 +
      ((corePtR fr.fb).2 - (corePtR fr.fa).2) ^ 2 = z11 := by
    unfold distSq at hds; linarith
  have hz : z11 ≠ 0 := ne_of_gt z11_pos
  unfold distSq frameIdeal; dsimp only
  rw [← U_sq_eq_U2]
  have hdx : (U : ℝ) * (((corePtR i).1 - (corePtR fr.fa).1) * ((corePtR fr.fb).1 - (corePtR fr.fa).1) +
        ((corePtR i).2 - (corePtR fr.fa).2) * ((corePtR fr.fb).2 - (corePtR fr.fa).2)) / z11 -
      (U : ℝ) * (((corePtR j).1 - (corePtR fr.fa).1) * ((corePtR fr.fb).1 - (corePtR fr.fa).1) +
        ((corePtR j).2 - (corePtR fr.fa).2) * ((corePtR fr.fb).2 - (corePtR fr.fa).2)) / z11 =
      (U : ℝ) * (((corePtR i).1 - (corePtR j).1) * ((corePtR fr.fb).1 - (corePtR fr.fa).1) +
        ((corePtR i).2 - (corePtR j).2) * ((corePtR fr.fb).2 - (corePtR fr.fa).2)) / z11 := by
    rw [← sub_div, ← mul_sub]; congr 2; ring
  have hdy : (U : ℝ) * (((corePtR i).2 - (corePtR fr.fa).2) * ((corePtR fr.fb).1 - (corePtR fr.fa).1) -
        ((corePtR i).1 - (corePtR fr.fa).1) * ((corePtR fr.fb).2 - (corePtR fr.fa).2)) / z11 -
      (U : ℝ) * (((corePtR j).2 - (corePtR fr.fa).2) * ((corePtR fr.fb).1 - (corePtR fr.fa).1) -
        ((corePtR j).1 - (corePtR fr.fa).1) * ((corePtR fr.fb).2 - (corePtR fr.fa).2)) / z11 =
      (U : ℝ) * (((corePtR i).2 - (corePtR j).2) * ((corePtR fr.fb).1 - (corePtR fr.fa).1) -
        ((corePtR i).1 - (corePtR j).1) * ((corePtR fr.fb).2 - (corePtR fr.fa).2)) / z11 := by
    rw [← sub_div, ← mul_sub]; congr 2; ring
  rw [hdx, hdy]
  exact distSq_frameIdeal_alg hz hv

public theorem frameIdeal_unit_edge {fr : Frame10} (hd : (fr.fa, fr.fb) ∈ diamEdges)
    {i j : Nat} (hu : (i, j) ∈ unitEdges) :
    distSq (frameIdeal fr i) (frameIdeal fr j) = (U2 : ℝ) / z11 := by
  rw [distSq_frameIdeal hd, corePtR_unit_edge hu, mul_one]

public theorem frameIdeal_diam_edge {fr : Frame10} (hd : (fr.fa, fr.fb) ∈ diamEdges)
    {i j : Nat} (he : (i, j) ∈ diamEdges) :
    distSq (frameIdeal fr i) (frameIdeal fr j) = (U2 : ℝ) := by
  rw [distSq_frameIdeal hd, corePtR_diam_edge he, div_mul_cancel₀ _ (ne_of_gt z11_pos)]

/-! ### Exact `±1` Enclosure of `frameIdeal` Around Integer Frame Centers (All 60 Points) -/

private theorem natAbs_cast_eq_abs' (a : Int) : ((Int.natAbs a : Nat) : ℝ) = |(a : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

public theorem checkFrameCoordPt_sound {fr : Frame10} {i : Nat} {cx cy : Int}
    {c : FrameCoordCert} (hchk : checkFrameCoordPt fr.fa fr.fb i cx cy c = true) :
    |(frameIdeal fr i).1 - (cx : ℝ)| ≤ 1 ∧ |(frameIdeal fr i).2 - (cy : ℝ)| ≤ 1 := by
  unfold checkFrameCoordPt at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hdx_pos, hax_len⟩, hidX⟩, ⟨⟨hdy_pos, hay_len⟩, hidY⟩⟩, hokX⟩, hokY⟩
  set du := polySubZ (coreU96 i) (coreU96 fr.fa)
  set dv := polySubZ (coreV96 i) (coreV96 fr.fa)
  set vu := polySubZ (coreU96 fr.fb) (coreU96 fr.fa)
  set vv := polySubZ (coreV96 fr.fb) (coreV96 fr.fa)
  set numX := polyAddZ (polyAddZ (polyScaleZ 2 (polyMulZ du vu)) (polyScaleZ 2 (polyMulZ dv vv)))
      (polyAddZ (polyMulZ du vv) (polyMulZ dv vu))
  set numY := polySubZ (polyMulZ dv vu) (polyMulZ du vv)
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnumX_eq : ((corePtR i).1 - (corePtR fr.fa).1) * ((corePtR fr.fb).1 - (corePtR fr.fa).1) +
      ((corePtR i).2 - (corePtR fr.fa).2) * ((corePtR fr.fb).2 - (corePtR fr.fa).2) =
      evalZ numX z11 / 18432 := by
    unfold corePtR
    dsimp only [numX, du, dv, vu, vv]
    simp only [evalZ_add, evalZ_scale, evalZ_mul, evalZ_sub]
    push_cast
    linear_combination (evalZ (coreV96 i) z11 - evalZ (coreV96 fr.fa) z11) *
      (evalZ (coreV96 fr.fb) z11 - evalZ (coreV96 fr.fa) z11) / 36864 * hs3
  have hnumY_eq : ((corePtR i).2 - (corePtR fr.fa).2) * ((corePtR fr.fb).1 - (corePtR fr.fa).1) -
      ((corePtR i).1 - (corePtR fr.fa).1) * ((corePtR fr.fb).2 - (corePtR fr.fa).2) =
      evalZ numY z11 * Real.sqrt 3 / 18432 := by
    unfold corePtR
    dsimp only [numY, du, dv, vu, vv]
    simp only [evalZ_sub, evalZ_mul]
    ring
  have hz_ne : z11 ≠ 0 := ne_of_gt z11_pos
  have hdxR : (0 : ℝ) < (c.dx : ℝ) := by exact_mod_cast hdx_pos
  have hdyR : (0 : ℝ) < (c.dy : ℝ) := by exact_mod_cast hdy_pos
  have hEqX := evalZ_eq_of_polyEqZ hidX z11
  rw [evalZ_sub, evalZ_scale, evalZ_mul] at hEqX
  have hp11 : evalZ P11Z z11 = 0 := P11_z11
  rw [hp11, mul_zero] at hEqX
  simp only [evalZ, evalZ_scale, Int.cast_mul, Int.cast_natCast, Int.cast_zero, zero_add] at hEqX
  have hfx : (frameIdeal fr i).1 = evalZ c.ax z11 / (c.dx : ℝ) := by
    unfold frameIdeal; dsimp only; rw [hnumX_eq]
    have h1 : (c.dx : ℝ) * (U : ℝ) * evalZ numX z11 = 18432 * z11 * evalZ c.ax z11 := by
      push_cast at hEqX; linarith
    field_simp [hz_ne, ne_of_gt hdxR]
    linarith
  have hEqY := evalZ_eq_of_polyEqZ hidY z11
  rw [evalZ_sub, evalZ_scale, evalZ_mul, hp11, mul_zero] at hEqY
  simp only [evalZ, evalZ_scale, Int.cast_mul, Int.cast_natCast, Int.cast_zero, zero_add] at hEqY
  have hfy : (frameIdeal fr i).2 = evalZ c.ay z11 * Real.sqrt 3 / (c.dy : ℝ) := by
    unfold frameIdeal; dsimp only; rw [hnumY_eq]
    have h1 : (c.dy : ℝ) * (U : ℝ) * evalZ numY z11 = 18432 * z11 * evalZ c.ay z11 := by
      push_cast at hEqY; linarith
    field_simp [hz_ne, ne_of_gt hdyR]
    linarith
  have hzd : (0 : ℝ) < ((Z_DEN : Int) : ℝ) := by unfold Z_DEN; norm_num
  have hsd : (0 : ℝ) < (S3_DEN : ℝ) := by unfold S3_DEN; norm_num
  have hzLo0 : (0 : ℝ) ≤ ((Z_LO_N : Int) : ℝ) := by unfold Z_LO_N; norm_num
  have hz11_lo : ((Z_LO_N : Int) : ℝ) / ((Z_DEN : Int) : ℝ) ≤ z11 := by
    simp only [Int.cast_natCast]; exact z11_mem.1
  have hz11_hi : z11 ≤ ((Z_HI_N : Int) : ℝ) / ((Z_DEN : Int) : ℝ) := by
    simp only [Int.cast_natCast]; exact z11_mem.2
  have hzd3 : (0 : ℝ) < (Z_DEN : ℝ) ^ 3 := pow_pos (by simpa using hzd) 3
  constructor
  · rw [hfx]
    have hbx := evalZ_cubic_abs_sub_le hax_len hzd hz11_lo hz11_hi hzLo0
    simp only [Int.cast_natCast] at hbx
    have hokXR : |(evalCubicNum c.ax Z_LO_N Z_DEN : ℝ) -
        (cx : ℝ) * (Z_DEN : ℝ) ^ 3 * (c.dx : ℝ)| +
        (cubicErrNum c.ax Z_LO_N Z_HI_N Z_DEN : ℝ) ≤
        (Z_DEN : ℝ) ^ 3 * (c.dx : ℝ) := by
      have h' : ((((Int.natAbs (evalCubicNum c.ax Z_LO_N Z_DEN -
          cx * ((Z_DEN : Int) * Z_DEN * Z_DEN) * c.dx) : Nat) : Int) +
          cubicErrNum c.ax Z_LO_N Z_HI_N Z_DEN : Int) : ℝ) ≤
          ((((Z_DEN : Int) * Z_DEN * Z_DEN * c.dx) : Int) : ℝ) := by exact_mod_cast hokX
      push_cast at h'
      have heq1 : (Z_DEN : ℝ) * (Z_DEN : ℝ) * (Z_DEN : ℝ) = (Z_DEN : ℝ) ^ 3 := by ring
      rw [heq1] at h'
      linarith
    have htri : |evalZ c.ax z11 * (Z_DEN : ℝ) ^ 3 -
        (cx : ℝ) * (Z_DEN : ℝ) ^ 3 * (c.dx : ℝ)| ≤
        (Z_DEN : ℝ) ^ 3 * (c.dx : ℝ) := by
      have hsplit : evalZ c.ax z11 * (Z_DEN : ℝ) ^ 3 -
          (cx : ℝ) * (Z_DEN : ℝ) ^ 3 * (c.dx : ℝ) =
          (evalZ c.ax z11 * (Z_DEN : ℝ) ^ 3 - (evalCubicNum c.ax Z_LO_N Z_DEN : ℝ)) +
          ((evalCubicNum c.ax Z_LO_N Z_DEN : ℝ) -
           (cx : ℝ) * (Z_DEN : ℝ) ^ 3 * (c.dx : ℝ)) := by ring
      rw [hsplit]
      exact le_trans (abs_add_le _ _) (by linarith)
    have hden : (0 : ℝ) < (Z_DEN : ℝ) ^ 3 * (c.dx : ℝ) := mul_pos hzd3 hdxR
    have hfac : (evalZ c.ax z11 / (c.dx : ℝ) - (cx : ℝ)) *
        ((Z_DEN : ℝ) ^ 3 * (c.dx : ℝ)) =
        evalZ c.ax z11 * (Z_DEN : ℝ) ^ 3 -
        (cx : ℝ) * (Z_DEN : ℝ) ^ 3 * (c.dx : ℝ) := by
      field_simp [ne_of_gt hdxR]
    have habs : |evalZ c.ax z11 / (c.dx : ℝ) - (cx : ℝ)| *
        ((Z_DEN : ℝ) ^ 3 * (c.dx : ℝ)) ≤ 1 * ((Z_DEN : ℝ) ^ 3 * (c.dx : ℝ)) := by
      rw [← abs_of_pos hden, ← abs_mul, hfac, abs_of_pos hden, one_mul]; exact htri
    exact le_of_mul_le_mul_right habs hden
  · rw [hfy]
    have hby := evalZ_cubic_abs_sub_le hay_len hzd hz11_lo hz11_hi hzLo0
    simp only [Int.cast_natCast] at hby
    set A := evalZ c.ay z11 * (Z_DEN : ℝ) ^ 3
    set V := (evalCubicNum c.ay Z_LO_N Z_DEN : ℝ)
    set E := (cubicErrNum c.ay Z_LO_N Z_HI_N Z_DEN : ℝ)
    set S := Real.sqrt 3 * (S3_DEN : ℝ)
    have hS_bounds : (S3_LO_N : ℝ) ≤ S ∧ S ≤ (S3_HI_N : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right sqrt3_mem.1 (le_of_lt hsd)
      have h2 := mul_le_mul_of_nonneg_right sqrt3_mem.2 (le_of_lt hsd)
      unfold s3LoR at h1
      unfold s3HiR at h2
      have hne : (S3_DEN : ℝ) ≠ 0 := by unfold S3_DEN; norm_num
      rw [div_mul_cancel₀ _ hne] at h1 h2
      exact ⟨h1, h2⟩
    have hS0 : 0 ≤ S := mul_nonneg (Real.sqrt_nonneg 3) (le_of_lt hsd)
    have hokYR : |V * (S3_LO_N : ℝ) -
        (cy : ℝ) * (Z_DEN : ℝ) ^ 3 * (S3_DEN : ℝ) * (c.dy : ℝ)| +
        E * (S3_HI_N : ℝ) +
        |V| * ((S3_HI_N : ℝ) - (S3_LO_N : ℝ)) ≤
        (Z_DEN : ℝ) ^ 3 * (S3_DEN : ℝ) * (c.dy : ℝ) := by
      have h' : ((((Int.natAbs (evalCubicNum c.ay Z_LO_N Z_DEN * (S3_LO_N : Int) -
          cy * ((Z_DEN : Int) * Z_DEN * Z_DEN) * (S3_DEN : Int) * c.dy) : Nat) : Int) +
          cubicErrNum c.ay Z_LO_N Z_HI_N Z_DEN * (S3_HI_N : Int) +
          ((Int.natAbs (evalCubicNum c.ay Z_LO_N Z_DEN) : Nat) : Int) *
            ((S3_HI_N : Int) - (S3_LO_N : Int)) : Int) : ℝ) ≤
          ((((Z_DEN : Int) * Z_DEN * Z_DEN * (S3_DEN : Int) * c.dy) : Int) : ℝ) := by
        exact_mod_cast hokY
      push_cast at h'
      have heq1 : (Z_DEN : ℝ) * (Z_DEN : ℝ) * (Z_DEN : ℝ) = (Z_DEN : ℝ) ^ 3 := by ring
      rw [heq1] at h'
      dsimp only [V, E]; linarith
    have hsplit : A * S - (cy : ℝ) * (Z_DEN : ℝ) ^ 3 * (S3_DEN : ℝ) * (c.dy : ℝ) =
        ((A - V) * S + V * (S - (S3_LO_N : ℝ))) +
        (V * (S3_LO_N : ℝ) -
         (cy : ℝ) * (Z_DEN : ℝ) ^ 3 * (S3_DEN : ℝ) * (c.dy : ℝ)) := by ring
    have hterm1 : |(A - V) * S| ≤ E * (S3_HI_N : ℝ) := by
      rw [abs_mul, abs_of_nonneg hS0]
      have hE0 : 0 ≤ E := le_trans (abs_nonneg _) hby
      exact mul_le_mul hby hS_bounds.2 hS0 hE0
    have hterm2 : |V * (S - (S3_LO_N : ℝ))| ≤
        |V| * ((S3_HI_N : ℝ) - (S3_LO_N : ℝ)) := by
      rw [abs_mul, abs_of_nonneg (by linarith [hS_bounds.1] : 0 ≤ S - (S3_LO_N : ℝ))]
      exact mul_le_mul_of_nonneg_left (by linarith [hS_bounds.2]) (abs_nonneg V)
    have htri : |A * S - (cy : ℝ) * (Z_DEN : ℝ) ^ 3 * (S3_DEN : ℝ) * (c.dy : ℝ)| ≤
        (Z_DEN : ℝ) ^ 3 * (S3_DEN : ℝ) * (c.dy : ℝ) := by
      rw [hsplit]
      have h1 := abs_add_le ((A - V) * S + V * (S - (S3_LO_N : ℝ)))
        (V * (S3_LO_N : ℝ) -
         (cy : ℝ) * (Z_DEN : ℝ) ^ 3 * (S3_DEN : ℝ) * (c.dy : ℝ))
      have h2 := abs_add_le ((A - V) * S) (V * (S - (S3_LO_N : ℝ)))
      linarith [h1, h2, hterm1, hterm2, hokYR]
    have hden : (0 : ℝ) < (Z_DEN : ℝ) ^ 3 * (S3_DEN : ℝ) * (c.dy : ℝ) :=
      mul_pos (mul_pos hzd3 hsd) hdyR
    have hfac : (evalZ c.ay z11 * Real.sqrt 3 / (c.dy : ℝ) - (cy : ℝ)) *
        ((Z_DEN : ℝ) ^ 3 * (S3_DEN : ℝ) * (c.dy : ℝ)) =
        A * S - (cy : ℝ) * (Z_DEN : ℝ) ^ 3 * (S3_DEN : ℝ) * (c.dy : ℝ) := by
      dsimp only [A, S]; field_simp [ne_of_gt hdyR]
    have habs : |evalZ c.ay z11 * Real.sqrt 3 / (c.dy : ℝ) - (cy : ℝ)| *
        ((Z_DEN : ℝ) ^ 3 * (S3_DEN : ℝ) * (c.dy : ℝ)) ≤
        1 * ((Z_DEN : ℝ) ^ 3 * (S3_DEN : ℝ) * (c.dy : ℝ)) := by
      rw [← abs_of_pos hden, ← abs_mul, hfac, abs_of_pos hden, one_mul]; exact htri
    exact le_of_mul_le_mul_right habs hden

private theorem nat_beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (beq_eq_true hb) h

public theorem frame_ideal_near_centers {fIdx : Nat} {fr : Frame10}
    (hfr : getFrame fIdx = some fr) {i : Nat} (hi : i < 10) :
    let pt := frameCenterAt fr i
    |(frameIdeal fr i).1 - ((pt.x : ℝ) - (OFFSET : ℝ))| ≤ 1 ∧
    |(frameIdeal fr i).2 - ((pt.y : ℝ) - (OFFSET : ℝ))| ≤ 1 := by
  have hf6 : fIdx < 6 := by
    by_contra hge
    have hgt : 5 < fIdx := by omega
    have hnone : getFrame fIdx = none := by
      unfold getFrame
      have h1 : Nat.ble fIdx 2 = false := by
        cases h : Nat.ble fIdx 2
        · rfl
        · exfalso; have := ble_eq_true h; omega
      have h3 : Nat.beq fIdx 3 = false := nat_beq_false (by omega)
      have h4 : Nat.beq fIdx 4 = false := nat_beq_false (by omega)
      have h5 : Nat.beq fIdx 5 = false := nat_beq_false (by omega)
      simp [h1, h3, h4, h5]
    rw [hnone] at hfr; cases hfr
  have hchk := List.all_eq_true.mp all_frame_coords_ok fIdx (List.mem_range.mpr hf6)
  unfold checkFrameCoords at hchk
  rw [hfr] at hchk; dsimp only at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  have hi_chk := List.all_eq_true.mp hchk.2 i (List.mem_range.mpr hi)
  cases hcc : (getFrameCoordCerts fIdx)[i]? with
  | none => rw [hcc] at hi_chk; cases hi_chk
  | some cc =>
    rw [hcc] at hi_chk
    have h := checkFrameCoordPt_sound hi_chk
    push_cast at h
    exact h

/-! ### `List.foldl` Algebraic Helpers for `checkLemma31Dir` -/

private theorem foldl_add_int {α : Type*} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun s x => s + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

private theorem foldl_add_nat {α : Type*} (l : List α) (f : α → Nat) (init : Nat) :
    l.foldl (fun s x => s + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

private theorem sum_cast_int_real (l : List Int) : ((l.sum : Int) : ℝ) = (l.map (fun x => (x : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem sum_cast_nat_real (l : List Nat) : ((l.sum : Nat) : ℝ) = (l.map (fun x => (x : ℝ))).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem sum_list_add_real {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem sum_list_mul_right {α : Type*} (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun x => f x * c).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem sum_list_le {α : Type*} (l : List α) (f g : α → ℝ) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x (List.mem_cons_self ..)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    linarith

private theorem abs_sum_list_le {α : Type*} (l : List α) (f : α → ℝ) :
    |(l.map f).sum| ≤ (l.map fun x => |f x|).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact le_trans (abs_add_le _ _) (by linarith)

/-! ### Core Huang `Lemma 3.1` Linear-Algebraic Contradiction (All 6 Frames) -/

private theorem frame_meta_ok {fIdx : Nat} {fr : Frame10} (hfr : getFrame fIdx = some fr) :
    fIdx < 6 ∧ fr.fa < 10 ∧ fr.fb < 10 ∧ fr.fa ≠ fr.fb ∧
    (fr.fa, fr.fb) ∈ diamEdges ∧
    (∀ i < 10, (frameCenterAt fr i).x ≤ FIVE_U ∧ (frameCenterAt fr i).y ≤ FOUR_U) := by
  have hf6 : fIdx < 6 := by
    by_contra hge
    have hgt : 5 < fIdx := by omega
    have hnone : getFrame fIdx = none := by
      unfold getFrame
      have h1 : Nat.ble fIdx 2 = false := by
        cases h : Nat.ble fIdx 2
        · rfl
        · exfalso; have := ble_eq_true h; omega
      have h3 : Nat.beq fIdx 3 = false := nat_beq_false (by omega)
      have h4 : Nat.beq fIdx 4 = false := nat_beq_false (by omega)
      have h5 : Nat.beq fIdx 5 = false := nat_beq_false (by omega)
      simp [h1, h3, h4, h5]
    rw [hnone] at hfr; cases hfr
  have hchk := List.all_eq_true.mp all_frame_centers_bounds_ok fIdx (List.mem_range.mpr hf6)
  unfold checkFrameCentersBounds at hchk
  rw [hfr] at hchk; dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hchk
  rcases hchk with ⟨⟨⟨⟨hfa, hfb⟩, hne⟩, hdiam⟩, hpts⟩
  have hmem : (fr.fa, fr.fb) ∈ diamEdges := by
    unfold isEdgeIn at hdiam
    rcases List.any_eq_true.mp hdiam with ⟨⟨u, v⟩, hm, heq⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at heq
    rwa [heq.1, heq.2] at hm
  refine ⟨hf6, hfa, hfb, hne, hmem, ?_⟩
  intro i hi
  have hi_ok := List.all_eq_true.mp hpts i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hi_ok
  exact hi_ok

private theorem sum_range16_single_edge (fr : Frame10) (δ : Nat → ℝ × ℝ)
    (hfa : fr.fa < 10) (hfb : fr.fb < 10) (hfab : fr.fa ≠ fr.fb)
    (hδa : δ fr.fa = (0, 0)) (hδb : δ fr.fb = (0, 0))
    {ei ej : Nat} (hei : ei < 10) (hej : ej < 10) (heij : ei ≠ ej) (sgn : Int) :
    let moving := frameMovingPts fr.fa fr.fb
    ((List.range 16).map fun col =>
      let pt := moving.getD (col / 2) 0
      let dAx := col % 2
      let coeffCol : Int :=
        if pt == ei || pt == ej then
          let other := ei + ej - pt
          let cp := frameCenterAt fr pt
          let co := frameCenterAt fr other
          let delta : Int :=
            if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
          sgn * 2 * delta
        else 0
      (coeffCol : ℝ) * (if dAx = 0 then (δ pt).1 else (δ pt).2)).sum =
    (sgn : ℝ) * 2 *
      ((((frameCenterAt fr ei).x : ℝ) - ((frameCenterAt fr ej).x : ℝ)) * ((δ ei).1 - (δ ej).1) +
       (((frameCenterAt fr ei).y : ℝ) - ((frameCenterAt fr ej).y : ℝ)) * ((δ ei).2 - (δ ej).2)) := by
  intro moving
  have hlen : moving.length = 8 := by
    have : ∀ a b : Fin 10, a.1 ≠ b.1 → (frameMovingPts a.1 b.1).length = 8 := by decide
    exact this ⟨fr.fa, hfa⟩ ⟨fr.fb, hfb⟩ hfab
  have hnodup : moving.Nodup := List.Nodup.filter _ List.nodup_range
  have hmem_iff : ∀ p, p ∈ moving ↔ p < 10 ∧ p ≠ fr.fa ∧ p ≠ fr.fb := by
    intro p; simp [moving, frameMovingPts]
  have hsplit : ∀ (f : Nat → ℝ),
      ((List.range 16).map fun col => f col).sum =
      ((List.range 8).map fun idx => f (2 * idx) + f (2 * idx + 1)).sum := by
    intro f; simp [List.range_succ]; ring
  rw [hsplit]
  have hpair : ∀ (idx : Nat), idx < 8 →
      let pt := moving.getD idx 0
      let fx (p : Nat) : ℝ :=
        ((if p == ei || p == ej then
            let other := ei + ej - p
            sgn * 2 * (((frameCenterAt fr p).x : Int) - ((frameCenterAt fr other).x : Int))
          else 0 : Int) : ℝ) * (δ p).1
      let fy (p : Nat) : ℝ :=
        ((if p == ei || p == ej then
            let other := ei + ej - p
            sgn * 2 * (((frameCenterAt fr p).y : Int) - ((frameCenterAt fr other).y : Int))
          else 0 : Int) : ℝ) * (δ p).2
      ((if pt == ei || pt == ej then
          let other := ei + ej - pt
          sgn * 2 * (((frameCenterAt fr pt).x : Int) - ((frameCenterAt fr other).x : Int))
        else 0 : Int) : ℝ) * (δ pt).1 +
      ((if pt == ei || pt == ej then
          let other := ei + ej - pt
          sgn * 2 * (((frameCenterAt fr pt).y : Int) - ((frameCenterAt fr other).y : Int))
        else 0 : Int) : ℝ) * (δ pt).2 = fx pt + fy pt := fun _ _ => rfl
  let g (p : Nat) : ℝ :=
    ((if p == ei || p == ej then
        let other := ei + ej - p
        sgn * 2 * (((frameCenterAt fr p).x : Int) - ((frameCenterAt fr other).x : Int))
      else 0 : Int) : ℝ) * (δ p).1 +
    ((if p == ei || p == ej then
        let other := ei + ej - p
        sgn * 2 * (((frameCenterAt fr p).y : Int) - ((frameCenterAt fr other).y : Int))
      else 0 : Int) : ℝ) * (δ p).2
  have hsum_idx : ((List.range 8).map fun idx =>
      ((if moving.getD (2 * idx / 2) 0 == ei || moving.getD (2 * idx / 2) 0 == ej then
          let pt := moving.getD (2 * idx / 2) 0
          let other := ei + ej - pt
          let cp := frameCenterAt fr pt
          let co := frameCenterAt fr other
          let delta : Int :=
            if (2 * idx) % 2 == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
          sgn * 2 * delta
        else 0 : Int) : ℝ) * (if (2 * idx) % 2 = 0 then (δ (moving.getD (2 * idx / 2) 0)).1
                              else (δ (moving.getD (2 * idx / 2) 0)).2) +
      ((if moving.getD ((2 * idx + 1) / 2) 0 == ei || moving.getD ((2 * idx + 1) / 2) 0 == ej then
          let pt := moving.getD ((2 * idx + 1) / 2) 0
          let other := ei + ej - pt
          let cp := frameCenterAt fr pt
          let co := frameCenterAt fr other
          let delta : Int :=
            if (2 * idx + 1) % 2 == 0 then (cp.x : Int) - (co.x : Int)
            else (cp.y : Int) - (co.y : Int)
          sgn * 2 * delta
        else 0 : Int) : ℝ) * (if (2 * idx + 1) % 2 = 0 then (δ (moving.getD ((2 * idx + 1) / 2) 0)).1
                              else (δ (moving.getD ((2 * idx + 1) / 2) 0)).2)).sum =
      (moving.map g).sum := by
    have hmap : moving = (List.range 8).map (fun idx => moving.getD idx 0) := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi1 hi2
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
    conv_rhs => rw [hmap, List.map_map]
    exact congrArg List.sum (List.map_congr_left fun idx _ => by
      have hdiv0 : 2 * idx / 2 = idx := by omega
      have hdiv1 : (2 * idx + 1) / 2 = idx := by omega
      have hmod0 : (2 * idx) % 2 = 0 := by omega
      have hmod1 : (2 * idx + 1) % 2 = 1 := by omega
      simp [g, hdiv0, hdiv1, hmod0, hmod1])
  rw [hsum_idx]
  have hzero_other : ∀ p, p ≠ ei → p ≠ ej → g p = 0 := by
    intro p hp1 hp2
    dsimp only [g]
    have hb : (p == ei || p == ej) = false := by
      simp [beq_eq_false_iff_ne.mpr hp1, beq_eq_false_iff_ne.mpr hp2]
    simp [hb]
  have hg_a : g fr.fa = 0 := by dsimp only [g]; rw [hδa]; simp
  have hg_b : g fr.fb = 0 := by dsimp only [g]; rw [hδb]; simp
  have hsum_nodup : ∀ (l : List Nat), l.Nodup →
      (l.map g).sum = (if ei ∈ l then g ei else 0) + (if ej ∈ l then g ej else 0) := by
    intro l hnd
    induction l with
    | nil => simp
    | cons x xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hx_not, hxs⟩
      simp only [List.map_cons, List.sum_cons, ih hxs, List.mem_cons]
      by_cases hxi : ei = x
      · subst hxi
        have hxj : ej ≠ ei := Ne.symm heij
        simp [hx_not, hxj]
      · by_cases hxj : ej = x
        · subst hxj
          simp [hx_not, hxi]; ring
        · simp [hxi, hxj, hzero_other x (Ne.symm hxi) (Ne.symm hxj)]
  rw [hsum_nodup moving hnodup]
  have hgei : (if ei ∈ moving then g ei else 0) = g ei := by
    split_ifs with hm
    · rfl
    · have : ei = fr.fa ∨ ei = fr.fb := by
        have := (hmem_iff ei).not.mp hm; omega
      rcases this with rfl | rfl <;> [exact hg_a.symm; exact hg_b.symm]
  have hgej : (if ej ∈ moving then g ej else 0) = g ej := by
    split_ifs with hm
    · rfl
    · have : ej = fr.fa ∨ ej = fr.fb := by
        have := (hmem_iff ej).not.mp hm; omega
      rcases this with rfl | rfl <;> [exact hg_a.symm; exact hg_b.symm]
  rw [hgei, hgej]
  dsimp only [g]
  have hsub1 : ei + ej - ei = ej := by omega
  have hsub2 : ei + ej - ej = ei := by omega
  simp only [beq_self_eq_true, Bool.true_or, Bool.or_true, ↓reduceIte, hsub1, hsub2]
  push_cast
  ring

private theorem sum_range16_weighted_edges (fr : Frame10) (δ : Nat → ℝ × ℝ)
    (hfa : fr.fa < 10) (hfb : fr.fb < 10) (hfab : fr.fa ≠ fr.fb)
    (hδa : δ fr.fa = (0, 0)) (hδb : δ fr.fb = (0, 0))
    (es : List (Nat × Nat × Nat × Int))
    (hes : ∀ t ∈ es, t.2.1 < 10 ∧ t.2.2.1 < 10 ∧ t.2.1 ≠ t.2.2.1) :
    let moving := frameMovingPts fr.fa fr.fb
    ((List.range 16).map fun col =>
      let pt := moving.getD (col / 2) 0
      let dAx := col % 2
      let tot := es.foldl (fun s (coeff, ei, ej, sgn) =>
        if pt == ei || pt == ej then
          let other := ei + ej - pt
          let cp := frameCenterAt fr pt
          let co := frameCenterAt fr other
          let delta : Int :=
            if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
          s + (coeff : Int) * sgn * 2 * delta
        else s) (0 : Int)
      (tot : ℝ) * (if dAx = 0 then (δ pt).1 else (δ pt).2)).sum =
    (es.map fun (coeff, ei, ej, sgn) =>
      (coeff : ℝ) * ((sgn : ℝ) * 2 *
        ((((frameCenterAt fr ei).x : ℝ) - ((frameCenterAt fr ej).x : ℝ)) * ((δ ei).1 - (δ ej).1) +
         (((frameCenterAt fr ei).y : ℝ) - ((frameCenterAt fr ej).y : ℝ)) * ((δ ei).2 - (δ ej).2)))).sum := by
  intro moving
  induction es with
  | nil => simp
  | cons hd tl ih =>
    rcases hd with ⟨coeff, ei, ej, sgn⟩
    have hhd := hes (coeff, ei, ej, sgn) (List.mem_cons_self ..)
    have htl := ih (fun t ht => hes t (List.mem_cons_of_mem _ ht))
    simp only [List.map_cons, List.sum_cons]
    have hcol : ∀ col : Nat,
        let pt := moving.getD (col / 2) 0
        let dAx := col % 2
        let term (t : Nat × Nat × Nat × Int) : Int :=
          match t with
          | (c, a, b, sg) =>
            if pt == a || pt == b then
              let other := a + b - pt
              let cp := frameCenterAt fr pt
              let co := frameCenterAt fr other
              let delta : Int :=
                if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
              (c : Int) * sg * 2 * delta
            else 0
        (((coeff, ei, ej, sgn) :: tl).foldl (fun s t => s + term t) 0 : Int) =
          term (coeff, ei, ej, sgn) + tl.foldl (fun s t => s + term t) 0 := by
      intro col; dsimp only; rw [foldl_add_int, foldl_add_int]; simp [List.map_cons, List.sum_cons]
    have hfold_eq : ∀ (l : List (Nat × Nat × Nat × Int)) (pt dAx : Nat),
        l.foldl (fun s (c, a, b, sg) =>
          if pt == a || pt == b then
            let other := a + b - pt
            let cp := frameCenterAt fr pt
            let co := frameCenterAt fr other
            let delta : Int :=
              if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
            s + (c : Int) * sg * 2 * delta
          else s) (0 : Int) =
        l.foldl (fun s (c, a, b, sg) => s +
          if pt == a || pt == b then
            let other := a + b - pt
            let cp := frameCenterAt fr pt
            let co := frameCenterAt fr other
            let delta : Int :=
              if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
            (c : Int) * sg * 2 * delta
          else 0) (0 : Int) := by
      intro l pt dAx
      congr 1; funext s ⟨c, a, b, sg⟩
      by_cases h : (pt == a || pt == b) = true <;> simp [h]
    have hstep : ((List.range 16).map fun col =>
        let pt := moving.getD (col / 2) 0
        let dAx := col % 2
        let tot := ((coeff, ei, ej, sgn) :: tl).foldl (fun s (c, a, b, sg) =>
          if pt == a || pt == b then
            let other := a + b - pt
            let cp := frameCenterAt fr pt
            let co := frameCenterAt fr other
            let delta : Int :=
              if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
            s + (c : Int) * sg * 2 * delta
          else s) (0 : Int)
        (tot : ℝ) * (if dAx = 0 then (δ pt).1 else (δ pt).2)).sum =
      (coeff : ℝ) * ((List.range 16).map fun col =>
        let pt := moving.getD (col / 2) 0
        let dAx := col % 2
        let coeffCol : Int :=
          if pt == ei || pt == ej then
            let other := ei + ej - pt
            let cp := frameCenterAt fr pt
            let co := frameCenterAt fr other
            let delta : Int :=
              if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
            sgn * 2 * delta
          else 0
        (coeffCol : ℝ) * (if dAx = 0 then (δ pt).1 else (δ pt).2)).sum +
      ((List.range 16).map fun col =>
        let pt := moving.getD (col / 2) 0
        let dAx := col % 2
        let tot := tl.foldl (fun s (c, a, b, sg) =>
          if pt == a || pt == b then
            let other := a + b - pt
            let cp := frameCenterAt fr pt
            let co := frameCenterAt fr other
            let delta : Int :=
              if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
            s + (c : Int) * sg * 2 * delta
          else s) (0 : Int)
        (tot : ℝ) * (if dAx = 0 then (δ pt).1 else (δ pt).2)).sum := by
      have hmulL : (coeff : ℝ) * ((List.range 16).map fun col =>
          let pt := moving.getD (col / 2) 0
          let dAx := col % 2
          let coeffCol : Int :=
            if pt == ei || pt == ej then
              let other := ei + ej - pt
              let cp := frameCenterAt fr pt
              let co := frameCenterAt fr other
              let delta : Int :=
                if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
              sgn * 2 * delta
            else 0
          (coeffCol : ℝ) * (if dAx = 0 then (δ pt).1 else (δ pt).2)).sum =
        ((List.range 16).map fun col =>
          let pt := moving.getD (col / 2) 0
          let dAx := col % 2
          let coeffCol : Int :=
            if pt == ei || pt == ej then
              let other := ei + ej - pt
              let cp := frameCenterAt fr pt
              let co := frameCenterAt fr other
              let delta : Int :=
                if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
              sgn * 2 * delta
            else 0
          (coeff : ℝ) * ((coeffCol : ℝ) * (if dAx = 0 then (δ pt).1 else (δ pt).2))).sum := by
        rw [mul_comm, ← sum_list_mul_right]
        congr 1; apply List.map_congr_left; intro col _; ring
      rw [hmulL, ← sum_list_add_real]
      congr 1
      apply List.map_congr_left
      intro col _
      dsimp only
      rw [hfold_eq ((coeff, ei, ej, sgn) :: tl), hfold_eq tl, hcol col]
      push_cast
      split_ifs <;> ring
    rw [hstep, htl, sum_range16_single_edge fr δ hfa hfb hfab hδa hδb hhd.1 hhd.2.1 hhd.2.2 sgn]

private theorem single_edge_ineq_scalar {qx qy cx cy dx dy sgn rad M : ℝ}
    (hsgn : sgn = -1 ∨ sgn = 1) (hM0 : 0 ≤ M)
    (hds : sgn * (2 * (qx * dx + qy * dy) + (dx ^ 2 + dy ^ 2)) ≤ 0)
    (hdxM : |dx| ≤ 2 * M) (hdyM : |dy| ≤ 2 * M)
    (hdxR : |dx| ≤ 2 * rad) (hdyR : |dy| ≤ 2 * rad)
    (hex : |cx - qx| ≤ 2) (hey : |cy - qy| ≤ 2) :
    sgn * 2 * (cx * dx + cy * dy) ≤ (16 + 8 * rad) * M := by
  have hq : sgn * (2 * (qx * dx + qy * dy)) ≤ dx ^ 2 + dy ^ 2 := by
    rcases hsgn with rfl | rfl <;> nlinarith [sq_nonneg dx, sq_nonneg dy]
  have h1 : dx ^ 2 ≤ 4 * rad * M := by rw [← sq_abs dx]; nlinarith [abs_nonneg dx]
  have h2 : dy ^ 2 ≤ 4 * rad * M := by rw [← sq_abs dy]; nlinarith [abs_nonneg dy]
  have herr_x : |(cx - qx) * dx| ≤ 4 * M := by
    rw [abs_mul]; nlinarith [abs_nonneg (cx - qx), abs_nonneg dx]
  have herr_y : |(cy - qy) * dy| ≤ 4 * M := by
    rw [abs_mul]; nlinarith [abs_nonneg (cy - qy), abs_nonneg dy]
  have hdiff : |sgn * 2 * (cx * dx + cy * dy) - sgn * (2 * (qx * dx + qy * dy))| ≤ 16 * M := by
    have heq : sgn * 2 * (cx * dx + cy * dy) - sgn * (2 * (qx * dx + qy * dy)) =
        sgn * 2 * ((cx - qx) * dx + (cy - qy) * dy) := by ring
    rw [heq, abs_mul, abs_mul]
    have hsgn1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    rw [hsgn1, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum := abs_add_le ((cx - qx) * dx) ((cy - qy) * dy)
    linarith
  rw [abs_le] at hdiff
  linarith

private theorem single_edge_ineq {qi qj qsi qsj ci cj : ℝ × ℝ} {sgn rad M : ℝ}
    (hsgn : sgn = -1 ∨ sgn = 1) (hM0 : 0 ≤ M) (_hrad0 : 0 ≤ rad)
    (hds : sgn * (distSq qi qj - distSq qsi qsj) ≤ 0)
    (hdi1 : |qi.1 - qsi.1| ≤ M) (hdi2 : |qi.2 - qsi.2| ≤ M)
    (hdj1 : |qj.1 - qsj.1| ≤ M) (hdj2 : |qj.2 - qsj.2| ≤ M)
    (hri1 : |qi.1 - qsi.1| ≤ rad) (hri2 : |qi.2 - qsi.2| ≤ rad)
    (hrj1 : |qj.1 - qsj.1| ≤ rad) (hrj2 : |qj.2 - qsj.2| ≤ rad)
    (hci1 : |qsi.1 - ci.1| ≤ 1) (hci2 : |qsi.2 - ci.2| ≤ 1)
    (hcj1 : |qsj.1 - cj.1| ≤ 1) (hcj2 : |qsj.2 - cj.2| ≤ 1) :
    sgn * 2 * ((ci.1 - cj.1) * ((qi.1 - qsi.1) - (qj.1 - qsj.1)) +
               (ci.2 - cj.2) * ((qi.2 - qsi.2) - (qj.2 - qsj.2))) ≤
      (16 + 8 * rad) * M := by
  have hexp : distSq qi qj - distSq qsi qsj =
      2 * ((qsi.1 - qsj.1) * ((qi.1 - qsi.1) - (qj.1 - qsj.1)) +
           (qsi.2 - qsj.2) * ((qi.2 - qsi.2) - (qj.2 - qsj.2))) +
      (((qi.1 - qsi.1) - (qj.1 - qsj.1)) ^ 2 + ((qi.2 - qsi.2) - (qj.2 - qsj.2)) ^ 2) := by
    unfold distSq; ring
  rw [hexp] at hds
  refine single_edge_ineq_scalar hsgn hM0 hds ?_ ?_ ?_ ?_ ?_ ?_
  · linarith [abs_sub (qi.1 - qsi.1) (qj.1 - qsj.1)]
  · linarith [abs_sub (qi.2 - qsi.2) (qj.2 - qsj.2)]
  · linarith [abs_sub (qi.1 - qsi.1) (qj.1 - qsj.1)]
  · linarith [abs_sub (qi.2 - qsi.2) (qj.2 - qsj.2)]
  · have h1 : (ci.1 - cj.1) - (qsi.1 - qsj.1) = (ci.1 - qsi.1) - (cj.1 - qsj.1) := by ring
    rw [h1]; linarith [abs_sub (ci.1 - qsi.1) (cj.1 - qsj.1), abs_sub_comm ci.1 qsi.1, abs_sub_comm cj.1 qsj.1]
  · have h1 : (ci.2 - cj.2) - (qsi.2 - qsj.2) = (ci.2 - qsi.2) - (cj.2 - qsj.2) := by ring
    rw [h1]; linarith [abs_sub (ci.2 - qsi.2) (cj.2 - qsj.2), abs_sub_comm ci.2 qsi.2, abs_sub_comm cj.2 qsj.2]

private theorem exists_max_col (v : Fin 16 → ℝ) :
    ∃ c0 : Fin 16, ∀ c : Fin 16, |v c| ≤ |v c0| := by
  have hne : (Finset.univ : Finset (Fin 16)).Nonempty := ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ (fun c => |v c|) hne with ⟨c0, _, hc0⟩
  exact ⟨c0, fun c => hc0 c (Finset.mem_univ c)⟩

private theorem frameActiveEdges_eq_map (fa fb : Nat) :
    frameActiveEdges fa fb =
    (frameActiveEdgesB fa fb).map fun (ei, ej, b) => (ei, ej, if b then (1 : Int) else -1) := by
  unfold frameActiveEdges frameActiveEdgesB
  simp [List.map_append, List.map_map, Function.comp_def]

private theorem listSumNat_eq_foldl (l : List Nat) (acc : Nat) :
    listSumNat l acc = l.foldl (· + ·) acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons x xs ih => exact ih (Nat.add acc x)

private theorem nat_ble_false_iff {a b : Nat} (h : Nat.ble a b = false) : b < a := by
  by_contra hle
  have h1 : a ≤ b := by omega
  have h2 : Nat.ble a b = true := Nat.ble_eq.mpr h1
  rw [h2] at h; cases h

private theorem natAbsDiff_eq_int_natAbs (a b : Nat) :
    natAbsDiff a b = Int.natAbs ((a : Int) - (b : Int)) := by
  unfold natAbsDiff
  cases h : Nat.ble a b
  · have hlt : b < a := nat_ble_false_iff h
    have hsub : ((a : Int) - (b : Int)) = ((Nat.sub a b : Nat) : Int) := by
      rw [Nat.sub_eq]; omega
    rw [hsub]; rfl
  · have hle : a ≤ b := Nat.ble_eq.mp h
    have hsub : ((a : Int) - (b : Int)) = -((Nat.sub b a : Nat) : Int) := by
      rw [Nat.sub_eq]; omega
    rw [hsub, Int.natAbs_neg]; rfl

private theorem l31_nlt_eq_true {a b : Nat} (h : nlt a b = true) : a < b := by
  unfold nlt at h
  cases hble : Nat.ble b a
  · exact nat_ble_false_iff hble
  · rw [hble] at h; cases h

private theorem l31ColSumNat_eq (fr : Frame10) (pt dAx : Nat) :
    ∀ (ws : List Nat) (es : List (Nat × Nat × Bool)) (pos neg : Nat),
    ((l31ColSumNat fr pt dAx ws es pos neg).1 : Int) -
    ((l31ColSumNat fr pt dAx ws es pos neg).2 : Int) =
    ((pos : Int) - (neg : Int)) +
    (ws.zip (es.map fun (ei, ej, b) => (ei, ej, if b then (1 : Int) else -1))).foldl
      (fun s (coeff, ei, ej, sgn) =>
        if pt == ei || pt == ej then
          let other := ei + ej - pt
          let cp := frameCenterAt fr pt
          let co := frameCenterAt fr other
          let delta : Int :=
            if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
          s + (coeff : Int) * sgn * 2 * delta
        else s) (0 : Int)
  | [], _, pos, neg => by simp [l31ColSumNat]
  | _ :: _, [], pos, neg => by simp [l31ColSumNat]
  | coeff :: ws, (ei, ej, isDiam) :: es, pos, neg => by
    let fTerm : (Nat × Nat × Nat × Int) → Int := fun (c, a, b, sg) =>
      if pt == a || pt == b then
        let other := a + b - pt
        let cp := frameCenterAt fr pt
        let co := frameCenterAt fr other
        let delta : Int :=
          if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
        (c : Int) * sg * 2 * delta
      else 0
    have hfold_eq : ∀ (l : List (Nat × Nat × Nat × Int)) (init : Int),
        l.foldl (fun s (c, a, b, sg) =>
          if pt == a || pt == b then
            let other := a + b - pt
            let cp := frameCenterAt fr pt
            let co := frameCenterAt fr other
            let delta : Int :=
              if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
            s + (c : Int) * sg * 2 * delta
          else s) init = init + (l.map fTerm).sum := by
      intro l init
      have hf : (fun s (x : Nat × Nat × Nat × Int) =>
          if pt == x.2.1 || pt == x.2.2.1 then
            let other := x.2.1 + x.2.2.1 - pt
            let cp := frameCenterAt fr pt
            let co := frameCenterAt fr other
            let delta : Int :=
              if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
            s + (x.1 : Int) * x.2.2.2 * 2 * delta
          else s) = (fun s x => s + fTerm x) := by
        funext s ⟨c, a, b, sg⟩; dsimp only [fTerm]; split_ifs <;> ring
      rw [hf, foldl_add_int]
    rw [hfold_eq]
    simp only [List.map_cons, List.zip_cons_cons, List.sum_cons, zero_add]
    unfold l31ColSumNat
    cases h1 : Nat.beq pt ei <;> cases h2 : Nat.beq pt ej
    · have hb : (pt == ei || pt == ej) = false := by
        change ((Nat.beq pt ei || Nat.beq pt ej) = false); rw [h1, h2]; rfl
      have hft0 : fTerm (coeff, ei, ej, if isDiam then (1 : Int) else -1) = 0 := by
        dsimp only [fTerm]; simp [hb]
      simp only [h1, h2, hft0, zero_add]
      rw [l31ColSumNat_eq fr pt dAx ws es pos neg, hfold_eq, zero_add]
    all_goals
      have hb : (pt == ei || pt == ej) = true := by
        change ((Nat.beq pt ei || Nat.beq pt ej) = true); simp [h1, h2]
      simp only [h1, h2]
      have hdax_eq : ∀ b : Bool, Nat.beq dAx 0 = b → (dAx == 0) = b := fun _ h => h
      cases hdax : Nat.beq dAx 0 <;> (
        have hft : fTerm (coeff, ei, ej, if isDiam then (1 : Int) else -1) =
            (coeff : Int) * (if isDiam then (1 : Int) else -1) * 2 *
            (if dAx == 0 then ((frameCenterAt fr pt).x : Int) - ((frameCenterAt fr (ei + ej - pt)).x : Int)
             else ((frameCenterAt fr pt).y : Int) - ((frameCenterAt fr (ei + ej - pt)).y : Int)) := by
          dsimp only [fTerm]; simp only [hb, ↓reduceIte]
        rw [hft, hdax_eq _ hdax]
        simp only [Bool.false_eq_true, ↓reduceIte]
        generalize hvp : (frameCenterAt fr pt).x = x1
        generalize hvo : (frameCenterAt fr (Nat.sub (Nat.add ei ej) pt)).x = x2
        generalize hvp2 : (frameCenterAt fr pt).y = y1
        generalize hvo2 : (frameCenterAt fr (Nat.sub (Nat.add ei ej) pt)).y = y2
        first
        | (cases hble : Nat.ble x2 x1
           · have hlt : x1 < x2 := nat_ble_false_iff hble
             cases isDiam <;> (
               simp only [Bool.false_eq_true, ↓reduceIte]
               rw [l31ColSumNat_eq fr pt dAx ws es, hfold_eq, zero_add]
               simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
               push_cast [Nat.cast_sub (le_of_lt hlt)]
               ring)
           · have hle : x2 ≤ x1 := Nat.ble_eq.mp hble
             cases isDiam <;> (
               simp only [Bool.false_eq_true, ↓reduceIte]
               rw [l31ColSumNat_eq fr pt dAx ws es, hfold_eq, zero_add]
               simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
               push_cast [Nat.cast_sub hle]
               ring))
        | (cases hble : Nat.ble y2 y1
           · have hlt : y1 < y2 := nat_ble_false_iff hble
             cases isDiam <;> (
               simp only [Bool.false_eq_true, ↓reduceIte]
               rw [l31ColSumNat_eq fr pt dAx ws es, hfold_eq, zero_add]
               simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
               push_cast [Nat.cast_sub (le_of_lt hlt)]
               ring)
           · have hle : y2 ≤ y1 := Nat.ble_eq.mp hble
             cases isDiam <;> (
               simp only [Bool.false_eq_true, ↓reduceIte]
               rw [l31ColSumNat_eq fr pt dAx ws es, hfold_eq, zero_add]
               simp only [Nat.add_eq, Nat.mul_eq, Nat.sub_eq]
               push_cast [Nat.cast_sub hle]
               ring)))

private theorem l31ColSumAbs_eq (fr : Frame10) (pt dAx : Nat) :
    ∀ (ws : List Nat) (es : List (Nat × Nat × Bool)) (pos neg : Nat),
    l31ColSumAbs fr pt dAx ws es pos neg =
    natAbsDiff (l31ColSumNat fr pt dAx ws es pos neg).1
               (l31ColSumNat fr pt dAx ws es pos neg).2
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | coeff :: ws, (ei, ej, isDiam) :: es, pos, neg => by
    unfold l31ColSumAbs l31ColSumNat
    dsimp only
    cases Nat.beq pt ei <;> cases Nat.beq pt ej <;> simp only
    · exact l31ColSumAbs_eq fr pt dAx ws es pos neg
    all_goals
      cases Nat.ble _ _ <;> cases isDiam <;> simp only <;>
        exact l31ColSumAbs_eq fr pt dAx ws es _ _

private theorem l31ColResFast_eq (fr : Frame10) (edgesB : List (Nat × Nat × Bool))
    (pt dAx k col : Nat) (w : List Nat) :
    l31ColResFast fr edgesB pt dAx k col w =
    let edges := edgesB.map fun (ei, ej, b) => (ei, ej, if b then (1 : Int) else -1)
    let tot := (w.zip edges).foldl (fun s (coeff, ei, ej, sgn) =>
      if pt == ei || pt == ej then
        let other := ei + ej - pt
        let cp := frameCenterAt fr pt
        let co := frameCenterAt fr other
        let delta : Int :=
          if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
        s + (coeff : Int) * sgn * 2 * delta
      else s) (0 : Int)
    let target : Int := if col == k / 2 then (if k % 2 == 0 then 1 else -1) else 0
    Int.natAbs (tot - (U : Int) * (WEIGHT_SCALE : Int) * target) := by
  unfold l31ColResFast
  dsimp only
  have hdv2 : Nat.div k (nat_lit 2) = k / 2 := rfl
  have hmd2 : Nat.mod k (nat_lit 2) = k % 2 := rfl
  rw [hdv2, hmd2]
  cases hc : Nat.beq col (k / 2)
  · have hcf : (col == k / 2) = false := hc
    simp only [hcf, Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero]
    rw [l31ColSumAbs_eq, natAbsDiff_eq_int_natAbs, l31ColSumNat_eq]
    simp
  · have hct : (col == k / 2) = true := hc
    simp only [hct, ↓reduceIte]
    cases hm : Nat.beq (k % 2) 0
    · have hmf : (k % 2 == 0) = false := hm
      simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      rw [l31ColSumAbs_eq, natAbsDiff_eq_int_natAbs, l31ColSumNat_eq]
      congr 1; simp only [Nat.mul_eq]; push_cast; ring
    · have hmt : (k % 2 == 0) = true := hm
      simp only [hmt, ↓reduceIte]
      rw [l31ColSumAbs_eq, natAbsDiff_eq_int_natAbs, l31ColSumNat_eq]
      congr 1; simp only [Nat.mul_eq]; push_cast; ring

private theorem l31ColsResMoving_eq (fr : Frame10) (edgesB : List (Nat × Nat × Bool))
    (moving : List Nat) (k : Nat) (w : List Nat) :
    ∀ (rest : List Nat) (idx acc : Nat),
    (∀ j, (hj : j < rest.length) → moving.getD (idx + j) 0 = rest[j]) →
    l31ColsResMoving fr edgesB k w rest (2 * idx) acc =
    ((List.range (2 * rest.length)).map (fun t => 2 * idx + t)).foldl
      (fun a col => a + l31ColResFast fr edgesB (moving.getD (col / 2) 0) (col % 2) k col w) acc
  | [], idx, acc, _ => by simp [l31ColsResMoving]
  | pt :: rest, idx, acc, hget => by
    unfold l31ColsResMoving
    dsimp only
    have hpt : moving.getD idx 0 = pt := by
      have h0 := hget 0 (by simp)
      simpa only [Nat.add_zero, List.getElem_cons_zero] using h0
    have hrest : ∀ j, (hj : j < rest.length) → moving.getD ((idx + 1) + j) 0 = rest[j] := by
      intro j hj
      have h1 := hget (j + 1) (by simp; omega)
      have heq : idx + (j + 1) = (idx + 1) + j := by omega
      rwa [heq] at h1
    have hcol2 : Nat.add (2 * idx) (nat_lit 2) = 2 * (idx + 1) := by
      change 2 * idx + 2 = 2 * (idx + 1); omega
    have hcol1 : Nat.add (2 * idx) (nat_lit 1) = 2 * idx + 1 := rfl
    have hadd1 : Nat.add (Nat.add acc (l31ColResFast fr edgesB pt 0 k (2 * idx) w))
        (l31ColResFast fr edgesB pt 1 k (2 * idx + 1) w) =
        acc + l31ColResFast fr edgesB pt 0 k (2 * idx) w +
          l31ColResFast fr edgesB pt 1 k (2 * idx + 1) w := rfl
    change l31ColsResMoving fr edgesB k w rest (Nat.add (2 * idx) (nat_lit 2))
      (Nat.add (Nat.add acc (l31ColResFast fr edgesB pt (nat_lit 0) k (2 * idx) w))
        (l31ColResFast fr edgesB pt (nat_lit 1) k (Nat.add (2 * idx) (nat_lit 1)) w)) = _
    rw [hcol1, hcol2, hadd1, l31ColsResMoving_eq fr edgesB moving k w rest (idx + 1) _ hrest]
    have hrange : (List.range (2 * (pt :: rest).length)).map (fun t => 2 * idx + t) =
        (2 * idx) :: (2 * idx + 1) ::
          ((List.range (2 * rest.length)).map (fun t => 2 * (idx + 1) + t)) := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        cases i with
        | zero => simp
        | succ i1 =>
          cases i1 with
          | zero => simp
          | succ i2 =>
            simp only [List.getElem_map, List.getElem_range, List.getElem_cons_succ]
            omega
    rw [hrange, List.foldl_cons, List.foldl_cons]
    have hd0 : (2 * idx) / 2 = idx := by omega
    have hm0 : (2 * idx) % 2 = 0 := by omega
    have hd1 : (2 * idx + 1) / 2 = idx := by omega
    have hm1 : (2 * idx + 1) % 2 = 1 := by omega
    rw [hd0, hm0, hd1, hm1, hpt]

private theorem checkDirsListNat_get (fr : Frame10) (edgesB : List (Nat × Nat × Bool))
    (moving : List Nat) : ∀ (start : Nat) (ws : List (List Nat)),
    checkDirsListNat fr edgesB moving start ws = true →
    ∀ (idx : Nat) (w : List Nat), ws[idx]? = some w →
    checkLemma31DirNat fr edgesB moving (start + idx) w = true
  | _, [], _, _, _, h => by cases h
  | start, w0 :: ws, hok, idx, w, hget => by
    change (match checkLemma31DirNat fr edgesB moving start w0 with
      | false => false
      | true => checkDirsListNat fr edgesB moving (Nat.add start (nat_lit 1)) ws) = true at hok
    cases hc0 : checkLemma31DirNat fr edgesB moving start w0
    · rw [hc0] at hok; cases hok
    · rw [hc0] at hok
      cases idx with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget; simpa using hc0
      | succ j =>
        simp only [List.getElem?_cons_succ] at hget
        have hrec := checkDirsListNat_get fr edgesB moving (Nat.add start 1) ws hok j w hget
        have heq : Nat.add start 1 + j = start + (j + 1) := by rw [Nat.add_eq]; omega
        rwa [heq] at hrec

/-- Main universal Huang `Lemma 3.1` theorem:
Any 11-point shifted configuration with `P 0 = (2U, 2U)`, `P 1 = (3U, 2U)`,
`sStar ≤ distSq (P i) (P j) ≤ U2` for `i ≠ j`, and strict `U2 / z11 < sStar`
cannot lie in any of the 6 local rigidity balls (under any Klein-4 reflection). -/
public theorem localFramesRefuted_of_strict_sStar {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hstrict : (U2 : ℝ) / z11 < sStar)
    (h0 : P ⟨0, by decide⟩ = ((OFFSET : ℝ), (OFFSET : ℝ)))
    (h1 : P ⟨1, by decide⟩ = ((OFFSET_PLUS_U : ℝ), (OFFSET : ℝ)))
    (hsep : ∀ i j : Fin 11, i ≠ j → sStar ≤ distSq (P i) (P j))
    (hdiam : ∀ i j : Fin 11, i ≠ j → distSq (P i) (P j) ≤ (U2 : ℝ)) :
    LocalFramesRefuted P := by
  intro fIdx sx sy fr hfr hsx hsy lbl hinj hlbl_a hlbl_b hbox
  rcases frame_meta_ok hfr with ⟨hf6, hfa, hfb, hfab, hdiam_ab, hpt_bounds⟩
  -- Unreflect & unshift P ∘ lbl via the exact Klein-4 Euclidean isometry
  let Q : Nat → ℝ × ℝ := fun i =>
    if hi : i < 10 then
      let p := P (lbl ⟨i, hi⟩)
      ((if sx = 0 then p.1 else (FIVE_U : ℝ) - p.1) - (OFFSET : ℝ),
       (if sy = 0 then p.2 else (FOUR_U : ℝ) - p.2) - (OFFSET : ℝ))
    else (0, 0)
  have hQ_distSq : ∀ {i j : Nat} (hi : i < 10) (hj : j < 10),
      distSq (Q i) (Q j) = distSq (P (lbl ⟨i, hi⟩)) (P (lbl ⟨j, hj⟩)) := by
    intro i j hi hj
    simp only [Q, hi, hj, ↓reduceDIte, distSq]
    split_ifs <;> ring
  have hQ_fa : Q fr.fa = (0, 0) := by
    simp only [Q, hfa, ↓reduceDIte]
    have hval := hlbl_a hfa
    split_ifs with hsx0 hsy0
    · have hfin : lbl ⟨fr.fa, hfa⟩ = ⟨0, by decide⟩ := Fin.ext (by simpa [hsx0] using hval)
      rw [hfin, h0]; simp
    · have hfin : lbl ⟨fr.fa, hfa⟩ = ⟨0, by decide⟩ := Fin.ext (by simpa [hsx0] using hval)
      rw [hfin, h0]; unfold FOUR_U OFFSET; norm_num
    · have hfin : lbl ⟨fr.fa, hfa⟩ = ⟨1, by decide⟩ := Fin.ext (by simpa [hsx0] using hval)
      rw [hfin, h1]; unfold FIVE_U OFFSET_PLUS_U OFFSET; norm_num
    · have hfin : lbl ⟨fr.fa, hfa⟩ = ⟨1, by decide⟩ := Fin.ext (by simpa [hsx0] using hval)
      rw [hfin, h1]; unfold FIVE_U FOUR_U OFFSET_PLUS_U OFFSET; norm_num
  have hQ_fb : Q fr.fb = ((U : ℝ), 0) := by
    simp only [Q, hfb, ↓reduceDIte]
    have hval := hlbl_b hfb
    split_ifs with hsx0 hsy0
    · have hfin : lbl ⟨fr.fb, hfb⟩ = ⟨1, by decide⟩ := Fin.ext (by simpa [hsx0] using hval)
      rw [hfin, h1]; unfold OFFSET_PLUS_U OFFSET U; norm_num
    · have hfin : lbl ⟨fr.fb, hfb⟩ = ⟨1, by decide⟩ := Fin.ext (by simpa [hsx0] using hval)
      rw [hfin, h1]; unfold OFFSET_PLUS_U FOUR_U OFFSET U; norm_num
    · have hfin : lbl ⟨fr.fb, hfb⟩ = ⟨0, by decide⟩ := Fin.ext (by simpa [hsx0] using hval)
      rw [hfin, h0]; unfold FIVE_U OFFSET U; norm_num
    · have hfin : lbl ⟨fr.fb, hfb⟩ = ⟨0, by decide⟩ := Fin.ext (by simpa [hsx0] using hval)
      rw [hfin, h0]; unfold FIVE_U FOUR_U OFFSET U; norm_num
  let δ : Nat → ℝ × ℝ := fun i =>
    ((Q i).1 - (frameIdeal fr i).1, (Q i).2 - (frameIdeal fr i).2)
  have hδ_a : δ fr.fa = (0, 0) := by
    dsimp only [δ]; rw [hQ_fa, frameIdeal_fa]; simp
  have hδ_b : δ fr.fb = (0, 0) := by
    dsimp only [δ]; rw [hQ_fb, frameIdeal_fb hdiam_ab]; simp
  -- Every point i < 10 has |δ i| <= fr.rad (via +-1 center enclosure + box margin + 1)
  have hδ_rad : ∀ i < 10, |(δ i).1| ≤ (fr.rad : ℝ) ∧ |(δ i).2| ≤ (fr.rad : ℝ) := by
    intro i hi
    have hbi := hbox ⟨i, hi⟩
    have hci := frame_ideal_near_centers hfr hi
    have hbd := hpt_bounds i hi
    change InFrameCorePt (P (lbl ⟨i, hi⟩)) (frameCenterAt fr i) sx sy fr.rad at hbi
    unfold InFrameCorePt at hbi
    dsimp only at hbi hci
    have hqx : |(Q i).1 - (((frameCenterAt fr i).x : ℝ) - (OFFSET : ℝ))| + 1 ≤ (fr.rad : ℝ) := by
      simp only [Q, hi, ↓reduceDIte]
      rcases hbi with ⟨hbx, _⟩
      by_cases hsx0 : sx = 0
      · simp only [hsx0, ↓reduceIte] at hbx ⊢
        have : (P (lbl ⟨i, hi⟩)).1 - (OFFSET : ℝ) - (((frameCenterAt fr i).x : ℝ) - (OFFSET : ℝ)) =
            (P (lbl ⟨i, hi⟩)).1 - ((frameCenterAt fr i).x : ℝ) := by ring
        rwa [this]
      · simp only [hsx0, ↓reduceIte] at hbx ⊢
        rw [nat_sub_eq, Nat.cast_sub hbd.1] at hbx
        have : (FIVE_U : ℝ) - (P (lbl ⟨i, hi⟩)).1 - (OFFSET : ℝ) -
            (((frameCenterAt fr i).x : ℝ) - (OFFSET : ℝ)) =
            -((P (lbl ⟨i, hi⟩)).1 - ((FIVE_U : ℝ) - ((frameCenterAt fr i).x : ℝ))) := by ring
        rw [this, abs_neg]; exact hbx
    have hqy : |(Q i).2 - (((frameCenterAt fr i).y : ℝ) - (OFFSET : ℝ))| + 1 ≤ (fr.rad : ℝ) := by
      simp only [Q, hi, ↓reduceDIte]
      rcases hbi with ⟨_, hby⟩
      by_cases hsy0 : sy = 0
      · simp only [hsy0, ↓reduceIte] at hby ⊢
        have : (P (lbl ⟨i, hi⟩)).2 - (OFFSET : ℝ) - (((frameCenterAt fr i).y : ℝ) - (OFFSET : ℝ)) =
            (P (lbl ⟨i, hi⟩)).2 - ((frameCenterAt fr i).y : ℝ) := by ring
        rwa [this]
      · simp only [hsy0, ↓reduceIte] at hby ⊢
        rw [nat_sub_eq, Nat.cast_sub hbd.2] at hby
        have : (FOUR_U : ℝ) - (P (lbl ⟨i, hi⟩)).2 - (OFFSET : ℝ) -
            (((frameCenterAt fr i).y : ℝ) - (OFFSET : ℝ)) =
            -((P (lbl ⟨i, hi⟩)).2 - ((FOUR_U : ℝ) - ((frameCenterAt fr i).y : ℝ))) := by ring
        rw [this, abs_neg]; exact hby
    constructor
    · dsimp only [δ]
      have htri := abs_sub_le (Q i).1 (((frameCenterAt fr i).x : ℝ) - (OFFSET : ℝ)) (frameIdeal fr i).1
      rw [abs_sub_comm (((frameCenterAt fr i).x : ℝ) - (OFFSET : ℝ))] at htri
      linarith [hci.1]
    · dsimp only [δ]
      have htri := abs_sub_le (Q i).2 (((frameCenterAt fr i).y : ℝ) - (OFFSET : ℝ)) (frameIdeal fr i).2
      rw [abs_sub_comm (((frameCenterAt fr i).y : ℝ) - (OFFSET : ℝ))] at htri
      linarith [hci.2]
  -- Pick maximum moving displacement M = max_{col < 16} |δ_col|
  let moving := frameMovingPts fr.fa fr.fb
  let vCol : Fin 16 → ℝ := fun col =>
    let pt := moving.getD (col.1 / 2) 0
    if col.1 % 2 = 0 then (δ pt).1 else (δ pt).2
  rcases exists_max_col vCol with ⟨c0, hc0⟩
  set M := |vCol c0|
  have hM0 : 0 ≤ M := abs_nonneg _
  have hmem_moving : ∀ i < 10, i ≠ fr.fa → i ≠ fr.fb → ∃ idx < 8, moving.getD idx 0 = i := by
    intro i hi h1' h2'
    have hlen : moving.length = 8 := by
      have : ∀ a b : Fin 10, a.1 ≠ b.1 → (frameMovingPts a.1 b.1).length = 8 := by decide
      exact this ⟨fr.fa, hfa⟩ ⟨fr.fb, hfb⟩ hfab
    have hm : i ∈ moving := by simp [moving, frameMovingPts, hi, h1', h2']
    rcases List.getElem_of_mem hm with ⟨idx, hidx, hget⟩
    refine ⟨idx, by omega, ?_⟩
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx] using hget
  have hδ_M : ∀ i < 10, |(δ i).1| ≤ M ∧ |(δ i).2| ≤ M := by
    intro i hi
    by_cases h1' : i = fr.fa
    · subst h1'; rw [hδ_a]; simp [hM0]
    · by_cases h2' : i = fr.fb
      · subst h2'; rw [hδ_b]; simp [hM0]
      · rcases hmem_moving i hi h1' h2' with ⟨idx, hidx, hget⟩
        have hx := hc0 ⟨2 * idx, by omega⟩
        have hy := hc0 ⟨2 * idx + 1, by omega⟩
        have hd0 : 2 * idx / 2 = idx := by omega
        have hd1 : (2 * idx + 1) / 2 = idx := by omega
        have hm0 : (2 * idx) % 2 = 0 := by omega
        have hm1 : (2 * idx + 1) % 2 = 1 := by omega
        simp only [vCol, hd0, hd1, hm0, hm1, hget, ↓reduceIte, Nat.one_ne_zero] at hx hy
        exact ⟨hx, hy⟩
  -- Case 1: M = 0 contradicts strict sStar > U2 / z11 on unit edge (0, 8)!
  by_cases hM_zero : M = 0
  · have hQ_eq : ∀ i < 10, Q i = frameIdeal fr i := by
      intro i hi
      have h := hδ_M i hi
      rw [hM_zero] at h
      have hx : (δ i).1 = 0 := abs_nonpos_iff.mp h.1
      have hy : (δ i).2 = 0 := abs_nonpos_iff.mp h.2
      dsimp only [δ] at hx hy
      exact Prod.ext (by linarith) (by linarith)
    have hu08 : (0, 8) ∈ unitEdges := by decide
    have hds1 : distSq (Q 0) (Q 8) = (U2 : ℝ) / z11 := by
      rw [hQ_eq 0 (by decide), hQ_eq 8 (by decide)]
      exact frameIdeal_unit_edge hdiam_ab hu08
    have hne : lbl ⟨0, by decide⟩ ≠ lbl ⟨8, by decide⟩ :=
      fun h => by have := hinj h; exact absurd (congrArg Fin.val this) (by decide)
    have hds2 : sStar ≤ distSq (Q 0) (Q 8) := by
      rw [hQ_distSq (by decide) (by decide)]
      exact hsep _ _ hne
    linarith
  -- Case 2: M > 0 — apply direction k of checkFrame32Weights!
  · have hM_pos : 0 < M := lt_of_le_of_ne hM0 (Ne.symm hM_zero)
    let k : Nat := if 0 ≤ vCol c0 then 2 * c0.1 else 2 * c0.1 + 1
    have hk32 : k < 32 := by
      dsimp only [k]; split_ifs <;> omega
    have hfw := all_frame_weights_ok fIdx hf6
    have hlit := frame_lit_eq fIdx hf6
    rw [hfr] at hlit
    unfold checkFrame32WeightsNat at hfw
    rw [hfr] at hfw; dsimp only at hfw
    rw [hlit.1, hlit.2] at hfw
    have hband : ∀ a b : Bool, band a b = true → a = true ∧ b = true := by
      intro a b h; cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h
    rcases hband _ _ hfw with ⟨hed_len_b, hfw1⟩
    rcases hband _ _ hfw1 with ⟨hmv_len_b, hfw2⟩
    rcases hband _ _ hfw2 with ⟨hws_len_b, hdirs_ok⟩
    have hed_len : (frameActiveEdges fr.fa fr.fb).length = 17 := by
      rw [frameActiveEdges_eq_map, List.length_map]
      exact Nat.beq_eq.mp hed_len_b
    have hmv_len : moving.length = 8 := Nat.beq_eq.mp hmv_len_b
    have hws_len : (getFrameWeights fIdx).length = 32 := Nat.beq_eq.mp hws_len_b
    cases hw_get : (getFrameWeights fIdx)[k]? with
    | none =>
      have : k < (getFrameWeights fIdx).length := by omega
      rw [List.getElem?_eq_getElem this] at hw_get; cases hw_get
    | some w =>
      have hk_ok := checkDirsListNat_get fr (frameActiveEdgesB fr.fa fr.fb) moving 0
        (getFrameWeights fIdx) hdirs_ok k w hw_get
      simp only [Nat.zero_add] at hk_ok
      unfold checkLemma31DirNat at hk_ok
      rcases hband _ _ hk_ok with ⟨hw_len_b, hbudget_nlt⟩
      have hw_len : w.length = 17 := Nat.beq_eq.mp hw_len_b
      have hbudget_raw :
          l31ColsResMoving fr (frameActiveEdgesB fr.fa fr.fb) k w moving 0 0 +
          (16 + 8 * fr.rad) * listSumNat w 0 < U * WEIGHT_SCALE := by
        have hlt := l31_nlt_eq_true hbudget_nlt
        simpa [Nat.add_eq, Nat.mul_eq] using hlt
      set edges := frameActiveEdges fr.fa fr.fb
      have hbudget :
          (List.range 16).foldl (fun acc col =>
            let pt := moving.getD (col / 2) 0
            let dAx := col % 2
            let tot := (w.zip edges).foldl (fun s (coeff, ei, ej, sgn) =>
              if pt == ei || pt == ej then
                let other := ei + ej - pt
                let cp := frameCenterAt fr pt
                let co := frameCenterAt fr other
                let delta : Int :=
                  if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
                s + (coeff : Int) * sgn * 2 * delta
              else s) (0 : Int)
            let target : Int := if col == k / 2 then (if k % 2 == 0 then 1 else -1) else 0
            acc + (Int.natAbs (tot - (U : Int) * (WEIGHT_SCALE : Int) * target) : Nat)) 0 +
          (16 + 8 * fr.rad) * w.foldl (· + ·) 0 < U * WEIGHT_SCALE := by
        have hres_mv := l31ColsResMoving_eq fr (frameActiveEdgesB fr.fa fr.fb) moving k w moving 0 0
          (fun j hj => by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj])
        simp only [Nat.mul_zero, Nat.zero_add, hmv_len, List.map_id'] at hres_mv
        rw [hres_mv, listSumNat_eq_foldl] at hbudget_raw
        have hfn : (fun a col => a + l31ColResFast fr (frameActiveEdgesB fr.fa fr.fb)
              (moving.getD (col / 2) 0) (col % 2) k col w) =
            (fun acc col =>
              let pt := moving.getD (col / 2) 0
              let dAx := col % 2
              let tot := (w.zip edges).foldl (fun s (coeff, ei, ej, sgn) =>
                if pt == ei || pt == ej then
                  let other := ei + ej - pt
                  let cp := frameCenterAt fr pt
                  let co := frameCenterAt fr other
                  let delta : Int :=
                    if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
                  s + (coeff : Int) * sgn * 2 * delta
                else s) (0 : Int)
              let target : Int := if col == k / 2 then (if k % 2 == 0 then 1 else -1) else 0
              acc + (Int.natAbs (tot - (U : Int) * (WEIGHT_SCALE : Int) * target) : Nat)) := by
          funext acc col
          rw [l31ColResFast_eq, ← frameActiveEdges_eq_map]
        rwa [hfn] at hbudget_raw
      -- Every edge in `edges` has valid endpoints < 10, ei ≠ ej, sgn ∈ {-1, 1}, and satisfies hds ≤ 0
      have hedges_prop : ∀ e ∈ edges,
          e.1 < 10 ∧ e.2.1 < 10 ∧ e.1 ≠ e.2.1 ∧ (e.2.2 = -1 ∨ e.2.2 = 1) ∧
          (e.2.2 : ℝ) * (distSq (Q e.1) (Q e.2.1) - distSq (frameIdeal fr e.1) (frameIdeal fr e.2.1)) ≤ 0 := by
        intro ⟨ei, ej, sgn⟩ he
        simp only [edges, frameActiveEdges, List.mem_append, List.mem_map, List.mem_filter] at he
        rcases he with ⟨⟨a, b⟩, hu, heq⟩ | ⟨⟨a, b⟩, ⟨hd, _⟩, heq⟩
        · cases heq
          have hb : a < 10 ∧ b < 10 ∧ a ≠ b := by
            have : ∀ p ∈ unitEdges, p.1 < 10 ∧ p.2 < 10 ∧ p.1 ≠ p.2 := by decide
            exact this (a, b) hu
          refine ⟨hb.1, hb.2.1, hb.2.2, Or.inl rfl, ?_⟩
          rw [frameIdeal_unit_edge hdiam_ab hu, hQ_distSq hb.1 hb.2.1]
          have hne : lbl ⟨a, hb.1⟩ ≠ lbl ⟨b, hb.2.1⟩ :=
            fun h => hb.2.2 (congrArg Fin.val (hinj h))
          have hge := hsep _ _ hne
          push_cast; linarith
        · cases heq
          have hb : a < 10 ∧ b < 10 ∧ a ≠ b := by
            have : ∀ p ∈ diamEdges, p.1 < 10 ∧ p.2 < 10 ∧ p.1 ≠ p.2 := by decide
            exact this (a, b) hd
          refine ⟨hb.1, hb.2.1, hb.2.2, Or.inr rfl, ?_⟩
          rw [frameIdeal_diam_edge hdiam_ab hd, hQ_distSq hb.1 hb.2.1]
          have hne : lbl ⟨a, hb.1⟩ ≠ lbl ⟨b, hb.2.1⟩ :=
            fun h => hb.2.2 (congrArg Fin.val (hinj h))
          have hle := hdiam _ _ hne
          push_cast; linarith
      -- Upper bound on ∑_{col < 16} tot(col) * δ(col) via weighted edge sum
      have hzip_mem : ∀ t ∈ w.zip edges, t.2 ∈ edges := fun t ht => (List.of_mem_zip ht).2
      have hupper : ((List.range 16).map fun col =>
          let pt := moving.getD (col / 2) 0
          let dAx := col % 2
          let tot := (w.zip edges).foldl (fun s (coeff, ei, ej, sgn) =>
            if pt == ei || pt == ej then
              let other := ei + ej - pt
              let cp := frameCenterAt fr pt
              let co := frameCenterAt fr other
              let delta : Int :=
                if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
              s + (coeff : Int) * sgn * 2 * delta
            else s) (0 : Int)
          (tot : ℝ) * (if dAx = 0 then (δ pt).1 else (δ pt).2)).sum ≤
          ((16 + 8 * fr.rad : Nat) : ℝ) * ((w.foldl (· + ·) 0 : Nat) : ℝ) * M := by
        rw [sum_range16_weighted_edges fr δ hfa hfb hfab hδ_a hδ_b (w.zip edges)
          (fun t ht => by
            have hp := hedges_prop t.2 (hzip_mem t ht)
            exact ⟨hp.1, hp.2.1, hp.2.2.1⟩)]
        have hstep_le : ((w.zip edges).map fun (coeff, ei, ej, sgn) =>
            (coeff : ℝ) * ((sgn : ℝ) * 2 *
              ((((frameCenterAt fr ei).x : ℝ) - ((frameCenterAt fr ej).x : ℝ)) *
                ((δ ei).1 - (δ ej).1) +
               (((frameCenterAt fr ei).y : ℝ) - ((frameCenterAt fr ej).y : ℝ)) *
                ((δ ei).2 - (δ ej).2)))).sum ≤
          ((w.zip edges).map fun t => (t.1 : ℝ) * ((16 + 8 * (fr.rad : ℝ)) * M)).sum := by
          apply sum_list_le
          rintro ⟨coeff, ei, ej, sgn⟩ ht
          have hp := hedges_prop (ei, ej, sgn) (hzip_mem _ ht)
          have hci := frame_ideal_near_centers hfr hp.1
          have hcj := frame_ideal_near_centers hfr hp.2.1
          have hdi := hδ_M ei hp.1
          have hdj := hδ_M ej hp.2.1
          have hri := hδ_rad ei hp.1
          have hrj := hδ_rad ej hp.2.1
          have hsg : (sgn : ℝ) = -1 ∨ (sgn : ℝ) = 1 := by
            rcases hp.2.2.2.1 with h | h <;> (dsimp only at h; simp [h])
          have hineq := single_edge_ineq
            (ci := (((frameCenterAt fr ei).x : ℝ) - (OFFSET : ℝ),
                    ((frameCenterAt fr ei).y : ℝ) - (OFFSET : ℝ)))
            (cj := (((frameCenterAt fr ej).x : ℝ) - (OFFSET : ℝ),
                    ((frameCenterAt fr ej).y : ℝ) - (OFFSET : ℝ)))
            hsg hM0 (Nat.cast_nonneg _) hp.2.2.2.2
            hdi.1 hdi.2 hdj.1 hdj.2 hri.1 hri.2 hrj.1 hrj.2
            hci.1 hci.2 hcj.1 hcj.2
          have hc_eq : ((frameCenterAt fr ei).x : ℝ) - ((frameCenterAt fr ej).x : ℝ) =
              (((frameCenterAt fr ei).x : ℝ) - (OFFSET : ℝ)) -
              (((frameCenterAt fr ej).x : ℝ) - (OFFSET : ℝ)) := by ring
          have hc_eq2 : ((frameCenterAt fr ei).y : ℝ) - ((frameCenterAt fr ej).y : ℝ) =
              (((frameCenterAt fr ei).y : ℝ) - (OFFSET : ℝ)) -
              (((frameCenterAt fr ej).y : ℝ) - (OFFSET : ℝ)) := by ring
          dsimp only [δ] at hineq ⊢
          rw [hc_eq, hc_eq2]
          exact mul_le_mul_of_nonneg_left hineq (Nat.cast_nonneg coeff)
        have hsumW_eq : ((w.zip edges).map fun t => (t.1 : ℝ) * ((16 + 8 * (fr.rad : ℝ)) * M)).sum =
            ((16 + 8 * fr.rad : Nat) : ℝ) * ((w.foldl (· + ·) 0 : Nat) : ℝ) * M := by
          rw [sum_list_mul_right]
          have hfst : (w.zip edges).map Prod.fst = w :=
            List.map_fst_zip (by omega : w.length ≤ edges.length)
          have hmap1 : ((w.zip edges).map fun t => (t.1 : ℝ)).sum =
              ((w.foldl (· + ·) 0 : Nat) : ℝ) := by
            rw [foldl_add_nat w (fun x => x) 0, Nat.zero_add, List.map_id']
            conv_rhs => rw [← hfst]
            generalize (w.zip edges) = zs
            induction zs with
            | nil => simp
            | cons x xs ih => simp [ih]
          rw [hmap1]; push_cast; ring
        linarith
      -- Lower bound via target column c0 and residual `res`
      let resNat : Nat := (List.range 16).foldl (fun acc col =>
        let pt := moving.getD (col / 2) 0
        let dAx := col % 2
        let tot := (w.zip edges).foldl (fun s (coeff, ei, ej, sgn) =>
          if pt == ei || pt == ej then
            let other := ei + ej - pt
            let cp := frameCenterAt fr pt
            let co := frameCenterAt fr other
            let delta : Int :=
              if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
            s + (coeff : Int) * sgn * 2 * delta
          else s) (0 : Int)
        let target : Int := if col == k / 2 then (if k % 2 == 0 then 1 else -1) else 0
        acc + (Int.natAbs (tot - (U : Int) * (WEIGHT_SCALE : Int) * target) : Nat)) 0
      have hres_eq : (resNat : ℝ) = ((List.range 16).map fun col =>
          let pt := moving.getD (col / 2) 0
          let dAx := col % 2
          let tot := (w.zip edges).foldl (fun s (coeff, ei, ej, sgn) =>
            if pt == ei || pt == ej then
              let other := ei + ej - pt
              let cp := frameCenterAt fr pt
              let co := frameCenterAt fr other
              let delta : Int :=
                if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
              s + (coeff : Int) * sgn * 2 * delta
            else s) (0 : Int)
          let target : Int := if col == k / 2 then (if k % 2 == 0 then 1 else -1) else 0
          |(tot : ℝ) - ((U : ℝ) * (WEIGHT_SCALE : ℝ) * (target : ℝ))|).sum := by
        dsimp only [resNat]
        rw [foldl_add_nat, Nat.zero_add]
        have hmap_cast : ∀ (l : List Nat) (f : Nat → Nat),
            ((l.map f).sum : ℝ) = (l.map fun x => (f x : ℝ)).sum := by
          intro l f; induction l with | nil => simp | cons x xs ih => simp [ih]
        rw [hmap_cast]
        exact congrArg List.sum (List.map_congr_left fun col _ => by
          rw [natAbs_cast_eq_abs']; push_cast; rfl)
      have htarget_sum : ((List.range 16).map fun col =>
          let pt := moving.getD (col / 2) 0
          let dAx := col % 2
          let target : Int := if col == k / 2 then (if k % 2 == 0 then 1 else -1) else 0
          ((U : ℝ) * (WEIGHT_SCALE : ℝ) * (target : ℝ)) *
            (if dAx = 0 then (δ pt).1 else (δ pt).2)).sum =
          (U : ℝ) * (WEIGHT_SCALE : ℝ) * M := by
        have hk_div : k / 2 = c0.1 := by dsimp only [k]; split_ifs <;> omega
        have honly : ∀ l : List Nat, l.Nodup →
            (l.map fun col =>
              let pt := moving.getD (col / 2) 0
              let dAx := col % 2
              let target : Int := if col == c0.1 then (if k % 2 == 0 then 1 else -1) else 0
              ((U : ℝ) * (WEIGHT_SCALE : ℝ) * (target : ℝ)) *
                (if dAx = 0 then (δ pt).1 else (δ pt).2)).sum =
            if c0.1 ∈ l then
              ((U : ℝ) * (WEIGHT_SCALE : ℝ) * ((if k % 2 == 0 then (1 : Int) else -1 : Int) : ℝ)) *
                vCol c0
            else 0 := by
          intro l hnd
          induction l with
          | nil => simp
          | cons x xs ih =>
            rcases List.nodup_cons.mp hnd with ⟨hx_not, hxs⟩
            simp only [List.map_cons, List.sum_cons, ih hxs, List.mem_cons]
            by_cases hxc : c0.1 = x
            · subst hxc
              simp [hx_not, vCol]
            · simp [hxc, beq_eq_false_iff_ne.mpr (Ne.symm hxc)]
        simp only [hk_div]
        rw [honly (List.range 16) List.nodup_range]
        have hmem16 : c0.1 ∈ List.range 16 := List.mem_range.mpr c0.2
        simp only [hmem16, ↓reduceIte]
        dsimp only [M]
        by_cases hpos : 0 ≤ vCol c0
        · have hkmod : k % 2 = 0 := by dsimp only [k]; simp [hpos]
          rw [abs_of_nonneg hpos]; simp [hkmod]
        · have hkmod : k % 2 = 1 := by dsimp only [k]; simp [hpos]
          rw [abs_of_neg (lt_of_not_ge hpos)]; simp [hkmod]
      have hdiff_le : |((List.range 16).map fun col =>
          let pt := moving.getD (col / 2) 0
          let dAx := col % 2
          let tot := (w.zip edges).foldl (fun s (coeff, ei, ej, sgn) =>
            if pt == ei || pt == ej then
              let other := ei + ej - pt
              let cp := frameCenterAt fr pt
              let co := frameCenterAt fr other
              let delta : Int :=
                if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
              s + (coeff : Int) * sgn * 2 * delta
            else s) (0 : Int)
          (tot : ℝ) * (if dAx = 0 then (δ pt).1 else (δ pt).2)).sum -
          (U : ℝ) * (WEIGHT_SCALE : ℝ) * M| ≤ (resNat : ℝ) * M := by
        rw [← htarget_sum, hres_eq, ← sum_list_mul_right]
        have hsub_eq : ((List.range 16).map fun col =>
            let pt := moving.getD (col / 2) 0
            let dAx := col % 2
            let tot := (w.zip edges).foldl (fun s (coeff, ei, ej, sgn) =>
              if pt == ei || pt == ej then
                let other := ei + ej - pt
                let cp := frameCenterAt fr pt
                let co := frameCenterAt fr other
                let delta : Int :=
                  if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
                s + (coeff : Int) * sgn * 2 * delta
              else s) (0 : Int)
            (tot : ℝ) * (if dAx = 0 then (δ pt).1 else (δ pt).2)).sum -
            ((List.range 16).map fun col =>
            let pt := moving.getD (col / 2) 0
            let dAx := col % 2
            let target : Int := if col == k / 2 then (if k % 2 == 0 then 1 else -1) else 0
            ((U : ℝ) * (WEIGHT_SCALE : ℝ) * (target : ℝ)) *
              (if dAx = 0 then (δ pt).1 else (δ pt).2)).sum =
          ((List.range 16).map fun col =>
            let pt := moving.getD (col / 2) 0
            let dAx := col % 2
            let tot := (w.zip edges).foldl (fun s (coeff, ei, ej, sgn) =>
              if pt == ei || pt == ej then
                let other := ei + ej - pt
                let cp := frameCenterAt fr pt
                let co := frameCenterAt fr other
                let delta : Int :=
                  if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
                s + (coeff : Int) * sgn * 2 * delta
              else s) (0 : Int)
            let target : Int := if col == k / 2 then (if k % 2 == 0 then 1 else -1) else 0
            ((tot : ℝ) - (U : ℝ) * (WEIGHT_SCALE : ℝ) * (target : ℝ)) *
              (if dAx = 0 then (δ pt).1 else (δ pt).2)).sum := by
          have hadd := sum_list_add_real (List.range 16)
            (fun col =>
              let pt := moving.getD (col / 2) 0
              let dAx := col % 2
              let tot := (w.zip edges).foldl (fun s (coeff, ei, ej, sgn) =>
                if pt == ei || pt == ej then
                  let other := ei + ej - pt
                  let cp := frameCenterAt fr pt
                  let co := frameCenterAt fr other
                  let delta : Int :=
                    if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
                  s + (coeff : Int) * sgn * 2 * delta
                else s) (0 : Int)
              let target : Int := if col == k / 2 then (if k % 2 == 0 then 1 else -1) else 0
              ((tot : ℝ) - (U : ℝ) * (WEIGHT_SCALE : ℝ) * (target : ℝ)) *
                (if dAx = 0 then (δ pt).1 else (δ pt).2))
            (fun col =>
              let pt := moving.getD (col / 2) 0
              let dAx := col % 2
              let target : Int := if col == k / 2 then (if k % 2 == 0 then 1 else -1) else 0
              ((U : ℝ) * (WEIGHT_SCALE : ℝ) * (target : ℝ)) *
                (if dAx = 0 then (δ pt).1 else (δ pt).2))
          have heq_fn : (fun col =>
              let pt := moving.getD (col / 2) 0
              let dAx := col % 2
              let tot := (w.zip edges).foldl (fun s (coeff, ei, ej, sgn) =>
                if pt == ei || pt == ej then
                  let other := ei + ej - pt
                  let cp := frameCenterAt fr pt
                  let co := frameCenterAt fr other
                  let delta : Int :=
                    if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
                  s + (coeff : Int) * sgn * 2 * delta
                else s) (0 : Int)
              let target : Int := if col == k / 2 then (if k % 2 == 0 then 1 else -1) else 0
              ((tot : ℝ) - (U : ℝ) * (WEIGHT_SCALE : ℝ) * (target : ℝ)) *
                (if dAx = 0 then (δ pt).1 else (δ pt).2) +
              ((U : ℝ) * (WEIGHT_SCALE : ℝ) * (target : ℝ)) *
                (if dAx = 0 then (δ pt).1 else (δ pt).2)) =
            (fun col =>
              let pt := moving.getD (col / 2) 0
              let dAx := col % 2
              let tot := (w.zip edges).foldl (fun s (coeff, ei, ej, sgn) =>
                if pt == ei || pt == ej then
                  let other := ei + ej - pt
                  let cp := frameCenterAt fr pt
                  let co := frameCenterAt fr other
                  let delta : Int :=
                    if dAx == 0 then (cp.x : Int) - (co.x : Int) else (cp.y : Int) - (co.y : Int)
                  s + (coeff : Int) * sgn * 2 * delta
                else s) (0 : Int)
              (tot : ℝ) * (if dAx = 0 then (δ pt).1 else (δ pt).2)) := by
            funext col; ring
          rw [heq_fn] at hadd; linarith
        rw [hsub_eq]
        refine le_trans (abs_sum_list_le _ _) ?_
        apply sum_list_le
        intro col hcol
        have hcol16 : col < 16 := List.mem_range.mp hcol
        rw [abs_mul]
        have hv_le : |if col % 2 = 0 then (δ (moving.getD (col / 2) 0)).1
                      else (δ (moving.getD (col / 2) 0)).2| ≤ M :=
          hc0 ⟨col, hcol16⟩
        exact mul_le_mul_of_nonneg_left hv_le (abs_nonneg _)
      have hbudgetR : (resNat : ℝ) + ((16 + 8 * fr.rad : Nat) : ℝ) *
          ((w.foldl (· + ·) 0 : Nat) : ℝ) < (U : ℝ) * (WEIGHT_SCALE : ℝ) := by
        have h' : ((resNat + (16 + 8 * fr.rad) * w.foldl (· + ·) 0 : Nat) : ℝ) <
            ((U * WEIGHT_SCALE : Nat) : ℝ) := Nat.cast_lt.mpr hbudget
        push_cast at h' ⊢; linarith
      rw [abs_le] at hdiff_le
      nlinarith

end

end N11Gate2
