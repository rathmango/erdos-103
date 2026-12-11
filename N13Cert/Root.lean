module

public import N13Cert.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue

/-!
# `N13Cert`: the target number `z13`

`P13` is the monic integer polynomial of degree 18 of the certificate
(`core_algebra.minimal_polynomial`), written out as an explicit expression. The published
bracket is `[9.93, 9.94]` (seal 009, `constants.n13.z_bracket_lo/hi`).

* `P13_eq_eval` — the explicit expression agrees with the coefficient list `P13c`;
* `P13_hasDerivAt`, `P13d_pos` — `P13' > 0` on `[9.93, 9.94]`, by the centred Taylor estimate
  `LPoly.posOnCheck` at centre `1987/200`, radius `1/200` (a finite rational test, evaluated by
  the kernel); `P13_strictMonoOn` — hence `P13` is strictly increasing there;
* `exists_root_tight` — `P13` has a root in the tight bracket (rational sign change + the
  intermediate value theorem); `z13` is that root;
* `P13_root_unique`, `P13_existsUnique_root` — `z13` is the only root of `P13` in
  `[9.93, 9.94]`;
* `Bracket13 lo hi` — a rational bracket inside `[9.93, 9.94]` with `P13 lo ≤ 0 ≤ P13 hi`;
  `z13_mem_of_bracket`, `P13_existsUnique_root_of_bracket` — `z13` lies in every such bracket
  and is the unique root there; instances: the certificate bracket (`bracket_cert`), the tight
  bracket and the three decimal brackets of seal 009;
* `z13_pos`, `cutoff13` — `0 < z13` and `L13 ≤ U13² / z13`.

No fixed-point theorem and no Sturm sequence is used: existence is the intermediate
value theorem, uniqueness is strict monotonicity.
-/

@[expose] public section

namespace N13Cert

open N101213Core

/-- **The polynomial `P13`** (monic, degree 18, integer coefficients). -/
noncomputable def P13 (z : ℝ) : ℝ :=
  z ^ 18 - 22 * z ^ 17 + 182 * z ^ 16 - 882 * z ^ 15 + 2638 * z ^ 14 + 2513 * z ^ 13
    + 8477 * z ^ 12 - 498360 * z ^ 11 + 1369615 * z ^ 10 + 3837571 * z ^ 9 - 19128796 * z ^ 8
    + 12844442 * z ^ 7 + 45552497 * z ^ 6 - 97943616 * z ^ 5 + 79165406 * z ^ 4
    - 30073926 * z ^ 3 + 5748313 * z ^ 2 - 1191972 * z + 218439

/-- The explicit expression is the evaluation of the coefficient list `P13c`. -/
theorem P13_eq_eval (z : ℝ) : P13 z = LPoly.eval₂ (Int.castRingHom ℝ) P13c z := by
  simp only [P13, P13c, LPoly.eval₂_cons, LPoly.eval₂_nil, eq_intCast]
  push_cast
  ring

/-- `P13` at a rational point is the cast of the rational value. -/
theorem P13_ratCast (q : ℚ) : P13 (q : ℝ) = ((P13q q : ℚ) : ℝ) := by
  rw [P13_eq_eval, P13q, LPoly.eval₂_ratCast]

/-- The derivative of `P13`, as the evaluation of the coefficient list `dP13c`. -/
noncomputable def P13d (z : ℝ) : ℝ := LPoly.eval₂ (Int.castRingHom ℝ) dP13c z

/-- `dP13c` is the formal derivative of `P13c`. -/
theorem dP13c_check : LPoly.eqCheck (LPoly.deriv P13c) dP13c = true := by decide +kernel

theorem P13_hasDerivAt (z : ℝ) : HasDerivAt P13 (P13d z) z := by
  have h := LPoly.hasDerivAt_eval₂ (Int.castRingHom ℝ) P13c z
  rw [LPoly.eval₂_eq_of_eqCheck (Int.castRingHom ℝ) dP13c_check z] at h
  have e : P13 = fun y => LPoly.eval₂ (Int.castRingHom ℝ) P13c y := funext P13_eq_eval
  rw [e]
  exact h

theorem P13_continuous : Continuous P13 :=
  continuous_iff_continuousAt.2 fun z => (P13_hasDerivAt z).continuousAt

/-- The centred Taylor test for `P13' > 0` on `[1987/200 - 1/200, 1987/200 + 1/200]`. -/
theorem P13d_taylor :
    LPoly.posOnCheck (dP13c.map (Int.castRingHom ℚ)) (1987 / 200) (1 / 200) = true := by
  decide +kernel

/-- `P13' > 0` on `[9.93, 9.94]`. -/
theorem P13d_pos {z : ℝ} (h1 : 993 / 100 ≤ z) (h2 : z ≤ 994 / 100) : 0 < P13d z := by
  apply LPoly.pos_of_posOnCheck_int P13d_taylor
  rw [abs_le]
  push_cast
  constructor <;> linarith

/-- `P13` is strictly increasing on `[9.93, 9.94]`. -/
theorem P13_strictMonoOn : StrictMonoOn P13 (Set.Icc (993 / 100 : ℝ) (994 / 100)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) P13_continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(P13_hasDerivAt x).deriv]
  exact P13d_pos hx.1.le hx.2.le

theorem cast_wide_lo {q : ℚ} (h : 993 / 100 ≤ q) : (993 / 100 : ℝ) ≤ (q : ℝ) := by
  have h' := (Rat.cast_le (K := ℝ)).2 h
  push_cast at h'
  exact h'

theorem cast_wide_hi {q : ℚ} (h : q ≤ 994 / 100) : (q : ℝ) ≤ 994 / 100 := by
  have h' := (Rat.cast_le (K := ℝ)).2 h
  push_cast at h'
  exact h'

/-- A rational bracket inside `[9.93, 9.94]` on which `P13` changes sign. -/
def Bracket13 (lo hi : ℚ) : Prop :=
  993 / 100 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 994 / 100 ∧ P13q lo ≤ 0 ∧ 0 ≤ P13q hi

instance (lo hi : ℚ) : Decidable (Bracket13 lo hi) := by
  unfold Bracket13; infer_instance

/-- The certificate's tight bracket (`kronecker_rur_witness.z_tight_bracket`). -/
theorem bracket_tight : Bracket13 zTightLo zTightHi := by decide +kernel

/-- The tight bracket lies inside the certificate bracket (as the reference requires). -/
theorem tight_subset_cert : zCertLo ≤ zTightLo ∧ zTightLo < zTightHi ∧ zTightHi ≤ zCertHi := by
  decide +kernel

/-- The certificate's bracket (`minimal_polynomial.z_bracket`). -/
theorem bracket_cert : Bracket13 zCertLo zCertHi := by decide +kernel

/-- Seal 009 `z_lo, z_hi` (50 decimals). -/
theorem bracket_seal : Bracket13 zSealLo zSealHi := by decide +kernel

/-- Seal 009 `z_exact30_lo, z_exact30_hi`. -/
theorem bracket_seal30 : Bracket13 zSeal30Lo zSeal30Hi := by decide +kernel

/-- Seal 009 `z_exact12_lo, z_exact12_hi`. -/
theorem bracket_seal12 : Bracket13 zSeal12Lo zSeal12Hi := by decide +kernel

/-- The published bracket `[9.93, 9.94]` itself. -/
theorem bracket_wide : Bracket13 (993 / 100) (994 / 100) := by decide +kernel

/-- `P13` has a root in the tight bracket: rational sign change and the intermediate
value theorem. -/
theorem exists_root_tight :
    ∃ z : ℝ, ((zTightLo : ℝ) ≤ z ∧ z ≤ (zTightHi : ℝ)) ∧ P13 z = 0 := by
  obtain ⟨-, hle, -, hlo, hhi⟩ := bracket_tight
  have hle' : (zTightLo : ℝ) ≤ zTightHi := by exact_mod_cast hle
  have h0 : (0 : ℝ) ∈ Set.Icc (P13 zTightLo) (P13 zTightHi) := by
    rw [P13_ratCast, P13_ratCast]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hle' P13_continuous.continuousOn h0
  exact ⟨z, ⟨hz.1, hz.2⟩, hz0⟩

/-- **The target number** `z13 = D(13)²` (conditionally): the root of `P13` in the tight
bracket. -/
noncomputable def z13 : ℝ := Classical.choose exists_root_tight

theorem z13_mem_tight : (zTightLo : ℝ) ≤ z13 ∧ z13 ≤ (zTightHi : ℝ) :=
  (Classical.choose_spec exists_root_tight).1

theorem z13_root : P13 z13 = 0 := (Classical.choose_spec exists_root_tight).2

theorem z13_mem_wide : 993 / 100 ≤ z13 ∧ z13 ≤ 994 / 100 := by
  obtain ⟨h1, -, h3, -, -⟩ := bracket_tight
  have h1' : (993 / 100 : ℝ) ≤ zTightLo := cast_wide_lo h1
  have h3' : (zTightHi : ℝ) ≤ 994 / 100 := cast_wide_hi h3
  exact ⟨h1'.trans z13_mem_tight.1, z13_mem_tight.2.trans h3'⟩

theorem z13_pos : 0 < z13 := by linarith [z13_mem_wide.1]

/-- `z13` is the only root of `P13` in `[9.93, 9.94]`. -/
theorem P13_root_unique {w : ℝ} (h1 : 993 / 100 ≤ w) (h2 : w ≤ 994 / 100) (hw : P13 w = 0) :
    w = z13 :=
  P13_strictMonoOn.injOn ⟨h1, h2⟩ ⟨z13_mem_wide.1, z13_mem_wide.2⟩ (hw.trans z13_root.symm)

/-- **`P13` has exactly one root in the published bracket `[9.93, 9.94]`.** -/
theorem P13_existsUnique_root :
    ∃! z : ℝ, z ∈ Set.Icc (993 / 100 : ℝ) (994 / 100) ∧ P13 z = 0 :=
  ⟨z13, ⟨⟨z13_mem_wide.1, z13_mem_wide.2⟩, z13_root⟩,
    fun _ hw => P13_root_unique hw.1.1 hw.1.2 hw.2⟩

/-- `z13` lies in every rational sign-change bracket inside `[9.93, 9.94]`. -/
theorem z13_mem_of_bracket {lo hi : ℚ} (h : Bracket13 lo hi) :
    (lo : ℝ) ≤ z13 ∧ z13 ≤ (hi : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h1' : (993 / 100 : ℝ) ≤ lo := cast_wide_lo h1
  have h2' : (lo : ℝ) ≤ hi := by exact_mod_cast h2
  have h3' : (hi : ℝ) ≤ 994 / 100 := cast_wide_hi h3
  have h4' : P13 (lo : ℝ) ≤ 0 := by rw [P13_ratCast]; exact_mod_cast h4
  have h5' : 0 ≤ P13 (hi : ℝ) := by rw [P13_ratCast]; exact_mod_cast h5
  have hw := z13_mem_wide
  constructor
  · by_contra hc
    push Not at hc
    have := P13_strictMonoOn ⟨hw.1, hw.2⟩ ⟨h1', h2'.trans h3'⟩ hc
    rw [z13_root] at this
    linarith
  · by_contra hc
    push Not at hc
    have := P13_strictMonoOn ⟨h1'.trans h2', h3'⟩ ⟨hw.1, hw.2⟩ hc
    rw [z13_root] at this
    linarith

/-- `P13` has exactly one root in every rational sign-change bracket inside `[9.93, 9.94]`. -/
theorem P13_existsUnique_root_of_bracket {lo hi : ℚ} (h : Bracket13 lo hi) :
    ∃! z : ℝ, z ∈ Set.Icc (lo : ℝ) (hi : ℝ) ∧ P13 z = 0 := by
  have hz := z13_mem_of_bracket h
  obtain ⟨h1, -, h3, -, -⟩ := h
  have h1' : (993 / 100 : ℝ) ≤ lo := cast_wide_lo h1
  have h3' : (hi : ℝ) ≤ 994 / 100 := cast_wide_hi h3
  exact ⟨z13, ⟨⟨hz.1, hz.2⟩, z13_root⟩,
    fun _ hw => P13_root_unique (h1'.trans hw.1.1) (hw.1.2.trans h3') hw.2⟩

/-- `z13` lies in the certificate bracket. -/
theorem z13_mem_cert : (zCertLo : ℝ) ≤ z13 ∧ z13 ≤ (zCertHi : ℝ) := z13_mem_of_bracket bracket_cert

theorem U13_pos : 0 < U13 := by decide

/-- The exact cross-multiplied cutoff test of the reference (`L_n · z_hi ≤ U²`). -/
theorem cutoff13q : (L13 : ℚ) * zCertHi ≤ (U13 : ℚ) ^ 2 := by decide +kernel

/-- **The integer cutoff**: `L13 ≤ U13² / z13`. -/
theorem cutoff13 : (L13 : ℝ) ≤ (U13 : ℝ) ^ 2 / z13 := by
  rw [le_div_iff₀ z13_pos]
  have h1 : ((L13 : ℚ) : ℝ) * ((zCertHi : ℚ) : ℝ) ≤ ((U13 : ℚ) : ℝ) ^ 2 := by
    exact_mod_cast cutoff13q
  have h2 : (0 : ℝ) ≤ ((L13 : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ (L13 : ℚ) := by decide +kernel
    exact_mod_cast this
  have h3 : ((L13 : ℚ) : ℝ) * z13 ≤ ((L13 : ℚ) : ℝ) * ((zCertHi : ℚ) : ℝ) :=
    mul_le_mul_of_nonneg_left z13_mem_cert.2 h2
  have e1 : ((L13 : ℚ) : ℝ) = (L13 : ℝ) := by norm_cast
  have e2 : ((U13 : ℚ) : ℝ) = (U13 : ℝ) := by norm_cast
  rw [e1] at h3
  rw [e1, e2] at h1
  linarith

end N13Cert
