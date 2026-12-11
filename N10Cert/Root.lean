module

public import N10Cert.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue

/-!
# `N10Cert`: the target number `z10`

`P10` is the monic integer polynomial of degree 22 of the certificate
(`core_algebra.minimal_polynomial`), written out as an explicit expression. The published
bracket is `[7.71, 7.72]` (seal 009, `constants.n10.z_bracket_lo/hi`).

* `P10_eq_eval` — the explicit expression agrees with the coefficient list `P10c`;
* `P10_hasDerivAt`, `P10d_pos` — `P10' > 0` on `[7.71, 7.72]`, by the centred Taylor estimate
  `LPoly.posOnCheck` at centre `1543/200`, radius `1/200` (a finite rational test, evaluated by
  the kernel); `P10_strictMonoOn` — hence `P10` is strictly increasing there;
* `exists_root_tight` — `P10` has a root in the tight bracket (rational sign change + the
  intermediate value theorem); `z10` is that root;
* `P10_root_unique`, `P10_existsUnique_root` — `z10` is the only root of `P10` in
  `[7.71, 7.72]`;
* `Bracket10 lo hi` — a rational bracket inside `[7.71, 7.72]` with `P10 lo ≤ 0 ≤ P10 hi`;
  `z10_mem_of_bracket`, `P10_existsUnique_root_of_bracket` — `z10` lies in every such bracket
  and is the unique root there; instances: the certificate bracket (`bracket_cert`), the tight
  bracket and the three decimal brackets of seal 009;
* `z10_pos`, `cutoff10` — `0 < z10` and `L10 ≤ U10² / z10`.

No fixed-point theorem and no Sturm sequence is used: existence is the intermediate
value theorem, uniqueness is strict monotonicity.
-/

@[expose] public section

namespace N10Cert

open N101213Core

/-- **The polynomial `P10`** (monic, degree 22, integer coefficients). -/
noncomputable def P10 (z : ℝ) : ℝ :=
  z ^ 22 - 16 * z ^ 21 + 83 * z ^ 20 - 132 * z ^ 19 + 240 * z ^ 18 - 8260 * z ^ 17
    + 72477 * z ^ 16 - 328324 * z ^ 15 + 971449 * z ^ 14 - 2184966 * z ^ 13 + 4394183 * z ^ 12
    - 8779564 * z ^ 11 + 16603299 * z ^ 10 - 26716230 * z ^ 9 + 34351525 * z ^ 8
    - 34449092 * z ^ 7 + 26633235 * z ^ 6 - 15671358 * z ^ 5 + 6869635 * z ^ 4
    - 2160096 * z ^ 3 + 456488 * z ^ 2 - 57530 * z + 3241

/-- The explicit expression is the evaluation of the coefficient list `P10c`. -/
theorem P10_eq_eval (z : ℝ) : P10 z = LPoly.eval₂ (Int.castRingHom ℝ) P10c z := by
  simp only [P10, P10c, LPoly.eval₂_cons, LPoly.eval₂_nil, eq_intCast]
  push_cast
  ring

/-- `P10` at a rational point is the cast of the rational value. -/
theorem P10_ratCast (q : ℚ) : P10 (q : ℝ) = ((P10q q : ℚ) : ℝ) := by
  rw [P10_eq_eval, P10q, LPoly.eval₂_ratCast]

/-- The derivative of `P10`, as the evaluation of the coefficient list `dP10c`. -/
noncomputable def P10d (z : ℝ) : ℝ := LPoly.eval₂ (Int.castRingHom ℝ) dP10c z

/-- `dP10c` is the formal derivative of `P10c`. -/
theorem dP10c_check : LPoly.eqCheck (LPoly.deriv P10c) dP10c = true := by decide +kernel

theorem P10_hasDerivAt (z : ℝ) : HasDerivAt P10 (P10d z) z := by
  have h := LPoly.hasDerivAt_eval₂ (Int.castRingHom ℝ) P10c z
  rw [LPoly.eval₂_eq_of_eqCheck (Int.castRingHom ℝ) dP10c_check z] at h
  have e : P10 = fun y => LPoly.eval₂ (Int.castRingHom ℝ) P10c y := funext P10_eq_eval
  rw [e]
  exact h

theorem P10_continuous : Continuous P10 :=
  continuous_iff_continuousAt.2 fun z => (P10_hasDerivAt z).continuousAt

/-- The centred Taylor test for `P10' > 0` on `[1543/200 - 1/200, 1543/200 + 1/200]`. -/
theorem P10d_taylor :
    LPoly.posOnCheck (dP10c.map (Int.castRingHom ℚ)) (1543 / 200) (1 / 200) = true := by
  decide +kernel

/-- `P10' > 0` on `[7.71, 7.72]`. -/
theorem P10d_pos {z : ℝ} (h1 : 771 / 100 ≤ z) (h2 : z ≤ 772 / 100) : 0 < P10d z := by
  apply LPoly.pos_of_posOnCheck_int P10d_taylor
  rw [abs_le]
  push_cast
  constructor <;> linarith

/-- `P10` is strictly increasing on `[7.71, 7.72]`. -/
theorem P10_strictMonoOn : StrictMonoOn P10 (Set.Icc (771 / 100 : ℝ) (772 / 100)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) P10_continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(P10_hasDerivAt x).deriv]
  exact P10d_pos hx.1.le hx.2.le

theorem cast_wide_lo {q : ℚ} (h : 771 / 100 ≤ q) : (771 / 100 : ℝ) ≤ (q : ℝ) := by
  have h' := (Rat.cast_le (K := ℝ)).2 h
  push_cast at h'
  exact h'

theorem cast_wide_hi {q : ℚ} (h : q ≤ 772 / 100) : (q : ℝ) ≤ 772 / 100 := by
  have h' := (Rat.cast_le (K := ℝ)).2 h
  push_cast at h'
  exact h'

/-- A rational bracket inside `[7.71, 7.72]` on which `P10` changes sign. -/
def Bracket10 (lo hi : ℚ) : Prop :=
  771 / 100 ≤ lo ∧ lo ≤ hi ∧ hi ≤ 772 / 100 ∧ P10q lo ≤ 0 ∧ 0 ≤ P10q hi

instance (lo hi : ℚ) : Decidable (Bracket10 lo hi) := by
  unfold Bracket10; infer_instance

/-- The certificate's tight bracket (`kronecker_rur_witness.z_tight_bracket`). -/
theorem bracket_tight : Bracket10 zTightLo zTightHi := by decide +kernel

/-- The tight bracket lies inside the certificate bracket (as the reference requires). -/
theorem tight_subset_cert : zCertLo ≤ zTightLo ∧ zTightLo < zTightHi ∧ zTightHi ≤ zCertHi := by
  decide +kernel

/-- The certificate's bracket (`minimal_polynomial.z_bracket`). -/
theorem bracket_cert : Bracket10 zCertLo zCertHi := by decide +kernel

/-- Seal 009 `z_lo, z_hi` (50 decimals). -/
theorem bracket_seal : Bracket10 zSealLo zSealHi := by decide +kernel

/-- Seal 009 `z_exact30_lo, z_exact30_hi`. -/
theorem bracket_seal30 : Bracket10 zSeal30Lo zSeal30Hi := by decide +kernel

/-- Seal 009 `z_exact12_lo, z_exact12_hi`. -/
theorem bracket_seal12 : Bracket10 zSeal12Lo zSeal12Hi := by decide +kernel

/-- The published bracket `[7.71, 7.72]` itself. -/
theorem bracket_wide : Bracket10 (771 / 100) (772 / 100) := by decide +kernel

/-- `P10` has a root in the tight bracket: rational sign change and the intermediate
value theorem. -/
theorem exists_root_tight :
    ∃ z : ℝ, ((zTightLo : ℝ) ≤ z ∧ z ≤ (zTightHi : ℝ)) ∧ P10 z = 0 := by
  obtain ⟨-, hle, -, hlo, hhi⟩ := bracket_tight
  have hle' : (zTightLo : ℝ) ≤ zTightHi := by exact_mod_cast hle
  have h0 : (0 : ℝ) ∈ Set.Icc (P10 zTightLo) (P10 zTightHi) := by
    rw [P10_ratCast, P10_ratCast]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc hle' P10_continuous.continuousOn h0
  exact ⟨z, ⟨hz.1, hz.2⟩, hz0⟩

/-- **The target number** `z10 = D(10)²` (conditionally): the root of `P10` in the tight
bracket. -/
noncomputable def z10 : ℝ := Classical.choose exists_root_tight

theorem z10_mem_tight : (zTightLo : ℝ) ≤ z10 ∧ z10 ≤ (zTightHi : ℝ) :=
  (Classical.choose_spec exists_root_tight).1

theorem z10_root : P10 z10 = 0 := (Classical.choose_spec exists_root_tight).2

theorem z10_mem_wide : 771 / 100 ≤ z10 ∧ z10 ≤ 772 / 100 := by
  obtain ⟨h1, -, h3, -, -⟩ := bracket_tight
  have h1' : (771 / 100 : ℝ) ≤ zTightLo := cast_wide_lo h1
  have h3' : (zTightHi : ℝ) ≤ 772 / 100 := cast_wide_hi h3
  exact ⟨h1'.trans z10_mem_tight.1, z10_mem_tight.2.trans h3'⟩

theorem z10_pos : 0 < z10 := by linarith [z10_mem_wide.1]

/-- `z10` is the only root of `P10` in `[7.71, 7.72]`. -/
theorem P10_root_unique {w : ℝ} (h1 : 771 / 100 ≤ w) (h2 : w ≤ 772 / 100) (hw : P10 w = 0) :
    w = z10 :=
  P10_strictMonoOn.injOn ⟨h1, h2⟩ ⟨z10_mem_wide.1, z10_mem_wide.2⟩ (hw.trans z10_root.symm)

/-- **`P10` has exactly one root in the published bracket `[7.71, 7.72]`.** -/
theorem P10_existsUnique_root :
    ∃! z : ℝ, z ∈ Set.Icc (771 / 100 : ℝ) (772 / 100) ∧ P10 z = 0 :=
  ⟨z10, ⟨⟨z10_mem_wide.1, z10_mem_wide.2⟩, z10_root⟩,
    fun _ hw => P10_root_unique hw.1.1 hw.1.2 hw.2⟩

/-- `z10` lies in every rational sign-change bracket inside `[7.71, 7.72]`. -/
theorem z10_mem_of_bracket {lo hi : ℚ} (h : Bracket10 lo hi) :
    (lo : ℝ) ≤ z10 ∧ z10 ≤ (hi : ℝ) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have h1' : (771 / 100 : ℝ) ≤ lo := cast_wide_lo h1
  have h2' : (lo : ℝ) ≤ hi := by exact_mod_cast h2
  have h3' : (hi : ℝ) ≤ 772 / 100 := cast_wide_hi h3
  have h4' : P10 (lo : ℝ) ≤ 0 := by rw [P10_ratCast]; exact_mod_cast h4
  have h5' : 0 ≤ P10 (hi : ℝ) := by rw [P10_ratCast]; exact_mod_cast h5
  have hw := z10_mem_wide
  constructor
  · by_contra hc
    push Not at hc
    have := P10_strictMonoOn ⟨hw.1, hw.2⟩ ⟨h1', h2'.trans h3'⟩ hc
    rw [z10_root] at this
    linarith
  · by_contra hc
    push Not at hc
    have := P10_strictMonoOn ⟨h1'.trans h2', h3'⟩ ⟨hw.1, hw.2⟩ hc
    rw [z10_root] at this
    linarith

/-- `P10` has exactly one root in every rational sign-change bracket inside `[7.71, 7.72]`. -/
theorem P10_existsUnique_root_of_bracket {lo hi : ℚ} (h : Bracket10 lo hi) :
    ∃! z : ℝ, z ∈ Set.Icc (lo : ℝ) (hi : ℝ) ∧ P10 z = 0 := by
  have hz := z10_mem_of_bracket h
  obtain ⟨h1, -, h3, -, -⟩ := h
  have h1' : (771 / 100 : ℝ) ≤ lo := cast_wide_lo h1
  have h3' : (hi : ℝ) ≤ 772 / 100 := cast_wide_hi h3
  exact ⟨z10, ⟨⟨hz.1, hz.2⟩, z10_root⟩,
    fun _ hw => P10_root_unique (h1'.trans hw.1.1) (hw.1.2.trans h3') hw.2⟩

/-- `z10` lies in the certificate bracket. -/
theorem z10_mem_cert : (zCertLo : ℝ) ≤ z10 ∧ z10 ≤ (zCertHi : ℝ) := z10_mem_of_bracket bracket_cert

theorem U10_pos : 0 < U10 := by decide

/-- The exact cross-multiplied cutoff test of the reference (`L_n · z_hi ≤ U²`). -/
theorem cutoff10q : (L10 : ℚ) * zCertHi ≤ (U10 : ℚ) ^ 2 := by decide +kernel

/-- **The integer cutoff**: `L10 ≤ U10² / z10`. -/
theorem cutoff10 : (L10 : ℝ) ≤ (U10 : ℝ) ^ 2 / z10 := by
  rw [le_div_iff₀ z10_pos]
  have h1 : ((L10 : ℚ) : ℝ) * ((zCertHi : ℚ) : ℝ) ≤ ((U10 : ℚ) : ℝ) ^ 2 := by
    exact_mod_cast cutoff10q
  have h2 : (0 : ℝ) ≤ ((L10 : ℚ) : ℝ) := by
    have : (0 : ℚ) ≤ (L10 : ℚ) := by decide +kernel
    exact_mod_cast this
  have h3 : ((L10 : ℚ) : ℝ) * z10 ≤ ((L10 : ℚ) : ℝ) * ((zCertHi : ℚ) : ℝ) :=
    mul_le_mul_of_nonneg_left z10_mem_cert.2 h2
  have e1 : ((L10 : ℚ) : ℝ) = (L10 : ℝ) := by norm_cast
  have e2 : ((U10 : ℚ) : ℝ) = (U10 : ℝ) := by norm_cast
  rw [e1] at h3
  rw [e1, e2] at h1
  linarith

end N10Cert
