module

public import N10Cert.Root
public import N10Cert.CheckEdges
public import N10Cert.CheckEnclosure

/-!
# `N10Cert`: the exact candidate `S10` for `n = 10`

The candidate is the Kronecker RUR realization of the certificate
(`core_algebra.kronecker_rur_witness`) at the root `z10` of `P10`:

`x_i = NX_i(z10) / P10'(z10)`,  `y_i = NY_i(z10) / P10'(z10) · y_ref`,
`y_ref = √S(z10) / |P10'(z10)|` (certificate sign `y_sign = +1`),

written with the integer polynomials `nx_i = M10 · NX_i`, `ny_i = M10 · NY_i` and
`S_M = M10² · S`:  `x_i = nx_i(z10) / (M10 · P10'(z10))`,
`y_i = ny_i(z10) / (M10 · P10'(z10)) · (√S_M(z10) / |M10 · P10'(z10)|)`.

* `S10` — the candidate (`S10_fst`, `S10_snd` spell out the coordinates);
* `Sm10_pos` — `S_M(z10) > 0`, from the interval enclosure on the tight bracket;
* `S10_edge`, `S10_unit_edges`, `S10_diam_edges` — the 13 unit edges have squared length `1`
  and the 5 diameter edges squared length `z10`: the integer polynomial identities of
  `CheckEdges.lean`, evaluated at the root (no interval arithmetic);
* `cart_mem` — `S10 i` lies in the rational box `cartIv10 i`;
* `q0`, `q0_inQ0box` — the frame-0 coordinates of `S10` (similarity with `0 ↦ (0, 0)`,
  `2 ↦ (1, 0)`) lie in the certificate's Krawczyk box `Q0box10`. The box is used as
  enclosure data: that the exact point lies in it is proved here by interval evaluation of
  the RUR on the tight bracket, not by a fixed-point argument;
* `S10_pair` — every pair is equal, a unit edge, a diameter edge, or has squared distance
  strictly between `1` and `z10` (the reference's inactive-pair test on the Krawczyk box);
* `S10_sep`, `S10_le_z10`, `S10_active` — the three candidate hypotheses of
  `global_soundness`.
-/

@[expose] public section

namespace N10Cert

open N101213Core

/-- `P10'(z10)`. -/
noncomputable def A10 : ℝ := P10d z10

/-- `S_M(z10)`, the radicand of `y_ref`. -/
noncomputable def Sm10 : ℝ := LPoly.eval₂ (Int.castRingHom ℝ) SM10c z10

/-- `nx_i(z10)`. -/
noncomputable def X10 (i : Fin 10) : ℝ := LPoly.eval₂ (Int.castRingHom ℝ) (nx10 i) z10

/-- `ny_i(z10)`. -/
noncomputable def Y10 (i : Fin 10) : ℝ := LPoly.eval₂ (Int.castRingHom ℝ) (ny10 i) z10

/-- **The exact candidate** for `n = 10`: the RUR realization at `z10`. -/
noncomputable def S10 (i : Fin 10) : ℝ × ℝ := rurPoint (M10 : ℝ) A10 Sm10 (X10 i) (Y10 i)

theorem S10_fst (i : Fin 10) : (S10 i).1 = X10 i / ((M10 : ℝ) * A10) := rfl

theorem S10_snd (i : Fin 10) :
    (S10 i).2 = Y10 i / ((M10 : ℝ) * A10) * (Real.sqrt Sm10 / |(M10 : ℝ) * A10|) := rfl

/-! ### Values of the auxiliary polynomials at the root -/

theorem A10_pos : 0 < A10 := P10d_pos z10_mem_wide.1 z10_mem_wide.2

theorem M10_pos : (0 : ℝ) < (M10 : ℝ) := by
  have : (0 : ℤ) < M10 := by decide
  exact_mod_cast this

theorem MA10_pos : 0 < (M10 : ℝ) * A10 := mul_pos M10_pos A10_pos

theorem P10c_root : LPoly.eval₂ (Int.castRingHom ℝ) P10c z10 = 0 := by
  rw [← P10_eq_eval]; exact z10_root

theorem A2_eval : LPoly.eval₂ (Int.castRingHom ℝ) A2c10 z10 = ((M10 : ℝ) * A10) ^ 2 := by
  rw [LPoly.eval₂_eq_of_eqCheck (Int.castRingHom ℝ) A2c10_check z10, LPoly.eval₂_smul,
    LPoly.eval₂_mul]
  show ((M10 * M10 : ℤ) : ℝ) * (A10 * A10) = _
  push_cast
  ring

theorem A4_eval : LPoly.eval₂ (Int.castRingHom ℝ) A4c10 z10 = ((M10 : ℝ) * A10) ^ 4 := by
  rw [LPoly.eval₂_eq_of_eqCheck (Int.castRingHom ℝ) A4c10_check z10, LPoly.eval₂_mul, A2_eval]
  ring

theorem Sm10_eq : Sm10 = ((M10 : ℝ) * A10) ^ 2 * z10 - (X10 2 - X10 0) ^ 2 := by
  unfold Sm10
  rw [LPoly.eval₂_eq_of_eqCheck (Int.castRingHom ℝ) SM10c_check z10, LPoly.eval₂_sub,
    LPoly.eval₂_zero_cons, LPoly.eval₂_mul, LPoly.eval₂_sub, A2_eval]
  unfold X10
  ring

/-! ### The enclosure chain: real numbers in their rational intervals -/

theorem enclosure_facts :
    0 < ztIv10.lo ∧ 0 < dpIv10.lo ∧ 0 < maIv10.lo ∧ 0 < smIv10.lo ∧ 0 ≤ sqrtLo10 ∧
      0 ≤ sqrtHi10 ∧ sqrtLo10 * sqrtLo10 ≤ smIv10.lo ∧ smIv10.hi ≤ sqrtHi10 * sqrtHi10 ∧
      ∀ k : Fin 10, k ≠ 0 → k ≠ 2 → boxSubset (q0Iv10 k) (Q0box10 k) = true := by
  have h := enclosureCheck10_true
  simp only [enclosureCheck10, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun k hk0 hk2 => ?_⟩
  rcases h9 k (List.mem_finRange k) with (hk | hk) | hk
  · exact absurd hk hk0
  · exact absurd hk hk2
  · exact hk

theorem zt_mem : ztIv10.Mem z10 := z10_mem_tight

theorem A10_mem : dpIv10.Mem A10 := QIv.mem_ivEval dP10c zt_mem

theorem MA10_mem : maIv10.Mem ((M10 : ℝ) * A10) := by
  have h := QIv.mem_mul (QIv.mem_ofRat (M10 : ℚ)) A10_mem
  rw [Rat.cast_intCast] at h
  exact h

theorem X10_mem (i : Fin 10) : (nxIv10 i).Mem (X10 i) := QIv.mem_ivEval (nx10 i) zt_mem

theorem Y10_mem (i : Fin 10) : (nyIv10 i).Mem (Y10 i) := QIv.mem_ivEval (ny10 i) zt_mem

theorem Sm10_mem : smIv10.Mem Sm10 := by
  have h := QIv.mem_sub
    (QIv.mem_mul (QIv.mem_mul (QIv.mem_ofRat ((M10 : ℚ) * (M10 : ℚ))) (QIv.mem_sq A10_mem)) zt_mem)
    (QIv.mem_sq (QIv.mem_sub (X10_mem 2) (X10_mem 0)))
  have e : Sm10 = (((M10 : ℚ) * (M10 : ℚ) : ℚ) : ℝ) * A10 ^ 2 * z10 - (X10 2 - X10 0) ^ 2 := by
    rw [Sm10_eq]; push_cast; ring
  rw [e]
  exact h

/-- **`S_M(z10) > 0`**: the radicand of `y_ref` is positive (interval enclosure on the tight
bracket). -/
theorem Sm10_pos : 0 < Sm10 := by
  have h : (0 : ℝ) < smIv10.lo := by exact_mod_cast enclosure_facts.2.2.2.1
  exact lt_of_lt_of_le h Sm10_mem.1

theorem sqrtSm10_mem : sqrtIv10.Mem (Real.sqrt Sm10) := by
  obtain ⟨-, -, -, -, h5, h6, h7, h8, -⟩ := enclosure_facts
  exact QIv.mem_sqrt h5 h7 h8 h6 Sm10_mem

theorem yref10_mem : yrefIv10.Mem (Real.sqrt Sm10 / |(M10 : ℝ) * A10|) := by
  rw [abs_of_pos MA10_pos]
  exact QIv.mem_div enclosure_facts.2.2.1 sqrtSm10_mem MA10_mem

/-- The candidate point `S10 i` lies in the rational box `cartIv10 i`. -/
theorem cart_mem (i : Fin 10) : InQBox (cartIv10 i) (S10 i) :=
  ⟨QIv.mem_div enclosure_facts.2.2.1 (X10_mem i) MA10_mem,
    QIv.mem_mul (QIv.mem_div enclosure_facts.2.2.1 (Y10_mem i) MA10_mem) yref10_mem⟩

/-! ### Active edges: exact identities at the root -/

/-- Every active edge has the exact squared length (`1` or `z10`): the integer polynomial
identity with its quotient witness, evaluated at the root `z10`. -/
theorem S10_edge : ∀ r ∈ rurEdges10,
    distSq (S10 r.1.1) (S10 r.1.2.1) = if r.1.2.2 then z10 else 1 := by
  intro r hr
  have h := rurEdgeCheck_sound (rurEdges10_check r hr) P10c_root
  rw [LPoly.eval₂_sub, LPoly.eval₂_sub, A2_eval, A4_eval] at h
  exact distSq_rurPoint MA10_pos.ne' Sm10_pos.le h

/-- The 13 unit edges have squared length `1`. -/
theorem S10_unit_edges : ∀ e ∈ unitEdges10, distSq (S10 e.1) (S10 e.2) = 1 := by
  intro e he
  have hm : (e.1, e.2, false) ∈ rurEdges10.map Prod.fst := by
    rw [rurEdges10_edges]
    exact List.mem_append_left _ (List.mem_map.2 ⟨e, he, rfl⟩)
  obtain ⟨r, hr, hre⟩ := List.mem_map.1 hm
  have h := S10_edge r hr
  rw [hre] at h
  exact h

/-- The 5 diameter edges have squared length `z10`. -/
theorem S10_diam_edges : ∀ e ∈ diamEdges10, distSq (S10 e.1) (S10 e.2) = z10 := by
  intro e he
  have hm : (e.1, e.2, true) ∈ rurEdges10.map Prod.fst := by
    rw [rurEdges10_edges]
    exact List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩)
  obtain ⟨r, hr, hre⟩ := List.mem_map.1 hm
  have h := S10_edge r hr
  rw [hre] at h
  exact h

/-! ### Frame-0 coordinates in the Krawczyk box -/

theorem S10_02 : distSq (S10 0) (S10 2) = z10 := S10_diam_edges (0, 2) (by decide)

/-- Frame-0 coordinates of the candidate: the similarity image with `S10 0 ↦ (0, 0)`,
`S10 2 ↦ (1, 0)`. -/
noncomputable def q0 (k : Fin 10) : ℝ × ℝ := frameMap (S10 0) (S10 2) z10 (S10 k)

theorem q0_zero : q0 0 = (0, 0) := frameMap_anchor0 _ _ _

theorem q0_two : q0 2 = (1, 0) := frameMap_anchor1 z10_pos.ne' S10_02

theorem Q0box10_zero : Q0box10 0 = (⟨0, 0⟩, ⟨0, 0⟩) := by decide +kernel

theorem Q0box10_two : Q0box10 2 = (⟨1, 1⟩, ⟨0, 0⟩) := by decide +kernel

theorem mem_point (q : ℚ) : (⟨q, q⟩ : QIv).Mem (q : ℝ) := ⟨le_refl _, le_refl _⟩

/-- **The exact frame-0 coordinates lie in the certificate's Krawczyk box.** -/
theorem q0_inQ0box (k : Fin 10) : InQBox (Q0box10 k) (q0 k) := by
  by_cases hk0 : k = 0
  · rw [hk0, Q0box10_zero, q0_zero]
    exact ⟨by simpa using mem_point 0, by simpa using mem_point 0⟩
  by_cases hk2 : k = 2
  · rw [hk2, Q0box10_two, q0_two]
    exact ⟨by simpa using mem_point 1, by simpa using mem_point 0⟩
  have hm : InQBox (q0Iv10 k) (q0 k) :=
    frameIv_mem enclosure_facts.1 zt_mem (cart_mem 0) (cart_mem 2) (cart_mem k)
  have hs := enclosure_facts.2.2.2.2.2.2.2.2 k hk0 hk2
  simp only [boxSubset, Bool.and_eq_true] at hs
  exact ⟨QIv.mem_of_subset hs.1 hm.1, QIv.mem_of_subset hs.2 hm.2⟩

theorem S10_distSq_q0 (i j : Fin 10) : distSq (S10 i) (S10 j) = z10 * distSq (q0 i) (q0 j) := by
  unfold q0
  rw [distSq_frameMap z10_pos.ne' S10_02, mul_div_cancel₀ _ z10_pos.ne']

theorem d2_mem (i j : Fin 10) : (d2Iv10 i j).Mem (distSq (q0 i) (q0 j)) :=
  QIv.mem_add (QIv.mem_sq (QIv.mem_sub (q0_inQ0box i).1 (q0_inQ0box j).1))
    (QIv.mem_sq (QIv.mem_sub (q0_inQ0box i).2 (q0_inQ0box j).2))

/-! ### All pairs -/

/-- Kernel classification of all pairs: equal, active edge, or the Krawczyk-box interval of
the frame-0 squared distance lies strictly between `u_hi` and `1` (the reference's inactive
pair test). -/
theorem pairs10 : ∀ i j : Fin 10, i = j ∨ (i, j) ∈ unitEdges10 ∨ (j, i) ∈ unitEdges10 ∨
    (i, j) ∈ diamEdges10 ∨ (j, i) ∈ diamEdges10 ∨
    (uHi10 < (d2Iv10 i j).lo ∧ (d2Iv10 i j).hi < 1) := by
  decide +kernel

/-- `1 / u_hi` is the lower end of the certificate bracket (the reference's
`z_bracket = [1 / u_hi, 1 / u_lo]`). -/
theorem uHi10_zCertLo : uHi10 * zCertLo = 1 ∧ 0 < uHi10 := by decide +kernel

/-- Every pair of candidate points is equal, a unit edge, a diameter edge, or strictly between. -/
theorem S10_pair (i j : Fin 10) : i = j ∨ distSq (S10 i) (S10 j) = 1 ∨
    distSq (S10 i) (S10 j) = z10 ∨ (1 < distSq (S10 i) (S10 j) ∧ distSq (S10 i) (S10 j) < z10) := by
  rcases pairs10 i j with h | h | h | h | h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (S10_unit_edges (i, j) h))
  · exact Or.inr (Or.inl (by rw [distSq_comm]; exact S10_unit_edges (j, i) h))
  · exact Or.inr (Or.inr (Or.inl (S10_diam_edges (i, j) h)))
  · exact Or.inr (Or.inr (Or.inl (by rw [distSq_comm]; exact S10_diam_edges (j, i) h)))
  · refine Or.inr (Or.inr (Or.inr ?_))
    have hd := d2_mem i j
    have h1' : (uHi10 : ℝ) < (d2Iv10 i j).lo := by exact_mod_cast h1
    have h2' : ((d2Iv10 i j).hi : ℝ) < 1 := by exact_mod_cast h2
    have hu : (uHi10 : ℝ) * (zCertLo : ℝ) = 1 := by exact_mod_cast uHi10_zCertLo.1
    have hu0 : (0 : ℝ) < uHi10 := by exact_mod_cast uHi10_zCertLo.2
    have hz := z10_mem_cert.1
    have hzp := z10_pos
    rw [S10_distSq_q0]
    constructor
    · have ha : (uHi10 : ℝ) * (zCertLo : ℝ) ≤ (uHi10 : ℝ) * z10 :=
        mul_le_mul_of_nonneg_left hz hu0.le
      have hb : z10 * (uHi10 : ℝ) < z10 * distSq (q0 i) (q0 j) :=
        mul_lt_mul_of_pos_left (lt_of_lt_of_le h1' hd.1) hzp
      linarith
    · have hb : z10 * distSq (q0 i) (q0 j) < z10 * 1 :=
        mul_lt_mul_of_pos_left (lt_of_le_of_lt hd.2 h2') hzp
      linarith

theorem one_lt_z10 : 1 < z10 := by linarith [z10_mem_wide.1]

/-! ### The hypotheses of `global_soundness` -/

/-- `hS1`: the candidate is unit-separated. -/
theorem S10_sep : ∀ i j : Fin 10, i ≠ j → 1 ≤ distSq (S10 i) (S10 j) := by
  intro i j hij
  rcases S10_pair i j with h | h | h | h
  · exact absurd h hij
  · exact h.ge
  · rw [h]; exact one_lt_z10.le
  · exact h.1.le

/-- `hS2`: the candidate has squared diameter at most `z10`. -/
theorem S10_le_z10 : ∀ i j : Fin 10, distSq (S10 i) (S10 j) ≤ z10 := by
  intro i j
  rcases S10_pair i j with h | h | h | h
  · rw [h]
    have : distSq (S10 j) (S10 j) = 0 := by unfold distSq; ring
    rw [this]; exact z10_pos.le
  · rw [h]; exact one_lt_z10.le
  · exact h.le
  · exact h.2.le

/-- Every vertex lies on an active edge (kernel evaluation on the edge lists). -/
theorem active10 : ∀ i : Fin 10, ∃ j : Fin 10, j ≠ i ∧ ((i, j) ∈ unitEdges10 ∨
    (j, i) ∈ unitEdges10 ∨ (i, j) ∈ diamEdges10 ∨ (j, i) ∈ diamEdges10) := by
  decide +kernel

/-- `hSact`: every vertex of the candidate has an active edge (`z₀(S10) = 0`). -/
theorem S10_active : ∀ i : Fin 10, ∃ j : Fin 10, j ≠ i ∧
    (distSq (S10 i) (S10 j) = 1 ∨ distSq (S10 i) (S10 j) = z10) := by
  intro i
  obtain ⟨j, hji, h⟩ := active10 i
  refine ⟨j, hji, ?_⟩
  rcases h with h | h | h | h
  · exact Or.inl (S10_unit_edges (i, j) h)
  · exact Or.inl (by rw [distSq_comm]; exact S10_unit_edges (j, i) h)
  · exact Or.inr (S10_diam_edges (i, j) h)
  · exact Or.inr (by rw [distSq_comm]; exact S10_diam_edges (j, i) h)

end N10Cert
