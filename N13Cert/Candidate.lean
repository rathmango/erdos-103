module

public import N13Cert.Root
public import N13Cert.CheckEdges
public import N13Cert.CheckEnclosure

/-!
# `N13Cert`: the exact candidate `S13` for `n = 13`

The candidate is the Kronecker RUR realization of the certificate
(`core_algebra.kronecker_rur_witness`) at the root `z13` of `P13`:

`x_i = NX_i(z13) / P13'(z13)`,  `y_i = NY_i(z13) / P13'(z13) · y_ref`,
`y_ref = √S(z13) / |P13'(z13)|` (certificate sign `y_sign = +1`),

written with the integer polynomials `nx_i = M13 · NX_i`, `ny_i = M13 · NY_i` and
`S_M = M13² · S`:  `x_i = nx_i(z13) / (M13 · P13'(z13))`,
`y_i = ny_i(z13) / (M13 · P13'(z13)) · (√S_M(z13) / |M13 · P13'(z13)|)`.

* `S13` — the candidate (`S13_fst`, `S13_snd` spell out the coordinates);
* `Sm13_pos` — `S_M(z13) > 0`, from the interval enclosure on the tight bracket;
* `S13_edge`, `S13_unit_edges`, `S13_diam_edges` — the 19 unit edges have squared length `1`
  and the 6 diameter edges squared length `z13`: the integer polynomial identities of
  `CheckEdges.lean`, evaluated at the root (no interval arithmetic);
* `cart_mem`, `C_mem` — `S13 i` lies in the rational box `cartIv13 i`, hence in the dyadic box
  `C13box i`;
* `q0`, `q0_inQ0box` — the frame-0 coordinates of `S13` (similarity with `0 ↦ (0, 0)`,
  `11 ↦ (1, 0)`) lie in the reference's frame-0 enclosure `Q0box13` (`Q_0^sym`, which the
  reference derives from its Eisenstein 7×7 Krawczyk box). The box is used as enclosure data:
  that the exact point lies in it is proved here by interval evaluation of the RUR on the
  tight bracket, not by a fixed-point argument;
* `S13_pair` — every pair is equal, a unit edge, a diameter edge, or has squared distance
  strictly between `1` and `z13` (interval evaluation on the dyadic boxes of the exact
  candidate; the reference makes the same test on its Eisenstein box);
* `S13_sep`, `S13_le_z13`, `S13_active` — the three candidate hypotheses of
  `global_soundness`.
-/

@[expose] public section

namespace N13Cert

open N101213Core

/-- `P13'(z13)`. -/
noncomputable def A13 : ℝ := P13d z13

/-- `S_M(z13)`, the radicand of `y_ref`. -/
noncomputable def Sm13 : ℝ := LPoly.eval₂ (Int.castRingHom ℝ) SM13c z13

/-- `nx_i(z13)`. -/
noncomputable def X13 (i : Fin 13) : ℝ := LPoly.eval₂ (Int.castRingHom ℝ) (nx13 i) z13

/-- `ny_i(z13)`. -/
noncomputable def Y13 (i : Fin 13) : ℝ := LPoly.eval₂ (Int.castRingHom ℝ) (ny13 i) z13

/-- **The exact candidate** for `n = 13`: the RUR realization at `z13`. -/
noncomputable def S13 (i : Fin 13) : ℝ × ℝ := rurPoint (M13 : ℝ) A13 Sm13 (X13 i) (Y13 i)

theorem S13_fst (i : Fin 13) : (S13 i).1 = X13 i / ((M13 : ℝ) * A13) := rfl

theorem S13_snd (i : Fin 13) :
    (S13 i).2 = Y13 i / ((M13 : ℝ) * A13) * (Real.sqrt Sm13 / |(M13 : ℝ) * A13|) := rfl

/-! ### Values of the auxiliary polynomials at the root -/

theorem A13_pos : 0 < A13 := P13d_pos z13_mem_wide.1 z13_mem_wide.2

theorem M13_pos : (0 : ℝ) < (M13 : ℝ) := by
  have : (0 : ℤ) < M13 := by decide
  exact_mod_cast this

theorem MA13_pos : 0 < (M13 : ℝ) * A13 := mul_pos M13_pos A13_pos

theorem P13c_root : LPoly.eval₂ (Int.castRingHom ℝ) P13c z13 = 0 := by
  rw [← P13_eq_eval]; exact z13_root

theorem A2_eval : LPoly.eval₂ (Int.castRingHom ℝ) A2c13 z13 = ((M13 : ℝ) * A13) ^ 2 := by
  rw [LPoly.eval₂_eq_of_eqCheck (Int.castRingHom ℝ) A2c13_check z13, LPoly.eval₂_smul,
    LPoly.eval₂_mul]
  show ((M13 * M13 : ℤ) : ℝ) * (A13 * A13) = _
  push_cast
  ring

theorem A4_eval : LPoly.eval₂ (Int.castRingHom ℝ) A4c13 z13 = ((M13 : ℝ) * A13) ^ 4 := by
  rw [LPoly.eval₂_eq_of_eqCheck (Int.castRingHom ℝ) A4c13_check z13, LPoly.eval₂_mul, A2_eval]
  ring

theorem Sm13_eq : Sm13 = ((M13 : ℝ) * A13) ^ 2 - (X13 0 - X13 1) ^ 2 := by
  unfold Sm13
  rw [LPoly.eval₂_eq_of_eqCheck (Int.castRingHom ℝ) SM13c_check z13, LPoly.eval₂_sub,
    LPoly.eval₂_mul, LPoly.eval₂_sub, A2_eval]
  unfold X13
  ring

/-! ### The enclosure chain: real numbers in their rational intervals -/

theorem enclosure_facts :
    0 < ztIv13.lo ∧ 0 < dpIv13.lo ∧ 0 < maIv13.lo ∧ 0 < smIv13.lo ∧ 0 ≤ sqrtLo13 ∧
      0 ≤ sqrtHi13 ∧ sqrtLo13 * sqrtLo13 ≤ smIv13.lo ∧ smIv13.hi ≤ sqrtHi13 * sqrtHi13 ∧
      ∀ i : Fin 13, boxSubset (cartIv13 i) (C13box i) = true := by
  have h := enclosureCheck13_true
  simp only [enclosureCheck13, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun i => h9 i (List.mem_finRange i)⟩

theorem zt_mem : ztIv13.Mem z13 := z13_mem_tight

theorem A13_mem : dpIv13.Mem A13 := QIv.mem_ivEval dP13c zt_mem

theorem MA13_mem : maIv13.Mem ((M13 : ℝ) * A13) := by
  have h := QIv.mem_mul (QIv.mem_ofRat (M13 : ℚ)) A13_mem
  rw [Rat.cast_intCast] at h
  exact h

theorem X13_mem (i : Fin 13) : (nxIv13 i).Mem (X13 i) := QIv.mem_ivEval (nx13 i) zt_mem

theorem Y13_mem (i : Fin 13) : (nyIv13 i).Mem (Y13 i) := QIv.mem_ivEval (ny13 i) zt_mem

theorem Sm13_mem : smIv13.Mem Sm13 := by
  have h := QIv.mem_sub
    (QIv.mem_mul (QIv.mem_ofRat ((M13 : ℚ) * (M13 : ℚ))) (QIv.mem_sq A13_mem))
    (QIv.mem_sq (QIv.mem_sub (X13_mem 0) (X13_mem 1)))
  have e : Sm13 = (((M13 : ℚ) * (M13 : ℚ) : ℚ) : ℝ) * A13 ^ 2 - (X13 0 - X13 1) ^ 2 := by
    rw [Sm13_eq]; push_cast; ring
  rw [e]
  exact h

/-- **`S_M(z13) > 0`**: the radicand of `y_ref` is positive (interval enclosure on the tight
bracket). -/
theorem Sm13_pos : 0 < Sm13 := by
  have h : (0 : ℝ) < smIv13.lo := by exact_mod_cast enclosure_facts.2.2.2.1
  exact lt_of_lt_of_le h Sm13_mem.1

theorem sqrtSm13_mem : sqrtIv13.Mem (Real.sqrt Sm13) := by
  obtain ⟨-, -, -, -, h5, h6, h7, h8, -⟩ := enclosure_facts
  exact QIv.mem_sqrt h5 h7 h8 h6 Sm13_mem

theorem yref13_mem : yrefIv13.Mem (Real.sqrt Sm13 / |(M13 : ℝ) * A13|) := by
  rw [abs_of_pos MA13_pos]
  exact QIv.mem_div enclosure_facts.2.2.1 sqrtSm13_mem MA13_mem

/-- The candidate point `S13 i` lies in the rational box `cartIv13 i`. -/
theorem cart_mem (i : Fin 13) : InQBox (cartIv13 i) (S13 i) :=
  ⟨QIv.mem_div enclosure_facts.2.2.1 (X13_mem i) MA13_mem,
    QIv.mem_mul (QIv.mem_div enclosure_facts.2.2.1 (Y13_mem i) MA13_mem) yref13_mem⟩

/-! ### Active edges: exact identities at the root -/

/-- Every active edge has the exact squared length (`1` or `z13`): the integer polynomial
identity with its quotient witness, evaluated at the root `z13`. -/
theorem S13_edge : ∀ r ∈ rurEdges13,
    distSq (S13 r.1.1) (S13 r.1.2.1) = if r.1.2.2 then z13 else 1 := by
  intro r hr
  have h := rurEdgeCheck_sound (rurEdges13_check r hr) P13c_root
  rw [LPoly.eval₂_sub, LPoly.eval₂_sub, A2_eval, A4_eval] at h
  exact distSq_rurPoint MA13_pos.ne' Sm13_pos.le h

/-- The 13 unit edges have squared length `1`. -/
theorem S13_unit_edges : ∀ e ∈ unitEdges13, distSq (S13 e.1) (S13 e.2) = 1 := by
  intro e he
  have hm : (e.1, e.2, false) ∈ rurEdges13.map Prod.fst := by
    rw [rurEdges13_edges]
    exact List.mem_append_left _ (List.mem_map.2 ⟨e, he, rfl⟩)
  obtain ⟨r, hr, hre⟩ := List.mem_map.1 hm
  have h := S13_edge r hr
  rw [hre] at h
  exact h

/-- The 5 diameter edges have squared length `z13`. -/
theorem S13_diam_edges : ∀ e ∈ diamEdges13, distSq (S13 e.1) (S13 e.2) = z13 := by
  intro e he
  have hm : (e.1, e.2, true) ∈ rurEdges13.map Prod.fst := by
    rw [rurEdges13_edges]
    exact List.mem_append_right _ (List.mem_map.2 ⟨e, he, rfl⟩)
  obtain ⟨r, hr, hre⟩ := List.mem_map.1 hm
  have h := S13_edge r hr
  rw [hre] at h
  exact h

/-! ### The dyadic boxes, frame-0 coordinates in the reference enclosure -/

/-- The candidate point `S13 i` lies in its dyadic box. -/
theorem C_mem (i : Fin 13) : InQBox (C13box i) (S13 i) := by
  have hs := enclosure_facts.2.2.2.2.2.2.2.2 i
  simp only [boxSubset, Bool.and_eq_true] at hs
  exact ⟨QIv.mem_of_subset hs.1 (cart_mem i).1, QIv.mem_of_subset hs.2 (cart_mem i).2⟩

theorem S13_0_11 : distSq (S13 0) (S13 11) = z13 := S13_diam_edges (0, 11) (by decide)

/-- Frame-0 coordinates of the candidate: the similarity image with `S13 0 ↦ (0, 0)`,
`S13 11 ↦ (1, 0)`. -/
noncomputable def q0 (k : Fin 13) : ℝ × ℝ := frameMap (S13 0) (S13 11) z13 (S13 k)

theorem q0_zero : q0 0 = (0, 0) := frameMap_anchor0 _ _ _

theorem q0_eleven : q0 11 = (1, 0) := frameMap_anchor1 z13_pos.ne' S13_0_11

theorem Q0box13_zero : Q0box13 0 = (⟨0, 0⟩, ⟨0, 0⟩) := by decide +kernel

theorem Q0box13_eleven : Q0box13 11 = (⟨1, 1⟩, ⟨0, 0⟩) := by decide +kernel

theorem mem_point (q : ℚ) : (⟨q, q⟩ : QIv).Mem (q : ℝ) := ⟨le_refl _, le_refl _⟩

theorem frame0_facts :
    ∀ k : Fin 13, k ≠ 0 → k ≠ 11 → boxSubset (q0Iv13 k) (Q0box13 k) = true := by
  have h := frame0Check13_true
  simp only [frame0Check13, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  intro k hk0 hk11
  rcases h k (List.mem_finRange k) with (hk | hk) | hk
  · exact absurd hk hk0
  · exact absurd hk hk11
  · exact hk

/-- **The exact frame-0 coordinates lie in the reference's frame-0 enclosure `Q_0^sym`.** -/
theorem q0_inQ0box (k : Fin 13) : InQBox (Q0box13 k) (q0 k) := by
  by_cases hk0 : k = 0
  · rw [hk0, Q0box13_zero, q0_zero]
    exact ⟨by simpa using mem_point 0, by simpa using mem_point 0⟩
  by_cases hk11 : k = 11
  · rw [hk11, Q0box13_eleven, q0_eleven]
    exact ⟨by simpa using mem_point 1, by simpa using mem_point 0⟩
  have hm : InQBox (q0Iv13 k) (q0 k) :=
    frameIv_mem enclosure_facts.1 zt_mem (C_mem 0) (C_mem 11) (C_mem k)
  have hs := frame0_facts k hk0 hk11
  simp only [boxSubset, Bool.and_eq_true] at hs
  exact ⟨QIv.mem_of_subset hs.1 hm.1, QIv.mem_of_subset hs.2 hm.2⟩

theorem d2_mem (i j : Fin 13) : (d2Iv13 i j).Mem (distSq (S13 i) (S13 j)) :=
  QIv.mem_add (QIv.mem_sq (QIv.mem_sub (C_mem i).1 (C_mem j).1))
    (QIv.mem_sq (QIv.mem_sub (C_mem i).2 (C_mem j).2))

/-! ### All pairs -/

/-- Kernel classification of all pairs: equal, active edge, or the interval of the squared
distance of the two dyadic boxes lies strictly between `1` and the lower end of the tight
bracket (the reference's inactive-pair test `1 < d² < z_lo`). -/
theorem pairs13 : ∀ i j : Fin 13, i = j ∨ (i, j) ∈ unitEdges13 ∨ (j, i) ∈ unitEdges13 ∨
    (i, j) ∈ diamEdges13 ∨ (j, i) ∈ diamEdges13 ∨
    (1 < (d2Iv13 i j).lo ∧ (d2Iv13 i j).hi < zTightLo) := by
  decide +kernel

/-- Every pair of candidate points is equal, a unit edge, a diameter edge, or strictly between. -/
theorem S13_pair (i j : Fin 13) : i = j ∨ distSq (S13 i) (S13 j) = 1 ∨
    distSq (S13 i) (S13 j) = z13 ∨ (1 < distSq (S13 i) (S13 j) ∧ distSq (S13 i) (S13 j) < z13) := by
  rcases pairs13 i j with h | h | h | h | h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl (S13_unit_edges (i, j) h))
  · exact Or.inr (Or.inl (by rw [distSq_comm]; exact S13_unit_edges (j, i) h))
  · exact Or.inr (Or.inr (Or.inl (S13_diam_edges (i, j) h)))
  · exact Or.inr (Or.inr (Or.inl (by rw [distSq_comm]; exact S13_diam_edges (j, i) h)))
  · refine Or.inr (Or.inr (Or.inr ?_))
    have hd := d2_mem i j
    have h1' : ((1 : ℚ) : ℝ) < (d2Iv13 i j).lo := by exact_mod_cast h1
    have h2' : ((d2Iv13 i j).hi : ℝ) < (zTightLo : ℝ) := by exact_mod_cast h2
    rw [Rat.cast_one] at h1'
    exact ⟨lt_of_lt_of_le h1' hd.1, lt_of_le_of_lt hd.2 (lt_of_lt_of_le h2' z13_mem_tight.1)⟩

theorem one_lt_z13 : 1 < z13 := by linarith [z13_mem_wide.1]

/-! ### The hypotheses of `global_soundness` -/

/-- `hS1`: the candidate is unit-separated. -/
theorem S13_sep : ∀ i j : Fin 13, i ≠ j → 1 ≤ distSq (S13 i) (S13 j) := by
  intro i j hij
  rcases S13_pair i j with h | h | h | h
  · exact absurd h hij
  · exact h.ge
  · rw [h]; exact one_lt_z13.le
  · exact h.1.le

/-- `hS2`: the candidate has squared diameter at most `z13`. -/
theorem S13_le_z13 : ∀ i j : Fin 13, distSq (S13 i) (S13 j) ≤ z13 := by
  intro i j
  rcases S13_pair i j with h | h | h | h
  · rw [h]
    have : distSq (S13 j) (S13 j) = 0 := by unfold distSq; ring
    rw [this]; exact z13_pos.le
  · rw [h]; exact one_lt_z13.le
  · exact h.le
  · exact h.2.le

/-- Every vertex lies on an active edge (kernel evaluation on the edge lists). -/
theorem active13 : ∀ i : Fin 13, ∃ j : Fin 13, j ≠ i ∧ ((i, j) ∈ unitEdges13 ∨
    (j, i) ∈ unitEdges13 ∨ (i, j) ∈ diamEdges13 ∨ (j, i) ∈ diamEdges13) := by
  decide +kernel

/-- `hSact`: every vertex of the candidate has an active edge (`z₀(S13) = 0`). -/
theorem S13_active : ∀ i : Fin 13, ∃ j : Fin 13, j ≠ i ∧
    (distSq (S13 i) (S13 j) = 1 ∨ distSq (S13 i) (S13 j) = z13) := by
  intro i
  obtain ⟨j, hji, h⟩ := active13 i
  refine ⟨j, hji, ?_⟩
  rcases h with h | h | h | h
  · exact Or.inl (S13_unit_edges (i, j) h)
  · exact Or.inl (by rw [distSq_comm]; exact S13_unit_edges (j, i) h)
  · exact Or.inr (S13_diam_edges (i, j) h)
  · exact Or.inr (by rw [distSq_comm]; exact S13_diam_edges (j, i) h)

end N13Cert
