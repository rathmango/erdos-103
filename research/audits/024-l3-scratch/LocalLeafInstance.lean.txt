import N101213Core

open N101213Core Erdos103

/-! Positive control for the `"L"` interface: an equilateral-triangle frame (n = 3, z = 1),
Lemma 3.1 certificate checked by `decide +kernel`, and `boxClosed_local` instantiated with the
exact real frame `q* = (0,0), (1,0), (1/2, √3/2)` on a genuine (nonempty) leaf box. -/

def Qtri : Fin 3 → QIv × QIv :=
  ![(⟨0, 0⟩, ⟨0, 0⟩), (⟨1, 1⟩, ⟨0, 0⟩), (⟨1/2, 1/2⟩, ⟨866025/1000000, 866026/1000000⟩)]
def Etri : List (Edge 3) := [⟨0, 2, false⟩, ⟨1, 2, false⟩, ⟨0, 2, true⟩, ⟨1, 2, true⟩]
def wtri : Fin 3 → Bool → Bool → List ℕ := fun _ ax sg =>
  match ax, sg with
  | false, false => [0, 5000, 5000, 0]
  | false, true  => [5000, 0, 0, 5000]
  | true,  false => [0, 0, 2887, 2887]
  | true,  true  => [2887, 2887, 0, 0]
def Ftri : Frame31 3 := ⟨0, 1, Etri, Qtri, 1/2, 10000, wtri⟩

noncomputable def Stri : Fin 3 → ℝ × ℝ := ![(0, 0), (1, 0), (1/2, Real.sqrt 3 / 2)]
def Bt : Fin 3 → IntBox := ![IntBox.point 0 0, IntBox.point 1000 0, ⟨500, 500, 866, 867⟩]

theorem sqrt3_bounds : (1732050 / 1000000 : ℝ) ≤ Real.sqrt 3 ∧ Real.sqrt 3 ≤ 1732052 / 1000000 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  · rw [Real.sqrt_le_left (by norm_num)]; norm_num

theorem Bt_closed : BoxClosed 1000 1 Stri Bt := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨hlo, hhi⟩ := sqrt3_bounds
  refine boxClosed_local (U := 1000) (S := Stri) (B := Bt) one_pos Ftri (by decide +kernel)
    (qs := Stri) ?_ (by simp [Stri, Ftri]) (by simp [Stri, Ftri]) ?_ ?_ (fun v w => by simp)
    (sx := false) (sy := false) (τ := ![0, 1, 2]) (by decide +kernel)
  · intro m
    fin_cases m <;> simp [InQBox, QIv.Mem, Ftri, Qtri, Stri] <;> constructor <;> linarith
  · intro e he hd
    simp only [Ftri, Etri, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [Stri, distSq] <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  · intro e he hd
    simp only [Ftri, Etri, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [Stri, distSq] <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

#print axioms Bt_closed

/-- End-to-end n = 3 instance of the closing theorem through a genuine Lemma 3.1 `"L"` leaf
(cover = identity or `flipY`, one leaf box `Bt`): `D(3) = 1`, `h 3 = 1`. -/
theorem three_via_local_leaf : minDiam 3 = 1 ∧ h 3 = 1 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hS1 : ∀ i j : Fin (1 + 2), i ≠ j → 1 ≤ distSq (Stri i) (Stri j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [Stri, distSq] <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have hS2 : ∀ i j : Fin (1 + 2), distSq (Stri i) (Stri j) ≤ 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Stri, distSq] <;> nlinarith
  have hSact : ∀ i : Fin (1 + 2), ∃ j, j ≠ i ∧
      (distSq (Stri i) (Stri j) = 1 ∨ distSq (Stri i) (Stri j) = 1) := by
    intro i
    fin_cases i
    · exact ⟨1, by decide, Or.inl (by simp [Stri, distSq])⟩
    · exact ⟨0, by decide, Or.inl (by simp [Stri, distSq])⟩
    · exact ⟨0, by decide, Or.inl (by simp [Stri, distSq]; nlinarith)⟩
  have key := global_soundness_of_boxCover (k := 1) (U := 1000) (by norm_num) (z := 1) one_pos
    Stri hS1 hS2 hSact (fun s X hs hX => by
      have h02 := hX.lower 0 2 (by decide)
      have h12 := hX.lower 1 2 (by decide)
      have u02 := hX.upper 0 2
      have u12 := hX.upper 1 2
      rw [hX.anchor0] at h02 u02
      rw [hX.anchor1] at h12 u12
      simp only [distSq] at h02 h12 u02 u12
      push_cast at hs h02 h12 u02 u12
      have hx : (X 2).1 = 500 := by nlinarith
      have hy2 : (X 2).2 ^ 2 = 750000 := by nlinarith
      rcases le_total 0 (X 2).2 with hy | hy
      · refine ⟨X, GridEquiv.refl X, hX, Bt, ?_, Bt_closed⟩
        intro i
        fin_cases i
        · simp [Bt, InBox, IntBox.point, hX.anchor0]
        · simp [Bt, InBox, IntBox.point, hX.anchor1]
        · simp only [Bt, InBox]
          simp [hx]
          constructor <;> nlinarith
      · refine ⟨flipY X, gridEquiv_flipY X, hX.flipY, Bt, ?_, Bt_closed⟩
        intro i
        fin_cases i
        · simp [Bt, InBox, IntBox.point, flipY, hX.anchor0]
        · simp [Bt, InBox, IntBox.point, flipY, hX.anchor1]
        · simp only [Bt, InBox, flipY]
          simp [hx]
          constructor <;> nlinarith)
  exact ⟨by simpa using key.1, key.2.2.2⟩

#print axioms three_via_local_leaf
