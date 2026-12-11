import N101213Core

open N101213Core Erdos103

/-! ## A1. Farkas row with `i = j`.
A single lower-secant row on the pair `(0, 0)` makes the aggregated inequality
`rhs = -w L < 0 = boxMin` hold for *every* box (would refute every box, unsound);
`farkasCheck` must reject it through its `i ≠ j` guard. -/
def B2 : Fin 2 → IntBox := ![IntBox.point 0 0, IntBox.point 10 0]
def rowII : List (FarkasEntry 2) := [⟨0, 0, false, 1⟩]
-- the inequality part alone would pass:
example : decide (farkasRhs 50 100 B2 rowII <
    boxMin B2 (farkasCoef (fun e => e.fx B2) rowII) (farkasCoef (fun e => e.fy B2) rowII)) = true := by
  decide
-- but the full check rejects:
example : farkasCheck 50 100 B2 rowII = false := by decide
-- empty Farkas list is rejected (rhs = 0 = boxMin):
example : farkasCheck 50 100 B2 [] = false := by decide

/-! ## A2. Cone direction `h = 0` on the true anchored box (n = 2, U = 10). -/
example : coneCheck 10 B2 0 0 0 = false := by decide
example : coneCheck 10 B2 1 0 0 = false := by decide
-- positive control (n = 3): X₂ = (6, 8) is a diameter partner of anchor 0; h = (1, 1) works.
def B3 : Fin 3 → IntBox := ![IntBox.point 0 0, IntBox.point 10 0, IntBox.point 6 8]
example : coneCheck 10 B3 0 1 1 = true := by decide
example : coneCheck 10 B3 0 0 0 = false := by decide
-- a non-anchor `a` is rejected
example : coneCheck 10 B3 2 1 1 = false := by decide

/-! ## A3/A5/A6. Lemma 3.1 frame: a passing toy frame (equilateral triangle, z = 1) and
mutations: `R = 1`, empty edge list, `a = b`. -/
def Qtri : Fin 3 → QIv × QIv :=
  ![(⟨0, 0⟩, ⟨0, 0⟩), (⟨1, 1⟩, ⟨0, 0⟩),
    (⟨1/2, 1/2⟩, ⟨866025/1000000, 866026/1000000⟩)]
def Etri : List (Edge 3) :=
  [⟨0, 2, false⟩, ⟨1, 2, false⟩, ⟨0, 2, true⟩, ⟨1, 2, true⟩]
/-- weights for the signed directions of vertex 2 (order: unit02, unit12, diam02, diam12). -/
def wtri : Fin 3 → Bool → Bool → List ℕ := fun _ ax sg =>
  match ax, sg with
  | false, false => [0, 5000, 5000, 0]      -- +x
  | false, true  => [5000, 0, 0, 5000]      -- -x
  | true,  false => [0, 0, 2887, 2887]      -- +y
  | true,  true  => [2887, 2887, 0, 0]      -- -y
def Ftri : Frame31 3 := ⟨0, 1, Etri, Qtri, 1/2, 10000, wtri⟩
example : Ftri.check = true := by decide +kernel
-- R = 1 is rejected
example : ({ Ftri with R := 1 } : Frame31 3).check = false := by decide +kernel
-- R = 0 is rejected
example : ({ Ftri with R := 0 } : Frame31 3).check = false := by decide +kernel
-- empty edge list is rejected
example : ({ Ftri with edges := [] } : Frame31 3).check = false := by decide +kernel
-- all-diameter edge list (no unit edge, no scale recovery) is rejected
example : ({ Ftri with edges := [⟨0, 2, true⟩, ⟨1, 2, true⟩] } : Frame31 3).check = false := by decide +kernel
-- weights too small to be a certificate are rejected
example : ({ Ftri with wt := fun _ _ _ => [1, 1, 1, 1] } : Frame31 3).check = false := by decide +kernel

/-! ## A4. Local leaf: `τ` not a bijection, wrong anchor assignment, `a = b`. -/
-- a box around the true apex, U = 1000: x ∈ [500, 500], y ∈ [866, 866]
def Bloc : Fin 3 → IntBox := ![IntBox.point 0 0, IntBox.point 1000 0, ⟨500, 500, 866, 866⟩]
example : localCheck Ftri 1000 Bloc false false ![0, 1, 2] = true := by decide +kernel
-- reflected leaf (sx = 1, sy = 1): apex box at y = -866, anchors swapped
def BlocR : Fin 3 → IntBox := ![IntBox.point 0 0, IntBox.point 1000 0, ⟨500, 500, -866, -866⟩]
example : localCheck Ftri 1000 BlocR true true ![1, 0, 2] = true := by decide +kernel
example : localCheck Ftri 1000 BlocR true true ![0, 1, 2] = false := by decide +kernel  -- anchors not swapped
-- non-injective τ
example : localCheck Ftri 1000 Bloc false false ![0, 1, 1] = false := by decide +kernel
example : localCheck Ftri 1000 Bloc false false ![0, 0, 2] = false := by decide +kernel
-- frame with a = b: every τ fails (τ 0 = τ 1 contradicts Nodup)
example : ∀ τ : Fin 3 → Fin 3,
    localCheck ({ Ftri with b := 0 } : Frame31 3) 1000 Bloc false false τ = false := by decide +kernel
-- U ≤ 0 rejected
example : localCheck Ftri 0 Bloc false false ![0, 1, 2] = false := by decide +kernel
-- a box exceeding the radius R_f = 1/2 is rejected
def Bfar : Fin 3 → IntBox := ![IntBox.point 0 0, IntBox.point 1000 0, ⟨0, 1000, 0, 1000⟩]
example : localCheck Ftri 1000 Bfar false false ![0, 1, 2] = false := by decide +kernel

/-! ## A7. `hcover` is not vacuous: with a wrong `z` it is refutable (n = 2, U = 1, z = 2). -/
theorem hcover_refutable_wrong_z :
    ¬ (∀ (s : ℝ) (X : Fin (0 + 2) → ℝ × ℝ), ((1 : Int) : ℝ) ^ 2 / 2 ≤ s → Admissible 1 s X →
      ∃ X', GridEquiv X X' ∧ Admissible 1 s X' ∧
        (ConeImprovable 1 s X' ∨ FrameIdentified 1 2 ![(0, 0), (1, 0)] s X')) := by
  intro hc
  have hX : Admissible (k := 0) 1 1 ![(0, 0), (1, 0)] := by
    refine ⟨rfl, by simp, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [distSq]
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [distSq]
  obtain ⟨X', -, hX', hout⟩ := hc 1 _ (by norm_num) hX
  have h01 := hX'.distSq_anchors
  rcases hout with ⟨a, ha, h, hu, hd⟩ | ⟨hs, -⟩
  · rcases ha with rfl | rfl
    · have e1 := hu 1 (by decide) (by simpa using h01)
      have e2 := hd 1 (by decide) h01
      linarith
    · have h10 : distSq (X' 1) (X' 0) = ((1 : Int) : ℝ) ^ 2 := by rw [distSq_comm]; exact h01
      have e1 := hu 0 (by decide) (by simpa using h10)
      have e2 := hd 0 (by decide) h10
      linarith
  · norm_num at hs

#print axioms hcover_refutable_wrong_z
-- deliberate negative control: must FAIL (the toy frame does pass)
example : Ftri.check = false := by decide +kernel
-- deliberate negative control: must FAIL (i = j row rejected)
example : farkasCheck 50 100 B2 rowII = true := by decide
