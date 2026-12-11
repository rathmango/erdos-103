module

public import N12Cert.QSqrt3
public import N12Cert.Data
public import N101213Core.Global

/-!
# `N12Cert`: the candidate `S12` and the non-covering hypotheses of `global_soundness`

* `S12 : Fin 12 → ℝ × ℝ` — the candidate with exact coordinates in `ℚ(√3)` (generated table
  `S12c`, certificate field `core_algebra.unnorm_coords_q_sqrt3`);
* `z12 = 5 + 2 √3` — the squared diameter (`core_algebra.z_q_sqrt3`).

Proved over `ℝ`:

* `S12_sep` — `1 ≤ ‖S12 i - S12 j‖²` for `i ≠ j` (`hS1`);
* `S12_le_z12` — `‖S12 i - S12 j‖² ≤ z12` (`hS2`);
* `S12_active` — every vertex has a partner at squared distance exactly `1` or exactly `z12`
  (`hSact`);
* `S12_unit_edges`, `S12_diam_edges` — the 21 listed unit edges have squared length `1`, the 6
  listed diameter edges have squared length `z12`;
* `z12_pos`, `cutoff12` — `0 < z12` and `(L12 : ℝ) ≤ U12² / z12`.

Each statement is reduced to a finite exact computation in `ℚ(√3)` on the table `S12c`,
evaluated by the kernel (`decide +kernel`).
-/

@[expose] public section

namespace N12Cert

open N101213Core

/-- Coefficients of the candidate point `i`. -/
def S12cF (i : Fin 12) : (ℚ × ℚ) × (ℚ × ℚ) := S12c.getD i.val ((0, 0), (0, 0))

/-- **The candidate** `S12`: point `i` is `(a + b √3, c + d √3)` for
`S12cF i = ((a, b), (c, d))`. -/
noncomputable def S12 : Fin 12 → ℝ × ℝ := fun i => pt3 (S12cF i)

/-- The squared diameter `z = 5 + 2 √3` of the candidate (root of `z² - 10 z + 13`). -/
noncomputable def z12 : ℝ := 5 + 2 * Real.sqrt 3

theorem z12_eq : z12 = q3 (5, 2) := by unfold z12 q3; push_cast; ring

theorem z12_pos : 0 < z12 := by
  unfold z12
  have := Real.sqrt_nonneg 3
  linarith

/-- `z12` is a root of the minimal polynomial `z² - 10 z + 13`. -/
theorem z12_root : z12 ^ 2 - 10 * z12 + 13 = 0 := by
  unfold z12
  linear_combination 4 * sqrt3_mul_self

theorem S12_distSq (i j : Fin 12) :
    distSq (S12 i) (S12 j) = q3 (dsq3 (S12cF i) (S12cF j)) := distSq_pt3 _ _

/-! ### Kernel-evaluated facts on the coefficient table -/

theorem S12c_sep :
    ∀ i j : Fin 12, i ≠ j → q3le (1, 0) (dsq3 (S12cF i) (S12cF j)) = true := by
  decide +kernel

theorem S12c_le_z :
    ∀ i j : Fin 12, q3le (dsq3 (S12cF i) (S12cF j)) (5, 2) = true := by
  decide +kernel

theorem S12c_active :
    ∀ i : Fin 12, ∃ j : Fin 12, j ≠ i ∧
      (dsq3 (S12cF i) (S12cF j) = (1, 0) ∨ dsq3 (S12cF i) (S12cF j) = (5, 2)) := by
  decide +kernel

theorem S12c_unit_edges :
    ∀ e ∈ unitEdges12, dsq3 (S12cF e.1) (S12cF e.2) = (1, 0) := by
  decide +kernel

theorem S12c_diam_edges :
    ∀ e ∈ diamEdges12, dsq3 (S12cF e.1) (S12cF e.2) = (5, 2) := by
  decide +kernel

/-- Minimum active degree `≥ 3` (the reference checks `min_active_degree >= 3`; only
`S12_active`, i.e. degree `≥ 1`, is used by `global_soundness`). -/
theorem S12c_active_degree :
    ∀ i : Fin 12, 3 ≤ ((unitEdges12 ++ diamEdges12).filter fun e => e.1 = i ∨ e.2 = i).length := by
  decide +kernel

theorem cutoff12c : q3le ((L12 : ℚ) * 5, (L12 : ℚ) * 2) ((U12 : ℚ) ^ 2, 0) = true := by
  decide +kernel

/-! ### The hypotheses of `global_soundness` -/

/-- `hS1`: the candidate is unit-separated. -/
theorem S12_sep : ∀ i j : Fin 12, i ≠ j → 1 ≤ distSq (S12 i) (S12 j) := by
  intro i j hij
  have h := q3_le (S12c_sep i j hij)
  rw [q3_rat] at h
  rw [S12_distSq]
  exact_mod_cast h

/-- `hS2`: all squared distances of the candidate are `≤ z12`. -/
theorem S12_le_z12 : ∀ i j : Fin 12, distSq (S12 i) (S12 j) ≤ z12 := by
  intro i j
  rw [S12_distSq, z12_eq]
  exact q3_le (S12c_le_z i j)

/-- `hSact`: every vertex of the candidate has an active edge (`z₀(S12) = 0`). -/
theorem S12_active : ∀ i : Fin 12, ∃ j : Fin 12, j ≠ i ∧
    (distSq (S12 i) (S12 j) = 1 ∨ distSq (S12 i) (S12 j) = z12) := by
  intro i
  obtain ⟨j, hji, h⟩ := S12c_active i
  refine ⟨j, hji, ?_⟩
  rw [S12_distSq, z12_eq]
  rcases h with h | h
  · left; rw [h, q3_rat]; norm_num
  · right; rw [h]

/-- The 21 unit edges of the certificate have squared length exactly `1`. -/
theorem S12_unit_edges : ∀ e ∈ unitEdges12, distSq (S12 e.1) (S12 e.2) = 1 := by
  intro e he
  rw [S12_distSq, S12c_unit_edges e he, q3_rat]; norm_num

/-- The 6 diameter edges of the certificate have squared length exactly `z12`. -/
theorem S12_diam_edges : ∀ e ∈ diamEdges12, distSq (S12 e.1) (S12 e.2) = z12 := by
  intro e he
  rw [S12_distSq, S12c_diam_edges e he, z12_eq]

/-- The cutoff: `L12 ≤ U12² / z12` (the integer lower bound used by every leaf rule). -/
theorem cutoff12 : (L12 : ℝ) ≤ (U12 : ℝ) ^ 2 / z12 := by
  rw [le_div_iff₀ z12_pos]
  have h := q3_le cutoff12c
  rw [q3_rat] at h
  have e : q3 ((L12 : ℚ) * 5, (L12 : ℚ) * 2) = (L12 : ℝ) * z12 := by
    unfold q3 z12; push_cast; ring
  rw [e] at h
  exact_mod_cast h

theorem U12_pos : 0 < U12 := by decide

end N12Cert
