module

public import N13Cert.Defs

/-!
# `N13Cert`: kernel evaluation of the polynomial identities

* `A2c13_check`, `A4c13_check`, `SM13c_check` — the auxiliary polynomials are
  `M13² P13'²`, `(M13² P13'²)²` and `M13² P13'² − (nx_0 − nx_1)²`;
* `ny13_base_ref` — `NY_1 = 0` and `NY_0 = P13'`;
* `edgeId13_0` … `edgeId13_24` — for the active edge number `t` (`(i, j, diam)` with quotient
  `Q`):  `A2c13 (nx_i − nx_j)² + SM13c (ny_i − ny_j)² = z^[diam] A4c13 + Q · P13c` in `ℤ[z]`
  (both sides of degree up to 68, coefficients up to 200 bits; `Q` of degree up to 51, up
  to 174 bits; three quotients are zero).
  One declaration per edge keeps the peak memory of the kernel low;
* `rurEdges13_check` — the identity holds for all 25 entries of `rurEdges13`;
* `rurEdges13_edges` — the 25 edges are the 19 unit edges followed by the 6 diameter edges.
-/

@[expose] public section

namespace N13Cert

open N101213Core

theorem A2c13_check :
    LPoly.eqCheck A2c13 (LPoly.smul (M13 * M13) (LPoly.mul dP13c dP13c)) = true := by
  decide +kernel

theorem A4c13_check : LPoly.eqCheck A4c13 (LPoly.mul A2c13 A2c13) = true := by decide +kernel

theorem SM13c_check :
    LPoly.eqCheck SM13c (LPoly.sub A2c13
      (LPoly.mul (LPoly.sub (nx13 0) (nx13 1)) (LPoly.sub (nx13 0) (nx13 1)))) = true := by
  decide +kernel

/-- The base vertex `1` has `NY = 0` and the reference vertex `0` has `NY = P13'` (the two
side conditions of the reference on the RUR witness), so `y_ref` is the `y`-coordinate of
vertex `0` and vertex `1` lies on the `x`-axis. -/
theorem ny13_base_ref :
    ny13 1 = [] ∧ LPoly.eqCheck (ny13 0) (LPoly.smul M13 dP13c) = true := by
  decide +kernel

/-- The identity test of the active edge number `t`. -/
def edgeCheckAt (t : ℕ) : Bool := edgeCheck13 (rurEdges13.getD t ((0, 0, false), []))

theorem edgeId13_0 : edgeCheckAt 0 = true := by decide +kernel

theorem edgeId13_1 : edgeCheckAt 1 = true := by decide +kernel

theorem edgeId13_2 : edgeCheckAt 2 = true := by decide +kernel

theorem edgeId13_3 : edgeCheckAt 3 = true := by decide +kernel

theorem edgeId13_4 : edgeCheckAt 4 = true := by decide +kernel

theorem edgeId13_5 : edgeCheckAt 5 = true := by decide +kernel

theorem edgeId13_6 : edgeCheckAt 6 = true := by decide +kernel

theorem edgeId13_7 : edgeCheckAt 7 = true := by decide +kernel

theorem edgeId13_8 : edgeCheckAt 8 = true := by decide +kernel

theorem edgeId13_9 : edgeCheckAt 9 = true := by decide +kernel

theorem edgeId13_10 : edgeCheckAt 10 = true := by decide +kernel

theorem edgeId13_11 : edgeCheckAt 11 = true := by decide +kernel

theorem edgeId13_12 : edgeCheckAt 12 = true := by decide +kernel

theorem edgeId13_13 : edgeCheckAt 13 = true := by decide +kernel

theorem edgeId13_14 : edgeCheckAt 14 = true := by decide +kernel

theorem edgeId13_15 : edgeCheckAt 15 = true := by decide +kernel

theorem edgeId13_16 : edgeCheckAt 16 = true := by decide +kernel

theorem edgeId13_17 : edgeCheckAt 17 = true := by decide +kernel

theorem edgeId13_18 : edgeCheckAt 18 = true := by decide +kernel

theorem edgeId13_19 : edgeCheckAt 19 = true := by decide +kernel

theorem edgeId13_20 : edgeCheckAt 20 = true := by decide +kernel

theorem edgeId13_21 : edgeCheckAt 21 = true := by decide +kernel

theorem edgeId13_22 : edgeCheckAt 22 = true := by decide +kernel

theorem edgeId13_23 : edgeCheckAt 23 = true := by decide +kernel

theorem edgeId13_24 : edgeCheckAt 24 = true := by decide +kernel

theorem rurEdges13_length : rurEdges13.length = 25 := by decide +kernel

/-- All 25 polynomial edge identities hold. -/
theorem rurEdges13_check : ∀ r ∈ rurEdges13, edgeCheck13 r = true := by
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hr
  have ht' : t < 25 := rurEdges13_length ▸ ht
  have key : edgeCheckAt t = true := by
    interval_cases t
    exacts [edgeId13_0, edgeId13_1, edgeId13_2, edgeId13_3, edgeId13_4, edgeId13_5, edgeId13_6,
      edgeId13_7, edgeId13_8, edgeId13_9, edgeId13_10, edgeId13_11, edgeId13_12, edgeId13_13,
      edgeId13_14, edgeId13_15, edgeId13_16, edgeId13_17, edgeId13_18, edgeId13_19, edgeId13_20,
      edgeId13_21, edgeId13_22, edgeId13_23, edgeId13_24]
  rw [List.getElem_eq_getD ((0, 0, false), [])]
  exact key

theorem rurEdges13_edges : rurEdges13.map Prod.fst =
    (unitEdges13.map fun e => (e.1, e.2, false)) ++ (diamEdges13.map fun e => (e.1, e.2, true)) := by
  decide +kernel

end N13Cert
