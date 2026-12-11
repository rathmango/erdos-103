module

public import N10Cert.Defs

/-!
# `N10Cert`: kernel evaluation of the polynomial identities

* `A2c10_check`, `A4c10_check`, `SM10c_check` — the auxiliary polynomials are
  `M10² P10'²`, `(M10² P10'²)²` and `z · M10² P10'² − (nx_2 − nx_0)²`;
* `ny10_base_ref` — `NY_0 = 0` and `NY_2 = P10'`;
* `edgeId10_0` … `edgeId10_17` — for the active edge number `t` (`(i, j, diam)` with quotient
  `Q`):  `A2c10 (nx_i − nx_j)² + SM10c (ny_i − ny_j)² = z^[diam] A4c10 + Q · P10c` in `ℤ[z]`
  (degree up to 85, coefficients up to 179 bits; `Q` of degree up to 63, up to 153 bits).
  One declaration per edge keeps the peak memory of the kernel low;
* `rurEdges10_check` — the identity holds for all 18 entries of `rurEdges10`;
* `rurEdges10_edges` — the 18 edges are the 13 unit edges followed by the 5 diameter edges.
-/

@[expose] public section

namespace N10Cert

open N101213Core

theorem A2c10_check :
    LPoly.eqCheck A2c10 (LPoly.smul (M10 * M10) (LPoly.mul dP10c dP10c)) = true := by
  decide +kernel

theorem A4c10_check : LPoly.eqCheck A4c10 (LPoly.mul A2c10 A2c10) = true := by decide +kernel

theorem SM10c_check :
    LPoly.eqCheck SM10c (LPoly.sub (0 :: A2c10)
      (LPoly.mul (LPoly.sub (nx10 2) (nx10 0)) (LPoly.sub (nx10 2) (nx10 0)))) = true := by
  decide +kernel

/-- The base vertex `0` has `NY = 0` and the reference vertex `2` has `NY = P10'` (the two
side conditions of the reference on the RUR witness), so `y_ref` is the `y`-coordinate of
vertex `2` and vertex `0` lies on the `x`-axis. -/
theorem ny10_base_ref :
    ny10 0 = [] ∧ LPoly.eqCheck (ny10 2) (LPoly.smul M10 dP10c) = true := by
  decide +kernel

/-- The identity test of the active edge number `t`. -/
def edgeCheckAt (t : ℕ) : Bool := edgeCheck10 (rurEdges10.getD t ((0, 0, false), []))


theorem edgeId10_0 : edgeCheckAt 0 = true := by decide +kernel

theorem edgeId10_1 : edgeCheckAt 1 = true := by decide +kernel

theorem edgeId10_2 : edgeCheckAt 2 = true := by decide +kernel

theorem edgeId10_3 : edgeCheckAt 3 = true := by decide +kernel

theorem edgeId10_4 : edgeCheckAt 4 = true := by decide +kernel

theorem edgeId10_5 : edgeCheckAt 5 = true := by decide +kernel

theorem edgeId10_6 : edgeCheckAt 6 = true := by decide +kernel

theorem edgeId10_7 : edgeCheckAt 7 = true := by decide +kernel

theorem edgeId10_8 : edgeCheckAt 8 = true := by decide +kernel

theorem edgeId10_9 : edgeCheckAt 9 = true := by decide +kernel

theorem edgeId10_10 : edgeCheckAt 10 = true := by decide +kernel

theorem edgeId10_11 : edgeCheckAt 11 = true := by decide +kernel

theorem edgeId10_12 : edgeCheckAt 12 = true := by decide +kernel

theorem edgeId10_13 : edgeCheckAt 13 = true := by decide +kernel

theorem edgeId10_14 : edgeCheckAt 14 = true := by decide +kernel

theorem edgeId10_15 : edgeCheckAt 15 = true := by decide +kernel

theorem edgeId10_16 : edgeCheckAt 16 = true := by decide +kernel

theorem edgeId10_17 : edgeCheckAt 17 = true := by decide +kernel

theorem rurEdges10_length : rurEdges10.length = 18 := by decide +kernel

/-- All 18 polynomial edge identities hold. -/
theorem rurEdges10_check : ∀ r ∈ rurEdges10, edgeCheck10 r = true := by
  intro r hr
  obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hr
  have ht' : t < 18 := rurEdges10_length ▸ ht
  have key : edgeCheckAt t = true := by
    interval_cases t
    exacts [edgeId10_0, edgeId10_1, edgeId10_2, edgeId10_3, edgeId10_4, edgeId10_5, edgeId10_6,
      edgeId10_7, edgeId10_8, edgeId10_9, edgeId10_10, edgeId10_11, edgeId10_12, edgeId10_13,
      edgeId10_14, edgeId10_15, edgeId10_16, edgeId10_17]
  rw [List.getElem_eq_getD ((0, 0, false), [])]
  exact key

theorem rurEdges10_edges : rurEdges10.map Prod.fst =
    (unitEdges10.map fun e => (e.1, e.2, false)) ++ (diamEdges10.map fun e => (e.1, e.2, true)) := by
  decide +kernel

end N10Cert
