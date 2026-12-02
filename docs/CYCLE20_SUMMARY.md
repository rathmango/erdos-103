# Cycle 20 Summary — Macroscopic Circularity, Sharp Rigidity/Hull-Edge Bounds, Complete `k ≥ 6` Curved-Hex Refutation, and 100-Digit `[U]` #8 Audit

- **Branch:** `research/cycle20` (branched from clean `research/cycle19` @ `9567567`)
- **Lean 4 & Pre-Seal Commit:** `868294c9d45a8bc0ac2fc3f653beb07189c3ba08`
- **Track 2 Results Commit:** `5ca39d995014728377b4dfd14c51ff486878293a`
- **Abduction Debate Log:** `docs/debates/cycle20_abduction_debate.md`
- **Pre-Registered Track 2 Spec (`v2.1`):** `docs/specs/cycle20_u8_highprec_spec.md`
- **Independent Verification Reports (Opus `xhigh`, read-only):**
  - Phase 1 Pre-Seal Audit: `docs/verifications/cycle20_phase1_opus_audit.md`
  - Phase 1 Spec `v2` Re-Audit: `docs/verifications/cycle20_phase1_opus_spec_v2_reaudit.md`
  - Phase 2A Lean 4 Audit: **`PASS`** (`docs/verifications/cycle20_phase2a_opus_lean_audit.md`)
  - Phase 2B Track 2 Empirical Audit: **`PASS WITH CAVEATS`** (`docs/verifications/cycle20_phase2b_opus_empirical_audit.md`)
- **Holdout Accounting (`assay I5.c`):** **`confirm_peeks = 1`** (unchanged; zero `N_confirm` integers accessed or evaluated; `n_confirm_touched = false` at the key level — see `C5`).

---

## 1. Verified Lean 4 Theorems (`[V]` — Phase 2A Opus `xhigh`: **PASS**)

All three new modules were added without modifying any frozen module (`Erdos103.lean` appends only 3 `public import` lines). Full `lake build Erdos103 Solution` (`7567 jobs`) and fresh elaboration of all three modules exit `0` with empty output (`11.9s` / `4.1s` / `3.7s`), zero `sorry`/`admit`/`axiom`/`native_decide`/`set_option`, and all **23** exported declarations (20 theorems, 3 definitions) depend strictly on `[propext, Classical.choice, Quot.sound]`.

### Track 1A — `Erdos103/CircularityAndWidthStability.lean` (Unconditional `∀ n ≥ 3`, 0 `h n < ⊤` hypothesis)
1. **Cauchy Perimeter Identity & Area–Perimeter Bound (`[V]`):**
   - `sum_widthPartition_eq_polyPerim`: `∑ k, ∫_{β_k}^{β_{k+1}} ⟨v_{iPos k} - v_{iNeg k}, uVec θ⟩ = polyPerim P`.
   - `four_mul_polyArea_le_diam_mul_polyPerim`: `4 * polyArea P ≤ D * polyPerim P`.
2. **Unconditional `O(1)` Barbier Perimeter Stability (`[V]`):**
   - `barbier_perim_deficit_le_const`: `0 ≤ π * D - polyPerim P ≤ 2π(√3/2 - c_n) + 2√3 / D` for every `n ≥ 3` and every `n`-minimiser `A`.
3. **Direct `D`-Lipschitz Width & `O(D^{1/2})` Directional Width Stability (`[V]`):**
   - `widthFun_lipschitz_diam`: `|widthFun P θ₁ - widthFun P θ₂| ≤ D * |θ₁ - θ₂|` (proved directly from `max_{i,j} ⟨v_i - v_j, uVec θ⟩`, resolving `F1A-1`).
   - `directional_width_ge_diam_sub_sqrt` & `directional_width_ge_of_isMinimiser`:
     `D - √(2π(√3/2 - c_n) D + 2√3) ≤ widthFun P θ` for every direction `θ`.
4. **Intrinsic Steiner Centroid & Simultaneous Outer/Inner `O(D^{1/2})` Annular Circularity (`[V]`):**
   - `steinerCentroid P`, `centeredOdd P`, `exists_antiperiodic_eq_zero` (`F1A-2`), proved via `fourierCoeffOn_of_hasDeriv_right` + `AddCircle.tsum_sq_fourierCoeffOn` (`|k| ≥ 3 ⇒ 9 S_g ≤ S_g'`) + symmetric 1D Cauchy–Schwarz + `geometric_hahn_banach_closed_point`.
   - `steiner_annular_circularity_of_isMinimiser`: Around the shared center `z₀ := steinerCentroid P`, simultaneously:
     * **Outer disk:** `∀ x ∈ A, dist x z₀ ≤ D/2 + (3π/8) √((√3/2 - c_n) D + √3/π)`;
     * **Sharp inner inscribed disk:** `closedBall z₀ (D/2 - (1/2)√(2π(√3/2 - c_n)D + 2√3) - (3π/8)√((√3/2 - c_n)D + √3/π)) ⊆ convexHull ℝ A`;
     * **Absolute-constant inner disk (`F1A-3`):** `closedBall z₀ (D/2 - 3 √D) ⊆ convexHull ℝ A` (sharp `C_in* ≈ 2.8947 < 3`, non-vacuous for `D > 36`, i.e. `n ≳ 1200`).

### Track 1B — `Erdos103/GlobalRigidityAndHullSharp.lean` (7 public theorems, 1 definition)
1. **Sharp `O(D^{1/2})` Hull-Edge Sagitta Bound (`[V]`, `∀ n ≥ 3`, `h n < ⊤`):**
   - `hull_max_edge_lt_two_mul_sqrt_two_diam_sub_one_of_h_lt_top`: every consecutive convex-hull edge satisfies `dist (P.v i) (P.v (next i)) < 2 √(2 D - 1)` (upgrading Cycle 19's unconditional `5 D^{2/3}` to the sharp circle-sagitta exponent `1/2`).
2. **Unconditional Hopf–Pannwitz Diametral Cable Bound & Two-Sided Sandwich (`[V]`):**
   - `card_diamEdges_le_card_extremePts` (`∀ n ≥ 3`, unconditional via `UnifiedCaging.mem_extremePts_of_diamPartner_nonempty` + minimal-step surjection into `Eleven.diam_chords_alternate_of_disjoint`).
   - `card_diamEdges_le_pi_mul_minDiam`: `|diamEdges A| ≤ π * minDiam n`.
   - `card_diamEdges_sandwich_of_h_lt_top`: `(extremePts A).card ≤ 2 * (diamEdges A).card ≤ 2 * (extremePts A).card` (`4 ≤ n`, `h n < ⊤`).
3. **Global Bilateral Flex Nullity & Maxwell Unit-Strut Lower Bound (`[V]`, `h n < ⊤`):**
   - `finrank_bilateralFlex_le_card_diamEdges_add_two_of_h_lt_top`: `finrank ℝ (bilateralFlexSubspace A) ≤ (diamEdges A).card + 2` (algebraically sharp: `3 = 1 + 2` at `n = 2`).
   - `two_mul_card_le_unitEdges_add_two_mul_diamEdges_add_two_of_h_lt_top`: `2 n ≤ |unitEdges| + 2 |diamEdges| + 2`.
   - `two_mul_card_sub_two_pi_diam_le_unitEdges_of_h_lt_top`: `2 n - 2π D - 2 ≤ |unitEdges|` (`3 ≤ n`, `h n < ⊤`).

### Track 1C — `Erdos103/CurvedHexComplete.lean` (Complete `∀ k ≥ 6` Refutation — Zero `native_decide`)
- `minDiam_127_lt_curvedHex_six` (`k = 6`, `n = 127`, `Q = 1000`, `min_d2 = 1,001,450`, `max_d2 = 131,214,989`, `D ≈ 11.454911 < 36/3.1416 < 1/sin(π/36)`, `30` hull vertices; reproduced bit-for-bit from Cycle 15 `r3_ctrl_0` scaled by `1.0016`).
- `minDiam_169_lt_curvedHex_seven` (`k = 7`, `n = 169`, `Q = 500`, `min_d2 = 250,466`, `max_d2 = 44,383,265`, `D ≈ 13.324153 < 42/3.1416 < 1/sin(π/42)`, `33` hull vertices; reproduced bit-for-bit from exposed `n = 169` `t2_belt_hole_h48` scaled by `1.003`).
- `minDiam_curvedHex_lt_of_six_le` & `not_isMinimiser_curvedHex_of_six_le`: **Complete unconditional formal refutation of Lubachevsky–Graham `6k`-gon optimality for ALL `k ≥ 6`** (closing the last two remaining gap values above `CurvedHex.minDiam_curvedHex_lt_of_eight_le`, leaving only `k ≤ 5`, notably `k = 4 (n = 61)` and `k = 5 (n = 91)`).

---

## 2. Track 2 — 100-Digit High-Precision `[U]` #8 Audit (`Phase 2B Opus xhigh`: **PASS WITH CAVEATS**)

Executed strictly post-seal (`868294c` → `5ca39d9`, `132.3s`, `mpmath.mp.dps = 100`, exact `Q = 10^85` integer brute-force verification). All 5 SHA-256 hashes, all 6 qualification gates, exact `D` / `c_n`, self-stresses, active sets, H7 gaps, and ordered §3 verdicts were independently reproduced by Opus `xhigh`:

| Target | Selected | Qualification (`Q = 10^85`) | Pre-Registered Verdict | `H7-U8-Float64Horizon` |
| :--- | :--- | :--- | :--- | :--- |
| **`C15 n=217 a2_reul3_1`** | `c0` (`t=0.005`, `1e-9`) | **6/6 PASS** (`c_217 = 0.369195514510368661390...`, `456` struts + `22` cables, `max_act = 1.41e-75`, `stress_hp = 2.36e-77`, `9` rattlers clearance `≥ 3.53e-4`, Stage-2 `box=1.0` `ok` `E+=0`, Gordan dual confirmed, SVD `rank = 413`, `nullity = 0`, spectral gap `2.48e13`) | **`true_local_min_first_order_rigid_core ([E-hp])`** — **`217` CLOSED!** | **`not_applicable_rattler_artifact`** (all three C19 `6e-7` gaps were rattler–core pairs) |
| **`C16 n=697 a2_disk_02`** | `c2` (`t=1e-5`, `1e-9`) | **6/6 PASS** (`c_697 = 0.289674953413919309299...`, `1671` struts + `53` cables, `max_act = 1.00e-75`, `stress_hp = 7.29e-85`, `13` rattlers clearance `≥ 5.01e-6`, `min ω_supp = 2.52e-9`) | **`inconclusive_sub_threshold_or_higher_order ([U])`** (Stage-2 HiGHS `solver_unknown`; **`[U]` #8 stays open for `697`**, `C6`) | **`refuted_genuine_small_core_gap`** (all four core–core struts `(340,392),(361,411),(395,439),(432,470)` share an exact identical gap **`4.43804940370649588339e-8`**; `c0` also qualifies at `4.4380492472e-8`; `c3` drops them to converge to `c2`; `c1` forcing them closed fails at `‖F‖_∞ = 1.2e-8`) |

### Key Diagnostic Findings for Cycle 21 (Descriptive, Do Not Alter Sealed Verdicts)
1. **Genuine float64 LP ill-conditioning on `697 c2` (Opus Phase 2B §4):** All HiGHS variants (`highs-ds`, `highs-ipm`, no-presolve, Dantzig/steepest-edge, `box=1.0/10.0`) and Opus's independent Gordan dual fail in `0.2–0.5s` because `697 c2`'s exact 100-digit self-stress carries ultra-small positive weights (`2.52e-9` on `(395, 432)`, `4.79e-9` on `(436, 473)`) and max-min positive stress `δ* ≈ 1.7e-10` lies below float64 LP tolerances.
2. **Full-core rigidity signature of `697 c2`:** Opus's independent SVD of all `1724` active core edges (`684` vertices) gives **`rank = 1365 = 2*684 - 3` (`nullity_bilateral = 0`, `σ_rank = 3.47e-3`, spectral gap `1.35e12`)**, and `1206` of `1724` edges carry strictly positive 100-digit stress (`E+` is already restricted to the `518` zero-`ω` edges). An exact/high-precision Stage-2 LP or maximum-support stress LP is needed to settle `E+` on `697 c2`.
3. **Non-blocking Phase 2A/2B Caveats Logged Transparently:**
   - Lean housekeeping (`H1` stray empty file `2.89466` deleted; `H2` harmless unused `_hD` in `four_mul_polyArea_le_diam_mul_polyPerim`; optional `1.0016`/`1.003` scale factors in 1C docstring).
   - Empirical caveats (`C1` C19 Stage-2 helper runs at HiGHS default `1e-7` rather than `1e-10`; `C2` selection compares 30-digit `c_n` strings; `C3` 217 `min_core_inactive_*` JSON fields reflect `D - 1` from active cables/struts while true inactive core gaps are `2.10e-3` and `3.65e-3`; `C4` no UTC timestamp/run counter in `meta`; `C5` C19 gzip loaded whole though only `part_b_step_b2` keys accessed; `C6` H7 refutation does not by itself prove `697` is a local minimum).
