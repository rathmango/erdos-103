# Erdős Problem #103 — Cycle 25 Two-Stage Zero-Anchoring Abduction Debate & Converged Blueprint

- **Branch / Base:** `research/cycle25` (`HEAD = 45147e5`)
- **Date:** `2026-12-02 UTC`
- **Protocol Compliance (`AGENTS.md` Rule 1):** Strictly Two-Stage Zero-Anchoring Abduction with a fresh, uncontaminated Carbon High session (Cycle 24 session released before Cycle 25 start). Stage 1 sent ONLY raw verified facts, proved theorems, audited measurements, and killed dead-ends — zero Lead-seeded hypotheses, candidate lists, or proof mechanisms. Stage 2 cross-challenged all Stage 1 findings and Lead-introduced proposals on equal footing.
- **Holdout Hygiene (`assay I5.c`, `I9.d`):** `confirm_peeks = 1` preserved; `experiments/results/cycle19_witnesses_and_coords.json.gz` never opened or stat-probed; zero `N_CONFIRM` integers touched.

---

## 1. Raw Verified Facts Sent in Stage 1 (Zero Anchoring)

- **46 `sorry`-free Lean 4 modules** in `Erdos103/` (`4f9cb68`, Codex Phase 2A `PASS WITH NON-BLOCKING NITS`), including Cycle 24's `NearPlanarityAndHarborthStability.lean`, `TriangleConservationAndStraightChains.lean`, and `PocketSwitchMultiplicity.lean`.
- **Cycle 24 Track 2 audited results (`d57739d`, Codex Phase 2B `PASS WITH CAVEATS`):**
  - Gate 24B: `FALSIFY_D6_RecordSuperiority_Caveat6Closed [V]` (`24B_pair_warm_1e3_uncon`: `c = 0.32492173891924795811`; `24A_bkl_1483_d6_c22win_ctrl_nokick`: `c = 0.32497237434783935399`; best of 7 `$D_6$` runs: `0.31581007031337509396`, gap `> +0.00911`..`+0.00916`).
  - Gate 24A: `INCONCLUSIVE_Arm24A_MixedOrRankDeficientOrControlMatched [E]` (`18/20` Stage-2 runs exited at `step1:step1_eplus_failed` with collapsed inner status; `506_freshwin` exited at `step1b:eplus_failed_eplus_lp` with `14/15` Step-7 mobile `[V]`, `63` classifier candidates, `+5.6e-6 < 1e-5` max kick gain; `506_freshwin_top1_2e3` exited at `step1b:eplus_failed_eplus_empty` with `13/15` Step-7 mobile `[V]`).
  - Gate 24C: `INCONCLUSIVE_Control697Failed [E]` (`n = 697` max `0.258128 < 0.295` under `v6` vs `0.291646` in aborted `v5`; new `[V]` records at `1165`: `0.269155` and `1573`: `0.219182` / `0.219904` on `s2`).
  - Arm 24D-1: `54/54` rows + independent `24B` check satisfied `max_deg ≤ 6`, `max_frontier_deg ≤ 4` for all `η ∈ [0, 1/7]` and Harborth bound for `η ≤ 1/10`. Arm 24D-2: `0/8` fixed-hull repacks accepted.
- **Killed dead-ends:** Trap 1 (universal `|V| ≥ 3` degree-2 Weyl–Farkas impossibility), `$D_6$` superiority at `1483`, single-vertex closed-half-plane peeling, and `v5` unbounded opposing-slab `res2`.

---

## 2. Partner-Originated Unanchored Stage 1 Findings (Carbon High)

### 2.1 First-Hand Code & Artifact Discoveries (`[V]`)
1. **`F1 [V]` (Pipeline-Order Inversion `v5 → v6`):** `v5` ran `_iterative_eplus_strip` *after* 100-digit GN (passing `506_c22win`, `506_freshwin`, `697_c22win`); `v6` moved `_iterative_eplus_strip` *before* 100-digit GN onto unpolished `Q = 2^{40}` float64 coordinates with unnormalized length-`D` cable rows (`norm ~ 23..41`) and a `(1e-11, 1e-9]` `failed_eplus_gap` dead-zone.
2. **`F2 [V]` (HiGHS Presolve Failure on Always-Feasible Box LP):** In `_iterative_eplus_strip`, `(v = 0, z = 0)` is always strictly feasible in `[-1, 1]^{2nv} × [0, 1]^m`, yet `24A_cert_506_freshwin` logged `step1b:eplus_failed_eplus_lp`, proving HiGHS `presolve=True` numerically failed on a feasible bounded LP.
3. **`F3 [V]` (Load-Bearing `D_2` Arch Unraveling):** `506_freshwin_top1_2e3` passed Step 1 (`|V_stress_0| = 493`), peeled 2 degree-2 vertices, and hit `eplus_failed_eplus_empty` while Step 7 certified `13/15` mobile including antipodal vertex `371` (`rho_lo = 0.01293`, `antipodal_pi_perp`).
4. **`F4 [V]` (Stress-Only Buckling Classifier Bug):** `classify_unilateral_buckling_candidates` ignored opposing active struts with `w_pr < 1e-4 * w_arch`, falsely tagging geometrically caged interior `deg = 6` crystal centers (`125, 33, 64, 35, 62, 22`) as `"n_open_sides": 2` so `top1_2e3`/`top2_2e3` kicked them into `60°` unit neighbors.
5. **`F5 [V]` (Bit-Identical SLTP Trajectory Shift & Disqualification):** Bit-identical `24C_1573_s3_grid228_w1` dropped from `0.235923` (`v5`, unpinned) to `0.214551` (`v6`, pinned `A_eq`, stopping at `final_r = 0.075` via unguarded `pred_tol` after aggressive `r_max = 0.15` expansion), while `1573_s2` (`0.219904`, `final_r = 5.09e-10`) was disqualified as `lp_fail_collapse`.
6. **`F6 [V]` (Soft-Penalty Arm 24D-2 Artifact):** Perturbing all `180/445` interior vertices and minimizing soft quadratic penalty `100 * sum((1 + 1e-5 - d)^2)` inside a stressed fixed hull cannot maintain `min d >= 1`, whereas `506_freshwin` already has `14` Step-7 certified mobile segments preserving `(s_0, b_0)`.

### 2.2 Competing Hypotheses Generated in Stage 1
- **Deductive / Asymptotic:** `H25-G0` (sparse commensurate-shell bounded `liminf h(n) < ∞`), `H25-G1a` (eventual `h(n) = ⊤` via boundary-curvature jamming deficit), `H25-G1b` (exponential discrete pocket switching `h(n) ≥ 2^{k(n)} / (2π D(n))`), `H25-G2` (inversion-broken odd support harmonics `m = 3, 9` enabling Reuleaux constant-width circularization), `H25-G2-Null` (genuine arithmetic shell oscillation of `c_n`).
- **Stage-2 & Arm 24C/24D:** `H25-S1` (pre-GN `Q = 2^{40}` kink unraveling + `(1e-11, 1e-9]` dead-zone), `H25-S2` (HiGHS presolve numerical failure on unnormalized rows), `H25-S3` (load-bearing Euler-unstable `D_2` arches masked by `F4`), `H25-S4` (intrinsic collective rank deficiency), `H25-C1` (undamped `r_max = 0.15` + unguarded `pred_tol` + pinned `A_eq` + `lp_fail_collapse` artifact), `H25-C2` (multi-basin sampling variance), `H25-D1` (soft-penalty all-interior perturbation artifact).

---

## 3. Stage 2 Cross-Challenges & Blocking Traps Resolved Before Implementation

1. **Zero-Collar `Q_{1/√3}` Bypass for Track 25-1A (Lead Challenge → Carbon High Refinement):**
   - Because `VoronoiPacking.lean` and `SharpOler.lean` are frozen with `private` Voronoi/cap/Steiner lemmas, Carbon High endorsed the Lead's zero-collar `Q_{1/√3}` proof (`W(p) ⊆ Q_{1/√3}` for **all** `p ∈ A`, eliminating all boundary collars and exterior turning angles!) and sharpened the edge cover via public `HullDefectScaling.cyclicPoly_edge_angles_public` (one-sided outward rectangle `L_i / √3` + vertex balls `B(v_i, 1/√3)` using `card_extremePts_le_pi_mul_minDiam`), yielding `volume Q_{1/√3} ≤ (π/4) D² + (π/√3 + π²/3) D` (`≤ 5.10375 D` beyond `(π/4) D²`).
   - **Blocking Trap #1 Fixed:** An 8-octant injection into `Fin 8` only proves `card ≤ 8`, not `≤ 7`. Replaced with `β_0 = (1/2) arccos(5/8) ∈ (π/8, π/6)` and `sum_halfAngles_le_pi_of_disjoint` ⇒ `N.card * (π/8) < N.card * β_0 ≤ π` ⇒ `N.card ≤ 7`, plus monotonicity `|N_≤| C_0 + |N_>| C_η ≤ 5 C_0 + 2 C_η`, giving zero-additive-constant upper bounds **`475 * minDiam n`** (`η = 1/10`) and **`190 * minDiam n`** (`η = 1/7`).
   - **Blocking Trap #2 Fixed:** Cycle 23/24's existing `η = 1/10` defect and Harborth bounds have *negative* (vacuous) coefficients when `c_n = 0`. Fixed via the exact 35-line degree-5 Chebyshev identity `(1 + η)^4 ((12 s² - 16 s⁴ - 1) - (1 - 3η)) = η + 3η² + 10η³ + 10η⁴ + 3η⁵ ≥ 0` (`s = 1/(2(1+η))`), unlocking **strictly positive unconditional two-sided `Θ(√n)` defect sandwiches** (`(π/5 + (π/√3) c_n) D - 1 ≤ |A \ A_{6,1/10}| ≤ 475 D`, `(π/14 + (π/√3) c_n) D - 1 ≤ |A \ A_{6,1/7}| ≤ 190 D`) and a **strictly positive unconditional two-sided `3n - Θ(√n)` Harborth edge sandwich** (`3n - 1425 D ≤ |E_{1/10}| < 3n - (π(2√3 - 3)/20 + (π/√3) c_n) D + 1`).
2. **Track 25-1B (`AntipodalReleaseAndArchObstructions.lean`) — Blocking Trap #3 Fixed + Frontier Exclusion:**
   - Replaced ambiguous `Collinear` with exact antipodal midpoint `q₁ + q₂ = 2 • p` (plus clean `2 ≤ card ∧ Collinear (insert p ...)` corollary), verified square-free diameter margin `0 < t ≤ 1 / (2 D + 1)`, and added bonus theorem `notMem_frontier_of_antipodal_unitNeighbors_of_h_lt_top` ruling out antipodal pairs on `frontier (convexHull ℝ A)` even at degree 4.
3. **Track 25-1C Decision — Adopt Strengthened `ChiralWidthAndSymmetryObstruction.lean` (~200 lines); Reject `DegreeTwoTensegrityObstruction`:**
   - Generalizing `$D_6$` to `$C_6$` rotational symmetry (`rot60Vec`) and central symmetry (`2 • c₀ - x ∈ A`) yields circumradius `≤ D/2`, `steinerCentroid P = c₀`, `centeredOdd P θ = 0`, concentric circular hull pinning, even-cardinality `1/2`-cavity, `$C_6$/$D_6$` modulo-6 obstruction (`n % 6 ∈ {0, 1}` only, ruling out `4/6` of all integers!), and unit central cavity `1 ≤ ‖x‖`.
4. **Track 25-2 (`cycle25-postgn-chiral-pocket-v1`) — Blocking Trap #4 Fixed:**
   - 3-probe Stage-1/1B factorial (`probe_legacy_pre`, `probe_norm_pre`, `probe_norm_post`) on 7 baselines cleanly discriminates `H25-S1..S4`; true geometric buckling (`F4` fix, zero `w_pr` filter) on `T_25A = {506_freshwin, 697_c22win, 1261_uncon_win, 1483_uncon_c24win}`; `56`-run Arm 25B (`32`-run `2 × 2` SLTP gauge/damping ablation + `24`-run constant-width Reuleaux-3/9 seeds + exact normal-arc Fourier spectrum); and Arm 25C factorized exact big-int `IsPocketSwitchFamily` + `|Aut_int(B)|` + brute-force `2^{min(k, 5)}` verification on Stage-2 nudged `Q = 10^{85}` witnesses `{217_c0, 506_freshwin, 697_c22win}`.

---

## 4. Converged Cycle 25 Blueprint (Lean 4 Tracks 25-1A, 25-1B, 25-1C — 49 `sorry`-Free Modules Total)

Zero edits to all 46 existing `Erdos103/` modules or `Solution.lean`; strictly `+3` `public import` lines appended to `Erdos103.lean`. All public declarations live in `namespace Erdos103` under `@[expose] public section` and depend strictly on `[propext, Classical.choice, Quot.sound]`.

### 4.1 `Erdos103/BulkCrystallinityAndDefectScaling.lean` (1 def + 11 theorems)
- `noncomputable def truncatedVoronoiCell (A : Finset Plane) (p : Plane) : Set Plane`
- `theorem card_filter_dist_lt_two_div_sqrt_three_le_seven`
- `theorem sqrt_three_div_two_le_volume_truncatedVoronoiCell`
- `theorem volume_truncatedVoronoiCell_ge_of_notMem_nearDegSix_one_tenth` (`≥ √3/2 + 1/92`)
- `theorem volume_truncatedVoronoiCell_ge_of_notMem_nearDegSix_one_seventh` (`≥ √3/2 + 1/36`)
- `theorem card_sdiff_nearDegSix_one_tenth_le_of_isMinimiser` (`≤ 92*(π/√3 + π²/3 - (π/2)c_n)*D ∧ ≤ 475*D`)
- `theorem card_sdiff_nearDegSix_one_seventh_le_of_isMinimiser` (`≤ 36*(π/√3 + π²/3 - (π/2)c_n)*D ∧ ≤ 190*D`)
- `theorem card_nearDegSix_ge_sub_diam_of_isMinimiser` (`n - 475*D ≤ |A_{6,1/10}| ∧ n - 190*D ≤ |A_{6,1/7}|`)
- `theorem dist_nearDegSix_le_sub_sqrt_three_mul_one_sub_three_mul` (`dist p₁ p₂ ≤ D - √3*(1 - 3*η)`, `0 ≤ η ≤ 1/7`)
- `theorem card_sdiff_nearDegSix_ge_sharp_of_isMinimiser` (`(π/2 - 3πη + (π/√3)c_n)*D - 1 ≤ |A \ A_{6,η}|`)
- `theorem card_sdiff_nearDegSix_sandwich_of_isMinimiser` (two-sided `Θ(√n)` at `η = 1/10` and `η = 1/7`)
- `theorem card_nearUnitEdges_one_tenth_sandwich_of_isMinimiser` (`3n - 1425*D ≤ |E_{1/10}| < 3n - (π(2√3-3)/20 + (π/√3)c_n)*D + 1`)

### 4.2 `Erdos103/AntipodalReleaseAndArchObstructions.lean` (7 theorems)
- `theorem notMem_extremePts_and_dist_sq_le_diam_sq_sub_one_of_antipodal_unitNeighbors`
- `theorem h_eq_top_of_antipodal_unitNeighbors_one_sided`
- `theorem h_eq_top_of_two_le_card_collinear_unitNeighbors`
- `theorem exists_strict_both_sides_of_antipodal_unitNeighbors_of_h_lt_top`
- `theorem four_le_card_unitNeighbors_of_antipodal_of_h_lt_top`
- `theorem not_antipodal_of_card_unitNeighbors_le_three_of_h_lt_top`
- `theorem notMem_frontier_of_antipodal_unitNeighbors_of_h_lt_top`

### 4.3 `Erdos103/ChiralWidthAndSymmetryObstruction.lean` (3 defs + 5 theorems)
- `def IsCentrallySymmetric (c₀ : Plane) (A : Finset Plane) : Prop`
- `def IsC6Symmetric (A : Finset Plane) : Prop`
- `def IsD6Symmetric (A : Finset Plane) : Prop`
- `theorem subset_closedBall_diam_div_two_of_isCentrallySymmetric`
- `theorem dist_ge_half_of_isCentrallySymmetric_of_even_card`
- `theorem steinerCentroid_eq_and_centeredOdd_eq_zero_of_isCentrallySymmetric`
- `theorem isCentrallySymmetric_zero_and_mod_six_and_unitCavity_of_isC6Symmetric`
- `theorem not_exists_isD6Symmetric_of_mod_six_notMem`

*(Full Track 25-2 pre-registration specification is locked separately in `docs/specs/cycle25_postgn_chiral_pockets_spec.md`.)*
