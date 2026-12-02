# Erdős Problem #103 — Cycle 24 Summary

- **Branch / Seal → Archive:** `research/cycle24` (Lean co-seal `4f9cb68` → Track 2 `v6` pre-seal `786c114` → sealed results `d57739d` → Cycle 24 archive)
- **Date:** `2026-12-02 UTC`
- **Holdout Hygiene (`assay I5.c`, `I9.d`):** `confirm_peeks = 1` preserved; `experiments/results/cycle19_witnesses_and_coords.json.gz` never opened or stat-probed; zero `N_confirm` integers touched.
- **Independent Verification Verdicts (Tier-2 Verifier `Codex gpt-6.2-sol xhigh`, activated cleanly under `AGENTS.md` Rule 2 after Tier-1 Claude Code Opus weekly quota exhausted):**
  - **Phase 1 & Pre-Execution Audits (`docs/verifications/cycle24_phase1_codex_audit.md`, `cycle24_v6_preexec_codex_audit.md`, `cycle24_v6_preexec_codex_reaudit1.md`, `cycle24_v6_preexec_codex_signoff.md`):** Lean Tracks 1A–1C blueprint approved; Track 2 `v6` (`cycle24-stiemke-buckle-cap-v6`) passed all blocking audits (`V6-B1`–`V6-B5`, direct Trap 1 proof, unavailable-classifier Gate 24A separation) with explicit **`READY TO EXECUTE`**.
  - **Phase 2A Independent Lean 4 Audit (`docs/verifications/cycle24_phase2a_lean_codex_audit.md`):** **`PASS WITH NON-BLOCKING NITS`** (`4f9cb68`, 7,591 jobs, 0 warnings, 0 errors, 0 forbidden tokens, 38/38 public declarations strictly `[propext, Classical.choice, Quot.sound]`, 9/9 definitions definitionally equal to blueprint, 29/29 exact propositions, 0 edits to all 43 pre-Cycle-24 frozen modules; 1 non-blocking overview comment nit on `NearPlanarityAndHarborthStability.lean:36`).
  - **Phase 2B Independent Track 2 Audit (`docs/verifications/cycle24_phase2b_track2_codex_audit.md`):** **`PASS WITH CAVEATS`** (`786c114..d57739d`, 2 result files only, all 5 allowlisted input SHA-256 hashes + script/spec SHA-256 verified, 15,987,733 unordered pairs independently re-checked across all 24 persisted `Q = 10^{85}`/`Q = 2^{40}` configurations at `mpmath.iv` `dps = 150`, max retention drift `< 2.546e-84`, 13,635 exact `Fraction` full-segment mobility checks across all 27 positive Step-7 witnesses, all 54 Arm 24D-1 spectrum rows independently reproduced, all 3 pre-registered gate verdicts reproduced; caveats strictly on non-persisted raw trial arrays and collapsed Stage-2 `step1_eplus_failed` inner LP diagnostics).

---

## 1. Deductive Lean 4 Formalization (Tracks 1A–1C — 46 `sorry`-Free Modules Total)

Wired into `Erdos103.lean` via strictly `+3` `public import` lines (`2,767` new lines, `9` new public definitions + `29` new public theorems, `0` edits to all 43 frozen pre-Cycle-24 modules, `Solution.lean`, Paper 1/2 files, or release branches):

1. **Track 1A — `Erdos103/NearPlanarityAndHarborthStability.lean` (1,183 lines, 3 defs + 10 theorems):**
   - `nearUnitEdges`, `nearDegGeFive`, `nearDegLeFour`, and exact `η = 0` reductions (`nearNeighbors_zero_eq_unitNeighbors`, `nearUnitEdges_zero_eq_incidentUnitEdges`).
   - Sharp bilinear crossing identity `four_le_dist_sq_add_dist_sq_of_disjoint_segment_inter` and `four_le_dist_sq_add_dist_sq_of_openSegment_inter` (`4 ≤ ‖a - b‖² + ‖c - d‖²`), yielding unconditional near-unit planarity `disjoint_openSegment_of_nearUnitEdges` and `disjoint_segment_of_disjoint_nearUnitEdges` for all `0 ≤ η < √2 - 1` (sharp at the unit square!).
   - Exact convex-hull frontier degree cap `card_nearNeighbors_le_four_of_mem_frontier` (`≤ 4` for all `0 ≤ η ≤ 1 / 7`, sharp on the unit semicircle).
   - High-degree interior shrinking `dist_nearDegGeFive_le_sub_one_add` (`diam(A_{≥5,η}) ≤ D - 1 + 4 η`, `0 ≤ η ≤ 1 / 7`), quantitative low-degree count `card_nearDegLeFour_ge_of_isMinimiser`, and the Harborth-stability edge bound `card_nearUnitEdges_lt_three_mul_sub_diam_of_isMinimiser` (`|E_η(A)| < 3 n - ((3π/2√3) + (7π/2√3) c_n - (7π/√3) η) D + 1`, `0 ≤ η ≤ 1 / 10`).
2. **Track 1B — `Erdos103/TriangleConservationAndStraightChains.lean` (1,013 lines, 4 defs + 12 theorems):**
   - `triangleVertices`, `boundaryTriangleEdges`, `nonTriangleUnitEdges`, `interiorDegFour`.
   - Exact edge-triangle multiplicity bound (`card_unitTriangles_containing_edge_le_two`), degree-6 triangle lower bounds (`six_mul_degSix_add_sdiff_le_three_mul_unitTriangles`, `two_mul_card_degSix_le_card_unitTriangles`), exact incidence conservation `three_mul_card_unitTriangles_eq_two_mul_unitEdges` (`3 |T₁| = 2 |E₁| - |E_b| - 2 |E₀|`), exact degree-deficit conservation `unitTriangle_degree_conservation` (`3 |T₁| + |E_b| + 2 |E₀| + ∑_{v ∈ A} (6 - d₁(v)) = 6 n`), and upper bound `card_unitTriangles_lt_two_mul_sub_diam_of_isMinimiser`.
   - Local straight-chain and degree-4 crossing obstructions under `h n < ⊤`: `exists_pos_inner_unitNeighbor_of_not_mem_extremePts_of_h_lt_top`, `no_collinear_unitNeighbors_of_mem_interiorDegThree_of_h_lt_top`, `h_eq_top_of_interiorDegThree_collinear_pair`, `opposite_sides_of_mem_interiorDegFour_antipodal_of_h_lt_top`.
   - Exact extreme-point diametral-partner equivalence `mem_extremePts_iff_diamPartners_nonempty_of_h_lt_top` (`n ≥ 2`, `h n < ⊤`) and cable-count sharpening `card_extremePts_add_degOne_le_two_mul_diamEdges_of_h_lt_top` (`|ext(A)| + |A_1| ≤ 2 |E_diam(A)|`).
3. **Track 1C — `Erdos103/PocketSwitchMultiplicity.lean` (571 lines, 2 defs + 7 theorems):**
   - `pocketConfig`, `IsPocketSwitchFamily`, shell-isometry transport `image_extremePts_of_isometry_image_eq`, minimiser preservation `isMinimiser_and_extremePts_pocketConfig`, and exact choice injectivity `pocketConfig_injective`.
   - Finite-product and binary exponential multiplicity lower bounds: `prod_card_le_two_mul_extremePts_mul_h_of_pocketSwitchFamily` (`∏_i |O_i| ≤ 2 |ext| h(n)`), `two_pow_le_two_mul_extremePts_mul_h_of_pocketSwitchFamily` (`2^k ≤ 2 |ext| h(n)`), `two_pow_le_two_pi_minDiam_mul_h_of_pocketSwitchFamily` (`2^k ≤ 2 π D(n) h(n)`), and infinite-pocket release `h_eq_top_of_infinite_interior_pocket` (realized by the centered heptagon at `n = 8`).

---

## 2. Sealed Empirical Investigation (Track 2 — `cycle24-stiemke-buckle-cap-v6`)

After transparently disclosing and aborting the `v5` (`4f9cb68`) HiGHS hang on `24A_bkl_1261_uncon_win_ctrl_nokick` (archived in `docs/debates/cycle24_midexec_abduction_debate.md`, which also proved the exact universal `|V| ≥ 3` degree-2 Weyl–Farkas impossibility theorem `Trap 1 [V]`), the revised `v6` specification (`docs/specs/cycle24_stiemke_buckle_cap_spec.md`) was pre-audited, sealed at `786c114`, and executed cleanly in **685.1 s** on 8 workers (`results @ d57739d`, 24 exact coordinates persisted, zero hangs, zero unexpected warnings).

### 2.1 Major Verified Breakthrough — Gate 24B Falsifies `$D_6$` Record Superiority at `n = 1483` (`[V]`)

| Candidate (`n = 1483`, exact `Q = 10^{85}`) | Arm | Independently Verified `c_n` `[V]` | Gap vs Best `$D_6$` (`0.3158100703`) |
| :--- | :--- | :--- | :--- |
| **`24A_bkl_1483_d6_c22win_ctrl_nokick`** *(unconstrained from `$D_6$` baseline)* | Arm 24A ctrl | **`0.32497237434783935399`** | **`+0.0091623040`** |
| **`24B_pair_warm_1e3_uncon`** *(Gate 24B official witness)* | Arm 24B paired | **`0.32492173891924795811`** | **`+0.0091116686`** (`> 911 × ε`) |
| `24B_symbrk_warm_1e5` (`Q = 2^{40}`) | Arm 24B symbrk | `0.3248644766` (`78` cables) | `+0.0090544` |
| `24B_pair_warm_1e5_uncon` (`Q = 2^{40}`) | Arm 24B paired | `0.3213139504` (`79` cables) | `+0.0055039` |
| `24B_pair_warm_1e3_d6` *(best of all 7 `$D_6$` runs)* | Arm 24B `$D_6$` | `0.31581007031337509396` (`51` cables) | `0` (baseline) |

- All 6 paired `$D_6$`/`uncon` starts verified **bit-exact SHA-256** at solver entry; unconstrained decisively outperformed `$D_6$` on `warm_1e5` (`+0.00550`), `warm_1e3` (`+0.00911`), `warm_1e2` (`+0.00039`), and `cold_008` (`+0.01551`), closing Cycle 23 Caveat 6 with a verified exact `Q = 10^{85}` record at `n = 1483` (`c_{1483} ≥ 0.32497237434783935399 [V]`, jumping `+0.00916` above Cycle 22's `$D_6$` record `0.315810`).

### 2.2 Pre-Registered Gate Summary & Arm 24C / 24D Findings

| Gate / Arm | Verdict (Independently Recomputed) | Key Verified Measurements |
| :--- | :--- | :--- |
| **Gate 24A** | **`INCONCLUSIVE_Arm24A_MixedOrRankDeficientOrControlMatched [E]`** | All 5 baselines + 8 `U_24A` upgrades attained `oracle85_valid = True` (`drift < 2.55e-84`). `24A_cert_506_freshwin` verified **14/15** exact Step-7 mobile vertices (including 2 peeled `D_2` sites) and `63` unilateral open candidates (`uncapped_eplus_lp`), with kicked runs reaching at most `+5.6e-6 < 1e-5` (`all_4e3: 0.3191435863`; `top1_2e3`: **13/15** exact mobile). The other 3 targets (`697_c22win`, `1261_uncon_win`, `1483_d6_c22win`) exited at `step1:step1_eplus_failed` (`open_counts = None`, `skipped_classifier_unavailable`), honestly blocking Branch 4 without false zero imputation. |
| **Gate 24B** | **`FALSIFY_D6_RecordSuperiority_Caveat6Closed [V]`** | `24B_pair_warm_1e3_uncon` (`0.3249217389`) rigorously beats all 7 `$D_6$` runs (best `0.3158100703`) by `> +0.0091116686` (`≫ 1e-5`). |
| **Gate 24C** | **`INCONCLUSIVE_Control697Failed [E]`** | Exact `Q = 2^{40}` eligible winners: `n = 697`: **`0.2581284911`** (`s5_armchair_1e3`, `< 0.295` control threshold); `n = 1165`: **`0.2691547880`** (`s2_grid228_peel_1e3`, new `n = 1165` record, `+0.107` above `grid228` `0.16214` and `+0.013` above C23 `0.25620`!); `n = 1395`: **`0.2452935048`** (`s2_grid228_peel_1e3`); `n = 1573`: **`0.2191823170`** (`s7_radial_bow_1e3`; `0.2199040880` on `s2_grid228_peel_1e3`, `+0.0178` above C22 `0.20214` and `+0.0324` above C23 `0.18748`!). Because the `n = 697` control failed under `v6`'s 3-DOF pinned SLTP gauge, the calibrated finite-budget cliff inference is properly withheld. |
| **Arm 24D-1** | **54/54 Exact Spectrum Rows Reproduced `[V]`** | Every audited configuration (`506_c22win`, `506_freshwin`, `697_c22win`, `1261_uncon_win`, `1483_d6_c22win`, `24C_winner_n1573_q40`, plus independent check of `24B_pair_warm_1e3_uncon`) satisfies Track 1A's exact `max_deg ≤ 6` and `max_frontier_deg ≤ 4` across the entire `η ∈ [0, 1/7]` spectrum and Harborth edge bound across `η ≤ 1/10`. |
| **Arm 24D-2** | **0/8 Accepted Fixed-Hull Repacks `[V/E]`** | All 4 trials on `217_c0` and all 4 trials on `506_freshwin` (`σ ∈ {0.03, 0.08, 0.15, 0.25}`) failed `s_new ≥ s0` under fixed convex hull (baseline distance-multiset hashes reproduced). |

---

## 3. Raw Open Diagnostics Carried into Cycle 25 Stage 1 Unanchored Abduction

1. **Collapsed `step1:step1_eplus_failed` Exits (`18/20` Stage-2 Records, Codex Caveat `[V/U]`):** Eighteen Stage-2 runs exited at `step1:step1_eplus_failed` (and `506_freshwin` / `506_freshwin_top1_2e3` exited in Step 1B at `eplus_failed_eplus_lp` / `eplus_failed_eplus_empty`), while `v6` collapsed multiple possible `_iterative_eplus_strip` exit modes (`failed_eplus_empty`, `failed_eplus_lp`, `failed_eplus_gap`, `failed_eplus_cap`) without persisting the inner LP status or `E_init` size. Consequently, no collective rank-deficiency claim is made on those 18 records.
2. **Arm 24C `n = 697` Control Regression Under `v6` vs `v5`:** Under `v5` (unpinned SLTP), `697` reached `0.291646` and `1573` reached `0.235923`; under `v6` (3-DOF pinned `A_eq` gauge + `beta = 200` smooth-ratio polish), `697` reached `0.258128` (`s5_armchair_1e3`), `1165` jumped to `0.269155`, `1395` reached `0.245294`, and `1573` reached `0.219182` (`0.219904` on `s2`).
3. **New Verified Exact `[V]` Records Established in Cycle 24:**
   - **`n = 1483`:** `c_{1483} ≥ 0.32497237434783935399` (`24A_bkl_1483_d6_c22win_ctrl_nokick`, exact `Q = 10^{85}`, `+0.00916` over C22 `$D_6$`).
   - **`n = 1165`:** `c_{1165} ≥ 0.26915478798456481850` (`24C_winner_n1165_q40`, exact `Q = 2^{40}`, `+0.01295` over C23 `0.25620`).
   - **`n = 1573`:** `c_{1573} ≥ 0.21918231696745806890` (`24C_winner_n1573_q40`, exact `Q = 2^{40}`, `+0.01704` over C22 `0.20214` and `+0.03170` over C23 `0.18748`).
