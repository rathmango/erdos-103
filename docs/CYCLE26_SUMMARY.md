# Cycle 26 Summary — Support Fourier Hurwitz–Blaschke Obstruction, Exact Hull-Stabilizer Crystal Quotients, Midpoint Contraction Duality, Negative Connelly Prestress Buckling, & `n = 1573` Cliff Break Past `0.2516`

**Branch:** `research/cycle26`  
**Holdout Accounting:** `confirm_peeks = 1` (strictly untouched; zero holdout sizes evaluated).  
**Frozen Boundaries:** All 49 pre-Cycle-26 Lean 4 modules and `Solution.lean` strictly untouched (`0`-line diff vs `e7c36b6`).  
**Independent Audits (Codex `gpt-6.2-sol xhigh`):**
- **Track 26-1 (Lean 4 — 3 modules, 6 defs + 14 theorems):** **`PASS`** ([cycle26_phase2a_codex_audit.md](verifications/cycle26_phase2a_codex_audit.md))
- **Track 26-2 Pre-Execution Script (`cycle26-stiemke-connelly-pockets-v4`):** **`READY TO EXECUTE`** ([cycle26_phase2a_codex_audit.md](verifications/cycle26_phase2a_codex_audit.md))
- **Track 26-2 Sealed Results (`4addfbe` vs seal `fc90375`):** **ALL numerical results, exact certificates, all `72` pocket configs, all `4` winners, and all `3` gates independently verified `[V]`** ([cycle26_phase2b_track2_codex_audit.md](verifications/cycle26_phase2b_track2_codex_audit.md); two non-blocking artifact notes: `meta.n_confirm_holdout` declares the holdout list while evaluating `0` holdout sizes, and `506_c22win`'s archived exploratory kick `0.31693354` lacked a persisted `Q=2^{40}` frame so it stays `[E]`, while Codex independently verified a stronger `[V]` kick `c_40 > 0.31693511`).

---

## 1. Track 26-1 — Lean 4 Formalization (3 New Modules, 6 Defs + 14 Theorems, `0` Warnings, `0` `sorry`)

All 20 declarations passed independent definitional/type verification against [cycle26_lean_blueprint.md](specs/cycle26_lean_blueprint.md) with standard axioms only (`[propext, Classical.choice, Quot.sound]`) and clean `7,603`-job `lake build Erdos103 Solution`:

1. **[Erdos103/SupportFourierAndConstantWidthObstruction.lean](../Erdos103/SupportFourierAndConstantWidthObstruction.lean)** (`1` def + `6` theorems, `[V]`):
   - Formalizes `supportFourierCoeff`, proves `integral_supportFun_eq_polyPerim`, the exact one-sided Hurwitz–Blaschke Sobolev identity (`hurwitz_blaschke_support_identity`), the minimiser Sobolev bound (`tsum_supportFourier_sob_le_of_isMinimiser`), the sign-independent third-harmonic defect penalty (`defect_le_sub_sq_third_harmonic`), `norm_supportFourier_three_le_sqrt_diam` (`|h_hat(3)| <= O(sqrt(D))`), and the Fejér–Barbier even-harmonic cap (`two_mul_norm_supportFourier_even_le_barbier_deficit`).
2. **[Erdos103/HullStabilizerAndCrystalQuotient.lean](../Erdos103/HullStabilizerAndCrystalQuotient.lean)** (`1` def + `5` theorems, `[V]`):
   - Formalizes exact `hullIsoCard`, proves `card_unitTriangles_add_three_le_two_mul_card` (`|T_1| + 3 <= 2n`), sharp dihedral bounds `1 <= hullIsoCard <= 2m` (`hullIsoCard_bounds_of_cyclicPoly`), exact hull-stabilizer pocket quotient (`prod_pocket_card_le_hullIsoCard_mul_h`), multi-grain `K_3` union quotient (`prod_pocket_card_le_twelve_mul_grains_mul_h`), and single-grain `12`-factor quotient (`prod_pocket_card_le_twelve_mul_h`, zero centroid-in-lattice assumption).
3. **[Erdos103/DegreeTwoContractionAndStressDuality.lean](../Erdos103/DegreeTwoContractionAndStressDuality.lean)** (`4` defs + `3` theorems, `[V]`):
   - Formalizes `subBilateralFlex`, `HasPosSubEquilStress`, `IsSubUnilateralStiemke`, and `midpointContract`, proving `three_le_finrank_subBilateralFlex`, `low_degree_flex_or_zero_stress_dichotomy`, and exact bidirectional `midpoint_strut_contraction_equiv` (positive stress preservation, bilateral flex nullity drop by `1`, and bidirectional unilateral Stiemke equivalence).

---

## 2. Track 26-2 — Sealed Computational Audit (`cycle26-stiemke-connelly-pockets-v4`)

Artifacts: `experiments/results/cycle26_stiemke_connelly_pockets.json` and `experiments/results/cycle26_stiemke_connelly_pockets_coords.json.gz` (wall time `1579.2s`, 8 workers, `0` unexpected warnings, seal `fc90375`, result commit `4addfbe`).

### Pre-Registered Gate Verdicts (All 3 Independently Reproduced `[V]`)

| Gate | Branch | Verdict | Key Verified Quantitative Result |
| :--- | :---: | :--- | :--- |
| **`Gate 26A-Core`** | **4** | `MIXED_OR_RESIDUAL_INSTABILITY [V/E]` | `N_f1 = 1` (`217_c0` uncontracted Branch Ib certified, `208` vertices, `rank = 413`, `δ_cert > 2.1765e-5`), `N_f2 = 0`. `506_c22win` reached `confirm = ok_below_1e7` (`485` vertices) with `d_f = 1` and **negative Connelly prestress eigenvalue `-0.0105096`** (`beta_star = -0.0105096`, `accel_delta2_opt = -0.0052548`). Remaining `7` targets hit `gn_pre_strip_failed` after `45` drops (`10^{-23}`–`10^{-10}` residual). |
| **`Gate 26B-PocketsAndQuotient`** | **4** | `RETAINED_PARTIAL_POCKETS_OR_DIAGNOSTIC [V/E]` | `0` mobility reductions on both pinned baselines (`217_c0`: `3/3` qualifying slots stayed `3 -> 3`; `506_freshwin`: `4/4` qualifying slots stayed `11 -> 11`). Detached-`371` preserved exact extrema and converged to `c_40 ≈ 0.31913799164` (`+4.17e-12`). `2` targets verified exact asymmetric `IsPocketSwitchFamily` (`217_c0`: `k=3, 8/8` non-congruent; **`506_c22win`**: `k=6, 64/64` non-congruent, `|Aut_int(E)| = 1`). |
| **`Gate 26C-CliffAndMicroOdd`** | **2** | `INCONCLUSIVE_26C_Control697Below0295 [E]` | `40/40` eligible (`38/40` monotonic polish accepted). Control `n = 697` peaked at `0.274237 < 0.295` under single-shot `D2_hybrid_v2`, while **`n = 1573` broke past `0.250` to certified `c_1573 >= 0.251604254134197917`** under `s_micro3_h025_bow`! |

### Key Verified Quantitative Findings (Raw Inputs for Cycle 27 Abduction)

1. **`n = 1573` Cliff Broken Past `0.250` by Micro-Odd Constant-Width Seeding (`Arm 26C`, `[V]`):**
   - `26C_n1573_s_micro3_h025_bow_G1_pinned3dof` certified **`c_1573 >= 0.251604254134197917`** (`|h_hat(3)| = 0.04805`, `HB_gap_400 = 0.01130`), beating Cycle 25's best (`0.23577`) by **`+0.01583`** and beating EVERY bowed/unbowed `1573` seed in Arm 26C (`best = 0.21749`) by **`+0.03411`**!
   - `s_micro3_h025_bow` also won `n = 1395` (`c_1395 >= 0.2472550773` vs best bowed/unbowed `0.241018`, `+0.00624`) and `n = 697` (`c_697 >= 0.2742366894` vs best bowed/unbowed `0.259517`, `+0.01472`), while `s2_unbowed` won `n = 1165` (`0.2622083506` vs micro `0.25634866`).
   - Larger odd amplitude `s_micro3_h050_bow` (`0.17921` at `1573`, `0.23137` at `697`) underperformed `s_micro3_h025_bow` at all 4 sizes, showing a sharp interior optimum in `|h_hat(3)|` near `0.025–0.05`.
   - Under `D2_hybrid_v2` (`r0 = 0.08, max_iter = 220`), `n = 697` reached only `0.27424` (vs `0.30590` in Cycle 25 under `D0`/`D1`), indicating that `D2_hybrid_v2`'s aggressive step-holding / `r0 = 0.08` escapes differently from `D1_c22_damped` at `n = 697`.
   - Across `8` bit-exact shared-seed gauge pairs, `G1_pinned3dof` beat `G1_orth_se2` on `6/8` cells (including `s_micro3_h025_bow`: `0.251604` vs `0.245129` at `1573`; `0.274237` vs `0.268817` at `697`), while `G1_orth_se2` beat `G1_pinned3dof` on `s2_bow_004` at both sizes (`+0.0365` at `697`, `+0.0135` at `1573`).
2. **First Confirmed Connelly Second-Order Buckling Escape on `506_c22win` (`Arm 26A`, `[V/E]`):**
   - `506_c22win` (`c_85 ≈ 0.31691843`) yielded a clean `485`-vertex Stiemke core (`confirm = ok_below_1e7`, `max_z = 2.12e-9`) with exact `d_f = 1` nonrigid flex (`rank = 966, nullity = 4`), zero midpoints contracted (`mid = 0`), Virial residual `~10^{-17}`, `min_eig_Q_ipm = beta_star = -0.0105096`, and `accel_delta2_opt = -0.0052548 < 0`.
   - Kicking along that exact second-order buckling mode escaped the `506_c22win` saddle: Codex independently certified a full-cloud `Q = 2^{40}` witness at **`c_40 > 0.31693510995256`** (`+1.6677e-5` above `506_c22win` `[V]`; archived unpersisted kick logged `0.31693354` `[E]`).
   - On the remaining `7` targets (`506_freshwin`, `697`×2, `1261`, `1483`×2, `1573`), multi-scale `res2` support union `S_ms` on `pool(1e-6)` was over-constrained for 100-digit Chord-GN (`max_drops = 45` exhausted with residuals `10^{-23}`–`10^{-10}`), preventing them from reaching Step-3 confirm/prestress.
3. **Persistence of Strict-Interior Rattler Mobility & Second 64-Configuration Asymmetric Pocket Family (`Arm 26B`, `[V]`):**
   - Across `28` dispatched Voronoi cavity swaps (`12` on `217_c0`, `16` on `506_freshwin`), every single qualifying slot (`3` on `217_c0`, `4` on `506_freshwin`) preserved the exact strict-interior mobile count (`3 -> 3` and `11 -> 11`); zero expulsions reduced mobility while staying within `10^{-5}` of baseline defect.
   - `506_c22win` yielded a **second** independent `64`-configuration exact `Q = 10^{85}` asymmetric `IsPocketSwitchFamily` (`k = 6, |Aut_int(E)| = 1`, all `64/64` pairwise non-congruent), alongside `217_c0` (`k = 3, 8/8`) and Cycle 25's `506_freshwin` (`k = 6, 64/64`).
   - Exploratory `[E]` `K_3`-grain telemetry inside the full/core point clouds showed `g_cover_approx = 1` on `1261_uncon_win` (`top = 1706` unit triangles), `1483_d6_c22win` (`top = 2106`), and `1483_uncon_c24win` (`top = 2202`); `g_cover_approx = 2` on `697_c22win` (`top = [628, 203]`) and `c25_winner_1573` (`top = [1297, 640, 176]`); `g_cover_approx = 7` on `c25_winner_697`; and `g_cover_approx = None` on `217_c0`, `506_c22win`, and `506_freshwin`.
