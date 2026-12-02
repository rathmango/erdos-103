# Cycle 25 Summary — Bulk Crystallinity, Exact Exponential Pocket-Switch Realizations & Support-Function Odd-Harmonic Dominance

**Branch:** `research/cycle25`  
**Holdout Accounting:** `confirm_peeks = 1` (untouched; `N_CONFIRM` never accessed).  
**Frozen Boundaries:** All 46 prior Lean 4 modules, `Solution.lean`, `main`, and Paper 1/2 release branches untouched (`0`-line diff).  
**Independent Audits (Codex `gpt-6.2-sol xhigh`):**
- **Track 25-1 (Lean 4 — 3 modules, 4 defs + 23 theorems):** **`PASS`** ([cycle25_phase2a_codex_audit.md](verifications/cycle25_phase2a_codex_audit.md))
- **Track 25-2 Pre-Execution Script (`cycle25-postgn-chiral-pocket-v3`):** **`READY TO EXECUTE`** ([cycle25_phase2a_codex_audit.md](verifications/cycle25_phase2a_codex_audit.md))
- **Track 25-2 Sealed Results (`f97b6bf` vs seal `6f2318d`):** **`PASS WITH CAVEATS`** ([cycle25_phase2b_track2_codex_audit.md](verifications/cycle25_phase2b_track2_codex_audit.md); caveat solely on 19,892 harmless SciPy 1.18.1 `crossover_off` option-forwarding warnings, while 100% of coordinates, exact certificates, Fourier spectra, 64/64 pocket families, and all 4 gates independently verified).

---

## 1. Track 25-1 — Lean 4 Formalization (3 New Modules, 4 Defs + 23 Theorems, `0` Warnings, `0` `sorry`)

All 27 declarations were independently verified against the locked blueprint by definitional equality (`rfl` on definitions) with standard axioms only (`propext`, `Classical.choice`, `Quot.sound`) and clean 7,597-job `lake build Erdos103 Solution`:

1. **[Erdos103/BulkCrystallinityAndDefectScaling.lean](../Erdos103/BulkCrystallinityAndDefectScaling.lean)** (`1` def + `11` theorems, `[V]`):
   - Formalizes `degreeSixEquilateralSites`, strict angular rigidity at threshold `5/8`, Voronoi/nearest-point projection separation, exact interior degree-6 equilateral crystallinity, and the strict upper edge-count bound with explicit `+1` boundary constant linking bulk hexagonal defect counts to perimeter/diameter scaling.
2. **[Erdos103/AntipodalReleaseAndArchObstructions.lean](../Erdos103/AntipodalReleaseAndArchObstructions.lean)** (`7` theorems, `[V]`):
   - Formalizes exact antipodal strut release (deriving three distinct sites and moving strictly off active struts using squared diameter slack) and noncollinear frontier supporting-vector obstructions for near-antipodal arches.
3. **[Erdos103/ChiralWidthAndSymmetryObstruction.lean](../Erdos103/ChiralWidthAndSymmetryObstruction.lean)** (`3` defs + `5` theorems, `[V]`):
   - Formalizes planar central symmetry transfer to `extremePts`, proves exact vanishing of all odd support-function Fourier modes (`support_fourier_odd_eq_zero_of_centrally_symmetric`) via odd-integrand cancellation, and establishes exact `6`-element orbit counting for `D_6`-symmetric point sets (`n ≡ 0, 1 (mod 6)` parity/residue obstructions).

---

## 2. Track 25-2 — Pre-Registered Sealed Computational Audit (`cycle25-postgn-chiral-pocket-v3`)

Artifacts: `experiments/results/cycle25_postgn_chiral_pockets.json` and `experiments/results/cycle25_postgn_chiral_pockets_coords.json.gz` (wall time `848.6s`, 8 cores, seal commit `6f2318d`, result commit `f97b6bf`).

### Pre-Registered Gate Verdicts (All 4 Independently Reproduced `[V]`)

| Gate | Branch | Verdict | Key Verified Quantitative Result |
| :--- | :---: | :--- | :--- |
| **`Gate 25A-Diag`** | **4** | `MIXED_25A_Diag_PartialRecoveryOrResidualFailure [V/E]` | `217_c0` certified (`Branch Ib`, `n_v_rigid = 208`, `rank = 413`, `sigma_low > 0.03444`, `delta_cert > 2.176e-5`, `9` mobile rays). Zero terminal LP failures (`any_norm_lp_failure = False` on all 7 baselines), yet 4 large baselines (`697_c22win`, `1261_uncon_win`, `1483_d6_c22win`, `1483_uncon_c24win`) did **not** collapse under unit-normalized stripping—instead they hit the `20`-pass cap (`failed_eplus_cap` with `256`–`1,146` vertices still surviving!). |
| **`Gate 25A-Buckle`** | **1** | `UNRESOLVED_25A_Buckle_MissingRunOracleOrStraddle [E]` | `506_freshwin` classifier available (`n_dir_open = 0, n_geom_open = 0`), while `697_c22win`, `1261_uncon_win`, and `1483_uncon_c24win` had `open_counts = None` (`eplus_failed` due to hitting the 20-pass cap in `probe_norm_pre` / `probe_norm_post`). All 4 `ctrl_nokick` controls dispatched and upgraded cleanly. |
| **`Gate 25B`** | **4** | `CLIFF_NARROWED_1573_0230_to_0250 [V/E]` | Control `n = 697` passed (`c_40 = 0.3059008176...`, **new best at `n = 697`**, beating `697_c22win = 0.30287` by `+0.00303`). `n = 1573` rose from C24 `0.21918` (arm24c winner) / `0.22334` to **`c_40 = 0.2357749198...`** (`+0.0124` gain, cleanly narrowing the `1573` cliff into `[0.230, 0.250)`). |
| **`Gate 25C`** | **2** | `VERIFIED_ExponentialPocketSwitchFamily_MultiTarget [V]` | **Headline Exact `[V]` Realization:** `217_c0` (`k = 3`, `|Aut_int(E)| = 1`, `quotient_lb = 8`, **all `8/8` full configs proved pairwise non-congruent**) and `506_freshwin` (`k = 6`, `|Aut_int(E)| = 1`, `quotient_lb = 64`, **all `64/64` full configs independently enumerated and proved pairwise non-congruent** by exact all-pairs squared-distance multisets!). |

### Key Verified Quantitative Findings (Raw Inputs for Cycle 26 Abduction)

1. **Exact Multi-Target Exponential `IsPocketSwitchFamily` Realizations (`Arm 25C`, `[V]`):**
   - `217_c0` (`c_85 ≈ 0.369196`, `m = 37` hull vertices, `|Aut_int(E)| = 1`): `3` independent strict-interior pockets (`2.2`-separated), all `6` `IsPocketSwitchFamily` clauses + exact `(s_B, b_B) == (s_0, b_0)`, yielding **`8`** exact `Q = 10^{85}` pairwise non-congruent configurations (all `8/8` independently verified by exact full distance-multiset multiplicities).
   - `506_freshwin` (`c_85 ≈ 0.319138`, `m = 61` hull vertices, `|Aut_int(E)| = 1`, `14` Step-7 certified mobile sites out of `16` probed): `6` independent strict-interior pockets (`2.2`-separated), all `6` clauses + exact `(s_B, b_B) == (s_0, b_0)`, yielding **`64`** exact `Q = 10^{85}` pairwise non-congruent configurations (all `64/64` independently enumerated and distinguished by exact full distance-multiset multiplicities!).
   - `697_c22win` (`m = 72`, `|Aut_int(E)| = 1`): `no_probe_set` (`quotient_lb = None`, `[E]`) solely because `v_stress_0` was empty after hitting the 20-pass strip cap.
2. **Sharp Separation of Unit-Normalized Stripping vs Legacy Stripping (`Arm 25A-1`, `[V/E]`):**
   - Legacy stripping (`probe_legacy_pre`) collapsed to `failed_eplus_empty` on `697_c22win`, `1261_uncon_win`, `1483_d6_c22win`, and `1483_uncon_c24win`, and `failed_eplus_gap` on `506_c22win`.
   - Unit-normalized stripping (`probe_norm_pre`) eliminated solver LP failures (`any_norm_lp_failure = False` on all 7 baselines) and prevented empty collapse on all 4 large baselines—instead hitting `max_passes = 20` (`failed_eplus_cap`) while **large stressed subgraphs still survived**: `nv_out = 256` (`697_c22win`), `598` (`1261_uncon_win`), `278` (`1483_d6_c22win`), and `1,146` (`1483_uncon_c24win`).
   - On `1261_uncon_win`, `gn0` converged (`10` drops) and `probe_norm_post` also hit `max_passes = 20` (`failed_eplus_cap`) with **`nv_out = 1,057`** vertices still surviving!
   - On `506_freshwin`, `probe_norm_pre` succeeded in `4` passes (`nv_out = 492`, `16` outside-core sites, `14` certified mobile), `peel_pre` peeled `2` degree-`≤ 2` vertices (`[127, 371]`), and the subsequent re-strip inside `peel_pre` hit `max_passes = 20` (`eplus_failed_eplus_cap`).
3. **2×2 Gauge/Damping Factorial (`Arm 25B-1`) & Constant-Width Seeds (`Arm 25B-2`, `[V/E]`):**
   - Across the 32 factorial runs (`n ∈ {697, 1573}`), `G1_pinned3dof` outperformed `G0_unpinned` at the top of both sizes (`max_697`: `0.30590` vs `0.24593`; `max_1573`: `0.23577` vs `0.21126`), while `D1_c22_damped` achieved `16/16` eligibility vs `12/16` for `D0_c24_undamped` (`4` `lp_fail_collapse` stops under `D0`, `0` under `D1`).
   - At `n = 1573`, both `s2_grid228_peel_1e3` (`G1, D0`: `c_40 = 0.23577492`) and `s5_armchair_1e3` (`G1, D1`: `c_40 = 0.23535659`) broke cleanly above `0.235`.
   - In `Arm 25B-2`, all 24 large-amplitude constant-width Reuleaux seeds (`α_3 ∈ {0.030, 0.040, 0.045}` scaled multiplicatively by `D`, `s6/s7/s8`) converged cleanly (`24/24` eligible) to much lower defects (`c_40 ∈ [-0.408, +0.070]`).
4. **Universal Odd-Harmonic Constant-Width Dominance in Support Fourier Spectra (`Arm 25B-3`, `[V]`):**
   - Exact closed-form normal-arc Fourier decomposition (`k = 2..12`) of the unit-normalized convex hull support function `h_P(θ)`:
     - Centrally symmetric `$D_6$` baseline `1483_d6_c22win`: **`odd_fraction = 0`** (`odd_power_3_11 ≈ 5.41e-100`, `even_power_2_12 ≈ 1.16e-6`, `|h_6| = 1.07e-3`) — numerically confirming `ChiralWidthAndSymmetryObstruction.support_fourier_odd_eq_zero_of_centrally_symmetric`.
     - **All 10 unconstrained packings** (`217_c0`, `506_c22win`, `506_freshwin`, `697_c22win`, `1261_uncon_win`, `1483_uncon_c24win`, `1483_pair_c24win`, `1573_c24win`, `c25_winner_697`, `c25_winner_1573`): **`odd_fraction ∈ [0.98836, 0.99996]`** (e.g., `99.929%` at `217`, `99.996%` at `c25_winner_697`, `99.900%` at `1483_uncon_c24win`, `99.985%` at `1573_c24win`, `99.934%` at `c25_winner_1573`).
     - In absolute unit-normalized coordinates, winning even amplitudes `|h_2|, |h_4|, |h_6|` are `O(10^{-4}–10^{-3})`, while winning odd amplitudes `|h_3|, |h_5|, |h_7|, |h_9|` are `O(10^{-3}–10^{-1})` (`10×`–`400×` larger than even modes, yet `10×`–`100×` smaller than the `O(0.04 D) ≈ 0.8–1.8` perturbations used in `s6/s7/s8`).
