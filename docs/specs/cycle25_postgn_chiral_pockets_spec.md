# Cycle 25 Track 2 Pre-Registration Specification (`cycle25-postgn-chiral-pocket-v1`)

- **Spec ID:** `cycle25-postgn-chiral-pocket-v1`
- **Target Script:** `experiments/audit_c25_postgn_chiral_pockets.py` (100% self-contained; zero imports from `audit_c19_*` or any prior experiment script)
- **Result Artifacts (committed ONLY after sealed execution):**
  - `experiments/results/cycle25_postgn_chiral_pockets.json`
  - `experiments/results/cycle25_postgn_chiral_pockets_coords.json.gz`
- **Date (`as_of`):** `2026-12-02 UTC`
- **Holdout Firewall (`assay I4.a`, `I5.c`, `I9.d`):**
  - `N_CONFIRM = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` strictly forbidden (`assert_not_n_confirm(n)` at every entry point).
  - `experiments/results/cycle19_witnesses_and_coords.json.gz` never imported, opened, read, or stat-probed (`confirm_peeks = 1` unchanged).
- **Determinism & Threading:** Pin `OMP_NUM_THREADS=1`, `OPENBLAS_NUM_THREADS=1`, `MKL_NUM_THREADS=1`, `VECLIB_MAXIMUM_THREADS=1`, `NUMEXPR_NUM_THREADS=1` before importing NumPy/SciPy; retain `_probe_highs_crossover_off()` 5-variable interior-face LP (`RuntimeError` on failure, zero fail-open) and exact `mp.iv.dps = 120` `_mpi_` binary endpoint extraction (`Fraction` + 45-digit directed Decimal serialization).
- **Runtime Budget on 8 Workers:** `~2.3 min` wall-clock (`< 5 min` cap).

---

## 1. Pinned Input Allowlist (`open_tracked` Symlink-Free Pre-Open SHA-256 Guard)

| Allowlisted Relative Path | Pinned SHA-256 (`HEAD = 45147e5`) | Allowed Keys & Schema | Key → `n` |
| :--- | :--- | :--- | :--- |
| `experiments/results/cycle20_u8_highprec_coords.json.gz` | `daceac01b344cfe6a4160d858f650ad5365ac9640eb47b276966fd96cc29b080` | Root `"C15_n217_a2_reul3_1"` (`Q = 10^{85}`, `xs_int_str`, `ys_int_str`) | `217` |
| `experiments/results/cycle22_vacancy_d6_cliff_coords.json.gz` | `e2454a5848459bb209c62506f708ac0aeff7a850cd23ccf084e56066569b559d` | `certificates["armB1_n1483_d6_winner"]` (`Q = 2^{40}`, `xs_int`, `ys_int`) | `1483` |
| `experiments/results/cycle23_converged_kkt_arch_coords.json.gz` | `8a87f9f22a5a82e6d246ad7069d05a7f83ae40111bfafc75ddfe321025c7ccfb` | `certificates[k]` for `k ∈ {"arm2a_n506_c22win_q40", "arm2b_n506_fresh_winner_q40", "arm2a_n697_c22win_q40", "2C-B1-uncon_n1261_winner_q40"}` (`Q = 2^{40}`) | `506, 506, 697, 1261` |
| `experiments/results/cycle23_converged_kkt_arch.json` | `b9f1fc63f58a0728ac7011ae0d7cbc8d94f427af8fffc0ad28b3367b2529644b` | `baselines.grid228_verified[str(n)]` (`q_max`, `center_uv30`, `c_grid228`) for `n ∈ {697, 1165, 1395, 1573}` | metadata only |
| `experiments/results/cycle24_stiemke_buckle_cap_coords.json.gz` | `7e80c9a7d37c0e5ef73a4e81f52959a4bfb7a23394202a78c77955984f5a7a37` | `certificates[k]` for `k ∈ {"24A_bkl_1483_d6_c22win_ctrl_nokick", "24B_pair_warm_1e3_uncon", "24C_winner_n1573_q40"}` (`Q = 10^{85}` / `Q = 2^{40}`) | `1483, 1483, 1573` |
| `experiments/results/cycle24_stiemke_buckle_cap.json` | `646f0e41edb4060810593dfcd6cea714e69175ac4d2459952cee85173b8f6584` | Read-only C24 reference intervals (`arm_24a.certs`, `arm_24c.winners`) | metadata only |

---

## 2. Exact Algorithmic Specifications Across Arms 25A, 25B, 25C

### 2.1 Arm 25A — 3-Probe Stage-2 `E^+` Diagnostic, Post-GN Certification & True Geometric Buckling (`F1`–`F4` Fix)
1. **Baselines (`CERT_BASELINES_25A`, `7` records):**
   `217_c0`, `506_c22win`, `506_freshwin`, `697_c22win`, `1261_uncon_win`, `1483_d6_c22win`, `1483_uncon_c24win` (`24A_bkl_1483_d6_c22win_ctrl_nokick`). `certify_stage2_c25` handles both `Q = 2^{40}` and `Q = 10^{85}` input integer arrays uniformly, checking retention drift `≤ Fraction(1, 10**7)` against `oracle_in`.
2. **Unit-Normalized `E^+` Strip (`_iterative_eplus_strip_norm`):**
   - Normalize every strut row `(i, j)` by `len_e = hypot(dx, dy)` to `[-ux, -uy, ux, uy, 1.0]` and every cable row to `[ux, uy, -ux, -uy, 1.0]`.
   - Solver cascade: `highs-ds (presolve=True)` → `highs-ds (presolve=False)` → `highs-ipm (presolve=False, run_crossover=off)`.
   - Unified drop threshold `z_drop = 1e-10` (eliminating `v6`'s `(1e-11, 1e-9]` `failed_eplus_gap` dead-zone).
   - Persist full non-collapsed telemetry: `{ok, ep_status, method_used, highs_status, highs_message, max_z_first, max_z_final, passes, n_v_init, n_s_init, n_c_init, n_v_out, n_s_out, n_c_out}`.
3. **3-Probe Staged Pipeline (`certify_stage2_c25`):**
   - Run bounded equality-form `res1`/`res2` (`0 ≤ w ≤ 1000`, `time_limit = 10.0`) on `P0_f64` (`gap ≤ 2e-7`) to extract `w_pool`, forming `E_init = {e : gap ≤ 1e-8 or (gap ≤ 2e-7 and w_pool ≥ 1e-6)}`.
   - **`probe_legacy_pre`:** Exact `v6` (`unit_norm=False, presolve=True, deadzone=(1e-11, 1e-9]`) on `P0_f64` (logged strictly for diagnostic attribution of C24 `step1_eplus_failed`).
   - **`probe_norm_pre`:** `_iterative_eplus_strip_norm` on unpolished `P0_f64` (isolates `H25-S2`).
   - **`probe_norm_post`:** Run 100-digit `_chord_gn_polish_100d` first on `E_init` (`max_steps = 18`, up to `12` lowest-`w_pool` outlier drops with `|F_e| > 1e-50`) to obtain `P_gn0_mp` (`P_gn0_f64`). If `gn0` converges (`< 1e-70`), run `_iterative_eplus_strip_norm` (`probe_norm_post` → `(V_stress_0, E_stress_0, w_stress_0)` with explicit `w_stress_0_source = "uncapped_eplus_lp_postgn"`) and `_peel_deg_le_two_and_eplus_fixpoint` (`peel_post` → `(V_rigid, S_rigid, C_rigid, d2_peeled, non_peel_lost)`) on `P_gn0_f64`; else fall back to `probe_norm_pre` if `probe_norm_pre["ok"]` (`w_stress_0_source = "uncapped_eplus_lp_pregn"`), else cleanly enter `Branch Ia` (untouched `P0_mp` rounded to `Q = 10^{85}` + Step 7 `rho_indiv`, `n_v_rigid = 0`, explicit `branch_ia_mobility_probe_set`).
   - When `peel_post` succeeds: re-run 100-digit `_chord_gn_polish_100d` strictly on `(V_rigid, S_rigid, C_rigid)`, confirm post-GN `E^+` (1 pass), solve Step-4 uncapped interior self-stress LP + 120-digit `M_pinv` refinement with mandatory final-iterate `r_norm2 < 1e-80` guard, run Step 5 (120-digit midpoint + chord-perpendicular nudge + joint LP on `R_rigid`), round to `Q = 10^{85}`, verify retention drift `≤ 1e-7`, `< 1e-70` core activity, exact unrounded `M_raw_int` mod-`p` rank, signed-limb outward Fan–Hoffman Weyl/Farkas (`b ∈ {28, 42}`), exact lineage partition (`first_order_rigid_full_Vstress` / `first_order_rigid_subcore_after_D2_peel` / `first_order_rigid_subcore_reduced`), and Step-7 exact `Fraction` `rho_indiv`.
4. **True Geometric Buckling Classifier (`classify_geom_open_buckling`, `F4` Fix) & `T_25A` (`20` slots):**
   - On `(V_stress_0, E_stress_0, w_stress_0)` ONLY when `w_stress_0_source in ("uncapped_eplus_lp_postgn", "uncapped_eplus_lp_pregn")` (never substituting pool weights; if unavailable, record `open_counts[t] = None` and `skipped_classifier_unavailable`!), find best stressed `π`-arch `(q1, q2)` (`ang ≥ π - 1e-2`, `w_arch ≥ 1e-4`) per vertex `p`, unit normal `e_perp`, and check `u = s_dir * e_perp` (`s_dir ∈ {+1, -1}`) against **ALL** active contacts in `E_act(1e-6)` (`strut gap ≤ 1e-6`, `cable gap ≤ 1e-6`):
     `is_open = True` **iff** `all(dot(P[r] - P[p], u) <= 1e-3 for r in act_struts[p] if r not in (q1, q2))` **and** `all(dot(P[r] - P[p], u) >= -1e-3 for r in act_cables[p])` (**ZERO `w_pr` weight threshold!**).
   - Targets `T_25A = {"506_freshwin", "697_c22win", "1261_uncon_win", "1483_uncon_c24win"}` × `{"ctrl_nokick", "top1_2e3", "top2_2e3", "all_1e3", "all_4e3"}` (`20` slots), optimized symmetrically under `(G1_pinned3dof, D1_c22_damped)` (`r0 = 0.02`, `max_iter = 120`, `polish_maxfun = 150`). Upgrade set `U_25A`: all 4 `ctrl_nokick` + kicked runs with `c40_hi ≥ c_base_85_lo(t) - 1e-4 - 2e-7` OR `n_rat_stiemke_f64 == 0`.

### 2.2 Arm 25B — $2 \times 2$ SLTP Gauge/Damping Ablation + Chiral Constant-Width Seeds + Exact Arc-Fourier (`56` runs)
1. **Sub-arm 25B-1 (`32` runs):**
   - `n ∈ {697, 1573}` × `s ∈ {s0_a2disk_concentric_rings, s2_grid228_peel_1e3, s3_grid228_w1, s5_armchair_1e3}` × `G ∈ {G0_unpinned, G1_pinned3dof}` × `D ∈ {D0_c24_undamped, D1_c22_damped}` (`max_iter = 160`, `polish_maxfun = 150`).
   - `D0_c24_undamped`: `r0 = 0.08`, `r_max = 0.15`, unguarded `pred_tol`.
   - `D1_c22_damped`: `r0 = r_max = 0.08`, `rho > 0.75 -> min(0.08, 1.5*r)`, `rho < 0.25 -> 0.5*r`, `pred_tol` guarded by `r ≤ 1e-9` (else `r *= 0.5`), `presolve=False` LP fallback retry.
2. **Sub-arm 25B-2 (`24` runs):**
   - `n ∈ {697, 1165, 1395, 1573}` × `s ∈ {s6_reuleaux3_a2, s7_reuleaux39_a2, s8_reuleaux3_grid228}` × `{(G0_unpinned, D1_c22_damped), (G1_pinned3dof, D1_c22_damped)}`.
   - Deterministic constant-width support-envelope seeds: for shift `z_sh`, `(α_3, φ_3, α_9, φ_9)` (`|α_3| + |α_9| ≤ 0.061`), and `θ_m = 2π m / 360` (`m = 0..359`), score `$A_2$` lattice points `x` (`|a|, |b| ≤ ceil(sqrt(n)) + 6`, `p_x = x - z_sh`) by `ρ_chiral(p_x) = max_m ⟨p_x, u(θ_m)⟩ / (1/2 + α_3 cos(3 θ_m + φ_3) + α_9 cos(9 θ_m + φ_9))`:
     * `s6_reuleaux3_a2`: `z_sh = (0.25, SQRT3 / 6.0)`, `α_3 = 0.045, φ_3 = π / 6, α_9 = 0.0, φ_9 = 0.0`, take lowest `n`, bow `κ = 0.005`, `σ = 1e-3`.
     * `s7_reuleaux39_a2`: `z_sh = (0.31, 0.19)`, `α_3 = 0.055, φ_3 = 0.0, α_9 = -0.006, φ_9 = 0.0`, take lowest `n`, bow `κ = 0.006`, `σ = 1e-3`.
     * `s8_reuleaux3_grid228`: `z_sh = center_uv30(n)`, `α_3 = 0.030, φ_3 = π / 12, α_9 = -0.003, φ_9 = 0.0`, take lowest `n + 18`, exact integer greedy diameter-peel `18` points down to `n`, bow `κ = 0.005`, `σ = 1e-3`.
   - Assert `norm_mult ≤ 1.25` on every seed.
   - Eligibility (`is_eligible`): `exact_valid == True` AND `n_active_cables_1e7_final >= 2` AND (`final_r <= 1e-9` under `D1`, or `stop_reason in ("r_conv_tol", "pred_tol")` under `D0`). Persist exact `Q = 2^{40}` winner for each `n ∈ {697, 1165, 1395, 1573}`.
3. **Sub-arm 25B-3 (Exact Normal-Arc Support Fourier Spectrum):**
   - Exact closed-form integration of convex-hull support function `h_P(θ)` over the `m` outward-normal arcs of `exact_integer_convex_hull_ccw` for Fourier modes `k = 1..12` (`|h_hat(k)|`, `odd_power_3_11`, `even_power_2_12`, `odd_fraction`) across `8` persisted baselines (`217_c0`, `506_c22win`, `506_freshwin`, `697_c22win`, `1261_uncon_win`, `1483_d6_c22win`, `1483_uncon_c24win`, `24B_pair_warm_1e3_uncon`, plus `24C_winner_n1573_q40` -> `9` baselines + `2` C25 winners `697`, `1573`).

### 2.3 Arm 25C — Exact Big-Int `IsPocketSwitchFamily` Verification (`{217_c0, 506_freshwin, 697_c22win}`)
- On Stage-2 `Q = 10^{85}` coordinates of `{217_c0, 506_freshwin, 697_c22win}`, select certified Step-7 witnesses (`rho_lo_frac >= Fraction(1, 10**4)`) strictly inside `hull_ccw` (`det2 > 0` for all hull edges), sort descending by `rho_lo_frac`, greedily choose `P_indep` with pairwise normalized distance `≥ 2.2` (`d2_int >= int(Fraction(484, 100) * s_0)`), freeze `B = V \ P_indep`, construct 2 exact integer placements `{p_i^{(0)}, p_i^{(1)}}` (`p_i^{(1)} = p_i^{(0)} + floor(τ_i * rho_lo * √s_0) * u_i`, `τ_i = 0.30 + 0.02 * (i % 8)`), verify **all 6 `IsPocketSwitchFamily` clauses** + `s_B == s_0` + `b_B == b_0` + exact integer symmetry group order `|Aut_int(hull_ccw, B)|` in exact Python big-int arithmetic, and brute-force enumerate all `2^{min(k, 5)} ≤ 32` full configurations on the top `min(k, 5)` pockets checking `s_new == s_0`, `b_new == b_0`, `det2 > 0`, and `n_unique_d2_hashes`. Tagged strictly as `[V]` exact near-minimiser realizations of `IsPocketSwitchFamily` (zero global-minimality claim).

---

## 3. Smoke-Test Invariants (`--smoke-test`)
Hard-disables `open_tracked` (`0` file reads, `0` file writes), strictly on synthetic `n ∈ {4, 7, 91, 151}` (`n ∉ N_CONFIRM`, `n ∉ TARGET_NS`):
1. `_probe_highs_crossover_off()` 5-var interior-face LP + unit-normalized `_iterative_eplus_strip_norm` `presolve=False` cascade + non-collapsed telemetry check.
2. `F4` regression test: synthetic interior regular-hexagon `deg = 6` vertex with 2 stressed collinear struts and 4 unstressed active struts MUST return `n_open_sides == 0`, while synthetic boundary `deg = 2` / `T`-junction `deg = 3` arch returns `n_open_sides >= 1`.
3. End-to-end `certify_stage2_c25` on `n = 91` (`Branch Ib` full core), `n = 151` (`Branch Ib` peeled `D_2` core), unbowed `$D_6$` `n = 91` (`Branch Ia`), and `Q = 10^{85}` re-entry compatibility.
4. All 3 chiral seeds `s6, s7, s8` on `n = 151` (`norm_mult <= 1.25`), 4-cell `(G0/G1 × D0/D1)` smoke on `n = 91` (`D1` `pred_tol` never stops with `final_r > 1e-9`; `lp_fail_collapse` at `final_r < 1e-9` retained eligible), and exact arc-Fourier test on regular hexagon (`odd_power_3_11 < 1e-28`) vs equilateral triangle (`odd_fraction > 0.99`).
5. Synthetic 3-pocket `IsPocketSwitchFamily` (`n = 91`, `2^3 = 8` distinct `d2_multiset_sha256` digests at identical `(s_0, b_0)`), plus planted exhaustive unit tests for all 4 gates (`Gate 25A-Diag`, `Gate 25A-Buckle`, `Gate 25B`, `Gate 25C`).

---

## 4. Pre-Registered Mutually Exclusive `Fraction` Decision Gates (`First Match Wins`)

1. **`Gate 25A-Diag`** (`B_collapse = {"506_c22win", "506_freshwin", "697_c22win", "1261_uncon_win", "1483_d6_c22win"}`):
   1. `UNRESOLVED_25A_Diag_MissingOrOracleInvalid [E]`: Any of `7` baselines missing, `!oracle85_ok`, or missing any of `(probe_legacy_pre, probe_norm_pre, probe_norm_post)`.
   2. `RESOLVED_PipelineAndConditioningArtifact_H25_S1_S2 [V/E-hp]`: (1) fails, `506_freshwin` passes `probe_norm_pre["ok"]`, AND `>= 3/5` of `B_collapse` pass `probe_norm_post["ok"]` AND achieve `step6_status == "certified"` (`Branch Ib`).
   3. `CONFIRMED_GenuineArchOrCollectiveRankDeficiency_H25_S3_S4 [V/E-hp]`: (1)–(2) fail, `0` solver LP failures (`ep_status != "failed_eplus_lp"`) across all `probe_norm_post` and `peel_post`, AND every non-certified baseline in `B_collapse` either unravels under `D_2` peel (`n_d2_peeled >= 1` and `peel_post.reason in ("peel_collapsed", "eplus_failed_eplus_empty")`) OR has exact unrounded `modp_rank < 2 * n_v_rigid - 3`.
   4. `MIXED_25A_Diag_PartialRecoveryAndRankDeficiency [V/E]`: Exact complement of (1)–(3).
2. **`Gate 25A-Buckle`** (`T_25A`, `ε = Fraction(1, 10**5)` unchanged from C24):
   1. `UNRESOLVED_25A_Buckle_MissingOracleOrStraddle [E]`: Missing slot, failed `oracle85_ok` on `T_25A ∪ U_25A`, `classifier_incomplete_targets != []`, or any kicked upgrade straddles `base + ε` or `ctrl + ε`.
   2. `ZERO_GEOM_OPEN_AllChampionsCaged_F4_Confirmed [V/E]`: (1) fails, AND all `4` targets in `T_25A` have `n_geom_open == 0`.
   3. `BUCKLING_IMPROVES_FullRigidCore [V/E-hp]`: (1)–(2) fail, AND some kicked `u ∈ U_25A` satisfies `c85_lo(u) >= base_hi + ε`, `c85_lo(u) >= ctrl_hi + ε`, `rigid_cert_ok(u)`, and `core_kind == "first_order_rigid_full_Vstress"` (`n_outside_core == 0`).
   4. `BUCKLING_IMPROVES_PorousWithMobile [V/E]`: (1)–(3) fail, AND some kicked `u ∈ U_25A` satisfies `c85_lo(u) >= base_hi + ε`, `c85_lo(u) >= ctrl_hi + ε`, `n_outside_core >= 1`, and `n_certified_mobile >= 1`.
   5. `NO_BUCKLING_GAIN_OverMatchedControls [V/E]`: Exact complement of (1)–(4).
3. **`Gate 25B`** (thresholds `295/1000`, `230/1000`, `250/1000` identical to C24):
   1. `UNRESOLVED_25B_MissingRunOrIntervalStraddle [E]`: Any of `56` runs missing, zero eligible runs on `697` or `1573`, or max eligible `697` straddles `295/1000`, or (when `c697_lo >= 295/1000`) max eligible `1573` straddles `230/1000` or `250/1000`.
   2. `INCONCLUSIVE_25B_Control697Below0295 [E]`: (1) fails, and `c697_hi < Fraction(295, 1000)`.
   3. `CLIFF_CLOSED_1573_Above0250 [V/E]`: (1)–(2) fail (`c697_lo >= 295/1000`), and `c1573_lo >= Fraction(250, 1000)`.
   4. `CLIFF_NARROWED_1573_0230_to_0250 [V/E]`: (1)–(3) fail (`c697_lo >= 295/1000`), `c1573_lo >= Fraction(230, 1000)`, and `c1573_hi < Fraction(250, 1000)`.
   5. `PERSISTENT_CLIFF_1573_Below0230_CalibratedControlPassed [V/E]`: Exact complement of (1)–(4).
4. **`Gate 25C`** (`{217_c0, 506_freshwin, 697_c22win}`):
   1. `UNRESOLVED_25C_MissingCert [E]`: Any of the `3` targets missing or `!oracle85_ok`.
   2. `VERIFIED_ExponentialPocketSwitchFamily_MultiTarget [V]`: (1) fails, AND on `>= 2` targets (including `506_freshwin`), all `6` exact big-int `IsPocketSwitchFamily` clauses + `s_B == s_0` + `b_B == b_0` hold with `k_indep >= 3` (`ceil(2**k_indep / aut_order_B) >= 8`), AND all `2**min(k_indep, 5)` brute-force configurations pass `(s_new == s_0, b_new == b_0, det2_ok)` with `ceil(2**min(k_indep, 5) / aut_order_B)` distinct `d2_multiset_sha256` digests.
   3. `VERIFIED_SinglePocketSwitch_Ge2 [V]`: (1)–(2) fail, AND `>= 1` target certifies `k_indep >= 1` (`>= 2` distinct `d2_multiset_sha256` at identical `(s_0, b_0)`).
   4. `FALSIFIED_ZeroFrozenCorePocketSwitches [V/E]`: Exact complement of (1)–(3).
