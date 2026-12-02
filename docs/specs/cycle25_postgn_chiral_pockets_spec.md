# Cycle 25 Track 2 Pre-Registration Specification (`cycle25-postgn-chiral-pocket-v3`)

- **Spec ID:** `cycle25-postgn-chiral-pocket-v3` *(resolves all Part B blockers `B1`–`B6` and `v2` delta pins from `docs/verifications/cycle25_phase1_codex_audit.md` and `docs/verifications/cycle25_phase1_spec_v2_codex_reaudit.md`)*
- **Inherited Sealed Policies:** Explicitly inherits `docs/specs/cycle24_stiemke_buckle_cap_spec.md` (`v6`) §2.1 exact integer oracle & directed `_mpi_` → `Fraction` / 45-digit Decimal serialization, §2.3 Step 1 equality-form `res1`/`res2` LP definitions (including `res2` support link `u_e - w_e ≤ 0`), and §4 `oracle85_ok` / `rigid_cert_ok` / ordered-interval comparison (`cmp_ge`, `cmp_gt`, `cmp_lt`, `iv_max_enclosure`, `interval_straddles_iv`) policies verbatim.
- **Target Script:** `experiments/audit_c25_postgn_chiral_pockets.py` (100% self-contained; zero imports from `audit_c19_*` or any prior experiment script)
- **Result Artifacts (committed ONLY after sealed execution):**
  - `experiments/results/cycle25_postgn_chiral_pockets.json`
  - `experiments/results/cycle25_postgn_chiral_pockets_coords.json.gz`
- **Date (`as_of`):** `2026-12-02 UTC`
- **Holdout Firewall (`assay I4.a`, `I5.c`, `I9.d`):**
  - `N_CONFIRM = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` strictly forbidden (`assert_not_n_confirm(n)` at every entry point).
  - `experiments/results/cycle19_witnesses_and_coords.json.gz` never imported, opened, read, or stat-probed (`confirm_peeks = 1` unchanged).
- **Determinism, Threading & Precision:**
  - Pin `OMP_NUM_THREADS=1`, `OPENBLAS_NUM_THREADS=1`, `MKL_NUM_THREADS=1`, `VECLIB_MAXIMUM_THREADS=1`, `NUMEXPR_NUM_THREADS=1` before importing NumPy/SciPy.
  - Retain `_probe_highs_crossover_off()` 5-variable interior-face LP (`RuntimeError` on failure, zero fail-open), single-scale exact big-integer oracle (`Q = 2^{40}` and `Q = 10^{85}`), exact `mp.iv.dps = 120` `_mpi_` binary endpoint → Python `Fraction` extraction, and sign-safe 45-digit `ROUND_FLOOR`/`ROUND_CEILING` Decimal serialization.
  - Directed retention check on BOTH `Q = 2^{40}` and `Q = 10^{85}` re-entry inputs: compute exact input oracle `oracle_in` from raw input integers and verify `max(or85["c_hi_frac"] - oracle_in["c_lo_frac"], oracle_in["c_hi_frac"] - or85["c_lo_frac"]) <= Fraction(1, 10**7)`.
- **Runtime Budget on 8 Workers:** `~2.5 min` wall-clock (`< 5 min` cap).

---

## 1. Pinned Input Allowlist (`open_tracked` Symlink-Free Pre-Open SHA-256 Guard)

| Allowlisted Relative Path | Pinned SHA-256 (`HEAD = 45147e5`) | Allowed Keys & Exact Verified Schema | Key → `n` |
| :--- | :--- | :--- | :--- |
| `experiments/results/cycle20_u8_highprec_coords.json.gz` | `daceac01b344cfe6a4160d858f650ad5365ac9640eb47b276966fd96cc29b080` | Root `"C15_n217_a2_reul3_1"` (`rat_denom_pow10 == 85`, `xs_int_str`, `ys_int_str`) | `217` |
| `experiments/results/cycle22_vacancy_d6_cliff_coords.json.gz` | `e2454a5848459bb209c62506f708ac0aeff7a850cd23ccf084e56066569b559d` | `certificates["armB1_n1483_d6_winner"]` (`Q == 2^{40}` int, `xs_int`, `ys_int`) | `1483` |
| `experiments/results/cycle23_converged_kkt_arch_coords.json.gz` | `8a87f9f22a5a82e6d246ad7069d05a7f83ae40111bfafc75ddfe321025c7ccfb` | `certificates[k]` for `k ∈ {"arm2a_n506_c22win_q40", "arm2b_n506_fresh_winner_q40", "arm2a_n697_c22win_q40", "2C-B1-uncon_n1261_winner_q40"}` (`Q == 2^{40}` int, `xs_int`, `ys_int`) | `506, 506, 697, 1261` |
| `experiments/results/cycle23_converged_kkt_arch.json` | `b9f1fc63f58a0728ac7011ae0d7cbc8d94f427af8fffc0ad28b3367b2529644b` | `baselines.grid228_verified[str(n)]` (`q_max`, `center_uv30`, `c_grid228`) for `n ∈ {697, 1165, 1395, 1573}` | metadata only |
| `experiments/results/cycle24_stiemke_buckle_cap_coords.json.gz` | `7e80c9a7d37c0e5ef73a4e81f52959a4bfb7a23394202a78c77955984f5a7a37` | `certificates[k]` for `k ∈ {"24A_bkl_1483_d6_c22win_ctrl_nokick", "24B_pair_warm_1e3_uncon", "24C_winner_n1573_q40"}` (`Q == "1e85"` or `Q == "1099511627776"` str, `xs_int_str`, `ys_int_str`) | `1483, 1483, 1573` |
| `experiments/results/cycle24_stiemke_buckle_cap.json` | `646f0e41edb4060810593dfcd6cea714e69175ac4d2459952cee85173b8f6584` | Read-only C24 reference intervals (`arm_24a.certs`, `arm_24c.winners`) | metadata only |

---

## 2. Exact Algorithmic Specifications Across Arms 25A, 25B, 25C

### 2.1 Arm 25A — Compound Stage-2 `E^+` Diagnostic, Post-GN Certification & Geometric Kick Screening (`B1`–`B3` Resolved)
1. **Baselines (`CERT_BASELINES_25A`, `7` records):**
   `217_c0`, `506_c22win`, `506_freshwin`, `697_c22win`, `1261_uncon_win`, `1483_d6_c22win`, `1483_uncon_c24win` (`24A_bkl_1483_d6_c22win_ctrl_nokick`).
2. **Locked Step-1 Balance LP & Candidate Graph (Inherited Verbatim from `v6` §2.3 Step 1):**
   - Pool (`gap ≤ 1e-6`): `struts_pool = {d ≤ 1 + 1e-6}`, `cables_pool = {d ≥ D_0 - 1e-6}`.
   - `res1`: `highs`, `presolve=True`, `maxiter=50000`, `time_limit=10.0`, `primal/dual_feasibility_tolerance=1e-9`; `min ∑(r_+ + r_-)` s.t. `M w + r_+ - r_- = 0`, `∑_C w = 2`, `0 ≤ w ≤ 1000`, `0 ≤ r_± ≤ 10`; fail if `!success` or `t_sum / (2n) > 1e-3`.
   - `res2`: `highs-ipm`, `presolve=False`, `run_crossover=_HIGHS_CROSSOVER_OFF`, `maxiter=500`, `time_limit=10.0`; `min -∑ u_e` s.t. `M w + r_+ - r_- = 0`, `∑_C w = 2`, `∑(r_+ + r_-) ≤ max(5 t_sum, 1e-11)`, `u_e - w_e ≤ 0`, `0 ≤ w ≤ 1000`, `0 ≤ r_± ≤ 10`, `0 ≤ u_e ≤ 1e-3` (fallback `w_pool = res1.x[:m]` if `!res2.success`; `res2_crossover_nit` preserves `None`).
   - `E_init = {e ∈ pool : gap(e) ≤ 1e-8 or (gap(e) ≤ 2e-7 and w_pool[e] ≥ 1e-6)}`.
3. **Unit-Normalized Heuristic `E^+` Strip (`_iterative_eplus_strip_norm`):**
   - Normalize every strut row `(i, j)` by `len_e = hypot(dx, dy)` to `[-ux, -uy, ux, uy, 1.0]` and every cable row to `[ux, uy, -ux, -uy, 1.0]`.
   - Per-pass LP options: `max_passes = 20`, `maxiter = 50000`, `time_limit = 15.0`, `primal_feasibility_tolerance = 1e-9`, `dual_feasibility_tolerance = 1e-9` (note: heuristic `z_drop = 1e-10` sits below HiGHS's `1e-9` feasibility tolerance and is strictly an exploratory selection heuristic; rigorous rigidity relies solely on Step 6 exact `M_raw_int` rank + Fan–Hoffman Weyl/Farkas!).
   - Solver cascade per pass: `highs-ds (presolve=True)` → `highs-ds (presolve=False)` → `highs-ipm (presolve=False, run_crossover=_HIGHS_CROSSOVER_OFF, maxiter=500)`.
   - Zero `(1e-11, 1e-9]` dead-zone: drop all edges with `z_e > 1e-10`; stop cleanly with `ok = True` when `max_z ≤ 1e-10` (`ep_status = "ok"`), else `failed_eplus_empty` / `failed_eplus_lp` / `failed_eplus_cap`.
   - Persist full non-collapsed telemetry on EVERY probe: `{attempted, ok, ep_status, method_used, highs_status, highs_message, max_z_first, max_z_final, passes, n_v_init, n_s_init, n_c_init, n_v_out, n_s_out, n_c_out}`.
4. **3-Probe Compound Diagnostic & Staged Certification (`certify_stage2_c25`):**
   *(All three probes are explicitly tagged as compound diagnostics `[E]` — changing scaling, solver cascade, drop threshold, and pre/post-GN geometry simultaneously — not isolated single-factor proofs of presolve internals.)*
   - **`probe_legacy_pre` (Exact `v6` Replay):** Runs exact `v6` unnormalized `highs (presolve=True)` `(1e-11, 1e-9]` dead-zone strip on `E_init` (`P0_f64`) **including `v6`'s restricted-support (`w_pool >= 1e-7`) retry** if the first strip fails, logging exact `ep_status`, `highs_status`, `highs_message`, `max_z_final`, and `retry_used`.
   - **`probe_norm_pre`:** Runs `_iterative_eplus_strip_norm` on `E_init` (`P0_f64`, with `w_pool >= 1e-7` restricted-support retry if first strip fails).
   - **`probe_norm_post`:**
     * Run 100-digit `_chord_gn_polish_100d` FIRST on `E_init` (`max_steps = 18`, 1 Jacobian refresh at iter `6` if `max_res ≥ 1e-45`, up to `12` lowest-`w_pool` outlier drops with `|F_e| > 1e-50`) → `P_gn0_mp`, `P_gn0_f64`.
     * If `gn0` converges (`< 1e-70`): run `_iterative_eplus_strip_norm` on `(V_gn0, S_gn0, C_gn0)` at `P_gn0_f64` → `probe_norm_post` (`attempted = True`). If `probe_norm_post["ok"]`, solve uncapped float64 self-stress LP on `(V_stress_0, E_stress_0)` → `w_stress_0` (`w_stress_0_source = "uncapped_eplus_lp_postgn"`, else `"uncapped_lp_failed_postgn"` with `w_stress_0 = []`), and run `_peel_deg_le_two_and_eplus_fixpoint` (`max_rounds = 10`, using `_iterative_eplus_strip_norm`) → `peel_post` (`attempted = True`).
     * If `gn0` fails to converge: set `probe_norm_post = {"attempted": False, "ok": False, "ep_status": "not_reached_gn0_failed", "gn0_max_res": ...}` and `peel_post = {"attempted": False, "ok": False, "reason": "not_reached_gn0_failed"}`; if `probe_norm_pre["ok"]`, adopt `probe_norm_pre`'s `(V_stress_0, E_stress_0)` and solve uncapped LP (`"uncapped_eplus_lp_pregn"` / `"uncapped_lp_failed_pregn"`) and run `peel_pre` (`max_rounds = 10`) on `P0_f64`; otherwise jump directly to `Branch Ia` (`w_stress_0_source = "eplus_failed"`, `w_stress_0 = []`).
   - **Candidate Rigidity Pipeline, Exact Ranked-Matrix Dimensions & Terminal LP Failure Tracking (`B1`, `B2`):**
     * Persist ALL five probe/peel records (`probe_legacy_pre`, `probe_norm_pre`, `probe_norm_post`, `peel_post`, `peel_pre` with explicit `attempted: True/False`) and nested `last_ep_status` inside peel records. Define explicit boolean `any_norm_lp_failure` = `True` iff ANY attempted record among `(probe_norm_pre, probe_norm_post, peel_post, peel_pre)` has `ep_status == "failed_eplus_lp"` OR `reason == "eplus_failed_eplus_lp"` OR `last_ep_status == "failed_eplus_lp"`.
     * Whenever Step 6A reaches `modp_rank_unrounded_m_raw` on `(xs85, ys85, v_rigid, s_rigid, c_rigid)`, record BOTH `modp_rank_cand = int(modp["rank_mod_p"])` AND `modp_rank_nv_cand = len(v_rigid)` (the exact vertex count of the matrix actually ranked, AFTER any GN/Step-3 drops!), else set BOTH to `None` (never comparing a post-drop rank to a pre-Step-2 vertex count!).
     * When peel succeeds: re-run 100-digit `_chord_gn_polish_100d` (`max_steps = 18`, up to `15` drops) strictly on `(V_rigid, S_rigid, C_rigid)`, confirm 1-pass `_iterative_eplus_strip_norm` (`0` drops), solve Step-4 uncapped interior stress LP + 15-step 120-digit `M_pinv` refinement with mandatory final-iterate `r_norm2 < 1e-80` guard, run Step 5 (120-digit midpoint + exact chord-perpendicular nudge + joint LP on `R_rigid`), quantize to `Q = 10^{85}`, verify exact directed retention `≤ 1e-7`, `< 1e-70` core activity, `modp_rank_unrounded_m_raw`, outward Fan–Hoffman Weyl/Farkas (`b ∈ {28, 42}`), exact lineage partition (`first_order_rigid_full_Vstress` / `first_order_rigid_subcore_after_D2_peel` / `first_order_rigid_subcore_reduced`), and Step-7 exact `Fraction` `rho_indiv` on `R_rigid`.
     * Any failure falls cleanly to `Branch Ia` (untouched `P0_mp` quantized to `Q = 10^{85}`, exact directed retention `≤ 1e-7`, `n_v_rigid = 0`, `step6_status = "unverified_arch_or_rank_def"`, `core_kind = "second_order_arch_or_rank_deficient"`, Step-7 exact `Fraction` `rho_indiv` on explicitly named `branch_ia_mobility_probe_set = sorted((A \ V_stress_0) ∪ d2_peeled)` when `V_stress_0` nonempty else `[]`). Mobility is reported independently of rigidity status.
5. **Directional + Single-Site Finite-Step Geometric Kick Screening (`classify_geom_open_buckling`, `B3` Fix) & `T_25A` (`20` slots):**
   - Start frame `P_b` for target `t`: Stage-2 `Q = 10^{85}` normalized coordinates `certs_25a[t]` if `oracle85_valid` else raw baseline `P_0` (`D_b` matching `P_b`).
   - Runs ONLY when `w_stress_0_source in ("uncapped_eplus_lp_postgn", "uncapped_eplus_lp_pregn")` (never substitutes pool weights; otherwise `open_counts[t] = None` and kicked slots tagged `"skipped_classifier_unavailable"`).
   - Evaluates **every** qualifying stressed near-antipodal pair `(q1, q2)` (`q1 < q2`) at vertex `p` (`ang ≥ π - 1e-2`, `w_arch = min(w(p,q1), w(p,q2)) ≥ 1e-4`) on the geometry `P_cls` matching `(V_stress_0, E_stress_0)` (`P_gn0_f64` for `postgn`, `P0_f64` for `pregn`).
   - For each side `s_dir ∈ {+1, -1}` (`u = s_dir * e_perp` orthogonal to chord `q2 - q1`):
     1. **Directional screening against ALL `E_act(1e-6)` contacts (zero `w_pr` filter!):** `dot(P_cls[r] - P_cls[p], u) <= 1e-3` for all non-defining active struts `r`, `dot(P_cls[r] - P_cls[p], u) >= -1e-3` for all active cables `r`, **AND** defining-pair non-compression check `dot(P_cls[q1] - P_cls[p], u) <= 1e-6` and `dot(P_cls[q2] - P_cls[p], u) <= 1e-6`.
     2. **Single-site finite-step screening on `P_b` (`amp_screen = 2e-3`):** Verify that displacing `p → p + amp_screen * u` on `P_b` satisfies `dist(p + amp_screen * u, q) >= 1.0 - 1e-6` for ALL other points `q != p` in `P_b` and `dist(p + amp_screen * u, r) <= D_b + 1e-6` for all active cables `r`.
   - Keep best passing `(w_arch, q1, q2, s_dir, u)` per vertex `p` under deterministic tie-break key `(-w_arch, q1, q2, -s_dir)`, and sort surviving vertices by `(-w_arch, p)`. Define **`n_geom_open := len(cands)`** (vertices passing BOTH directional and single-site finite-step screening; used uniformly for BOTH slot dispatch AND `Gate 25A-Buckle` Branch 2!), while separately logging `n_dir_open` for telemetry.
   - **Exploratory Multi-Site / Large-Amplitude Kick Normalization (`B3` Explicit Policy):** Simultaneous kicks (`top2_2e3`, `all_1e3`, `all_4e3`) and `amp = 4e-3` kicks are explicitly **exploratory unconstrained SLTP initializations**; if a multi-site or `4e-3` kick brings any pair slightly below `1.0`, `run_sltp_and_polish_uncon`'s entry guard rescales `P_k ← P_k / d_min(P_k)` before SLTP iteration `0` and logs `kick_init_dmin_before_norm` and `kick_init_norm_mult` transparently for every dispatched slot.
   - Targets `T_25A = {"506_freshwin", "697_c22win", "1261_uncon_win", "1483_uncon_c24win"}` × `{"ctrl_nokick", "top1_2e3", "top2_2e3", "all_1e3", "all_4e3"}` (`20` slots), optimized symmetrically under `(G1_pinned3dof, D1_c22_damped)` (`r0 = 0.02`, `max_iter = 120`, `polish_maxfun = 150`). Upgrade set `U_25A`: all 4 `ctrl_nokick` + kicked runs with `c40_hi ≥ c_base_85_lo(t) - 1e-4 - 2e-7` OR `n_rat_stiemke_f64 == 0`.

### 2.2 Arm 25B — $2 \times 2$ SLTP Gauge/Damping Ablation + Strictly Convex Constant-Width Odd-Harmonic Seeds + Exact Arc-Fourier (`56` runs, `B4` & Pins Resolved)
1. **Shared Seed-Byte Determinism & Normalization:**
   - For each `(n, seed_name)`, generate the seed `P_seed` ONCE with deterministic seed `deterministic_seed("25B", n, seed_name)`, normalize to `d_min = 1`, record `seed_sha256 = sha256_array(P_seed)`, and pass an exact copy into every `(G, D)` cell so all factorial cells share **bit-exact identical entry arrays** (`init_array_sha256 == seed_sha256`).
2. **Sub-arm 25B-1 (`32` runs):**
   - `n ∈ {697, 1573}` × `s ∈ {s0_a2disk_concentric_rings, s2_grid228_peel_1e3, s3_grid228_w1, s5_armchair_1e3}` × `G ∈ {G0_unpinned, G1_pinned3dof}` × `D ∈ {D0_c24_undamped, D1_c22_damped}` (`max_iter = 160`, `polish_maxfun = 150`).
   - `D0_c24_undamped`: `r0 = 0.08`, `r_max = 0.15`, unguarded `pred_tol`.
   - `D1_c22_damped`: `r0 = r_max = 0.08`, `rho > 0.75 -> min(0.08, 1.5*r)`, `rho < 0.25 -> 0.5*r`, `pred_tol` guarded by `r ≤ 1e-9` (else `r *= 0.5`), `presolve=False` LP fallback retry.
3. **Sub-arm 25B-2 (`24` runs — Strictly Convex Constant-Width Support Functions `h + h'' > 0`):**
   - `n ∈ {697, 1165, 1395, 1573}` × `s ∈ {s6_reuleaux3_a2, s7_reuleaux39_a2, s8_reuleaux3_grid228}` × `{(G0_unpinned, D1_c22_damped), (G1_pinned3dof, D1_c22_damped)}`.
   - For shift `z_sh`, `(α_3, φ_3, α_9, φ_9)` strictly satisfying the global curvature positivity condition **`8 |α_3| + 80 |α_9| < 1/2`** (guaranteeing `h(θ) + h''(θ) = 1/2 - 8 α_3 cos(3θ + φ_3) - 80 α_9 cos(9θ + φ_9) > 0` for all `θ`, so `h(θ)` is a genuine strictly convex constant-width support function with `h(θ) + h(θ + π) = 1` identically!):
     * Exact conversion of `center_uv30 = [u30, v30]` to Cartesian: `z_sh = ((u30 + 0.5 * v30) / 30.0, (SQRT3_HALF * v30) / 30.0)`.
     * Candidate lattice box: `(a, b) ∈ [-lim, lim]^2` with `lim = int(math.ceil(math.sqrt(n))) + 8`, lattice point `x(a, b) = (a + 0.5 * b, SQRT3_HALF * b)`, `p_x = x(a, b) - z_sh`, uniform `θ_m = 2π m / 360` (`m = 0..359`), score `ρ(p_x) = max_m ⟨p_x, u(θ_m)⟩ / (0.5 + α_3 cos(3 θ_m + φ_3) + α_9 cos(9 θ_m + φ_9))`, deterministic tie-break key `(ρ(p_x), a*a + a*b + b*b, a, b)`.
     * `s6_reuleaux3_a2`: `z_sh = (0.25, SQRT3 / 6.0)`, `α_3 = 0.045, φ_3 = π / 6, α_9 = 0.0, φ_9 = 0.0` (`8|α_3| + 80|α_9| = 0.36 < 0.50`), take lowest `n`, recenter at centroid, radial bow `r ← r (1 - 0.005 (r / r_max)^2)`, Gaussian jitter `σ = 1e-3`.
     * `s7_reuleaux39_a2`: `z_sh = (0.31, 0.19)`, `α_3 = 0.040, φ_3 = 0.0, α_9 = -0.002, φ_9 = 0.0` (`8|α_3| + 80|α_9| = 0.48 < 0.50`), take lowest `n`, recenter at centroid, radial bow `κ = 0.006`, jitter `σ = 1e-3`.
     * `s8_reuleaux3_grid228`: `z_sh = cart(center_uv30(n))`, `α_3 = 0.030, φ_3 = π / 12, α_9 = -0.002, φ_9 = 0.0` (`8|α_3| + 80|α_9| = 0.40 < 0.50`), take lowest `n + 18`, **unconditionally delete 18 points** one-by-one via exact integer convex hull diameter-degree greedy peel (`exact_integer_convex_hull_ccw([2*a+b], [b])`, picking `max` diametral degree breaking ties by `(-a*a - a*b - b*b, -a, -b)`), recenter at centroid, radial bow `κ = 0.005`, jitter `σ = 1e-3`.
   - Assert `norm_mult ≤ 1.25` on every generated seed.
4. **Eligibility Separation & Winner Persistence:**
   - Log distinct boolean flags `eligible_d1_radius` (`exact_valid and n_active_cables_1e7_final >= 2 and final_r <= 1e-9`) and `eligible_d0_stopcode` (`exact_valid and n_active_cables_1e7_final >= 2 and stop_reason in ("r_conv_tol", "pred_tol")`), with `is_eligible = eligible_d1_radius if D == "D1_c22_damped" else eligible_d0_stopcode`.
   - If zero eligible runs exist for some `n`, persist `winner_eligible = False` and `coords_key = None` (and trigger `Gate 25B` Branch 1 `UNRESOLVED` for `n ∈ {697, 1573}`); otherwise select the deterministic winner by maximizing `(c40_lo_frac, c40_hi_frac, run_id)` and persist its exact `Q = 2^{40}` winning coordinates for each `n ∈ {697, 1165, 1395, 1573}`.
5. **Sub-arm 25B-3 (Exact Closed-Form Normal-Arc Support Fourier Spectrum — Diagnoses Inversion Asymmetry, NOT Mirror Chirality):**
   - On the `9` explicitly named persisted baselines (`217_c0`, `506_c22win`, `506_freshwin`, `697_c22win`, `1261_uncon_win`, `1483_d6_c22win`, `1483_uncon_c24win` = `24A_bkl_1483_d6_c22win_ctrl_nokick`, `1483_pair_c24win` = `24B_pair_warm_1e3_uncon`, `1573_c24win` = `24C_winner_n1573_q40`) plus the Cycle 25 eligible `697` and `1573` winners:
   - Normalize coordinates by `1 / √s` and shift by Steiner centroid `c_S = (2 * Re(h_hat(1)), -2 * Im(h_hat(1)))`? Even simpler and translation-invariant: exclude mode `k = 1` (pure translation) and analyze **nontranslation modes `k ∈ {2, ..., 12}`**!
   - Compute exact closed-form normal-arc Fourier coefficients `h_hat(k) = (1 / (2π)) ∫_0^{2π} h_P(θ) e^{-i k θ} dθ` by summing over the `m` outward-normal arcs `[a_j, b_j]` of `exact_integer_convex_hull_ccw` with vertex `(x_j, y_j)`:
     `contrib(j, k) = ((x_j - i y_j) * J(1 - k, a_j, b_j) + (x_j + i y_j) * J(-1 - k, a_j, b_j)) / (4π)` where `J(0, a, b) = b - a` and `J(m, a, b) = (exp(i m b) - exp(i m a)) / (i m)`.
   - Define `odd_power_3_11 = sum(|h_hat(k)|^2 for k in (3, 5, 7, 9, 11))`, `even_power_2_12 = sum(|h_hat(k)|^2 for k in (2, 4, 6, 8, 10, 12))`, `total_nontrans_power = odd_power_3_11 + even_power_2_12`, and `odd_fraction = odd_power_3_11 / total_nontrans_power` if `total_nontrans_power > 1e-30` else `None`.

### 2.3 Arm 25C — Exact Big-Int `IsPocketSwitchFamily` & Hull-Stabilizer Quotient Verification (`B5`, `B6` Resolved)
- Targets: `{217_c0, 506_freshwin, 697_c22win}` using Stage-2 `Q = 10^{85}` coordinates `certs_25a[cid]`.
- Exact candidate selection & integer step (`B5`):
  - Take certified Step-7 witnesses with `rho_lo_frac >= Fraction(1, 10**4)` that lie strictly inside `hull_ccw` (`det2 > 0` for all hull edges).
  - Sort descending by `(rho_lo_frac, -vertex)`, greedily select `P_indep` with pairwise normalized distance `≥ 2.2` checked strictly via exact integer inequality **`25 * ((xs[i] - xs[j])^2 + (ys[i] - ys[j])^2) >= 121 * s_0`**.
  - Define frozen shell `B = V \ P_indep` and extreme hull `E = hull_ccw`.
  - For each `p_i ∈ P_indep` with Step-7 dyadic certificate `(ux, uy, k_cert)` (`T = k_cert / 2^40`), compute the conservative direct integer step `step_i = (k_cert * tau_num_i) // (100 * (1 << 40))` (`tau_num_i = 30 + 2 * (i % 8)`), giving `(dx_i, dy_i) = (step_i * ux, step_i * uy)` strictly inside the certified ray segment `0 ≤ t ≤ T`. If `step_i == 0` (e.g. an unnormalized `Q = 10^{85}`-scale `antipodal_pi_perp` ray with `T < 1`), compute the rounded integer displacement `dx_i = int((Fraction(k_cert * tau_num_i, 100 * (1 << 40)) * ux))`, `dy_i = int((Fraction(k_cert * tau_num_i, 100 * (1 << 40)) * uy))`, accepting `(dx_i, dy_i)` ONLY if `(dx_i, dy_i) != (0, 0)` AND `p_i^{(1)} = (xs[p_i] + dx_i, ys[p_i] + dy_i)` independently passes ALL exact big-int separation and hull clauses (else drop `p_i` from `P_indep` and log `dropped_zero_step`). Require `p_i^{(1)} != p_i^{(0)}` (two strictly distinct integer points per singleton pocket `O_i = {p_i^{(0)}, p_i^{(1)}}`!).
- Exact verification of ALL 6 `IsPocketSwitchFamily` clauses (`Erdos103/PocketSwitchMultiplicity.lean:54`) + exact `s_B == s_0`, `b_B == b_0` + exact hull stabilizer `|Aut_int(E)|` (`B6`):
  1. `E ⊆ B` (`extreme_in_B`);
  2. `∀ x ∈ B, x ∈ conv(E)` (`det2 >= 0` on every hull edge, `B_in_conv_E`);
  3. `∀ u < v ∈ B, d2(u, v) >= s_0`, AND independently check `s_B == s_0` and `b_B == b_0` (`B_sep_and_extrema_exact`);
  4. `|B| + |P_indep| == n` (`card_eq_n`);
  5. For every pocket `i` and both options `o ∈ {p_i^{(0)}, p_i^{(1)}}`: `o ∈ conv(E)` (`det2 > 0` strict interior), `o ∉ B`, and `∀ b ∈ B, s_0 <= d2(o, b) <= b_0` (`pocket_options_valid`);
  6. For every pair of distinct pockets `i < j` and ALL 4 cross-choice pairs `(o_i, o_j) ∈ O_i × O_j`: `s_0 <= d2(o_i, o_j) <= b_0` (`all_cross_pocket_pairs_valid`).
  - **Exact Hull-Isometry Stabilizer `|Aut_int(E)| ≤ 2 |E|` (`B6` Fix):** Compute the exact Euclidean isometry group order of the extreme hull `E` (`|Aut_int(E)|`) by enumerating all `2 |E|` cyclic rotations and reflections `π` of `hull_ccw` and testing exact integer all-pairs squared distance preservation `∀ 0 ≤ a < b < |E|, d2(E[π(a)], E[π(b)]) == d2(E[a], E[b])` (necessary and sufficient for a unique global planar isometry on noncollinear `E`, zero floats or division!). By `PocketSwitchMultiplicity.prod_card_le_two_mul_extremePts_mul_h_of_pocketSwitchFamily` (and `isometry` fixing `E`!), the certified lower bound on pairwise **non-congruent** equal-`(s_0, b_0)` configurations is **`ceil(2^k / |Aut_int(E)|)`** (never dividing by `|Aut(B)|`!).
  - **Brute-Force Sub-Family Enumeration (`2^{min(k, 5)} ≤ 32`):** Explicitly build all `2^{min(k, 5)}` full `n`-point configurations on the top `min(k, 5)` pockets, independently verifying `s_new == s_0`, `b_new == b_0`, `det2 >= 0` on all hull edges, and recording `n_unique_d2_hashes` (`d2_multiset_sha256` directly certifies `>= n_unique_d2_hashes` pairwise non-congruent configurations without assuming equality with `ceil(2^m / |Aut_int(E)|)`!).
  - Tag strictly as `[V]` exact near-minimiser realizations of `IsPocketSwitchFamily` (zero global-minimality claim).

---

## 3. Smoke-Test Invariants (`--smoke-test`)
Hard-disables `open_tracked` (`0` file reads, `0` file writes), strictly on synthetic `n ∈ {4, 7, 91, 151}` (`n ∉ N_CONFIRM`, `n ∉ TARGET_NS`):
1. `_probe_highs_crossover_off()` 5-var interior-face LP (`RuntimeError` on failure) + unit-normalized `_iterative_eplus_strip_norm` `presolve=False` cascade + non-collapsed telemetry check.
2. `F4` + `B3` regression tests: (a) synthetic interior regular-hexagon `deg = 6` vertex with 2 stressed collinear struts and 4 unstressed active struts MUST return `n_open_sides == 0`; (b) Codex's exact `t_0 = 1/500` defining-pair violation fixture `(±(1-t_0^2)/(1+t_0^2), 2 t_0/(1+t_0^2))` + `(0, -1)` MUST reject the upward move; (c) synthetic genuine open `D_2` arch returns `n_open_sides >= 1`.
3. End-to-end `certify_stage2_c25` on `n = 91` (`Branch Ib` full core), `n = 151` (`Branch Ib` peeled `D_2` core), unbowed `$D_6$` `n = 91` (`Branch Ia`), and `Q = 10^{85}` re-entry compatibility.
4. All 3 strictly convex constant-width seeds `s6, s7, s8` on `n = 151` (`8|α_3| + 80|α_9| < 0.5`, `len == 151`, `norm_mult <= 1.25`), 4-cell `(G0/G1 × D0/D1)` smoke on `n = 91` (bit-exact `init_array_sha256` across all 4 cells, `D1` `pred_tol` never stops with `final_r > 1e-9`, `lp_fail_collapse` at `final_r < 1e-9` retained eligible), and exact arc-Fourier test (`k = 2..12`) on regular hexagon (`odd_power_3_11 < 1e-28`) vs equilateral triangle (`0.945 < odd_fraction < 0.951`, matching exact `101202101 / 106750645 ≈ 0.9480233`!).
5. Synthetic 3-pocket `IsPocketSwitchFamily` (`n = 91` with 3 interior rattlers -> all 6 clauses + `|Aut_int(E)|` + `2^3 = 8` brute-force configurations at exact `(s_0, b_0)`), plus planted exhaustive unit tests for all 4 gates (`Gate 25A-Diag`, `Gate 25A-Buckle`, `Gate 25B`, `Gate 25C`).

---

## 4. Pre-Registered Mutually Exclusive `Fraction` Decision Gates (`First Match Wins`, `B1`–`B6` Resolved)

1. **`Gate 25A-Diag`** (`B_collapse = {"506_c22win", "506_freshwin", "697_c22win", "1261_uncon_win", "1483_d6_c22win"}`):
   1. `UNRESOLVED_25A_Diag_MissingOrOracleInvalid [E]`: Any of `7` `CERT_BASELINES_25A` missing, `!oracle85_ok`, or missing any of `(probe_legacy_pre, probe_norm_pre, probe_norm_post, peel_post)`.
   2. `RESOLVED_CompoundPostGNAndNormRecovery_H25_S1_S2 [V/E-hp]`: (1) fails, `506_freshwin` passes `probe_norm_pre["ok"]`, AND `>= 3/5` of `B_collapse` have `probe_norm_post["attempted"] and probe_norm_post["ok"]` AND achieve `step6_status == "certified"` (`Branch Ib`).
   3. `RETAINED_UnverifiedAfterCleanStrip_NoSolverLPFailure [V/E]`: (1)–(2) fail, the set `F_uncert = {b ∈ B_collapse : step6_status != "certified"}` is **nonempty**, `any_norm_lp_failure == False` across ALL `5` baselines in `B_collapse`, AND every `b ∈ F_uncert` has `probe_norm_post["attempted"] == True` AND either failed via heuristic peel collapse (`peel_post["attempted"] and peel_post["reason"] in ("peel_collapsed", "eplus_failed_eplus_empty")`) OR had an observed rank comparison on the exact ranked matrix (`modp_rank_cand is not None and modp_rank_nv_cand is not None and modp_rank_cand < 2 * modp_rank_nv_cand - 3`; noting mod-`p` rank is a lower bound, not a real-rank upper bound!).
   4. `MIXED_25A_Diag_PartialRecoveryOrResidualFailure [V/E]`: Exact complement of (1)–(3).

2. **`Gate 25A-Buckle`** (`T_25A`, `ε = Fraction(1, 10**5)` unchanged from C24):
   1. `UNRESOLVED_25A_Buckle_MissingRunOracleOrStraddle [E]`: Any of `20` required slots missing or unknown `dispatch_status`, any dispatched slot `!exact_valid`, any `ctrl_nokick` missing from `U_25A`, any `t ∈ T_25A` with `open_counts[t] is None` or `skipped_classifier_unavailable`, any `T_25A ∪ U_25A` failing `oracle85_ok`, or any kicked upgrade straddling `base + ε` or `ctrl + ε`.
   2. `ZERO_QUALIFYING_GEOM_OPEN_CANDIDATES [V/E]`: (1) fails, AND all `4` targets in `T_25A` have `n_geom_open == 0` under `classify_geom_open_buckling` (does NOT claim global caging!).
   3. `BUCKLING_IMPROVES_FullRigidCore [V/E-hp]`: (1)–(2) fail, AND some kicked `u ∈ U_25A` satisfies `c85_lo(u) >= base_hi + ε`, `c85_lo(u) >= ctrl_hi + ε`, `rigid_cert_ok(u)`, and `core_kind == "first_order_rigid_full_Vstress"` (`n_d2_peeled == 0`, `n_outside_core == 0`).
   4. `BUCKLING_IMPROVES_PorousWithMobile [V/E]`: (1)–(3) fail, AND some kicked `u ∈ U_25A` satisfies `c85_lo(u) >= base_hi + ε`, `c85_lo(u) >= ctrl_hi + ε`, `n_outside_core >= 1`, and `n_certified_mobile >= 1`.
   5. `NO_QUALIFYING_STRUCTURAL_BUCKLING_GAIN [V/E]`: Exact complement of (1)–(4) (explicitly listing any kicked run that beat `base + ε` and `ctrl + ε` numerically without meeting Branch 3 or Branch 4 structural predicates!).

3. **`Gate 25B`** (thresholds `295/1000`, `230/1000`, `250/1000` identical to C24):
   1. `UNRESOLVED_25B_MissingRunOrIntervalStraddle [E]`: Any of `56` runs missing, zero eligible runs on `697` or `1573`, or max eligible `697` straddles `295/1000`, or (when `c697_lo >= 295/1000`) max eligible `1573` straddles `230/1000` or `250/1000`.
   2. `INCONCLUSIVE_25B_Control697Below0295 [E]`: (1) fails, and `c697_hi < Fraction(295, 1000)`.
   3. `CLIFF_CLOSED_1573_Above0250 [V/E]`: (1)–(2) fail (`c697_lo >= 295/1000`), and `c1573_lo >= Fraction(250, 1000)`.
   4. `CLIFF_NARROWED_1573_0230_to_0250 [V/E]`: (1)–(3) fail (`c697_lo >= 295/1000`), `c1573_lo >= Fraction(230, 1000)`, and `c1573_hi < Fraction(250, 1000)`.
   5. `PERSISTENT_CLIFF_1573_Below0230_CalibratedControlPassed [V/E]`: Exact complement of (1)–(4).

4. **`Gate 25C`** (`{217_c0, 506_freshwin, 697_c22win}`):
   1. `UNRESOLVED_25C_MissingCert [E]`: Any of the `3` targets missing or `!oracle85_ok`.
   2. `VERIFIED_ExponentialPocketSwitchFamily_MultiTarget [V]`: (1) fails, AND on `>= 2` targets (including `506_freshwin`), all `6` exact big-int `IsPocketSwitchFamily` clauses + `s_B == s_0` + `b_B == b_0` hold with `k_indep >= 3` AND exact hull-stabilizer quotient **`ceil(2**k_indep / aut_order_E) >= 8`** (`aut_order_E = |Aut_int(E)| <= 2 |E|`), AND all `2**min(k_indep, 5)` explicitly enumerated brute-force configurations pass `(s_new == s_0 and b_new == b_0 and det2_ok)` (recording `n_unique_d2_hashes` separately as a direct lower bound!).
   3. `VERIFIED_SinglePocketSwitch_Ge2 [V]`: (1)–(2) fail, AND on `>= 1` target, all `6` exact big-int `IsPocketSwitchFamily` clauses + `s_B == s_0` + `b_B == b_0` hold with `k_indep >= 1` AND `max(ceil(2**k_indep / aut_order_E), n_unique_d2_hashes) >= 2`.
   4. `NO_MULTI_POCKET_SWITCH_VERIFIED [V/E]`: Exact complement of (1)–(3) (explicitly distinguishing `no_probe_set`, `no_feasible_step`, and `quotient_lt_2`, never claiming global falsification of all frozen-core switches!).
