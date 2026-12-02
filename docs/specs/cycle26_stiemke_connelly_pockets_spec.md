# Cycle 26 Track 2 Pre-Registration Specification (`cycle26-stiemke-connelly-pockets-v2`)

**Script:** `experiments/audit_c26_stiemke_connelly_pockets.py` (100% self-contained; zero imports from prior audit scripts)  
**Outputs (strictly 2 files):**
- `experiments/results/cycle26_stiemke_connelly_pockets.json`
- `experiments/results/cycle26_stiemke_connelly_pockets_coords.json.gz`

---

## 1. Execution Hygiene, Zero-Warning HiGHS Policy, & Holdout Firewall

1. **Thread Pinning & Zero-Warning Enforcement (`S2-Catch-1`):**
   - Pin all 5 thread variables (`OMP_NUM_THREADS`, `OPENBLAS_NUM_THREADS`, `MKL_NUM_THREADS`, `VECLIB_MAXIMUM_THREADS`, `NUMEXPR_NUM_THREADS`) to `"1"` before importing `numpy`/`scipy`.
   - Enforce **`warnings.simplefilter("error")`** globally across both `--smoke-test` and sealed execution.
   - **NEVER** pass `"threads": 1` in SciPy `linprog(..., options=...)`.
   - Pass `"run_crossover": "off"` **solely** when `method == "highs-ipm"`, wrapped in an exact single-message regex `warnings.catch_warnings()` filter ignoring ONLY `^Unrecognized options detected: \{'run_crossover': 'off'\}\.` of category `scipy.optimize.OptimizeWarning`. Any other warning raises a fatal error; record `meta.unexpected_warnings_captured == 0`.
2. **Holdout Firewall (`confirm_peeks = 1` Preserved):**
   - `N_CONFIRM = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` forbidden in every entry point (`assert_not_n_confirm`).
   - Pre-open allowlist `PINNED_ALLOWLIST` strictly pinned by SHA-256 (symlink-checked, smoke-disabled; `experiments/results/cycle19_witnesses_and_coords.json.gz` never opened, read, or stat-probed):
     - `experiments/results/cycle20_u8_highprec_coords.json.gz`: `daceac01b344cfe6a4160d858f650ad5365ac9640eb47b276966fd96cc29b080`
     - `experiments/results/cycle22_vacancy_d6_cliff_coords.json.gz`: `e2454a5848459bb209c62506f708ac0aeff7a850cd23ccf084e56066569b559d`
     - `experiments/results/cycle23_converged_kkt_arch_coords.json.gz`: `8a87f9f22a5a82e6d246ad7069d05a7f83ae40111bfafc75ddfe321025c7ccfb`
     - `experiments/results/cycle23_converged_kkt_arch.json`: `b9f1fc63f58a0728ac7011ae0d7cbc8d94f427af8fffc0ad28b3367b2529644b`
     - `experiments/results/cycle24_stiemke_buckle_cap_coords.json.gz`: `7e80c9a7d37c0e5ef73a4e81f52959a4bfb7a23394202a78c77955984f5a7a37`
     - `experiments/results/cycle25_postgn_chiral_pockets_coords.json.gz`: `e923eb8847a65e7c001cbd44acbf4e0ab15e96ff69f763142115c9eebc92993b`
     - `experiments/results/cycle25_postgn_chiral_pockets.json`: `5456a8a657bab93fdc397fe480cbeb2c64739bb753dab80a100acb1a1d94e079`
3. **Exact Oracle, Directed Intervals, & Inherited Gate Policies:**
   - Exact big-int all-pairs squared distance extrema `(s, b)` + directed `mpmath.iv` (`dps >= 120`) `Fraction` interval enclosures `(c_lo_frac, c_hi_frac)`, `(D_lo_frac, D_hi_frac)` and exact `Q = 10^{85}` / `Q = 2^{40}` persistence.
   - Inherited `oracle85_ok` predicate (applied to Arms 26A & 26B; Arm 26C is `Q = 2^{40}`-only with zero Step-7 dependency): `oracle85_valid and oracle_q85.exact_valid and ((n_outside_core == 0 and step7_status == "skipped_empty_R") or (n_outside_core > 0 and step7_status == "ok"))`.
   - JSON serialized strictly with `allow_nan=False`.

---

## 2. Three Experimental Arms

### 2.1 Arm 26A — Compound Catch-22-Free Multi-Scale Post-GN Stiemke Core & Exploratory Prestress Audit (`9` Targets)

**Target Roster (`T_26A`, `9` pinned targets):**
1. `217_c0` (`n = 217`, `cycle20` `C15_n217_a2_reul3_1`)
2. `506_c22win` (`n = 506`, `cycle23` `arm2a_n506_c22win_q40`)
3. `506_freshwin` (`n = 506`, `cycle23` `arm2b_n506_fresh_winner_q40`)
4. `697_c22win` (`n = 697`, `cycle23` `arm2a_n697_c22win_q40`)
5. `c25_winner_697` (`n = 697`, `cycle25` `25B_winner_n697_q40`)
6. `1261_uncon_win` (`n = 1261`, `cycle23` `2C-B1-uncon_n1261_winner_q40`)
7. `1483_d6_c22win` (`n = 1483`, `cycle22` `armB1_n1483_d6_winner`)
8. `1483_uncon_c24win` (`n = 1483`, `cycle24` `24A_bkl_1483_d6_c22win_ctrl_nokick`)
9. `c25_winner_1573` (`n = 1573`, `cycle25` `25B_winner_n1573_q40`)

**Pipeline per Target (`certify_stage2_c26` — explicitly compound; no single-factor causal attribution claimed):**
1. **Multi-Scale `res2` Support Union (`S_ms`) on `pool(1e-6)`:**
   - Build `pool(1e-6)` (`d_s <= 1 + 1e-6`, `d_c >= D - 1e-6`, zero `2e-7` truncation).
   - **Step 1a (`res1`, `highs-ds`, `primal_feasibility_tolerance = 1e-9`):** Solve `min sum_i (r_ix^+ + r_ix^- + r_iy^+ + r_iy^-)` s.t. `M w - r^+ + r^- = 0`, `w >= 0`, `r^+, r^- >= 0`, `sum_{c ∈ C} w_c = 2` → `t_sum`. If `res1` fails, fall cleanly to Branch Ia (`branch_ia_reason = "step1_res1_failed"`).
   - **Step 1b (Multi-scale `res2`, `4` `highs-ipm` solves with `run_crossover="off"`, `ipm_optimality_tolerance = 1e-12`, `primal_feasibility_tolerance = 1e-9`, `dual_feasibility_tolerance = 1e-9`):**
     * `3` capped solves (`u_cap ∈ {1e-2, 1e-5, 1e-8}`): `max sum_e u_e` s.t. `0 <= u_e <= u_cap`, `u_e - w_e <= 0`, `M w - r^+ + r^- = 0`, `sum (r^+ + r^-) <= max(5 * t_sum, 1e-9)`, `w >= 0`, `r^+, r^- >= 0`, `sum_c w_c = 2`.
     * `1` analytic-center solve: `min 0` under the identical equilibrium & slack constraints.
   - Define `w_ms(e) = max_{successful solves} w_e` and `S_ms = {e ∈ pool(1e-6) : w_ms(e) >= 1e-9}` (`V_ms` = incident vertices; if no solve succeeds or `S_ms` has `0` struts or `0` cables or `< 3` vertices, fall to Branch Ia `branch_ia_reason = "step1_ms_empty"`). Record `laman_surplus_pre_gn = len(S_ms) - (2 * len(V_ms) - 3)`.
2. **100-Digit Chord-GN BEFORE Strict `E^+` Stripping:**
   - Run 100-digit `_chord_gn_polish_100d` on `(V_ms, S_ms)` (`max_steps = 18`, 1 Jacobian refresh at iter `6`, up to `max_drops = 45` outlier drops with `|F_e| > 1e-50`, deterministic drop priority key `(w_ms(e), -|F_e|, kind, i, j)` with `kind ∈ {"s", "c"}` and `i < j`) until `max_res < 1e-70` → `(P_gn_mp, P_gn_f64, D_gn_f64, V_gn, S_gn, C_gn)`. If `gn` fails to converge, fall to Branch Ia (`branch_ia_reason = "gn_pre_strip_failed"`).
3. **Exploratory Float64 IPM Stiemke Candidate Extraction & Stall-Free Confirm Loop (`z_drop = z_confirm_tol = 1e-7`):**
   - On polished `(P_gn_f64, V_gn, S_gn, C_gn)` (explicitly tagged `[E]` candidate extraction — NOT an exact certificate of `E_+ = ∅` until certified in Step 5!):
     * Run `1`-solve `highs-ipm` (`presolve=False`, `run_crossover="off"`, `ipm_optimality_tolerance = 1e-12`, `primal_feasibility_tolerance = 1e-9`): first attempt exact `M_gn w = 0, w >= 0, sum_c w_c = 2`; if infeasible, compute `t_sum_gn` via `res1` on `M_gn` and solve with `|M_gn w|_1 <= max(5 * t_sum_gn, 1e-12)` (`ipm_mode = "exact"` vs `"slack"` vs `"failed"`). Extract `S_ipm = {e : w_e >= 1e-9}`.
     * Run stall-free unit-normalized primal confirm loop (`max_passes = 80`, `z_drop = 1e-7`, `z_confirm_tol = 1e-7` — strictly `100 ×` above `primal_feasibility_tolerance = 1e-9`): in each pass solve `max sum_e z_e` (`v ∈ [-1,1]^{2|V|}`, `0 <= z_e <= 1`, `A_S v - z_S >= 0`, `-A_C v - z_C >= 0`, `highs-ds` with `presolve=True` → `presolve=False` → `highs-ipm` cascade). If `max_z <= 1e-7`, terminate with `confirm_status = "ok_below_1e7"` (persisting exact `max_z_final`); else drop all edges with `z_e > 1e-7` and repeat. If empty or `80`-pass cap reached with `max_z > 1e-7`, fall cleanly to Branch Ia (`confirm_status = "failed_eplus_empty"` / `"failed_eplus_cap"` / `"failed_eplus_lp"`).
4. **Two-Sided Geometric Bracing Augmentation (With Clean Rollback):**
   - Identify tight struts `E_add = {e ∈ E_act(1e-7) \ S_core : e ⊆ V_core}` connecting vertices already in `V_core`.
   - If `E_add` is nonempty: test 100-digit GN (`max_drops = 15`) on `(V_core, S_core ∪ E_add, C_core)` followed by strict `1`-pass confirm (`z_drop = 1e-7`, `0` drops). If BOTH pass, adopt the augmented `(P_gn_mp, V_core, S_core_aug, C_core)` (`aug_status = "accepted"`, recording `n_aug_added`); otherwise **roll back cleanly** to the pre-augmentation `(P_gn_mp, V_core, S_core, C_core)` and log `aug_status = "rolled_back_<reason>"`.
5. **Exact Uncontracted Branch Ib Certification (`[V/E-hp]`) vs Exploratory Single-Pass Unit-Pair Midpoint Contraction (`[E]`):**
   - **Uncontracted Certification (`(V_core, S_core, C_core)` — the ONLY path counting as `step6_status == "certified"`):**
     * Solve Step-4 uncapped interior self-stress LP (`highs-ipm`, `run_crossover="off"`) + 15-step 120-digit `M_pinv` refinement (mandatory `r_norm2 < 1e-80` guard) → rational `omega_rat > 0`.
     * Run Step-5 120-digit midpoint + chord-perpendicular nudge + joint LP on `R_core = V \ V_core`, quantize to `Q = 10^{85}`, verify exact directed retention `<= 1e-7` and strict `< 10^{-70}` core activity (`(d2 - s85)*10^70 < s85` and `(b85 - d2)*10^70 < s85`), exact `modp_rank_unrounded_m_raw` (`rank_mod_p == 2 |V_core| - 3`), and exact outward `mpmath.iv` Weyl–Farkas (`b ∈ {28, 42}`, `diff_iv ** 2`, `rv ** 2`, `delta_cert > 0`).
     * Passing all of Step 5 yields `step6_status = "certified"` (`labelled_eplus_empty_V = True`, `first_order_rigid_core_algebraic_E_hp = True`). Any failure falls cleanly to Branch Ia (`step6_status = "unverified_arch_or_rank_def"`, quantizing untouched `P0_mp` to `Q = 10^{85}` with retention `<= 1e-7`), recording `branch_ia_reason`, `modp_rank_cand`, and `modp_rank_nv_cand`.
     * Run Step-7 exact `Fraction` `rho_indiv` on `R_core` (Branch Ib) or `branch_ia_mobility_probe_set = sorted(V \ V_core)` (Branch Ia when `V_core` nonempty, else `[]`).
   - **Exploratory Midpoint Contraction Companion (`contracted_core_diag [E]`, strictly separate from Branch Ib certification):**
     * Restricted strictly to **original unit-length strut pairs** (`(p, q_1), (p, q_2) ∈ S_core`, zero chaining of contracted edges): identify `p ∈ V_core` with `deg_{S_core}(p) == 2`, `deg_{C_core}(p) == 0`, `(q_1, q_2) ∉ S_core ∪ C_core`, `q_1, q_2` not already contracted endpoints, and exact midpoint discrepancy `||q_1 + q_2 - 2 p|| <= 1e-12` (on `P_gn_f64`; also logging exact integer midpoint defect `|(xs85[q1]+xs85[q2]-2*xs85[p])|`!). Replace `(q_1, p), (p, q_2)` by virtual length-2 strut `(q_1, q_2)` (unit weight `ω_virt = ω_1`), recording `n_midpoints_contracted`, `max_midpoint_err_f64`, `exact_int_midpoint_ok`, and `modp_rank_contracted_diag` strictly under `[E]` telemetry (never conflated with uncontracted first-order rigidity!).
6. **Exploratory Float64 Reduced Connelly Prestress Quadratic Form & `Tensegrity2` Blocking LP (`prestress_diag [E]`):**
   - Executed whenever `confirm_status == "ok_below_1e7"` and `step6_status != "certified"` (i.e. candidate core has float64 `d_f = nullity_f64 - 3 >= 1`, where `nullity_f64` is the count of singular values of `M_gn` below `1e-9 * s_max` and `omega_ipm` is the normalized Step-3 IPM stress on `(V_core, S_core, C_core)`):
     * Build orthonormal basis `B_perp ∈ ℝ^{2|V_core| × d_f}` of `ker_f64(M_gn^T) ∩ se(2)^⊥` via SVD (`se(2)` basis centered at core centroid `c_core = mean(P_core)`).
     * Assemble stress-Laplacian `Ω_ω` of $Q_\omega(v) = \sum_{c\in C}\frac{\omega_c}{D}\|v_i - v_j\|^2 - \sum_{s\in S}\omega_s\|v_i - v_j\|^2$ (cables `+`, struts `-`).
     * Compute **centered Virial rotational zero-mode residual**: `v_rot(i) = (-(y_i - c_y), x_i - c_x)`, `virial_rot_resid = abs(Q_ω(v_rot)) / max(1.0, sum_i ||v_rot(i)||^2)`. Unified threshold across arm and gate: **`< 1e-9`**!
     * Compute eigenvalues of symmetric `H_ω = B_perp^T Ω_ω B_perp` (`min_eig_Q_ipm`, `n_neg_eigs_Q`, `max_eig_Q_ipm`, strictly tagged `[E]`).
     * If `min_eig_Q_ipm <= 1e-8`: take unit eigenvector `v_min = B_perp u_min` and solve the `Tensegrity2` multi-stress blocking LP:
       `beta_star = max Q_ω(v_min)` s.t. `M_gn ω = 0`, `ω >= 0`, `sum_c ω_c = 2` (fallback slack `<= max(5*t_sum_gn, 1e-12)` if exact infeasible, logging `blocking_lp_status`).
     * If `beta_star is not None and beta_star < -1e-7`: solve the second-order acceleration LP `min delta_2` s.t. `⟨p_i - p_j, a_i - a_j⟩ + ||v_i - v_j||^2 >= 0` (`∀ (i,j) ∈ S_core`), `⟨p_i - p_j, a_i - a_j⟩ + ||v_i - v_j||^2 <= D_gn * delta_2` (`∀ (i,j) ∈ C_core`), `|a_ix|, |a_iy| <= 10.0` (`highs-ds`). If infeasible, record `kick_status = "accel_lp_infeasible"`; if feasible, launch `P_kick = P_gn_f64 + t_kick * v_min + 0.5 * (t_kick^2) * a` (`t_kick = 2e-3`) through `120`-step `G1_pinned3dof + D2_hybrid_v2` SLTP + `60`-step active-set LP polish and record exact `Q = 2^{40}` `(c_lo_str, c_hi_str)` and `kick_status = "ok"` / `"kick_sltp_failed"`.
   - Persist exact `Q = 10^{85}` coordinates for all `9` targets (`26A_base_<cid>`).

---

### 2.2 Arm 26B — Steelmanned Vacancy Expulsion (`H26-C0`), Detached-`371` Test (`H26-C3`), Exact Multi-Size `IsPocketSwitchFamily` (`[V]`), & Exploratory `K_3`-Grain Telemetry (`[E]`)

1. **Deterministic Steelmanned Vacancy-Expulsion Swap (`217_c0` and `506_freshwin`, `H26-C0`):**
   - **Exact Pinned Source Frames:** `25A_base_217_c0` and `25A_base_506_freshwin` from pinned `cycle25_postgn_chiral_pockets_coords.json.gz` (`Q = 10^{85}`).
   - **Matched Strict-Interior Mobility Baseline (Identical Probe Rule):** Compute exact Step-7 `Fraction` `rho_indiv` on **ALL strict-interior sites** (`{v : v ∉ hull_ccw}`) of `25A_base_217_c0` (`n_int_mob_base_217`) and `25A_base_506_freshwin` (`n_int_mob_base_506`).
   - **Explicit Slot Manifest:** Rank strict-interior mobile sites (`rho_lo >= 1e-4`) by `(-rho_lo, v)`: select up to `K_vac = 3` on `217_c0` (`3 × 6 = 18` slots) and up to `K_vac = 4` on `506_freshwin` (`4 × 6 = 24` slots; if fewer than `K_vac` sites exist, explicitly log `"skipped_insufficient_mobile_sites"` for remaining slots).
   - For each selected `v_rat`, compute Voronoi vertices of `P \ {v_rat}` inside `Disk(c_E, D/2 + 0.6)` where `c_E = mean(P[hull_ccw])` (hull centroid), filtered by `d_min >= 0.80` and `d_max <= D + 0.30`, sorted deterministically by `(max(0.0, 1.0 - d_min) + max(0.0, d_max - D), -d_min, x_cav, y_cav)`, greedily picking up to `6` cavities pairwise separated by `>= 0.5` (explicitly logging `"skipped_insufficient_cavities"` if `< 6`).
   - On each dispatched slot: relocate `v_rat ↦ x_cav`, run `120`-step `G1_pinned3dof + D2_hybrid_v2` SLTP + `60`-step monotonic `Q = 2^{40}` active-set LP polish → `(xs40, ys40, oracle_q40)`.
   - **Mandatory Qualifying Follow-Up (Matched Probe Rule):** For EVERY dispatched slot with `c40_hi >= c_base_85_lo - Fraction(1, 10**5)`, compute exact Step-7 `Fraction` `rho_indiv` on **ALL strict-interior sites** (`{v : v ∉ hull_ccw(xs40, ys40)}`) at `Q = 2^{40}`, recording `followup_step7_status`, `n_int_mob_after`, and `mob_reduced = (n_int_mob_after < n_int_mob_base)`! Any missing/failed Step-7 follow-up on a qualifying slot triggers `Gate 26B` Branch 1.
2. **Zero-Parameter Detached-`371` Test (`506_freshwin`, `H26-C3`):**
   - Read exact `(dx_str, dy_str)` for `vertex == 371` from pinned `cycle25_postgn_chiral_pockets.json["arm_25c"]["pockets"]["506_freshwin"]["pockets"]`, apply directly to `25A_base_506_freshwin` (`Q = 10^{85}`), assert exact `(s_new, b_new) == (s_0, b_0)`, normalize to float64, run `150`-step `G1_pinned3dof + D2_hybrid_v2` SLTP + `60`-step monotonic `Q = 2^{40}` active-set LP polish, and log exact `Q = 2^{40}` `(c_lo_str, c_hi_str)` (upgrading to `Q = 10^{85}` if `c40_hi >= c_base_85_lo(506_freshwin) + Fraction(1, 10**5)`).
3. **Exact Multi-Size `IsPocketSwitchFamily` + `hullIsoCard(E)` (`[V]`) & Exploratory `K_3`-Grain Telemetry (`[E]`) (`All 9 Targets`):**
   - On every `t ∈ T_26A` (using its Arm 26A `Q = 10^{85}` coordinates and Step-7 witnesses):
     * Run exact big-int `verify_pocket_switch_family_exact` (all 6 clauses + exact `(s_B, b_B) == (s_0, b_0)` + exact `hullIsoCard(E) = |Aut_int(E)|` + brute-force up to `2^5 = 32` configs; `quotient_lb = None` and `[E]` tag whenever `not all_6_clauses_ok` or early exit).
     * Compute **exploratory `[E]` `K_3`-grain telemetry** inside the verified shell `B` (`V \ P_indep` if `all_6_clauses_ok`, else `V_core` if nonempty, else `V`) at float64 tolerance `|d - 1| <= 1e-5` (explicitly noting `4 det² = 3 d⁴` prohibits exact equilateral triangles in `ℤ²` Cartesian coordinates!): form edge-sharing triangle connected components `K_0, K_1, ...` sorted descending by `|T_1(K_j)|`, check approximate `A_2`-lattice fit (`max_a2_err < 1e-4`), and compute `g_cover_approx` using **exact set-union cardinality** `len(set().union(*(tris_of_grain[j] for j in range(g))))` so `|T_1(K_0)| + |⋃_{j=0}^{g-1} T_1(K_j)| >= 2 * n - 2` (`None` if not reached). Strictly exploratory `[E]` telemetry — NOT part of any `[V]` gate predicate!

---

### 2.3 Arm 26C — Repaired `D2_hybrid_v2` SLTP, Monotonic `Q = 2^{40}` Active-Set LP Polish, & Bowed vs Micro-Odd Factorial (`40` Runs, `Q = 2^{40}`-Only)

1. **Repaired Optimizer (`D2_hybrid_v2` + Monotonic `Q = 2^{40}` Active-Set LP Polish):**
   - **`D2_hybrid_v2`:** `r0 = 0.08`, `r_max = 0.15`, `max_iter = 220`. On each step: solve SLTP LP (`highs-ds`, `presolve=True`; automatic fallback to `presolve=False` if LP fails or returns non-finite/nonpositive `pred_improv`).
     * If both presolve modes fail: if `r > 1e-9`, halve `r *= 0.5` and continue; else stop with `stop_reason = "lp_fail_collapse"`.
     * If `pred_improv <= 1e-15` (nonpositive/tiny): if `r <= 1e-9`, stop with `stop_reason = "pred_tol"`; else halve `r *= 0.5` and continue.
     * If `actual_improv > 1e-15`: accept step; expand `r = min(r_max, 1.5 * r)` when `rho > 0.75`, and **hold `r` unchanged** when `0 < rho <= 0.75` (never shrinking on accepted improving steps!).
     * If `actual_improv <= 1e-15`: reject step and halve `r *= 0.5`. Stop with `stop_reason = "r_conv_tol"` when `r < 1e-10`.
   - **Monotonic `Q = 2^{40}` Active-Set LP Polish:** Evaluate `quantize_and_eval_q40` on `P_pre_polish` → `or40_pre`. Run `60` iterations of tightened active-set LP refinement (`r0 = 1e-3`, `r_max = 2e-3`, active pool `gap <= 5e-3`, `highs-ds` with `presolve=False` fallback, shrinking on rejection) tracking best feasible `P_cand`, evaluate `quantize_and_eval_q40(P_cand)` → `or40_post`, and accept `P_cand` **iff** `or40_post["exact_valid"]` AND `or40_post["c_lo_frac"] >= or40_pre["c_lo_frac"]` (guaranteed exact `Q = 2^{40}` monotonicity!).
   - **Eligibility:** `exact_valid and n_active_cables_1e7_final >= 2 and final_r <= 1e-9`.
2. **Pinned `40`-Run Factorial Manifest (`n ∈ {697, 1165, 1395, 1573}`):**
   - Closed-form diameter estimate for micro-odd scaling: **`D_est(n) := math.sqrt((2.0 * math.sqrt(3.0) / math.pi) * n) - 0.30`**.
   - Generate each `(n, seed_name)` seed ONCE with deterministic seed `deterministic_seed("26C", n, seed_name)`, normalize to `d_min = 1` & zero centroid, record `seed_sha256 = sha256_array(P_seed)`, and pass exact copies so paired `G1_pinned3dof` and `G1_orth_se2` runs share bit-exact identical entry arrays (`init_array_sha256 == seed_sha256`):
     * **`32` `G1_pinned3dof` runs (`4` sizes × `8` seeds):**
       1. `s2_unbowed` (`s2_grid228_peel_1e3`, `κ = 0, β_3 = 0`)
       2. `s5_unbowed` (`s5_armchair_1e3`, `κ = 0, β_3 = 0`)
       3. `s2_bow_004` (`s2_grid228_peel_1e3` + radial bow `κ = 0.004`)
       4. `s2_bow_007` (`s2_grid228_peel_1e3` + radial bow `κ = 0.007`)
       5. `s5_bow_005` (`s5_armchair_1e3` + radial bow `κ = 0.005`)
       6. `s_micro3_h025_bow` (support-function constant-width cut at `grid228_center(n)` with `β_3 = 2 * 0.025 / D_est(n)`, `φ_3 = π / 6`, `18`-point exact hull peel, radial bow `κ = 0.004`, jitter `σ = 1e-3`)
       7. `s_micro3_h050_bow` (support-function constant-width cut at `grid228_center(n)` with `β_3 = 2 * 0.050 / D_est(n)`, `φ_3 = π / 12`, `18`-point exact hull peel, radial bow `κ = 0.004`, jitter `σ = 1e-3`)
       8. `s3_jitter02` (`s3_grid228_w1`, `σ = 0.02` control)
     * **`8` `G1_orth_se2` paired runs (`n ∈ {697, 1573}` × `{s2_unbowed, s2_bow_004, s_micro3_h025_bow, s3_jitter02}`):** exact 3-constraint orthogonal $\mathfrak{se}(2)$ gauge (`∑ dP_x = 0, ∑ dP_y = 0, ∑ (x_i dP_{iy} - y_i dP_{ix}) = 0`) sharing bit-exact `seed_sha256` with the matching `G1_pinned3dof` cell.
   - Compute exact normal-arc Fourier spectrum (`odd_fraction`, `|h_hat(2..6)|`, realized `|h_hat(3)|` before & after SLTP, and Hurwitz–Blaschke partial-sum gap `k = 2..400`) on all `40` optimized hulls, and persist exact `Q = 2^{40}` winning coordinates for each `n ∈ {697, 1165, 1395, 1573}` (`26C_winner_n*_q40`, maximizing `(c_lo_frac, c_hi_frac, run_id)`).

---

## 3. Mandatory `--smoke-test` Suite (`0` Disk I/O, `warnings.simplefilter("error")`, Synthetic `n ∈ {4, 5, 6, 7, 19, 24, 91}`)

1. **`ST-1` (`HiGHS-ZeroWarn`):** 5-variable interior-face LP on `highs-ds` and `highs-ipm` (`run_crossover="off"`) under `warnings.simplefilter("error")`, asserting `0` unexpected warnings, `success == True`, interior solution, and `co_nit == 0` on IPM.
2. **`ST-2` (`HurwitzBlaschke-DirectedTail`):** On pinned unit-circumradius regular 7-gon (`Q = 10^{12}`) and pinned asymmetric 5-gon `[(0,0), (2,0), (3,1), (1,3), (-1,2)]` (`Q = 10^{12}`), computes `S_K = ∑_{k=2}^{K} (k^2 - 1) |h_hat(k)|^2` at `K = 400` and asserts BOTH the monotone lower bound `S_K <= (Perim^2 / (4π) - Area) / (2π) + 1e-12` AND the exact provable tail upper bound `0 <= (Perim^2 / (4π) - Area) / (2π) - S_K <= Perim^2 / (4 π^2 K)`, plus Fejér–Barbier `2 |h_hat(2k)| <= D - Perim/π` for `k = 1..10`.
3. **`ST-3` (`Stiemke-NoCatch22` & `Weyl-Farkas`):** On pinned unit square + `2` redundant interior diagonals/edges and exact 3-by-4 rectangle, verifies 1-solve IPM + `z_drop = 1e-7` confirm strips `E_+` cleanly (`max_z <= 1e-9`, `rank == 2|V| - 3`) and Weyl–Farkas passes with `** 2`.
4. **`ST-4` (`MidpointContraction` & `Connelly-VirialRot`):** On pinned 5-site unbraced `180°` midpoint `[(0,0), (-1,0), (1,0), (0,2), (0,-2)]` vs pinned 6-site braced diamond midpoint (with perpendicular cables/struts), verifies `nullity_uncontracted == 4`, `nullity_contracted == 3`, `E_+ == ∅` on both, centered Virial rotation `|Q_ω(v_rot)| / max(1, ||v_rot||^2) < 1e-12`, and `min_eig_Q_ipm < 0` on the unbraced strut midpoint vs `> 0` on a taut-cable midpoint!
5. **`ST-5` (`GrainCover-Approx` & `Arm26B-Clauses`):** Verifies `g_cover_approx == 1` on a 19-point `A_2` hex disk, `g_cover_approx == 2` on two `15°`-rotated 12-triangle `A_2` patches (using exact set-union cardinality), and `clauses_failed` / `quotient_lb is None` / `[E]` tag on the pinned 7-site square-shell counterexample.
6. **`ST-6` (`D2_hybrid_v2` & `G1_orth_se2`):** Runs both gauges on a shared `n = 91` seed, verifying bit-exact `init_array_sha256`, exact `Q = 2^{40}` monotonic polish (`c40_post_lo >= c40_pre_lo`), and zero warnings.
7. **`ST-7` (`Gate-Partition`):** Exhaustive planted exact `Fraction` unit tests covering every branch (including Branch 1 missing/Step-7/Virial/subgroup-empty/straddle cases) of all 3 gates.

---

## 4. Pre-Registered Mutually Exclusive Exact `Fraction` Decision Gates (`First Match Wins`)

1. **`Gate 26A-Core`** (`T_26A`, `9` targets):
   - **Branch 1 (`UNRESOLVED_26A_MissingOracleOrVirial [E]`):** Any of the `9` targets missing or fails inherited `oracle85_ok`, OR any target with `confirm_status == "ok_below_1e7"` and `step6_status != "certified"` (rank-deficient candidate) has missing `virial_rot_resid` or `virial_rot_resid >= 1e-9`.
   - Let $N_{\mathrm{f1}}$ be the count of targets achieving exact **uncontracted** first-order Weyl–Farkas certification (`step6_status == "certified"`, `delta_cert > 0`, `modp_rank == 2 |V_core| - 3`), and $N_{\mathrm{f2}}$ be the count of remaining targets achieving `gn_max_res < 1e-70`, `confirm_status == "ok_below_1e7"`, AND exploratory float64 `min_eig_Q_ipm > Fraction(1, 10**8)` (`[E]`).
   - **Branch 2 (`RECOVERED_FIRST_ORDER_CORES_COMPOUND_PIPELINE [V/E-hp]`):** (1) fails, and $N_{\mathrm{f1}} \ge 5$ (confirms compound Arm 26A pipeline recovers exact uncontracted first-order rigid cores on `>= 5/9` targets; does not attribute recovery to a single component).
   - **Branch 3 (`EXPLORATORY_SECOND_ORDER_PRESTRESS_DOMINANT [E]`):** (1)–(2) fail, and $N_{\mathrm{f1}} + N_{\mathrm{f2}} \ge 5$ (exploratory float64 support for `H26-A5` second-order prestress stability; explicitly tagged `[E]`).
   - **Branch 4 (`MIXED_OR_RESIDUAL_INSTABILITY [V/E]`):** Exact complement of (1)–(3) (reporting `N_f1`, `N_f2`, `contracted_core_diag [E]`, all `beta_star < -1e-7` buckling kick outcomes, and residual failure reasons).

2. **`Gate 26B-PocketsAndQuotient`** (`217_c0` & `506_freshwin` expulsion + detached-`371` + all `9` targets exact `IsPocketSwitchFamily`):
   - **Branch 1 (`UNRESOLVED_26B_MissingOracleFollowupOrStraddle [E]`):** Any of the `9` targets missing `oracle85_ok` or pocket record; any required expulsion slot (`18` on `217_c0`, `24` on `506_freshwin`) missing or unknown status, or dispatched slot `!exact_valid`; detached-`371` run missing or `!exact_valid`; any qualifying expulsion slot (`c40_hi >= c_base_85_lo - Fraction(1, 10**5)`) missing valid Step-7 follow-up (`followup_step7_status != "ok"` when strict-interior set nonempty); or any expulsion slot straddling `c_base_85 - Fraction(1, 10**5)`.
   - **Branch 2 (`EXPULSION_REDUCES_INTERIOR_MOBILITY_BOTH_TARGETS [V/E]`):** (1) fails, AND on **both** `217_c0` and `506_freshwin`, some dispatched expulsion slot satisfies `c40_lo >= c_base_85_hi - Fraction(1, 10**5)` AND `n_int_mob_after < n_int_mob_base` (comparative empirical evidence for `H26-C0`; does not falsify previously certified near-minimiser families).
   - **Branch 3 (`VERIFIED_MULTI_TARGET_ASYMMETRIC_POCKET_FAMILIES [V]`):** (1)–(2) fail, AND at least `3` of the `9` targets satisfy all 6 exact big-int `IsPocketSwitchFamily` clauses + exact `(s_B, b_B) == (s_0, b_0)` with `quotient_lb >= 2` AND exact `hullIsoCard == 1` (pure exact big-int `[V]` predicate, zero dependence on approximate float64 `g_cover_approx`!).
   - **Branch 4 (`RETAINED_PARTIAL_POCKETS_OR_DIAGNOSTIC [V/E]`):** Exact complement of (1)–(3) (reporting detached-`371` outcome `H26-C3`, per-target `k_indep`, `hullIsoCard`, `quotient_lb`, and exploratory `g_cover_approx [E]`).

3. **`Gate 26C-CliffAndMicroOdd`** (`40` Arm 26C runs; `Q = 2^{40}`-only, zero Step-7 dependency):
   - Define `iv_n` = max eligible `Q = 2^{40}` interval across all runs at size `n ∈ {697, 1165, 1395, 1573}`; `iv_micro(n)` = max eligible under `G1_pinned3dof` over `{s_micro3_h025_bow, s_micro3_h050_bow}`; `iv_bow(n)` = max eligible under `G1_pinned3dof` over `{s2_unbowed, s2_bow_004, s2_bow_007, s5_unbowed, s5_bow_005}`; `min_iv_3 = (min_{n∈{1165,1395,1573}} iv_n[0], min_{n∈{1165,1395,1573}} iv_n[1])`.
   - **Branch 1 (`UNRESOLVED_26C_MissingSubgroupOrStraddle [E]`):** Any of the `40` pinned runs missing; zero eligible runs at any `n ∈ {697, 1165, 1395, 1573}` OR empty eligible `iv_micro(n)` or `iv_bow(n)` at any `n ∈ {1165, 1395, 1573}`; `iv_697` straddles `295/1000`; or (when `iv_697[0] >= 295/1000`) `iv_1573` straddles `250/1000`, OR (when `iv_1573[0] >= 250/1000`) any `n ∈ {1165, 1395, 1573}` has `interval_straddles_iv(iv_micro(n), iv_add_const(iv_bow(n), Fraction(2, 1000)))`.
   - **Branch 2 (`INCONCLUSIVE_26C_Control697Below0295 [E]`):** (1) fails, and `iv_697[1] < Fraction(295, 1000)`.
   - Define `micro_beats_bow(n)` iff `iv_micro(n)[0] >= iv_bow(n)[1] + Fraction(2, 1000)`.
   - **Branch 3 (`CLIFF_CLOSED_1573_WITH_MICRO_ODD_GAIN [V/E]`):** (1)–(2) fail, `iv_1573[0] >= Fraction(250, 1000)`, AND `micro_beats_bow(n)` holds on at least `2` of `{1165, 1395, 1573}`.
   - **Branch 4 (`CLIFF_CLOSED_1573_REPAIRED_ROSTER [V/E]`):** (1)–(3) fail, AND `iv_1573[0] >= Fraction(250, 1000)` (explicitly logging winning seed family & gauge on `1573` plus `min_iv_3`).
   - **Branch 5 (`BELOW_0250_ON_1573_IN_C26_ROSTER [V/E]`):** Exact complement of (1)–(4) (recording `iv_1573`, `min_iv_3`, `micro_beats_bow` counts, and `G1_orth_se2` vs `G1_pinned3dof` head-to-head on this roster).
