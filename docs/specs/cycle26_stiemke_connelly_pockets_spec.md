# Cycle 26 Track 2 Pre-Registration Specification (`cycle26-stiemke-connelly-pockets-v1`)

**Script:** `experiments/audit_c26_stiemke_connelly_pockets.py` (100% self-contained; zero imports from prior audit scripts)  
**Outputs (strictly 2 files):**
- `experiments/results/cycle26_stiemke_connelly_pockets.json`
- `experiments/results/cycle26_stiemke_connelly_pockets_coords.json.gz`

---

## 1. Execution Hygiene, Zero-Warning HiGHS Policy, & Holdout Firewall

1. **Thread Pinning & Zero-Warning Enforcement (`S2-Catch-1`):**
   - Pin all 5 thread variables (`OMP_NUM_THREADS`, `OPENBLAS_NUM_THREADS`, `MKL_NUM_THREADS`, `VECLIB_MAXIMUM_THREADS`, `NUMEXPR_NUM_THREADS`) to `"1"` before importing `numpy`/`scipy`.
   - Enforce **`warnings.simplefilter("error")`** globally across both `--smoke-test` and sealed execution.
   - **NEVER** pass `"threads": 1` in SciPy `linprog(..., options=...)` (avoids SciPy 1.18.1 warnings and stateful HiGHS abort).
   - Pass `"run_crossover": "off"` **solely** when `method == "highs-ipm"`, wrapped in an exact single-message regex `warnings.catch_warnings()` filter ignoring ONLY `^Unrecognized options detected: \{'run_crossover': 'off'\}\.` of category `scipy.optimize.OptimizeWarning`. Any other warning of any kind is a hard error; record `meta.unexpected_warnings_captured == 0`.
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
   - Inherited `oracle85_ok` predicate: `oracle85_valid and oracle_q85.exact_valid and ((n_outside_core == 0 and step7_status == "skipped_empty_R") or (n_outside_core > 0 and step7_status == "ok"))`.
   - JSON serialized strictly with `allow_nan=False`.

---

## 2. Three Experimental Arms

### 2.1 Arm 26A — Catch-22-Free Multi-Scale Post-GN Stiemke Core, Virtual Contraction & Connelly Prestress Audit (`9` Targets)

**Target Roster (`T_26A`, `9` pinned targets):**
1. `217_c0` (`n = 217`, `cycle20` `C15_n217_a2_reul3_1`, `c ≈ 0.369196`)
2. `506_c22win` (`n = 506`, `cycle23` `arm2a_n506_c22win_q40`, `c ≈ 0.316918`)
3. `506_freshwin` (`n = 506`, `cycle23` `arm2b_n506_fresh_winner_q40`, `c ≈ 0.319138`)
4. `697_c22win` (`n = 697`, `cycle23` `arm2a_n697_c22win_q40`, `c ≈ 0.302871`)
5. `c25_winner_697` (`n = 697`, `cycle25` `25B_winner_n697_q40`, `c ≈ 0.305901`)
6. `1261_uncon_win` (`n = 1261`, `cycle23` `2C-B1-uncon_n1261_winner_q40`, `c ≈ 0.281193`)
7. `1483_d6_c22win` (`n = 1483`, `cycle22` `armB1_n1483_d6_winner`, `c ≈ 0.315810`)
8. `1483_uncon_c24win` (`n = 1483`, `cycle24` `24A_bkl_1483_d6_c22win_ctrl_nokick`, `c ≈ 0.324972`)
9. `c25_winner_1573` (`n = 1573`, `cycle25` `25B_winner_n1573_q40`, `c ≈ 0.235775`)

**Catch-22-Free Pipeline per Target (`certify_stage2_c26`):**
1. **Multi-Scale `res2` Support Union (`S_ms`) on `pool(1e-6)` (`H26-A3` separation):**
   - On `pool(1e-6)` (`gap <= 1e-6`, zero `2e-7` truncation!), solve `res1` (`min t_sum` s.t. `|M w|_1 <= t_sum, w >= 0, sum_c w_c = 2`, using equality-form `u_e - w_e <= 0` slack), then solve **3 multi-scale capped equilibrium LPs** (`highs-ipm`, `run_crossover="off"`, `u_cap ∈ {1e-2, 1e-5, 1e-8}`, slack `<= max(5 * t_sum, 1e-9)`) plus **1 analytic-center feasibility IPM solve** (`c = 0`, `|M w|_1 <= max(5 * t_sum, 1e-9)`, `sum_c w_c = 2`, `run_crossover="off"`).
   - Take `S_ms` as the **union** of all edges with `w_e >= 1e-9` across all 4 solves (never injecting zero-stress `w = 0` accidental bystanders!). Record `laman_surplus_pre_gn = len(S_ms) - (2 * len(V_ms) - 3)`.
2. **100-Digit Chord-GN BEFORE Strict `E^+` Stripping (`H26-A1` fix):**
   - Run 100-digit `_chord_gn_polish_100d` directly on `(V_ms, S_ms)` (`max_steps = 18`, 1 Jacobian refresh at iter `6`, up to `max_drops = 45` lowest-weight outlier drops with `|F_e| > 1e-50`) until `max_res < 1e-70` (producing `P_gn_mp`, `P_gn_f64`, `D_gn_f64`).
3. **1-Solve Analytic-Center IPM Stiemke Core + Zero-Catch-22 Confirm Loop (`H26-A0`, `H26-A2` fix):**
   - On polished `P_gn_f64` (`max_res < 1e-70` so `t_sum < 1e-14`), run 1-solve `highs-ipm` (`presolve=False`, `run_crossover="off"`, `ipm_optimality_tolerance=1e-12`) solving `min 0` s.t. `M_gn w = 0, w >= 0, sum_c w_c = 2` (falling back to slack `|M_gn w|_1 <= 1e-12` only if strict equality is infeasible), extracting `S_ipm = {e : w_e >= 1e-9}`.
   - Run unit-normalized confirm loop (`max_passes = 80`, `z_drop = 1e-7` — strictly `10^2 ×` above `primal_feasibility_tolerance = 1e-9`, zero Catch-22!) stripping any edge with `z_e > 1e-7`, terminating when `max_z <= 1e-9` (`E_+ = ∅` confirmed).
4. **Two-Sided Geometric Bracing Augmentation (`127`-fix, `H26-A4`) & Virtual Length-2 Midpoint Contraction (`Track 26-1C`):**
   - Add any inactive-in-`S_core` tight strut in `E_act(1e-7)` connecting two vertices of `V_core` (closing one-sided stripping of geometrically caged sites like `506_freshwin` vertex `127`), re-polishing with 100-digit GN (`max_drops = 15`) and confirming `1`-pass zero-drop at `z_drop = 1e-7`.
   - Build BOTH:
     * **Uncontracted core `(V_core, S_core, C_core)`**, and
     * **Virtual-contracted core `(V_virt, S_virt, C_virt)`** obtained by iteratively replacing every degree-2 collinear `180°` strut-only vertex `p ∈ V_core` (`angle(q₁ - p, q₂ - p) >= π - 1e-6`, `(q₁, q₂) ∉ S_core ∪ C_core`) by a virtual length-2 strut `(q₁, q₂)` with unit-normalized weight `ω_virt = ω_1 = ω_2` (`Track 26-1C`).
   - Quantize `P_gn_mp` (after Step-5 rattler nudge on `R_core = V \ V_core`) to `Q = 10^{85}`, verify directed retention `<= 1e-7` and strict `< 10^{-70}` core activity, and run BOTH exact `modp_rank_unrounded_m_raw` (`nullity_uncontracted`, `nullity_contracted`) AND exact outward `mpmath.iv` Weyl–Farkas (`b ∈ {28, 42}`, `diff_iv ** 2`, `rv ** 2`, `delta_cert > 0`) on whichever of uncontracted / virtual-contracted achieves `rank == 2 |V| - 3` (preferring uncontracted if both pass!).
   - Run Step-7 exact `Fraction` `rho_indiv` mobility certification on `R_core` (or `branch_ia_mobility_probe_set = sorted(V \ V_stress_0)` on Branch Ia).
5. **Exact Reduced Connelly Prestress Quadratic Form & `Tensegrity2` Multi-Stress Blocking LP (`S2-Catch-8`, `H26-A5`):**
   - Whenever `E_+ = ∅` is confirmed on `(V_core, S_core, C_core)` and `nullity_uncontracted > 3` (`d_f = nullity_uncontracted - 3 >= 1`):
     * Compute orthonormal basis `B_perp ∈ ℝ^{2|V_core| × d_f}` of `ker(M_gn^T) ∩ se(2)^⊥` via exact SVD on `P_gn_f64`.
     * Assemble the exact stress-Laplacian `Ω_ω` of the reduced Connelly quadratic form (`Tensegrity2.lean` L35):
       $$Q_\omega(v) = \sum_{c=(i,j) \in C_{\mathrm{core}}} \frac{\omega_c}{D}\,\|v_i - v_j\|^2 - \sum_{s=(i,j) \in S_{\mathrm{core}}} \omega_s\,\|v_i - v_j\|^2$$
       (cables POSITIVE stabilizing, struts NEGATIVE destabilizing).
     * Assert Virial rotational zero-mode check `|Q_ω(v_rot)| / max(1, ||v_rot||^2) < 1e-10` (using global rotation `v_rot(p_i) = (-y_i, x_i)`).
     * Compute eigenvalues of symmetric `H_ω = B_perp^T Ω_ω B_perp` (`min_eig_Q_ipm`, `n_neg_eigs_Q`, `max_eig_Q_ipm`).
     * If `min_eig_Q_ipm <= 1e-8`, take unit eigenvector `v_min = B_perp u_min` and solve the exact `Tensegrity2` multi-stress blocking LP:
       $$\beta^*(v_{\min}) := \max\bigl\{ Q_\omega(v_{\min}) \;\big|\; M_{\mathrm{gn}}\omega = 0,\; \omega \ge 0,\; \sum_{c\in C}\omega_c = 2 \bigr\}.$$
       If `beta_star < -1e-7`, run `1` constructive quadratic buckling test kick (`t_kick = 2e-3`, `P_kick = P_gn + t v_min + 0.5 t^2 a`, followed by `120`-step `G1_pinned3dof + D2_hybrid_v2` SLTP) and persist its exact `Q = 2^{40}` outcome!
   - Persist exact `Q = 10^{85}` coordinates for all `9` targets (`26A_base_<cid>`).

---

### 2.2 Arm 26B — Steelmanned Vacancy Expulsion (`H26-C0`), Detached-`371` Test (`H26-C3`), Multi-Size `IsPocketSwitchFamily`, & Polycrystalline `g_cover` Audit

1. **Deterministic Steelmanned Vacancy-Expulsion Swap (`217_c0` and `506_freshwin`, `H26-C0` test):**
   - Select top `K_vac = 4` strict-interior mobile sites (`rho_lo >= 1e-4`, `v ∉ hull_ccw`) ordered by `(-rho_lo, v)` on `217_c0` (`3` interior mobile → all `3`) and `506_freshwin` (top `4`).
   - For each mobile site `v_rat`, compute deterministic candidate boundary cavities from the Voronoi vertices of `P \ {v_rat}` inside `Disk(c_E, D/2 + 0.6)` with `d_min_to_others >= 0.80` and `d_max_to_others <= D + 0.30`, ranked by `(max(0, 1 - d_min) + max(0, d_max - D), -d_min)` — take top `6` distinct cavities (`>= 0.5` apart).
   - Relocate `v_rat ↦ x_cav`, run `120`-step `G1_pinned3dof + D2_hybrid_v2` SLTP + `60`-step active-set LP polish (`18` runs on `217_c0` + `24` runs on `506_freshwin` = `42` fast solves), evaluate exact `Q = 2^{40}` `(c_lo_frac, c_hi_frac)`, AND on any run achieving `c_40_hi >= c_base_85_lo - 1e-5`, run exact Step-7 `rho_indiv` on strict-interior non-core sites to check whether interior mobile count strictly decreased!
2. **Zero-Parameter Detached-`371` Test (`506_freshwin`, `H26-C3`):**
   - Start from the exact Arm 25C switched configuration `p_1(371)` (recomputed identically via `tau_num = 38` on vertex `371` at `Q = 10^{85}` where `(s_new, b_new) == (s_0, b_0)`), run `150`-step `G1_pinned3dof + D2_hybrid_v2` SLTP + `60`-step active-set LP polish, and upgrade to exact `Q = 10^{85}` if `c_40_hi >= c_base_85_lo(506_freshwin) - 1e-5`.
3. **Multi-Size Exact Big-Int `IsPocketSwitchFamily` + `hullIsoCard(E)` + Exact `K_3`-Grain Cover `g_cover` (`All 9 Targets`):**
   - On every `t ∈ T_26A` (using its Arm 26A `Q = 10^{85}` coordinates and Step-7 witnesses):
     * Run exact big-int `verify_pocket_switch_family_exact` (all 6 clauses + exact `(s_B, b_B) == (s_0, b_0)` + exact `|Aut_int(E)| = hullIsoCard(E)` + brute-force up to `2^5 = 32` configs with full distance-multiset hashing, conditioning `quotient_lb` and `[V]` strictly on `all_6_clauses_ok`!).
     * Compute **exact `K_3`-domain grain decomposition** on `B = V_core` (or `V \ P_indep` when `V_core` empty): build the unit-triangle graph at tolerance `|d - 1| <= 1e-6` (`unitTriangles`), partition into edge-sharing connected components `K_0, K_1, ...` sorted descending by `|T_1(K_j)|`, verify each component's exact `A_2`-lattice fit residual (`max_a2_err < 1e-5`, checking `IsTriangularLatticeSubset`), and report:
       - `n_unit_triangles_total`, `n_a2_grains`, `max_k3_tri_ratio = |T_1(K_0)| / n`,
       - `g_cover`: minimum `g >= 1` such that the top `g` `A_2`-valid grains inside `B` satisfy `|T_1(K_0)| + sum_{j=0}^{g-1} |T_1(K_j)| >= 2 * n - 2` (`None` if not reached, directly measuring Track 26-1B's `12 * g`-fold hypothesis across `n = 217..1573`!).

---

### 2.3 Arm 26C — Repaired `D2_hybrid_v2` SLTP, Exact Active-Set LP Polish, & Bowed vs Micro-Odd Factorial (`40` Runs, `< 7 min` on 8 Cores)

1. **Repaired Optimizer (`D2_hybrid_v2` + Active-Set LP Polish, `H26-B3`, `H26-B4`):**
   - **`D2_hybrid_v2`:** `r0 = 0.08`, `r_max = 0.15`; **shrink `r *= 0.5` ONLY on rejected steps** (`actual_gain <= 1e-15`), expand `r = min(r_max, 1.5 * r)` if `rho > 0.75`, hold `r` unchanged if `0 < rho <= 0.75`; automatic `presolve=False` fallback on any HiGHS failure; `pred_tol` stop guarded by `r <= 1e-9`; `max_iter = 220`.
   - **Active-Set LP Polish (replacing `beta = 200` LSE):** `60` iterations of tightened active-set LP steps (`r0 = 1e-3 -> 1e-11`, shrinking on rejection, strictly monotonic best-feasible `P_best` tracking so polish NEVER degrades `c_pre_polish`).
   - **Eligibility:** `exact_valid and n_active_cables_1e7_final >= 2 and final_r <= 1e-9`.
2. **`40`-Run Matched Factorial (`n ∈ {697, 1165, 1395, 1573}`, shared bit-exact `seed_sha256`):**
   - **Main `32` Runs (`4` sizes × `8` deterministic seeds under `G1_pinned3dof` + `D2_hybrid_v2`):**
     1. `s2_unbowed`: Cycle 25 `s2_grid228_peel_1e3` control (`κ = 0, β_3 = 0`)
     2. `s5_unbowed`: Cycle 25 `s5_armchair_1e3` control (`κ = 0, β_3 = 0`)
     3. `s2_bow_004`: `s2_grid228_peel_1e3` + radial bow `κ = 0.004` (`r ← r (1 - κ (r/r_max)^2)`)
     4. `s2_bow_007`: `s2_grid228_peel_1e3` + radial bow `κ = 0.007`
     5. `s5_bow_005`: `s5_armchair_1e3` + radial bow `κ = 0.005`
     6. `s_micro3_h025_bow`: Hurwitz–Blaschke-compliant constant-width support seed centered at `grid228_center(n)` with unit-scale target `|h_hat(3)| = 0.025` (`β_3 = 2 * 0.025 / D_est(n) ≈ 0.0012–0.0018`, `φ_3 = π / 6`, `8 β_3^2 D < 0.0008`), 18-point exact hull peel, radial bow `κ = 0.004`, jitter `σ = 1e-3`
     7. `s_micro3_h050_bow`: Stronger unit-scale micro-odd seed with target `|h_hat(3)| = 0.050` (`β_3 = 2 * 0.050 / D_est(n) ≈ 0.0024–0.0036`, `φ_3 = π / 12`, `8 β_3^2 D < 0.0030`), 18-point exact hull peel, radial bow `κ = 0.004`, jitter `σ = 1e-3`
     8. `s3_jitter02`: high-jitter `σ = 0.02` symmetry-broken control (`s3_grid228_w1`)
   - **Gauge Head-to-Head `8` Runs (`G1_orth_se2` vs `G1_pinned3dof`):**
     * Exact 3-constraint orthogonal $\mathfrak{se}(2)$ gauge (`∑ dP_x = 0`, `∑ dP_y = 0`, `∑ (x_i dP_{iy} - y_i dP_{ix}) = 0`) on `n ∈ {697, 1573}` × `{s2_unbowed, s2_bow_004, s_micro3_h025_bow, s3_jitter02}` (`8` runs) using bit-exact identical entry arrays (`init_array_sha256 == seed_sha256`).
   - **Exact Normal-Arc Fourier & Hurwitz–Blaschke Identity Readout on All `40` Optimized Hulls:** Persist `odd_fraction`, `|h_hat(2..6)|`, and Hurwitz–Blaschke identity residual `|(Perim^2/(4π) - Area) - 2π ∑_{k=2}^{200} (k^2-1) |h_hat(k)|^2|` for every run, and persist exact `Q = 2^{40}` winning coordinates for each `n ∈ {697, 1165, 1395, 1573}` (`26C_winner_n*_q40`, maximizing `(c_lo_frac, c_hi_frac, run_id)`).

---

## 3. Mandatory `--smoke-test` Suite (`0` Disk I/O, `warnings.simplefilter("error")`, Synthetic `n ∈ {4, 5, 7, 19, 24, 91}`)

1. **`ST-1` (`HiGHS-ZeroWarn`):** Runs `highs-ds` and `highs-ipm` (`run_crossover="off"`) under `warnings.simplefilter("error")`, asserting `0` unexpected warnings, `success == True`, and `co_nit == 0` on IPM.
2. **`ST-2` (`HurwitzBlaschke-Exact`):** On an exact regular 7-gon and asymmetric cyclic 5-gon, asserts Hurwitz–Blaschke residual `< 1e-6` (partial sum `k = 2..400`) and Fejér–Barbier `2 |h_hat(2k)| <= D - Perim/π` for `k = 1..10`.
3. **`ST-3` (`Stiemke-NoCatch22` & `Weyl-Farkas`):** On a planted unit square + redundant edges and exact 3-by-4 rectangle, verifies 1-solve IPM + `z_drop = 1e-7` confirm strips `E_+` cleanly (`max_z < 1e-11`, `rank == 2|V| - 3`) and Weyl–Farkas passes with interval squaring `** 2`.
4. **`ST-4` (`MidpointContraction` & `Connelly-VirialRot`):** On a planted tensegrity with an exact `180°` midpoint `q₁ - p - q₂`, verifies `nullity_uncontracted == 4`, `nullity_contracted == 3`, `E_+ == ∅` on both, Virial rotation `|Q_ω(v_rot)| < 1e-12`, and `min_eig_Q_ipm < 0` on the unbraced midpoint vs `> 0` on a taut-cable midpoint!
5. **`ST-5` (`GrainCover-12g` & `Arm26B-Clauses`):** Verifies `g_cover == 1` on a 19-point hex disk, `g_cover == 2` on two rotated `A_2` grains, and `clauses_failed` / `quotient_lb is None` / `[E]` tag on the 7-site square-shell counterexample.
6. **`ST-6` (`D2_hybrid_v2` & `G1_orth_se2`):** Runs both gauges on a shared `n = 91` seed, verifying bit-exact `init_array_sha256`, monotonic active-set polish (`c_post >= c_pre - 1e-12`), and zero warnings.
7. **`ST-7` (`Gate-Partition`):** Exhaustive planted exact `Fraction` unit tests covering every single branch (including Branch 1 unresolved/missing/straddle and Step-7 failure) of all 3 gates.

---

## 4. Pre-Registered Mutually Exclusive Exact `Fraction` Decision Gates (`First Match Wins`)

1. **`Gate 26A-Core`** (`T_26A`, `9` targets):
   - **Branch 1 (`UNRESOLVED_26A_MissingOrOracleInvalid [E]`):** Any of the `9` targets missing or fails inherited `oracle85_ok`, or any confirmed-`E_+ = ∅` rank-deficient target fails the Virial rotational zero-mode check (`>= 1e-9`).
   - Let $N_{\mathrm{f1}}$ be the count of targets achieving exact first-order Weyl–Farkas certification (`step6_status == "certified"`, `delta_cert > 0`, `modp_rank == 2 |V| - 3` on either uncontracted or virtual-length-2-contracted core), and $N_{\mathrm{f2}}$ be the count of remaining targets achieving confirmed `E_+ = ∅`, `gn_max_res < 1e-70`, AND strict second-order Connelly prestress stability (`min_eig_Q_ipm > Fraction(1, 10**8)` on `ker M_gn^T ∩ se(2)^⊥`).
   - **Branch 2 (`PASS_FIRST_ORDER_CORE_RECOVERED [V/E-hp]`):** (1) fails, and $N_{\mathrm{f1}} \ge 5$ (confirms Cycle 25 collapse was LP Catch-22 / bystander / bracing artifacts; large first-order rigid cores exist across `n <= 1573`).
   - **Branch 3 (`PASS_SECOND_ORDER_PRESTRESS_RIGID [V/E]`):** (1)–(2) fail, and $N_{\mathrm{f1}} + N_{\mathrm{f2}} \ge 5$ (confirms `H26-A5`: cores are Maxwell-underconstrained at first order yet stabilized at second order by positive cable prestress).
   - **Branch 4 (`MIXED_OR_RESIDUAL_INSTABILITY [V/E]`):** Exact complement of (1)–(3) (reporting `N_f1`, `N_f2`, every `beta_star < -1e-7` Euler-buckling kick result, and every residual failure reason).

2. **`Gate 26B-PocketsAndQuotient`** (`217_c0`, `506_freshwin` expulsion/detachment + all `9` targets pocket/grain audit):
   - **Branch 1 (`UNRESOLVED_26B_MissingOrOracleInvalid [E]`):** Any of the `9` targets missing `oracle85_ok` or pocket/grain record, or any vacancy-expulsion / detached-`371` run missing or `!exact_valid`, or any expulsion comparison straddles `c_base_85 - Fraction(1, 10**5)`.
   - **Branch 2 (`KILL_INTERIOR_POCKETS_BY_EXPULSION [V/E]`):** (1) fails, AND on **both** `217_c0` and `506_freshwin`, some vacancy-expulsion relocation achieves `c_40_lo >= c_base_85_hi - Fraction(1, 10**5)` while strictly reducing certified interior mobile count (supporting `H26-C0`).
   - **Branch 3 (`PASS_MULTI_TARGET_BOUNDED_QUOTIENT [V]`):** (1)–(2) fail, AND at least `3` of the `9` targets pass all 6 exact big-int `IsPocketSwitchFamily` clauses + exact `(s_B, b_B) == (s_0, b_0)` with `quotient_lb >= 2` AND (`hullIsoCard == 1` OR (`g_cover is not None and g_cover <= 4`)).
   - **Branch 4 (`RETAINED_PARTIAL_POCKETS_OR_UNCOVERED [V/E]`):** Exact complement of (1)–(3) (explicitly reporting detached-`371` outcome `H26-C3`, per-target `k_indep`, `hullIsoCard`, `g_cover`, and `max_k3_tri_ratio`).

3. **`Gate 26C-CliffAndMicroOdd`** (`40` Arm 26C runs; calibrated on verified `c_n` scale):
   - **Branch 1 (`UNRESOLVED_26C_MissingOrStraddle [E]`):** Any of `40` runs missing, zero eligible runs on any `n ∈ {697, 1165, 1395, 1573}`, or `iv_697` straddles `295/1000`, or (when `iv_697[0] >= 295/1000`) `iv_1573` or `min_iv_3 = min_{n ∈ {1165, 1395, 1573}} iv_n` straddles `250/1000` (or `230/1000`), or any micro-odd vs bowed pair straddles `2/1000`.
   - **Branch 2 (`INCONCLUSIVE_26C_Control697Below0295 [E]`):** (1) fails, and `iv_697[1] < Fraction(295, 1000)`.
   - Let `iv_n` be the max eligible `Q = 2^{40}` interval at size `n`, and define `micro_beats_bow(n)` iff `max_eligible(s_micro3_h025_bow, s_micro3_h050_bow)_lo >= max_eligible(s2_unbowed, s2_bow_004, s2_bow_007, s5_unbowed, s5_bow_005)_hi + Fraction(2, 1000)` under `G1_pinned3dof`.
   - **Branch 3 (`CLIFF_CLOSED_WITH_MICRO_ODD_GAIN [V/E]`):** (1)–(2) fail, `iv_1573[0] >= Fraction(250, 1000)`, AND `micro_beats_bow(n)` holds on at least `2` of the `3` sizes `{1165, 1395, 1573}` (confirms both `H26-B5a` cliff closure and `H26-B2` active unit-scale odd-harmonic gain).
   - **Branch 4 (`CLIFF_CLOSED_BY_REPAIRED_BOWED_SLTP [V/E]`):** (1)–(3) fail, and `iv_1573[0] >= Fraction(250, 1000)` (confirms `H26-B5a` + `H26-B4`: `1573` cliff closed above `0.250` via repaired `D2_hybrid_v2` / bowing without extra micro-odd advantage).
   - **Branch 5 (`PERSISTENT_1573_BELOW_0250_REPAIRED_SOLVER [V/E]`):** Exact complement of (1)–(4) (confirms `H26-B5b` structural trough at `n = 1573` below `0.250` even under repaired `G1 + D2_hybrid_v2`, bowing, and unit-scale micro-odd seeds; separately logs `n ∈ {1165, 1395}` achievements and `G1_orth_se2` vs `G1_pinned3dof` head-to-head!).
