# Cycle 24 Track 2 Pre-Registered Specification (`cycle24-stiemke-buckle-cap-v1`)

- **Spec ID:** `cycle24-stiemke-buckle-cap-v1`
- **Branch:** `research/cycle24`
- **Target Script:** `experiments/audit_c24_stiemke_buckle_cap.py`
- **Result Artifacts (committed ONLY after sealed execution):**
  - `experiments/results/cycle24_stiemke_buckle_cap.json`
  - `experiments/results/cycle24_stiemke_buckle_cap_coords.json.gz`
- **Holdout Firewall (`assay I4.a`, `I5.b–c`, `I9.d`):**
  - `N_CONFIRM = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` is strictly forbidden (hard runtime assertion `assert n not in N_CONFIRM` before every seed generation, optimization, or certificate decode).
  - `experiments/results/cycle19_witnesses_and_coords.json.gz` is strictly forbidden (never imported, opened, read, or stat-probed). `confirm_peeks = 1` remains untouched.
  - Zero imports from `audit_c19_*` or any prior experiment script (`audit_c24_stiemke_buckle_cap.py` is 100% self-contained).

---

## 1. Provenance, File Allowlist & Determinism

### 1.1 Strict `open_tracked` File & Key Allowlist
Every read of an existing repository file MUST pass through `open_tracked(rel_path)` which logs `(rel_path, sha256)` into `meta.inputs_read` and raises `PermissionError` for any path outside the following 5 exact allowlisted files:
1. `experiments/results/cycle20_u8_highprec_coords.json.gz` — read strictly key `certificates["C15_n217_a2_reul3_1"]` (`xs_int_str`, `ys_int_str`, `rat_denom_pow10`) for Arm 24D-2 only.
2. `experiments/results/cycle22_vacancy_d6_cliff_coords.json.gz` — read strictly key `certificates["armB1_n1483_d6_winner"]` (`Q`, `xs_int`, `ys_int`, `min_d2_int`, `max_d2_int`).
3. `experiments/results/cycle22_vacancy_d6_cliff.json` — read-only reference for C22 baseline records (`arm_b1.target_summaries`, `arm_b2.cliff_summaries`).
4. `experiments/results/cycle23_converged_kkt_arch_coords.json.gz` — read strictly the 4 keys `{"arm2a_n506_c22win_q40", "arm2b_n506_fresh_winner_q40", "arm2a_n697_c22win_q40", "2C-B1-uncon_n1261_winner_q40"}` (`Q`, `xs_int`, `ys_int`, `min_d2_int`, `max_d2_int`, `D_ratio_str`, `c_exact_str`).
5. `experiments/results/cycle23_converged_kkt_arch.json` — read-only reference for `baselines.grid228_verified`.

### 1.2 Smoke Test Mode (`--smoke-test`)
- Must be executed and inspected BEFORE committing the pre-execution co-seal.
- Operates strictly on **synthetic in-memory** non-target instances `n = 91` and `n = 151` (`n ∉ N_CONFIRM`, `n ∉ {217, 506, 697, 1165, 1261, 1395, 1483, 1573}`).
- Opens zero allowlisted target coordinate files, writes **zero** files to disk, and exercises every code path: SLTP + L-BFGS-B, `Q = 2^40` big-int oracle, 2-stage Stiemke LP + 100-digit Chord-GN + `E^+` stripping + 120-digit `M_pinv` stress projection + joint LP pocket re-placement + `Q = 10^{85}` exact certification + limb-split `certify_weyl_rank` + `int64 % (10^9 + 7)` rank cross-check + exact `Fraction` full-segment `rho_indiv` + `unilateral_open` buckling classifier + `$D_6$` equivariant SLTP + `s0_a2disk_concentric_rings` + `s1_hex_lenticular_arcs` + `η`-spectrum + fixed-hull interior re-packing.

### 1.3 Determinism & Threading Controls
- Set `OMP_NUM_THREADS=1`, `OPENBLAS_NUM_THREADS=1`, `MKL_NUM_THREADS=1`, `VECLIB_MAXIMUM_THREADS=1`, `NUMEXPR_NUM_THREADS=1` before NumPy/SciPy import.
- All `scipy.optimize.linprog(..., method="highs")` calls pin `options={"threads": 1, "presolve": True, "simplex_iteration_limit": 50000, "ipm_iteration_limit": 500}`.
- All RNG seeds are explicit deterministic integer seeds derived strictly from `(arm_id, n, seed_idx)` via `np.random.default_rng(seed_int)`.
- Pre-seal metadata records `spec_id`, `git_head_sha`, `script_sha256`, `spec_sha256`, `inputs_read` SHA-256 table, `utc_started`, `utc_finished`, `wall_time_sec`, and `confirm_peeks = 1`.

---

## 2. Exact Mathematical Oracles & Solver Definitions

### 2.1 Exact Big-Integer `Q = 2^40` Lower-Bound Oracle (Every Optimization Run)
Given float64 coordinates `P ∈ ℝ^{n × 2}`:
1. Scale `P` by `1 / min_dist(P)` if `min_dist(P) < 1`, quantize to big Python integers `x_i = round(P_{i,0} * Q)`, `y_i = round(P_{i,1} * Q)` with `Q = 2**40`.
2. Compute exact big-integer squared distances `(x_i - x_j)^2 + (y_i - y_j)^2` over all $\binom{n}{2}$ pairs (via chunked `int64` / Python `int` exact verification so zero `int64` overflow is possible — squares reach `~2^94` at $n = 1573$).
3. Define `min_d2_int = min_{i < j} d2_int(i, j)` and `max_d2_int = max_{i < j} d2_int(i, j)`. Assert `min_d2_int > 0`.
4. Exact unit-separated diameter `D_exact = sqrt(max_d2_int / min_d2_int)` and exact lower bound `c_exact = sqrt((2*sqrt(3)/pi) * n) - D_exact`, computed in `mpmath` at `mp.dps = 60` (reported to 30+ decimal digits as `D_ratio_str`, `c_exact_str`, plus float64 `c_exact`).

### 2.2 Converged SLTP + L-BFGS-B Optimizer (Matched to Cycle 23)
- **Cable filter (provably safe `B-P1`):** Center points at `μ = mean(P)`, `R_max = max_i ‖P_i - μ‖`. Include all pairs `(i, j)` with `‖P_i - μ‖ ≥ D - R_max - max(0.25, 4 * r)` and `‖P_j - μ‖ ≥ D - R_max - max(0.25, 4 * r)` and `dist(i, j) ≥ D - max(0.25, 4 * r)`, plus a periodic all-pairs safety check on accepted steps (`d_max_true`).
- **Strut filter:** Spatial grid / `cKDTree` pairs within `1 + max(0.25, 4 * r)`.
- **Trust-region update:** Accept step iff true `D_new / d_min_new < D_old / d_min_old` (or exact penalized feasibility gain), growing `r ← min(r_max, 1.35 * r)` on strong acceptance and shrinking `r ← 0.5 * r` on rejection.
- **Exact `stop_reason` vocabulary:**
  - `"r_conv_tol"`: trust radius shrunk below `r_conv_tol = 1e-10`.
  - `"pred_tol"`: predicted LP diameter reduction `pred_dD < 1e-13` for 2 consecutive iterations.
  - `"lp_fail_collapse"`: HiGHS LP infeasible/status error at `r < 1e-9`.
  - `"max_iter"`: reached iteration budget (`120` in Arm 24A-Buckle, `150` in Arms 24B/24C).
- **L-BFGS-B Active-Set Polish:** `150` function evaluations (`maxfun = 150`) minimizing exact smooth penalty on `s_min` (true min pairwise distance) and `c_max` (true max pairwise distance), followed by `Q = 2^40` oracle.
- **`$D_6$`-Equivariant SLTP (Arm 24B):** Parameterizes the `$D_6$` orbit generators (origin `[0]` if `n ≡ 1 (mod 6)`, axis orbits of size 6 on `θ = 0` or `θ = π/6`, general orbits of size 12 in `0 < θ < π/6`) and applies identical trust-region LP + L-BFGS-B strictly within the `$D_6$` generator coordinates.

### 2.3 Two-Stage 100-Digit Stiemke Core Extraction & Exact `Q = 10^{85}` Certification (`Pins 4.1–4.4`)
Given an exact rational/quantized configuration `(P_0, D_0)`:
1. **Step 1 — Float64 Min-Residual & Capped-Support Stiemke LP (Candidate Core `V_cand`, `E_cand`):**
   - Collect active candidate struts (`dist ≤ 1 + 1e-6`) and cables (`dist ≥ D_0 - 1e-6`), and also record a micro-gap audit at `{1e-9, 1e-8, 1e-7, 1e-6}`.
   - Build normalized equilibrium matrix `M_f64 ∈ ℝ^{2n × m}` (unit strut vectors `+(p - q)/‖p - q‖` at `p`, `-(p - q)/‖p - q‖` at `q`; unit cable vectors `-(p - q)/‖p - q‖` at `p`, `+(p - q)/‖p - q‖` at `q`).
   - Solve `min t` s.t. `-t ≤ (M_f64 ω)_k ≤ t`, `ω ≥ 0`, `∑_{e ∈ C} ω_e = 2`. Record `t_min`.
   - Solve capped max-support LP: `max ∑_e u_e` s.t. `0 ≤ u_e ≤ ω_e`, `u_e ≤ 1e-3`, `‖M_f64 ω‖_∞ ≤ max(5 * t_min, 1e-10)`, `ω ≥ 0`, `∑_{e ∈ C} ω_e = 2`.
   - **Pin 4.1 (`E_cand` selection):** Include active edge `e` in `E_cand` iff `gap(e) ≤ 1e-9` OR `ω_e ≥ 1e-11`. Let `V_cand` be the vertices incident to `E_cand`. (Also record float64 Step-1 `n_rat_stiemke_f64 = n - |V_cand|` and strict Stage-1 peeling `n_rat_peel_strict` for comparison.)
2. **Step 2 — 100-Digit Chord-Gauss-Newton Polish (`mp.dps = 120`, Target `< 10^{-65}`):**
   - Fix 3 rigid-body gauge coordinates on 2 well-separated vertices in `V_cand` (e.g., an active cable pair `(a, b)` with `x_a, y_a, y_b` fixed) so variables are `(P_{V_cand}, D)` of dimension `2|V_cand| - 2`.
   - Compute `J_pinv = np.linalg.pinv(J_f64, rcond=1e-12)` once in float64, then run up to `15` 100-digit Chord-GN steps `z ← z - J_pinv @ F_mp(z)` until `max |F_mp(z)| < 10^{-70}` (or `< 10^{-65}`).
   - *Outlier fallback (Pin 4.1):* If residual stalls `> 10^{-50}` after 8 steps, drop the single edge in `E_cand` with `ω_e < 1e-9` having the largest `|F_mp(z)|` (up to 3 drops), update `V_cand`, and re-polish.
3. **Step 3 — Exact 100-Digit Primal `E^+` Stripping (`V_stress, E_stress, R_stress`):**
   - On the 100-digit polished core `(P_{V_cand}, D)`, solve the primal Gordan/Stiemke escape LP on `E_cand` (with 3 gauge pins):
     `max ∑_{e ∈ E_cand} z_e` s.t. `0 ≤ z_e ≤ 1`, `-1 ≤ v ≤ 1`, `(p - q)·(v_p - v_q) ≥ z_e` (struts), `(p - q)·(v_p - v_q) ≤ -z_e` (cables).
   - Drop all `E^+` edges (`z_e > 1e-9`), drop any vertices left with zero incident active edges (moving them to `R_stress = A \ V_stress`), and re-run 100-digit Chord-GN (`≤ 10` steps) on `(V_stress, E_stress)` until core residual `< 10^{-70}`. Repeat `E^+` check once to verify `E^+(V_stress) = ∅` numerically (`max z_e < 1e-11`).
4. **Step 4 — 120-Digit `M_pinv` Interior Self-Stress Refinement (`Pin 4.2`):**
   - On `(V_stress, E_stress)`, solve the float64 interior-stress LP `max τ` s.t. `M_f64 ω = 0`, `∑_{e ∈ C} ω_e = 2`, `τ ≤ ω_e ≤ 1` (`ω^{(0)} > 0`).
   - Compute `M_pinv = np.linalg.pinv(M_f64, rcond=1e-12)` and run `10` steps of 120-digit iterative residual projection `ω_mp ← ω_mp - s * M_pinv @ (r_mp / s)` (where `r_mp = M_unit_mp(P_{V_stress}) @ ω_mp`, `s = max |r_mp|`) until `‖r_mp‖_2 < 10^{-88}` and `min(ω_mp) > 0`.
5. **Step 5 — Joint Multi-Rattler Max-Margin LP Pocket Re-Placement (`Pin 4.3`):**
   - Freeze the 100-digit polished core `(P_{V_stress}, D)`. For `R_stress = A \ V_stress` (when nonempty), collect all pairs involving `R_stress` within strut window `dist ≤ 1 + 1e-3` or cable window `dist ≥ D - 1e-2`.
   - Solve the joint LP over `(Δp_r ∈ ℝ^2 for r ∈ R_stress, μ ∈ ℝ)` maximizing `μ` subject to `‖Δp_r‖_∞ ≤ 1e-5`:
     * For every candidate strut `(r, q)`: `‖p_r - p_q‖^2 + 2(p_r - p_q)·(Δp_r - Δp_q) ≥ 1 + μ` (where `Δp_q = 0` for `q ∈ V_stress`). By Pin 4.3, adding `‖Δp_r - Δp_q‖^2 ≥ 0` guarantees **exact nonlinear strut satisfaction**.
     * For every candidate cable `(r, q)`: `‖p_r - p_q‖^2 + 2(p_r - p_q)·(Δp_r - Δp_q) + 8e-10 ≤ D^2 - μ` (exact conservative upper bound on `‖Δp_r - Δp_q‖^2 ≤ 8 * (1e-5)^2 = 8e-10`!).
   - Update `P_r ← P_r + Δp_r` (iterating up to 3 rounds with shrinking box `1e-5 → 1e-7 → 1e-9` if needed) so every non-core pair has strictly positive clearance.
6. **Step 6 — Exact `Q = 10^{85}` Integer Quantization + `certify_weyl_rank` + 120-Digit Farkas Enclosure (`Pin 4.4`):**
   - Quantize ALL `n` points to exact big integers `X_i = round(P_{i,0} * Q85)`, `Y_i = round(P_{i,1} * Q85)` (`Q85 = 10**85`), and exact `D_rat = Fraction(D_int, Q85)` (or exact `sqrt(max_d2_int / min_d2_int)` with `min_d2_int ≥ Q85**2`, scaling `X, Y` slightly if needed so `min_d2_int ≥ Q85**2` holds strictly!).
   - Verify **all** $\binom{n}{2}$ pairs in exact Python big-integer arithmetic: `min_d2_int ≥ Q85**2` (or exact `min_d2_int > 0` yielding `D_exact = sqrt(max_d2_int / min_d2_int)` and `|c_1e85 - c_input| ≤ 1e-7`), and verify zero inactive core strut/cable violation.
   - **Unsquared Rectangular `certify_weyl_rank` (`Pin 4.4`):** Quantize `M_unit(P_rat)` at `Q0_BITS = 28` (`Q0 = 2**28`), compute float64 thin SVD `U, s, Vt` of `M_hat` (`r = 2|V_stress| - 3`), quantize `U_hat, V_hat` at `Q0 = 2**28`, and compute exact big-integer `G_U = U_hat^T U_hat`, `G_V = V_hat^T V_hat`, and `B_int = (U_hat^T M_hat) V_hat` using **15-bit limbs** (`LIMB_BITS = 15`, `L_UVM = 2` covering `|x| < 2^{30}`, `L_B = 5` covering `|x| < 2^{75}`, max partial BLAS sum `≤ 4500 * 2^{30} = 4.83e12 < 2^{43} ≪ 2^{53}` exact in IEEE-754 float64!). Bound `σ_low` rigorously by exact Gershgorin + Fan–Hoffman enclosure (`α_gersh < 1` + `σ_low > 0`), with automatic `Q0_BITS = 42` fallback if `0 < s_r < 2e-5`.
   - **Cross-check exact rank:** Run fast vectorized `int64 % 1000000007` Gaussian elimination on `M_hat` (`< 0.5 s` even at `r = 2915`), asserting `rank_mod_p == 2|V_stress| - 3`.
   - **Exact 120-Digit Farkas `E^+(V_stress) = ∅ [V]` Margin:** Compute `R_hi = upper_bound(‖M_unit(P_rat) ω_rat‖_2)` in 120-digit `mpmath.iv` interval arithmetic and `delta_cert = min(ω_rat) - R_hi / σ_low`. Assert `delta_cert > 0` (`E^+(V_stress) = ∅ [V]` by Gordan/Farkas!).
7. **Step 7 — Exact `Fraction` Full-Segment `rho_indiv` on `R_stress`:**
   - For every `p ∈ R_stress`, compute its exact escape ray `u_rat = (cos_q, sin_q)` (`Q = 2^30` rational direction from the unwrapped largest angular gap `θ_b := θ_a + gap`, `θ_esc = θ_a + gap/2 + π`, matching Cycle 23 `R1`) and certify the **full continuous segment** `[0, T_cert]` in exact `Fraction` arithmetic (zero bisection; quadratic discriminant / monotonicity check on every other vertex `q ≠ p` guaranteeing `‖p + t u_rat - q‖^2 ≥ 1` and `‖p + t u_rat - q‖^2 ≤ D^2` for **all** `t ∈ [0, T_cert]`). Record `rho_indiv_cert(p) := T_cert * ‖u_rat‖` (`[V]`).

---

## 3. Run Matrix & Runtime Budget (`~2–4 min` Wall-Clock on 8 Workers)

### 3.1 Arm 24A-Cert (`5` Persisted Record Inputs — Exact `Q = 10^{85}` Stiemke Certification)
- **Inputs:**
  1. `506_c22win` (`arm2a_n506_c22win_q40`, $c = 0.31691843$, diagnostic comparison to C23)
  2. `506_freshwin` (`arm2b_n506_fresh_winner_q40`, $c = 0.31913799$, **primary record** in `T_24A`)
  3. `697_c22win` (`arm2a_n697_c22win_q40`, $c = 0.30287145$, **primary record** in `T_24A`)
  4. `1261_uncon_win` (`2C-B1-uncon_n1261_winner_q40`, $c = 0.28119345$, **primary record** in `T_24A`)
  5. `1483_d6_c22win` (`armB1_n1483_d6_winner`, $c = 0.31580993$, **primary record** in `T_24A`)
- Primary 4-target evaluation set: `T_24A = {506_freshwin, 697_c22win, 1261_uncon_win, 1483_d6_c22win}`.
- Persist all 5 exact `Q = 10^{85}` certificates (including `V_stress`, `E_stress`, `omega_rat`, `rho_indiv` witnesses) to `cycle24_stiemke_buckle_cap_coords.json.gz`.

### 3.2 Arm 24A-Buckle (`4` Targets in `T_24A` × `≤ 4` Deterministic `unilateral_open` Snap-Through Kicks = `≤ 16` Runs)
- Using the Arm 24A-Cert Stiemke core `(V_stress, E_stress, ω_rat)` on each `t ∈ T_24A`, classify every vertex `p ∈ V_stress` having two stressed struts `{q_1, q_2} ⊆ E_stress` with angle `≥ π - 1e-2` and `ω_arch := min(ω_{pq_1}, ω_{pq_2}) ≥ 1e-4`:
  - Let `e_perp` be unit perpendicular to `q_2 - q_1`. A side `s ∈ {+1, -1}` is **open** iff every active contact `r ∈ E_stress(p) \ {q_1, q_2}` with `⟨r - p, s e_perp⟩ > 1e-3` satisfies `ω_{pr} < 1e-4 * ω_arch`.
  - If neither side is open: `bilateral_blocked`. If at least one side is open: `unilateral_open` (choosing `s` with smaller max opposing stress, tie-breaking by outward radial projection `⟨p - μ, s e_perp⟩` sign; rank `unilateral_open` vertices descending by `ω_arch`).
- For each `t ∈ T_24A` with `n_unilateral_open ≥ 1`, execute up to 4 deterministic runs (skipping `top2` if `n_unilateral_open < 2`):
  1. `buckle_top1_2e3`: displace rank-1 `unilateral_open` vertex by `+2e-3 * n_perp`.
  2. `buckle_top2_2e3`: displace top-2 `unilateral_open` vertices by `+2e-3 * n_perp`.
  3. `buckle_all_1e3`: displace all `unilateral_open` vertices by `+1e-3 * n_perp`.
  4. `buckle_all_4e3`: displace all `unilateral_open` vertices by `+4e-3 * n_perp`.
- Optimize each kicked configuration via SLTP (`r0 = 0.02`, `max_iter = 120`, `r_conv_tol = 1e-10`) + L-BFGS-B (`150` evals) + `Q = 2^40` oracle + float64 Step-1 Stiemke `n_rat_stiemke_f64`.
- **Mandatory Stage-2 Upgrade Rule:** Any Arm 24A-Buckle run achieving `c_exact ≥ c_input + 1e-5` OR `n_rat_stiemke_f64 == 0` MUST automatically undergo full Section 2.3 Stage-2 `Q = 10^{85}` Stiemke certification so Gate 24A decisions never rely solely on float64 counts.

### 3.3 Arm 24B (`n = 1483` Symmetric Caveat 6 & `H24-3` Closure = `10` Runs)
- All 10 runs use `r0 = 0.08`, `max_iter = 150`, `r_conv_tol = 1e-10`, L-BFGS-B `150` evals, `Q = 2^40` oracle, and float64 Step-1 Stiemke audit:
  - **Warm from `armB1_n1483_d6_winner` (`4` runs):**
    * `24B_warm_d6_s0`: `$D_6$`-equivariant (`sigma = 0`, exact re-polish at `r0 = 0.08`)
    * `24B_warm_uncon_1e5`, `24B_warm_uncon_1e3`, `24B_warm_uncon_1e2`: unconstrained with Gaussian kick `sigma ∈ {1e-5, 1e-3, 1e-2}` (seed_idx `0, 1, 2`).
  - **Cold matched from `d6_radial_compress` (`6` runs):**
    * `24B_cold_d6_005`, `24B_cold_d6_008`: `$D_6$`-equivariant radial compression `r_i ← r_i * (1 - coeff * (r_i / R_max)^2)` with `coeff ∈ {0.005, 0.008}`, `sigma = 0`.
    * `24B_cold_uncon_005_1e4`, `24B_cold_uncon_005_1e2`, `24B_cold_uncon_008_1e4`, `24B_cold_uncon_008_1e2`: unconstrained from the exact same two `d6_radial_compress` bases with `sigma ∈ {1e-4, 1e-2}`.
- **Mandatory Stage-2 Upgrade Rule:** The best `$D_6$` run, the best `unconstrained` run, AND any `$D_6$` run within `1e-5` of `c_d6_1483` reporting `n_rat_stiemke_f64 == 0` undergo full Section 2.3 Stage-2 `Q = 10^{85}` certification and are persisted to `coords.json.gz`.

### 3.4 Arm 24C (`n = 697` Positive Control + Cliffs `{1165, 1395, 1573}` = `32` Runs)
- Identical 8-seed suite per target `n ∈ {697, 1165, 1395, 1573}` (`r0 = 0.08`, `max_iter = 150`, `r_conv_tol = 1e-10`, L-BFGS-B `150` evals, `Q = 2^40` oracle, float64 Step-1 Stiemke audit):
  - Let $R_0 = \sqrt{\frac{\sqrt{3}}{2\pi} n}$.
  - **`s0_a2disk_concentric_rings`:** Take all centered $A_2$ points with $\|x\| \le R_{\text{core}} - 0.52$ where $R_{\text{core}} = R_0 - \sqrt{3}$ (truncating by largest $\|x\|$ if $|C_{\text{core}}| > n - 12$). Distribute remaining $m = n - |C_{\text{core}}|$ points proportionally to circumference onto 2 staggered full circular rings at radii $R_{\text{core}} + 0.40$ and $R_{\text{core}} + 1.28$ (angular offset $\pi/m_2$ on outer ring). Run 25 steps of L-BFGS soft-core pre-relaxation (`min ∑_{d < 1.01} (1.01 - d)^2 + 1e-3 ∑ ‖x_i‖^2`), add Gaussian noise `sigma = 1e-3`, and normalize to `d_min = 1.0`.
  - **`s1_hex_lenticular_arcs`:** Take the exact centered $A_2$ hexagon $H_M = \{a e_1 + b e_2 : \max(|a|, |b|, |a+b|) \le M\}$ with largest $M$ satisfying $1 + 3M(M+1) \le n - 6$ and $M \le \lfloor R_0 - 1 \rfloor$. Generate dense concentric arc candidates at radii $r_k = \frac{\sqrt{3}}{2}M + 0.90 + 0.866 k \le R_0 + 0.2$ (angular step `0.92 / r_k`), filter strictly by $\min_{y \in H_M} \|x - y\| \ge 0.92$, select $n - |H_M|$ points greedily (smallest radius first, enforcing pairwise spacing `≥ 0.92`; if fewer than $n - |H_M|$ pass at `0.92`, fill remaining from next outer ring `R_0 + 0.866` at spacing `0.92`), run the same 25-step soft-core pre-relaxation + `sigma = 1e-3` + `normalize_unit_sep`.
  - **`s2_grid228_w0`, `s3_grid228_w1`, `s4_grid228_w2`:** Optimal `grid228` shift from `baselines.grid228_verified[str(n)]` + `normal(0, 0.02)`.
  - **`s5_armchair_w0`, `s6_armchair_w1`:** Armchair-shifted $A_2$ (midpoint `(0.5, 0)`) + `normal(0, 0.015)`.
  - **`s7_radial_bow_w0`:** Optimal `grid228` shift compressed radially (`coeff = 0.006`) + `normal(0, 0.015)`.
- Persist every per-target winner (`697, 1165, 1395, 1573`) at `Q = 2^40` to `coords.json.gz`.

### 3.5 Arm 24D (Exploratory Non-Gate Diagnostics — `< 16 s` Total)
- **`24D-1` (`η`-Spectrum Scan):** On all 5 Arm 24A-Cert winners (and Arm 24C `1573` winner), evaluate `|nearDegSix A η|/n`, `|nearDegLeFour A η|/n`, `max_{v ∈ ext(A)} |nearNeighbors A η v|`, and `|nearUnitEdges A η|/n` across `η ∈ {0, 1e-8, 1e-6, 1e-4, 1e-3, 1e-2, 5e-2, 0.1, 1/7}`, checking every Track 1A Lean inequality (`≤ 4` on frontier for `η ≤ 1/7`, `|A_{≤4,η}|` lower bound for `η ≤ 1/7`, and Harborth edge upper bound for `η ≤ 1/10`).
- **`24D-2` (Fixed-Hull Interior Re-Packing Probe):** On `217 c0` (`C15_n217_a2_reul3_1`) and `506 freshwin` (`arm2b_n506_fresh_winner_q40`), freeze `E := extremePts A` (exact convex hull vertices ordered via `CyclicPoly`), perturb only `A \ E` with 4 seeds (`sigma ∈ {0.03, 0.08, 0.15, 0.25}`), and minimize `∑_{d < 1} (1 - d)^2 + ∑_{i, v} max(0, -det2(e_{i+1}-e_i, p_v - e_i))^2` via L-BFGS-B + constrained SLTP preserving `E` and `conv(E)`. Among valid `min_d ≥ 1 - 1e-9` interior re-packings (`D_exact == D_orig`), extract the Step-1 Stiemke core `(V_stress, E_stress)` and count distinct **core structural signatures** `(|V_stress|, |E_stress|, sorted_deg_seq(V_stress), sorted_k3_sizes(V_stress))` (anti-triviality filter against continuous rattler jitter).

---

## 4. Mutually Exclusive, Exhaustive Pre-Registered Decision Gates (`First Match Wins`)

### Gate 24A (`H24-1` + `H24-5` Porous Stiemke Core vs `H24-4` Euler-Buckling Escape)
Evaluated strictly over `T_24A = {506_freshwin, 697_c22win, 1261_uncon_win, 1483_d6_c22win}` (`506_c22win` co-reported separately):
1. **`SUPPORT_H24_4_BucklingCollapsesRattlers [V]`:** For at least one target `t ∈ T_24A`, an Arm 24A-Buckle run achieves `c_exact ≥ c_input + 1e-5` AND its Stage-2 `Q = 10^{85}` Stiemke certification verifies `|R_stress| == 0` (`V_stress == A`, `delta_cert > 0`, `E^+(A) = ∅ [V]`).
2. **`PARTIAL_H24_4_BucklingImprovesDefect_StillPorous [V/E]`:** (1) fails, AND for at least one target `t ∈ T_24A`, an Arm 24A-Buckle run achieves `c_exact ≥ c_input + 1e-5` (its Stage-2 cert retaining `|R_stress| ≥ 1`, or Stage-2 `Q = 10^{85}` non-jammed).
3. **`SUPPORT_H24_1_and_H24_5_CertifiedPorousStiemkeCores [V]`:** (1) and (2) fail (every Arm 24A-Buckle run across `T_24A` has `c_exact < c_input + 1e-5`, holding vacuously on any target with `0` `unilateral_open` vertices), AND on **all 4** targets `t ∈ T_24A`:
   - Arm 24A-Cert produces an exact `Q = 10^{85}` certificate with `|c_1e85 - c_input| ≤ 1e-7`, exact full rank `2|V_stress| - 3`, `delta_cert = min_omega - R_hi / sigma_low > 0` (`E^+(V_stress) = ∅ [V]`), `|R_stress| = n - |V_stress| ≥ 5`, and `max_{p ∈ R_stress} rho_indiv_cert(p) ≥ 1e-6 [V]`; AND
   - Every Arm 24A-Buckle run on `T_24A` with `c_exact ≥ c_input - 1e-4` retains `n_rat_stiemke_f64 ≥ 5`.
4. **`INCONCLUSIVE_Arm24A_CertOrMixed [E]`:** Exact complement of (1)–(3) (with explicit per-target sub-reason diagnostic).

### Gate 24B (`n = 1483` Symmetric Caveat 6 & `H24-3` Magic-Shell Uniqueness)
Let `c_d6_1483` be the maximum exact `Q = 2^40` `c_exact` over C22's `armB1_n1483_d6_winner` and all Arm 24B `$D_6$` runs, and let `c_uncon_1483` be the maximum exact `Q = 2^40` `c_exact` over all Arm 24B `unconstrained` runs:
1. **`SUPPORT_H24_3_D6_JammedSuperior [V/E]`:** `c_d6_1483 ≥ c_uncon_1483 - 1e-5` AND some `$D_6$` run within `1e-5` of `c_d6_1483` achieves Stage-2 `Q = 10^{85}` verified `|R_stress| == 0` (`E^+(A) = ∅ [V]`).
2. **`FALSIFY_D6_Superiority_Caveat6Closed [V]`:** (1) fails, AND `c_uncon_1483 ≥ c_d6_1483 + 1e-5`.
3. **`FALSIFY_H24_3_Uniqueness_PorousD6LeadOrTie [V/E]`:** Exact complement of (1)–(2) (i.e., `c_d6_1483 > c_uncon_1483 - 1e-5`, AND every `$D_6$` run within `1e-5` of `c_d6_1483` retains certified rattlers `|R_stress| ≥ 1`).

### Gate 24C (`H24-4` Multi-Layer Cap Trapping vs `H24-6` Genuine Shell Cliff, Calibrated by `n = 697`)
Evaluated on Arm 24C runs satisfying convergence (`stop_reason ∈ {"r_conv_tol", "pred_tol"}` and `n_active_cables_1e7 ≥ 2`; fallback to max `c_exact` logged separately):
1. **`INCONCLUSIVE_Control697Failed [E]`:** The converged Arm 24C `n = 697` positive-control winner fails to achieve `c_best_24c(697) ≥ 0.295`.
2. **`SUPPORT_H24_4_CliffWasColdCapArtifact [V]`:** (1) fails (`c_best_24c(697) ≥ 0.295`), AND `c_best_24c(1573) ≥ 0.250`.
3. **`SUPPORT_H24_6_PersistentCommensurabilityCliff [E]`:** (1) and (2) fail (`c_best_24c(697) ≥ 0.295`), AND `c_best_24c(1573) < 0.230`.
4. **`INTERMEDIATE_PartialCliffLift_023_to_025 [V/E]`:** Exact complement of (1)–(3) (`c_best_24c(697) ≥ 0.295` AND `0.230 ≤ c_best_24c(1573) < 0.250`).
