# Cycle 24 Track 2 Pre-Registered Specification (`cycle24-stiemke-buckle-cap-v6`)

- **Spec ID:** `cycle24-stiemke-buckle-cap-v6` *(transparently supersedes `v5` @ `4f9cb68` after `v5` abort disclosed in `docs/debates/cycle24_midexec_abduction_debate.md`; loosens **ZERO** `v5` numerical gate thresholds)*
- **Branch:** `research/cycle24` *(Tracks 1A–1C Lean 4 frozen at `4f9cb68`, Codex Phase 2A `PASS`)*
- **Target Script:** `experiments/audit_c24_stiemke_buckle_cap.py`
- **Result Artifacts (committed ONLY after sealed `v6` execution):**
  - `experiments/results/cycle24_stiemke_buckle_cap.json`
  - `experiments/results/cycle24_stiemke_buckle_cap_coords.json.gz`
- **Holdout Firewall (`assay I4.a`, `I5.b–c`, `I9.d`):**
  - `N_CONFIRM = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` is strictly forbidden (`assert n not in N_CONFIRM` before every seed generation, optimization, certificate decode, or diagnostic).
  - `experiments/results/cycle19_witnesses_and_coords.json.gz` is strictly forbidden (never imported, opened, read, or stat-probed). `confirm_peeks = 1` remains untouched.
  - Zero imports from `audit_c19_*` or any prior experiment script (`audit_c24_stiemke_buckle_cap.py` is 100% self-contained).

---

## 1. Provenance, Pre-Open Firewall, Smoke Mode & Determinism

### 1.1 Strict `open_tracked` Pre-Open Path Guard, Hash & Schema Allowlist (`B-B1`)
Identical to `v5` §1.1 (exact pinned 5-file SHA-256 allowlist, symlink-free canonical check before `open()`, exact decoding assertions on `len == expected_n`, `expected_n not in N_CONFIRM`, and exact big-integer `(s, b)` verification):

| Allowlisted Relative Path | Pinned SHA-256 (Committed Bytes) | Allowed Keys & Verified Schema | Key → `n` |
| :--- | :--- | :--- | :--- |
| `experiments/results/cycle20_u8_highprec_coords.json.gz` | `daceac01b344cfe6a4160d858f650ad5365ac9640eb47b276966fd96cc29b080` | **Root-level** key `"C15_n217_a2_reul3_1"` (`xs_int_str`, `ys_int_str`, `rat_denom_pow10 == 85`, Arm 24D-2 only) | `217` |
| `experiments/results/cycle22_vacancy_d6_cliff_coords.json.gz` | `e2454a5848459bb209c62506f708ac0aeff7a850cd23ccf084e56066569b559d` | `certificates["armB1_n1483_d6_winner"]` (`Q == 2^40`, `xs_int`, `ys_int`, string `min_d2_int`, `max_d2_int`) | `1483` |
| `experiments/results/cycle22_vacancy_d6_cliff.json` | `06ce6aca9c492a7a3f0df028956870089bdf24b77652bce55472d797a88c32cc` | Read-only baseline lists `arm_b1.target_summaries`, `arm_b2.cliff_summaries` | metadata only |
| `experiments/results/cycle23_converged_kkt_arch_coords.json.gz` | `8a87f9f22a5a82e6d246ad7069d05a7f83ae40111bfafc75ddfe321025c7ccfb` | `certificates[k]` for `k ∈ {"arm2a_n506_c22win_q40", "arm2b_n506_fresh_winner_q40", "arm2a_n697_c22win_q40", "2C-B1-uncon_n1261_winner_q40"}` (`Q == 2^40`) | `506, 506, 697, 1261` |
| `experiments/results/cycle23_converged_kkt_arch.json` | `b9f1fc63f58a0728ac7011ae0d7cbc8d94f427af8fffc0ad28b3367b2529644b` | Read-only `baselines.grid228_verified[str(n)]` (`q_max`, `center_uv30`, `c_grid228`) for `n ∈ {697, 1165, 1395, 1573}` | metadata only |

### 1.2 Smoke Test Mode (`--smoke-test`)
- Hard-disables `open_tracked` (**ZERO reads of ALL 5 allowlisted files**) and writes **ZERO files**.
- Exercises strictly synthetic in-memory fixtures for `n ∈ {4, 7, 91, 92, 151}` (`n ∉ N_CONFIRM`, `n ∉ TARGET_NS`):
  1. Unrounded `M_raw_int` mod-`p` rank (`= 5`) + Weyl/Farkas on rotated 3-4-5 unit square (`n = 4`).
  2. Adversarial signed limb-split matmul vs pure Python big-int oracle at `b = 28` (`L_UVM = 2, L_T = 5`) and `b = 42` (`L_UVM = 3, L_T = 7`).
  3. Directed `_mpi_` binary endpoint extraction & sign-safe 45-digit Decimal serialization on `±√2` and `iv.sqrt(iv.mpf(num)/iv.mpf(den))` on exact `Fraction` extremes.
  4. Exact `Fraction` `rho_indiv` on 0-ray, 1-ray, antipodal-`π`, `gap < π`, tangent/zero-discriminant, and empty-`R` cases.
  5. Fixed `v6` `s0_a2disk_concentric_rings`, `s1_hex_lenticular_arcs`, and `exact_a2_diameter_peel` on `n = 151` (`norm_mult ≤ 1.25`), `build_d6_origin_cut(151)` (`q_shell == 39`), and scalar-only `count_d6_shells_scalar(1483)` (`q_shell == 403`, `1459 + 24`, zero `1483`-point array built!).
  6. `_probe_highs_crossover_off()` + non-hanging `res1`/`res2` (`crossover_nit == 0`, zero unexpected warnings); `n = 91` paired `$D_6$` vs `uncon` solver-entry SHA-256 bit-exact match + matched smooth-ratio `beta = 200` L-BFGS-B polish (zero non-HiGHS warnings); Stage-2 `Branch Ib` (`first_order_rigid_full_Vstress` on `n = 91`), Stage-2 `Branch Ib` with peeled degree-2 antipodal vertex (`first_order_rigid_subcore_after_D2_peel` on planted `n = 92` verifying Step-5 perpendicular nudge prevents `s85` theft and Step 7 certifies `rho_lo > 0`), and Stage-2 `Branch Ia` (`second_order_arch_or_rank_deficient` on unbowed `$D_6$` `n = 91` verifying `oracle85_valid == True` & `step6_status == "unverified_arch_or_rank_def"`); plus exhaustive planted Gate 24A, 24B (including exact `unc == d6 + ε`, `Branch Ia` `$D_6$` losers, and `V4-B2` mixed-witness trap), and 24C unit tests!

### 1.3 Determinism, Threading, Non-Hanging HiGHS Wrapper & Metadata Separation (`S2-B1`, `S2-B2`)
- Pin `OMP_NUM_THREADS=1`, `OPENBLAS_NUM_THREADS=1`, `MKL_NUM_THREADS=1`, `VECLIB_MAXIMUM_THREADS=1`, `NUMEXPR_NUM_THREADS=1` before importing NumPy/SciPy.
- **Startup Crossover Probe (`_probe_highs_crossover_off`):** Probe `run_crossover in ("off", False)` on a 2-variable bounded toy LP under `method="highs-ipm"`, `presolve=False`, `maxiter=20`, `time_limit=2.0`, `threads=1`, selecting the value returning `success == True` and `crossover_nit == 0` cleanly (`"off"` on SciPy `1.18.1`).
- **Global `linprog_highs` Wrapper:** Uses SciPy's native `maxiter` (`50000` default) and `time_limit` (`15.0` default) plus `presolve`, `primal_feasibility_tolerance = 1e-9`, `dual_feasibility_tolerance = 1e-9`, `threads = 1`, narrowly capturing ONLY SciPy 1.18.1's known `"Unrecognized options detected"` `OptimizeWarning` on `threads`/`run_crossover`.
- `meta.sealed` records `spec_id = "cycle24-stiemke-buckle-cap-v6"`, `supersedes = "cycle24-stiemke-buckle-cap-v5@4f9cb68"`, `git_head_sha`, `script_sha256`, `spec_sha256`, `inputs_sha256`; `meta.execution` records timestamps, `wall_time_sec`, `workers`, `confirm_peeks = 1`, `highs_crossover_off_opt`, `highs_known_opt_warnings_captured`, and library versions.

---

## 2. Exact Oracles, Matched Optimizers & `v6` Two-Branch Stage-2 Certification

### 2.1 Single-Scale Exact Integer Oracle (`Q = 2^40` & `Q = 10^{85}`) + Directed `_mpi_` Serialization
Identical to `v5` §2.1 (`exact_all_pairs_extrema_bigint`, unified `P_norm = X_i / √s`, `mp.iv.dps = 120` exact `_mpi_` tuple → Python `Fraction` endpoints, sign-safe 45-digit `ROUND_FLOOR`/`ROUND_CEILING` Decimal serialization, exact `Fraction` three-way `cmp_ge`/`cmp_gt`/`cmp_lt`).

### 2.2 Matched All-Pairs-Checked Converged SLTP + Smooth-Ratio L-BFGS-B (`S2-B7`)
- **Unconstrained (`run_sltp_and_polish_uncon`):**
  - Compute `init_sha = sha256_array(P)` strictly after scale/recenter guard (preserving bit-exact paired entry SHA-256 on pre-normalized `$D_6$` starts!).
  - Each SLTP LP includes a **3-DOF linear rigid-motion equality gauge** `A_eq @ x = 0`: pick `i0 = argmin(‖P_i‖^2)` and `i1 = argmax(‖P_i - P_{i0}‖^2)` (`dv = P[i1] - P[i0]`), enforcing `Δx_{i0} = 0`, `Δy_{i0} = 0`, `-dv_y Δx_{i1} + dv_x Δy_{i1} = 0`.
  - All-pairs acceptance & `stop_reason ∈ {"r_conv_tol", "pred_tol", "lp_fail_collapse", "max_iter", "error_nonfinite"}` identical to `v5` §2.2.
- **`$D_6$` Oblique-Wedge (`run_sltp_and_polish_d6`):**
  - Identical linear oblique-wedge lift `P(θ) = L θ` (`r_ray ≥ 0.4`, `u, v ≥ 1e-5`) and ambient trust box `-r ≤ (L Δθ)_{i,c} ≤ r` as `v5` §2.2.
- **Matched Scale-Invariant Smooth-Ratio L-BFGS-B Polish (BOTH `uncon_opt` & `d6_opt`, `S2-B7`):**
  - Fixed near-active sets `S_win = {d_ij ≤ 1.03}`, `C_win = {d_ij ≥ D_0 - 0.10}`, `β = 200.0`, `maxfun = polish_maxfun = 150`:
    $$\Phi_{\text{ratio}}(P) := \frac{\text{smax}_\beta(\{d_{ij}^2\}_{C_{\text{win}}})}{\max(\text{smin}_\beta(\{d_{ij}^2\}_{S_{\text{win}}}),\, 10^{-6})}.$$
  - Track the monotonic best feasible iterate across **every** objective evaluation (exact all-pairs `d_max / d_min`, verifying `th / d_min ≥ lbs - 1e-12` in `d6_opt`), and accept post-polish **iff** `cmp_gt(or_post_q40, or_pre_q40) == "TRUE"`.

### 2.3 `v6` 7-Step Stage-2 Certification: Alternating `(D_2 ↔ E^+)` Decomposition & `Branch Ib` vs `Branch Ia` (`S2-B1..S2-B5`)
> **Evidentiary Discipline (`assay I5.b`):** Never disguise a peeled rigid subcore as full `V_stress` rigidity, and never claim first-order rigidity on a collective rank-deficient saddle (`Branch Ia`). Log `core_kind ∈ {"first_order_rigid_full_Vstress", "first_order_rigid_subcore_after_D2_peel", "second_order_arch_or_rank_deficient"}`, `n_outside_vstress0 = |A \ V_stress_0|`, `n_d2_peeled = |D_2_peeled|`, and `n_outside_core = |A \ V_rigid|` explicitly on every record.

1. **Step 1 (`[E]` Non-Hanging Bounded Equality-Form Support LP + Pre-Peel Stiemke Core `(V_stress_0, E_stress_0)`):**
   - Pool (`1e-6`): `struts_pool = {d ≤ 1 + 1e-6}`, `cables_pool = {d ≥ D_0 - 1e-6}`; compute `n_rat_peel_strict`.
   - **`res1`** (`method="highs"`, `time_limit=10.0`, `maxiter=50000`): `min ∑(r_+ + r_-)` s.t. `M w + r_+ - r_- = 0`, `∑_C w = 2`, `0 ≤ w ≤ 1000`, `0 ≤ r_± ≤ 10` (if infeasible or `t_sum / (2n) > 1e-3`, jump to Step 6B `Branch Ia`).
   - **`res2`** (`method="highs-ipm"`, `presolve=False`, `run_crossover=_HIGHS_CROSSOVER_OFF`, `maxiter=500`, `time_limit=10.0`): `min -∑ u_e` s.t. `M w + r_+ - r_- = 0`, `∑_C w = 2`, `∑(r_+ + r_-) ≤ max(5 t_sum, 1e-11)`, `u_e - w_e ≤ 0`, `0 ≤ w ≤ 1000`, `0 ≤ r_± ≤ 10`, `0 ≤ u_e ≤ 1e-3` (fallback `w_pool = res1.x[:m]` if `!res2.success`).
   - Initial active filter: `E_init = {e ∈ pool : gap(e) ≤ 1e-8 or (gap(e) ≤ 2e-7 and w_pool[e] ≥ 1e-6)}`.
   - Run float64 `_iterative_eplus_strip` on `E_init` (`max_passes = 20`) to obtain **`(V_stress_0, E_stress_0)`** (`n_rat_stiemke_f64 = n - |V_stress_0|`), plus uncapped float64 self-stress LP on `(V_stress_0, E_stress_0)` yielding `w_stress_0` (strictly for the **Arm 24A-Buckle classifier**, `[S2-B5]`!). If `!ok`, jump to Step 6B.
2. **Step 1B (`[E]` Alternating `(D_2 Peel ↔ E^+ Strip)` Fixed-Point Decomposition):**
   - Starting from `(V_cur, E_cur) = (V_stress_0, E_stress_0)`, `D_2_peeled = []`, repeat up to `10` rounds:
     1. Iteratively peel all vertices of total degree `≤ 2` in `E_cur` (appending to `D_2_peeled`, removing incident edges) until `min_deg ≥ 3` or `|V_cur| < 3` or `|E_cur_cables| == 0`.
     2. If `|V_cur| < 3` or `|E_cur_cables| == 0`, jump to Step 6B (`Branch Ia`).
     3. Run `_iterative_eplus_strip` on `(V_cur, E_cur)`. If `!ok`, jump to Step 6B; if `0` edges dropped, set `(V_cand_rigid, E_cand_rigid) = (V_cur, E_cur)` and break!
3. **Step 2 (`[E]` Rescaled 100-Digit Chord-GN on `(V_cand_rigid, E_cand_rigid)` With 1 Jacobian Refresh):**
   - Rescale the cable radius column from `ΔD` to dimensionless `Δu = D_0 ΔD` (entry `-2.0` instead of `-2.0 D_0`!).
   - Run up to `18` iterations in `mp.dps = 120`, refreshing `J_f64` and `J_pinv` once at iteration `6` if `max_res ≥ 10^{-45}`.
   - If `max_res ≥ 10^{-70}`, allow up to `15` drops of lowest-`w_pool` edges with `|F_e| > 10^{-50}` (re-running Step 1B's `(D_2 ↔ E^+)` fixed-point after any drop). If still unconverged (`≥ 10^{-70}`), **discard `P_cur`, restore untouched `P0_mp`, and jump cleanly to Step 6B (`Branch Ia`)**!
4. **Steps 3–4 (`[E]` Post-GN `E^+` Confirmation & 120-Digit `M_pinv` Stress With Mandatory Residual Guard):**
   - Confirm 1 pass `_iterative_eplus_strip` (`0` drops, `max_z ≤ 1e-11`) and `min_deg ≥ 3` on `(V_rigid, E_rigid)` (else 1 re-peel/re-polish retry, else Step 6B).
   - Solve uncapped Step-4 interior stress LP (`max τ`, `∑_C ω = 2`, `ω_e ≥ τ > 0`) and run up to `15` steps of 120-digit `M_pinv` refinement. **Mandatory guard:** require `r_norm2 < 10^{-80}` AND `min(ω_mp) > 0` AND `all(w > 0 for w in ω_rat)`, else restore `P0_mp` and jump to Step 6B!
5. **Step 5 (`[E]` Non-Core Pocket Re-Placement With Explicit Second-Order Perpendicular/Open-Ray Nudge, `S2-B4`):**
   - Set `R_rigid = sorted(A \ V_rigid)`. Freeze 120-digit `(P_{V_rigid}, D_mp)`.
   - First, for each `p ∈ R_rigid` with nonlinear margin `≤ 10^{-11}`: compute active ray-gap escape unit vectors at `1e-5` window (`±e_perp` if `|gap - π| ≤ 1e-2` — centering `p` longitudinally at `(p_{q_1} + p_{q_2})/2` first if `‖q_1 - q_2‖ ≥ 2 - 1e-9` — or gap bisector if `gap > π`), testing `τ ∈ (1e-3, 3e-4, 1e-4, 3e-5, 1e-5, 1e-6)` in `mp.dps = 120` and accepting the first move improving `margin_p > 10^{-10}` (or strictly improving `margin_p`).
   - Then run the joint multi-rattler LP (`b_iter ∈ (1e-5, 1e-7, 1e-9)`), accepting iff global nonlinear margin strictly increases.
6. **Step 6A (`[V]` `Branch Ib` Full `Q = 10^{85}` Certification on `(V_rigid, E_rigid)`):**
   - Identical exact checks to `v5` §2.3 Step 6 (`or85` exact valid, `ret_drift ≤ Fraction(1, 10**7)`, core near-activity `≤ 10^{-70}`, unrounded `M_raw_int` mod-`p` rank `== 2|V_rigid| - 3`, outward Fan-Hoffman/Gershgorin `certify_weyl_rank_and_farkas` at `b ∈ {28, 42}` with `σ_low > 0` and `δ_cert > 0`).
   - If ALL pass: `step6_status = "certified"`, `oracle85_valid = True`, `core_kind = "first_order_rigid_full_Vstress"` iff `len(D_2_peeled) == 0` else `"first_order_rigid_subcore_after_D2_peel"`.
   - If ANY check fails (e.g., hidden collective mechanism with `min_deg ≥ 3`), fall through cleanly to **Step 6B** on untouched `P0_mp`!
7. **Step 6B (`[V]` Clean `Branch Ia` `Q = 10^{85}` Coordinates + Step 7 Mobility Without Rigidity Claim, `S2-B3`):**
   - Quantize untouched `P0_mp = X_0 / √s_0` at `Q = 10^{85}` → `or85`, `oracle85_valid = bool(or85["exact_valid"] and ret_drift ≤ Fraction(1, 10**7))`, `step6_status = "unverified_arch_or_rank_def"`, `core_kind = "second_order_arch_or_rank_deficient"`, `R_rigid = sorted(A \ V_stress_0)` (if `V_stress_0` available, else `[]` if Step 1 failed — wait: if `V_stress_0` available, `R_rigid = sorted((A \ V_stress_0) ∪ D_2_peeled)`).
   - **Step 7 (`[V]` Exact `Fraction` Full-Segment `rho_indiv`):** Executed identically on BOTH Step 6A and Step 6B over `R_rigid` (`step7_status = "skipped_empty_R"` iff `len(R_rigid) == 0`, else `"ok"`).

---

## 3. Exact Run Matrix, Seed Definitions & Required Run IDs

- **Arm 24A-Cert (`5` Required IDs):** `24A_cert_506_c22win` + `24A_cert_{t}` for `t ∈ T_24A = {506_freshwin, 697_c22win, 1261_uncon_win, 1483_d6_c22win}`.
- **Arm 24A-Buckle (`20` Required IDs):** Identical 5 slots per `t ∈ T_24A` (`ctrl_nokick`, `top1_2e3`, `top2_2e3`, `all_1e3`, `all_4e3`), EXCEPT `classify_unilateral_buckling_candidates` runs directly on **pre-`D_2`-peel** `(V_stress_0, E_stress_0, w_stress_0)` from Step 1 regardless of Step 6 Weyl pass (`S2-B5`, breaking `Trap 3`!). Planned upgrade set `U_24A` formed strictly AFTER Arm 24A-Cert completes (unconditionally all 4 `ctrl_nokick` + kicked runs with `c40_hi ≥ c_base_85_lo(t) - 1e-4 - 2e-7` OR `n_rat_stiemke_f64 == 0`).
- **Arm 24B (`16` Required IDs at `n = 1483`):** Identical 12 paired `$D_6$`/`uncon` runs (verifying bit-exact solver-entry SHA-256 on all 6 shared starts) + 4 `symbrk` runs + `U_24B_d6` (all 7 `$D_6$` candidates) + `U_24B_uncon` (`c40_hi ≥ max_lo(S_uncon_40) - 1e-5 - 2e-7`).
- **Arm 24C (`32` Required IDs across `n ∈ {697, 1165, 1395, 1573}`):**
  Exact 8 required `run_id`s `24C_{n}_{seed_name}` using exact integer `exact_a2_diameter_peel(uv30, n, max_steps=10)`:
  1. `s0_a2disk_concentric_rings`: count-matched 2-ring construction (`m_1 = max(6, floor(2π(R_0 - 0.98)/1.04))`, `m_2 = max(6, floor(2π(R_0 - 0.10)/1.04))`, `n_core = max(7, n - m_1 - m_2)`, `r_1 = r_core_max + 0.95`, `r_2 = r_1 + 0.92`, 25-step `Ψ_soft` + `sigma = 1e-3`).
  2. `s1_hex_lenticular_arcs`: `$H_M$` (`M ≤ floor(R_0 - 0.25)`, `1 + 3M(M+1) ≤ n - 6`), outer rings `r_k = (√3/2)M + 0.88 + 0.45 k`, `Δθ_k = 2 arcsin(min(0.99, 0.96/(2 r_k)))`, clearance `≥ 0.94`, **evenly strided** selection `[ring_ok[floor(t * len / rem)]]` on the final partial ring + 25-step `Ψ_soft` + `sigma = 1e-3`.
  3. `s2_grid228_peel_1e3`: `exact_a2_diameter_peel` (`center_uv30`, `max_steps=10`) + `sigma = 1e-3`.
  4. `s3_grid228_w1`: center-based `grid228` cut + `sigma = 0.02`.
  5. `s4_grid228_w2`: center-based `grid228` cut + `sigma = 0.02` (independent RNG stream).
  6. `s5_armchair_1e3`: center-based armchair `(0.5, 0.0)` cut + `sigma = 1e-3`.
  7. `s6_armchair_008`: center-based armchair `(0.5, 0.0)` cut + `sigma = 0.008`.
  8. `s7_radial_bow_1e3`: `exact_a2_diameter_peel` recentered, radially bowed `r ← r(1 - 0.006(r/R_max)^2)` + `sigma = 1e-3`.
- **Arm 24D (`24D-1` & `24D-2`):** Identical to `v5` §3.5.

---

## 4. Mutually Exclusive, Exhaustive Single-Witness Pre-Registered Decision Gates (`First Match Wins`, `S2-B6`)

Helper predicates on Stage-2 record `rec`:
- `oracle85_ok(rec)`: `rec["oracle85_valid"] == True` AND `(rec["step7_status"] == "skipped_empty_R" if rec["n_outside_core"] == 0 else rec["step7_status"] == "ok")`.
- `rigid_cert_ok(rec)`: `oracle85_ok(rec) and rec["step6_status"] == "certified"`.

### Gate 24A (Thresholds Identical to `v5`: `+1e-5`, `1e-6`, `|R| ≥ 5`)
1. **`UNRESOLVED_Arm24A_MissingRunOracleOrInterval [E]`:** Missing required `24A-Cert`/`24A-Buckle` ID (not intentionally skipped), OR dispatched run fails `Q = 2^40` `exact_valid`, OR missing `ctrl_nokick` in `U_24A`, OR ANY run in `T_24A ∪ U_24A` fails `oracle85_ok`, OR any kicked `cmp_ge(c85(uid), c_base(t) + 1e-5)` / `cmp_ge(c85(uid), c_ctrl(t) + 1e-5)` returns `"UNRESOLVED_INTERVAL"`.
2. **`SUPPORT_H24_4_BucklingImproves_FullLabelledNearCore [V/E-hp]`:** (1) fails, AND for some `t ∈ T_24A`, kicked `uid ∈ U_24A(t)` satisfies `c85_lo(uid) ≥ c_base_hi(t) + 1e-5` AND `c85_lo(uid) ≥ c_ctrl_hi(t) + 1e-5` AND `rigid_cert_ok(uid)` AND `core_kind(uid) == "first_order_rigid_full_Vstress"` (`n_d2_peeled == 0`, `n_outside_core == 0`).
3. **`PARTIAL_H24_4_BucklingImprovesDefect_VerifiedPorous [V/E]`:** (1)–(2) fail, AND for some `t ∈ T_24A`, kicked `uid ∈ U_24A(t)` satisfies `c85_lo(uid) ≥ c_base_hi(t) + 1e-5` AND `c85_lo(uid) ≥ c_ctrl_hi(t) + 1e-5` AND `n_outside_core(uid) ≥ 1` AND `n_certified_mobile(uid) ≥ 1`.
4. **`SUPPORT_H24_1_and_H24_5_CertifiedPorousRigidSubcores [V/E-hp]`:** (1)–(3) fail, AND on all 4 `t ∈ T_24A` `rigid_cert_ok(certs_24a[t])` with `n_outside_core ≥ 5` and `max rho_lo ≥ 1e-6`, AND at least one `t` has `n_unilateral_open ≥ 1`, AND every kicked `uid ∈ U_24A(t)` satisfies `c85_hi(uid) < c_base_lo(t) + 1e-5` AND `rigid_cert_ok(uid)` with `n_outside_core ≥ 5` and `n_certified_mobile ≥ 1`.
5. **`INCONCLUSIVE_Arm24A_MixedOrRankDeficientOrControlMatched [E]`:** Exact complement of (1)–(4).

### Gate 24B (Thresholds Identical to `v5`: `ε = Fraction(1, 10**5)`)
1. **`UNRESOLVED_Arm24B_MissingRunOracleOrInterval [E]`:** `not d6_fit_ok`, OR any of 16 required `24B` runs missing or `!exact_valid`, OR `len(U_24B_d6) != 7`, OR `len(U_24B_uncon) == 0`, OR ANY run in `U_24B_d6 ∪ U_24B_uncon` fails `oracle85_ok`, OR `unc_max` straddles `d6_max + ε`, OR (when `unc_max_hi < d6_max_lo + ε`) ANY `r ∈ U_24B_d6` straddles `d6_max - ε` or `unc_max - ε`.
2. **`FALSIFY_D6_RecordSuperiority_Caveat6Closed [V]`:** (1) fails, AND `unc_max_lo ≥ d6_max_hi + ε`.
3. **`D6_SingleWitness_FullLabelledNearCore_Lead [V/E-hp]`:** (1)–(2) fail (`unc_max_hi < d6_max_lo + ε`), AND some `r ∈ S_d6_near` satisfies `c85_lo(r) ≥ unc_max_hi - ε` AND `rigid_cert_ok(r)` AND `core_kind(r) == "first_order_rigid_full_Vstress"` (`n_d2_peeled == 0`, `n_outside_core == 0`).
4. **`POROUS_D6_RecordLeadOrTie_H24_3_Undermined [V/E]`:** (1)–(3) fail, AND `len(S_d6_near) > 0`, AND every `r ∈ S_d6_near` satisfies `n_outside_core(r) ≥ 1` AND `n_certified_mobile(r) ≥ 1`.
5. **`INCONCLUSIVE_Arm24B_MixedCoverageOrUnverifiedMobility [E]`:** Exact complement of (1)–(4).

### Gate 24C (100% Verbatim From `v5`: `0.295` at `697`, `0.230` & `0.250` at `1573`)
1. `UNRESOLVED_Arm24C_MissingControlTestOrInterval [E]`
2. `INCONCLUSIVE_Control697Failed [E]` (`c697_hi < 295/1000`)
3. `ATTAINED_1573_Above_025_Supports_H24_4 [V/E]` (`c697_lo ≥ 295/1000` and `c1573_lo ≥ 250/1000`)
4. `PERSISTENT_1573_Below_023_ConsistentWith_H24_6 [E]` (`c697_lo ≥ 295/1000` and `c1573_hi < 230/1000`)
5. `INTERMEDIATE_1573_023_to_025 [V/E]` (`c697_lo ≥ 295/1000`, `c1573_lo ≥ 230/1000`, `c1573_hi < 250/1000`).
