# Cycle 27 Track 27-2 — Pre-Registered Empirical Specification (`audit_c27_stiemke_buckling_deconfounded_pockets.py`)

**Spec ID:** `cycle27_stiemke_buckling_deconfounded_pockets_v1`  
**Base Commit:** `research/cycle27 @ 179491f3828ab3668994a08aaeb0c3dc2c1d84af`  
**Output Artifacts (strictly two files):**
- `experiments/results/cycle27_stiemke_buckling_deconfounded_pockets.json`
- `experiments/results/cycle27_stiemke_buckling_deconfounded_pockets_coords.json.gz`

---

## 1. Hard Firewall, Allowlist, & Numerical Hygiene Invariants

1. **Holdout Firewall (`confirm_peeks = 1`):**
   - `N_CONFIRM = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` MUST NEVER be evaluated, optimized, inspected, or loaded at runtime; every public entry point enforces `assert n not in N_CONFIRM` (runtime guard verified in `ST-1`).
   - `experiments/results/cycle19_witnesses_and_coords.json.gz` MUST NEVER be opened, read, decompressed, hashed, or stat-probed.
   - Do **not** embed `N_CONFIRM` as an unused list in output metadata if unnecessary; store only `"holdout_status": {"confirm_peeks": 1, "evaluated_confirm_sizes": []}`!
2. **SHA-256 Pinned Pre-Open Allowlist (`PINNED_ALLOWLIST`, strictly 5 files; symlink-checked, disabled in `--smoke-test`):**
   - `experiments/results/cycle20_u8_highprec_coords.json.gz`: `daceac01b344cfe6a4160d858f650ad5365ac9640eb47b276966fd96cc29b080`
   - `experiments/results/cycle23_converged_kkt_arch_coords.json.gz`: `8a87f9f22a5a82e6d246ad7069d05a7f83ae40111bfafc75ddfe321025c7ccfb`
   - `experiments/results/cycle24_stiemke_buckle_cap_coords.json.gz`: `7e80c9a7d37c0e5ef73a4e81f52959a4bfb7a23394202a78c77955984f5a7a37`
   - `experiments/results/cycle25_postgn_chiral_pockets_coords.json.gz`: `e923eb8847a65e7c001cbd44acbf4e0ab15e96ff69f763142115c9eebc92993b`
   - `experiments/results/cycle26_stiemke_connelly_pockets_coords.json.gz`: `53dd3199a0c588f6d6e092286bead5f66a92e40e362f3a55291aae9101a034c9`
3. **Warning & SciPy 1.18.1 HiGHS Policy:**
   - Global `warnings.simplefilter("error")`; **strictly narrow** `warnings.filterwarnings("ignore", message=_HIGHS_CROSSOVER_REGEX, category=OptimizeWarning)` ONLY around HiGHS calls when `run_crossover="off"` (never global `ignore`); never pass `threads=1` to `linprog` options. Record `unexpected_warnings_count == 0`.
4. **Exact Big-Integer & Outward `mpmath.iv` Certification (`mp.dps = 100`):**
   - Every certified coordinate set at `Q = 2^{40}` or `Q = 10^{85}` computes exact integer `min_d2_int`, `max_d2_int` (via translation-safe exact all-pairs big-int check with distinct seeds `i0 != j0` and zero float collision), checks `min_d2_int >= Q^2`, and produces exact `Fraction` outward interval `[c_lo_frac, c_hi_frac]` bracketing `sqrt((2*sqrt(3)/pi)*n) - sqrt(max_d2_int / min_d2_int)` with `c_lo_frac <= c_exact <= c_hi_frac` (`exact_valid == True`).
   - All decision gates use **strict outward-interval arithmetic** on exact `Fraction` pairs:
     - `X > Y + δ` is **TRUE** iff `X_lo > Y_hi + δ`; **FALSE** iff `X_hi <= Y_lo + δ`; otherwise **STRADDLE** (routed to the gate's `[U]` straddle branch!).
     - `X >= Y - δ` is **TRUE** iff `X_lo >= Y_hi - δ`; **FALSE** iff `X_hi < Y_lo - δ`; otherwise **STRADDLE**.
     - For `K = 3` replicates `[lo_k, hi_k]`, median interval is `[sorted(lo)[1], sorted(hi)[1]]` and max interval is `[max(lo), max(hi)]` (both provably sound outward enclosures).

---

## 2. Arm 27A — Resolving the `10^{-23}` GN Wall & Controlled Connelly Buckling Escapes (`10` Targets)

### 2.1 Target Roster (`9` Stationarity Candidates + `1` Negative Stationarity Control)

| Target ID | Role | Source File & Certificate Path | `n` | Format |
| :--- | :--- | :--- | ---: | :--- |
| `217_c0` | Candidate | `cycle20_u8_highprec_coords.json.gz` → `C15_n217_a2_reul3_1` | `217` | `c20_q85` |
| `506_c22win` | Candidate | `cycle23_converged_kkt_arch_coords.json.gz` → `certificates.arm2a_n506_c22win_q40` | `506` | `c23_q40` |
| `506_freshwin` | Candidate | `cycle23_converged_kkt_arch_coords.json.gz` → `certificates.arm2b_n506_fresh_winner_q40` | `506` | `c23_q40` |
| `697_c22win` | **Neg-Stationarity Control** | `cycle23_converged_kkt_arch_coords.json.gz` → `certificates.arm2a_n697_c22win_q40` | `697` | `c23_q40` |
| `c25_winner_697` | Candidate | `cycle25_postgn_chiral_pockets_coords.json.gz` → `certificates.25B_winner_n697_q40` | `697` | `c25_str` |
| `26C_n1165` | Candidate | `cycle26_stiemke_connelly_pockets_coords.json.gz` → `certificates.26C_winner_n1165_q40` | `1165` | `c25_str` |
| `26C_n1395` | Candidate | `cycle26_stiemke_connelly_pockets_coords.json.gz` → `certificates.26C_winner_n1395_q40` | `1395` | `c25_str` |
| `1483_uncon_c24win` | Candidate | `cycle24_stiemke_buckle_cap_coords.json.gz` → `certificates.24A_bkl_1483_d6_c22win_ctrl_nokick` | `1483` | `c24_str` |
| `c25_winner_1573` | Candidate | `cycle25_postgn_chiral_pockets_coords.json.gz` → `certificates.25B_winner_n1573_q40` | `1573` | `c25_str` |
| `26C_n1573` | Candidate | `cycle26_stiemke_connelly_pockets_coords.json.gz` → `certificates.26C_winner_n1573_q40` | `1573` | `c25_str` |

### 2.2 Pipeline Per Target
1. **Base exact certification:** Decode exact coordinates, certify exact `c_base` (`c_base_lo_frac`, `c_base_hi_frac`, `exact_valid`), and persist base frame if needed (`27A_base_<cid>`).
2. **Direct `pool(1e-6)` + `safe_chord_gn(rcond=1e-9, step_guard=1e-3)` + Residual-First Adaptive Batch Drop:**
   - Extract active pool `|d - 1| <= 1e-6` (struts) and `|D - d| <= 1e-6` (cables); run iterative peeling of degree-`< 3` free vertices; run `safe_chord_gn` (100-digit `mpmath` residuals, float64 `pinv(J, rcond=1e-9)` with step-norm divergence guard `max_abs_dz * max_res <= 1e-3` halving step if exceeded, Jacobian refresh every 6 steps).
   - If `max_res >= 1e-70`, sort candidate edges strictly by **largest residual first** `(-rf, w_ms)` and drop `k_batch = 6` edges when `max_res > 1e-18` (else `k_batch = 1`), up to `max_drops = 48` total dropped edges. Record `gn_converged = (max_res < 1e-70)`, `max_res_final`, `n_drops`, `n_batch_passes`.
   - Persist converged `Q = 10^{85}` shell coordinates `27A_gn85_<cid>` and active `(struts_core, cables_core)` for every target with `gn_converged == True`.
3. **Stall-Free Stiemke `confirm` & Exact Rank/Prestress Analysis:**
   - Run direct `_stall_free_confirm_loop_norm` on the converged `Q = 10^{85}` geometry. Record `confirm_status` (`ok_below_1e7`, `failed_eplus_empty`, etc.), `v_core`, `s_core`, `c_core`, `omega_rat_str`, and both exact $\mathbb{F}_p$ rank (`p = 10^9 + 7` and `p = 10^9 + 9`, dual-prime check) and float64 SVD rank (`tol = 1e-9 * s_vals[0]`, `d_f = 2*|V_core| - 3 - rank_tol_f64`).
   - Whenever `confirm_status == "ok_below_1e7"`:
     - If `d_f == 0`: attempt Branch Ib uncontracted Weyl–Farkas certification with `rcond = 1e-9` stress refinement; persist `omega_rat_str` and exact rational stress residuals.
     - Compute reduced Connelly prestress quadratic form $Q_\omega(v)$ on the flex/soft subspace (exact Virial rotational zero-mode residual `vrot_err <= 1e-10` required!) and solve the exact `Tensegrity2` blocking LP for `beta_star = max_{ω ∈ W_+} Q_ω(v_min)` (with `min_eig_Q_ipm` also recorded separately).
4. **Controlled Saddle-Escape Experiment (Triggered on EVERY Candidate Target with `confirm_status == "ok_below_1e7"`, `omega_status == "ok"`, `vrot_err <= 1e-10`, and `beta_star < -1e-7`):**
   - Compute exact quadratic buckling mode `(v_min, a_opt)` (`‖v_min‖_2 = 1`, `v_min ⊥ se(2)`) and evaluate step `t_kick = 2e-3` in **both** orientations:
     - `kick_pos`: `P_core + t_kick * v_min + 0.5 * t_kick^2 * a_opt` (extended to peeled rattlers by keeping rattlers fixed)
     - `kick_neg`: `P_core - t_kick * v_min + 0.5 * t_kick^2 * a_opt`
   - Let `kick_disp_norm = ‖t_kick * v_min + 0.5 * t_kick^2 * a_opt‖_2` (evaluated on the positive orientation; verify `kick_disp_norm > 0`).
   - Construct a **matched-norm deterministic random control kick** `kick_rand` on `V_core`: draw `u_raw ~ N(0, I)` using `deterministic_seed("27A_randkick", cid)`, project orthogonally onto `se(2)^⊥` on `V_core`, rescale to exact `‖u_rand‖_2 == kick_disp_norm`, and form `P_core + u_rand`.
   - Pass all three perturbed frames (`kick_pos`, `kick_neg`, `kick_rand`) through the **identical** `r0 = 0.02, max_iter = 120` SLTP (`D2_hybrid_v2` damped schedule, `G1_pinned3dof`) + exact cross-multiplied monotonic `Q = 2^{40}` polish.
   - **Mandatory Persistence:** Persist ALL THREE `Q = 2^{40}` coordinate frames (`27A_kick_pos_<cid>_q40`, `27A_kick_neg_<cid>_q40`, `27A_kick_rand_<cid>_q40`) in `cycle27_stiemke_buckling_deconfounded_pockets_coords.json.gz` with exact `c_lo_frac`, `c_hi_frac`, `exact_valid`. Define `c_kick_best = max_interval(kick_pos, kick_neg)` (`lo = max(lo_pos, lo_neg)`, `hi = max(hi_pos, hi_neg)`).

---

## 3. Arm 27B — De-Confounded Micro-Odd × Phase × Hull-Peel × Schedule Factorial (`120` Runs)

- **Dev Sizes (explicitly disjoint from `N_CONFIRM`):** `n ∈ {697, 1165, 1395, 1573}`.
- **Fixed Baseline Geometry (`G1_pinned3dof`):**
  1. `ctrl_peel10_s2_bow004`: `_exact_a2_diameter_peel(center_uv30, n, max_steps=10)` + `bow_004` (`beta3 = 0`).
  2. `ctrl_peel18_b3_000`: `_peel_18_exact_hull(n + 18 -> n)` + `bow_004` (`beta3 = 0`, `phi3 = π/6`) — **exact ablated control**.
  3. `micro3_h025_pi6`: `_peel_18_exact_hull(n + 18 -> n)` + `bow_004`, `beta3 * D/2 = 0.025`, `phi3 = π/6`.
  4. `micro3_h050_pi6`: `_peel_18_exact_hull(n + 18 -> n)` + `bow_004`, `beta3 * D/2 = 0.050`, `phi3 = π/6`.
  5. `micro3_h075_pi6`: `_peel_18_exact_hull(n + 18 -> n)` + `bow_004`, `beta3 * D/2 = 0.075`, `phi3 = π/6`.
  6. `micro3_h100_pi6`: `_peel_18_exact_hull(n + 18 -> n)` + `bow_004`, `beta3 * D/2 = 0.100`, `phi3 = π/6`.
  7. `micro3_h025_pi12`: `_peel_18_exact_hull(n + 18 -> n)` + `bow_004`, `beta3 * D/2 = 0.025`, `phi3 = π/12`.
  8. `micro3_h050_pi12`: `_peel_18_exact_hull(n + 18 -> n)` + `bow_004`, `beta3 * D/2 = 0.050`, `phi3 = π/12`.
- **Replicates & Schedule Pairing (`96 + 24 = 120` Runs Total):**
  - **Primary (`96` runs):** `4` sizes × `8` cells × `K = 3` deterministic jitter replicates (`k_rep ∈ {0, 1, 2}`, `sigma = 1e-3`, seed `deterministic_seed("27B", n, cell, k_rep)`) under `D2_hybrid_v2(r0=0.08, max_iter=220)`.
  - **Paired Gentle-Schedule Control (`24` runs):** `4` sizes × `6` cells (`{ctrl_peel18_b3_000, micro3_h025_pi6, micro3_h050_pi6, micro3_h075_pi6, micro3_h100_pi6, micro3_h050_pi12}`) × `k_rep = 0` sharing **bit-exact identical initial seed array** (`init_array_sha256` equality enforced!) under `Gentle_D2(r0=0.02, r_max=0.04, max_iter=260)`.
- **Certification & Persistence:** Every run receives exact cross-multiplied monotonic `Q = 2^{40}` polish (`c_lo_frac`, `c_hi_frac`, `exact_valid`); compute support Fourier spectrum `k = 1..400` on the best run per `(n, cell)` (32 spectra); persist the best `Q = 2^{40}` coordinate winner per size (`27B_winner_n<n>_q40`) plus the overall `n = 1573` best per `phi3 = π/6` amplitude (`27B_n1573_<cell>_best_q40`).

---

## 4. Arm 27C — Non-Self 1D Vacancy-Glide, Pocket Topology, & Large-$n$ Relative Grain Quotients

### 4.1 Non-Self 1D $A_2$ Chain-Glide Expulsion (`42` Trials: `217_c0` × `18`, `506_freshwin` × `24`)
- **Base Frames:** Exact pinned `25A_base_217_c0` (`n = 217`, `3` strict-interior mobile sites) and `25A_base_506_freshwin` (`n = 506`, `4` strict-interior mobile sites) decoded from `cycle25_postgn_chiral_pockets_coords.json.gz`. Compute fresh matched baseline exact `det2 > 0` strict-interior Step-7 mobility (`n_int_mob_base`, `base_step7_status == "ok"` required) and persist `27C_base_step7_<bname>`.
- **Non-Self 1D $A_2$ Ray Glide Protocol (6 lattice rays `θ_r = r * π/3`, `r ∈ {0..5}` per site = `42` deterministic slots):**
  1. Starting from `v_rat`, trace a discrete chain of nearest neighbors along ray `e_r = (cos θ_r, sin θ_r)` (cone `⟪u, e_r⟫ ≥ 0.85`, step `0.85 ≤ dist ≤ 1.35`) until reaching the last site `v_end` strictly inside `conv(E_base)` before the hull boundary.
  2. Propose a candidate insertion position `z_target` near the peripheral vacancy notch of `v_end` strictly satisfying **both**:
     - **Non-self exclusion:** `dist(z_target, P_base[v_rat]) >= 1.0`, AND
     - **Hull containment:** `max_{q ∈ P_base \ {v_rat}} dist(z_target, q) <= D_base`.
     (If no valid chain/notch exists along ray `r`, mark `dispatch_status = "no_valid_ray_target"`.)
  3. Shift each chain site one hop inward toward `v_rat` (filling `v_rat`!) and insert the freed point at `z_target`.
  4. **Local Frozen-Hull Min-Separation LP (Zero Global `1/d_min` Blowup!):** Holding extreme hull vertices `E_base` fixed and bounding displacements `|dx_i|, |dy_i| <= 0.25` on the chain + 1-ring neighborhood, solve a HiGHS LP maximizing minimum pairwise separation `t` subject to linearized distance `>= t` and active cable distance `<= D_base`. Iterate up to `5` sequential LP steps.
  5. **Strict Qualification Guard (No Dilation):** Compute raw unscaled `d_min_post_lp`, `d_max_post_lp`. If `d_min_post_lp < 0.985` or `d_max_post_lp > D_base * 1.005`, mark `dispatch_status = "infeasible_local_glide"` and do **NOT** globally rescale or run SLTP!
  6. Qualifying slots (`d_min_post_lp >= 0.985` and `d_max_post_lp <= D_base * 1.005`) run `r0 = 0.02, max_iter = 160` SLTP (`G1_pinned3dof`) + exact monotonic `Q = 2^{40}` polish + matched exact `det2 > 0` strict-interior Step-7 mobility check (`n_int_mob_after`), persisting `27C_glide_<slot_id>_q40`.

### 4.2 Exact `Q = 10^{85}` `IsPocketSwitchFamily`, Relative Grain Quotient (`27-1A`), & Connected-Component Check
- Runs on **EVERY** Arm 27A candidate target achieving `confirm_status == "ok_below_1e7"` (on its converged `27A_gn85_<cid>` shell).
- **Exact `IsPocketSwitchFamily` (`Q = 10^{85}`):** Identify strict-interior mobile sites (`step7` mobility with exact `det2 > 0`), select maximal mutually non-interfering independent pocket subset `k_indep` (bounded at `k_cap = 6` for `2^k <= 64` explicit exact-integer configuration checks; record both total `k_total_indep` and explicitly certified `2^{k_cert}` non-congruent configurations via exact `Q = 10^{85}` canonical distance-multiset fingerprints + `hullIsoCard(E_exact)`).
- **Exact Relative Shell-Defect Grain Quotient (`g_cov_rel`, matching Track 27-1A `prod_pocket_card_le_twelve_mul_grains_of_shell_defect`):**
  - On the converged `Q = 10^{85}` shell `B`, extract exact unit triangles via exact `Q = 10^{85}` check (`|d^2 - 1| <= 1e-60`; also report float64 `1e-5` diagnostic count separately).
  - Partition `unitTriangles(B)` into maximal $A_2$-lattice-aligned grains `K_0, K_1, ...` (`|T_1(K_j)|` descending), verifying exact lattice coordinates `‖v - (o_j + a e_{1,j} + b e_{2,j})‖ <= 1e-30` on every grain vertex (`exact_a2_grain_ok == True`).
  - Record **both** Cycle 26's global cover `g_cov_global` (`2n - 2 <= |T_1(K_0)| + |⋃_{j<g} T_1(K_j)|`) AND Cycle 27's relative shell-defect cover `g_cov_rel`: smallest `g >= 1` satisfying `|T_1(B) \ ⋃_{j<g} T_1(K_j)| + 6 * ∑_{i<k_cert} sz_i < |T_1(K_0)|` (with `sz_i = 1` for single-vertex pockets; `None` if unreachable).
- **Connected-Component Segment-Barrier Diagnostic:** For each certified pocket `i = 1..k_cert` with state pair `(z_i^{(0)}, z_i^{(1)})`, sample `201` uniform convex-combination points along the segment `[z_i^{(0)}, z_i^{(1)}]` and record `min_seg_dist_to_B` (`>= 1 - 1e-12` confirms single path-connected continuous rattler cell; `< 1 - 1e-6` flags a genuine disconnected barrier!).

---

## 5. Pre-Registered Exhaustive Exact-`Fraction` Decision Gates

### `Gate 27A-CoreBuckling` (9 Candidate Targets + `697_c22win` Control)
- Let `n_cand_confirm` = count of candidate targets (`9` total, excluding `697_c22win`) with `gn_converged == True` AND `confirm_status == "ok_below_1e7"`.
- Let `kick_targets` = candidate targets triggering the controlled buckling kick (`confirm_status == "ok_below_1e7"`, `omega_status == "ok"`, `vrot_err <= 1e-10`, `beta_star < -1e-7`).
- Check integrity first: any missing/invalid base `exact_valid == False`, any missing/unpersisted/invalid kick frame (`kick_pos`, `kick_neg`, `kick_rand`), or any outward-interval straddle on `c_kick_best > c_base + 1/1000000` or `c_kick_best > c_rand + 1/1000000` for any `t ∈ kick_targets` → **Branch 3 (`STRADDLE_OR_INVALID_ORACLE_27A [U]`)**.
- Otherwise (all bases/kicks valid, zero straddles):
  - **Branch 1 (`UNIVERSAL_CORE_AND_VALIDATED_BUCKLING [V]`):** `n_cand_confirm >= 7`, `697_c22win.confirm_status != "ok_below_1e7"`, AND `>= 2` targets in `kick_targets` satisfy **both** `c_kick_best_lo > c_base_hi + 1/1000000` AND `c_kick_best_lo > c_rand_hi + 1/1000000`.
  - **Branch 2 (`CORE_UNLOCKED_MARGINAL_OR_NOISY_KICK [V/E]`):** `n_cand_confirm >= 7`, `697_c22win.confirm_status != "ok_below_1e7"`, AND `< 2` targets in `kick_targets` beat both base and matched-norm random kick by `> 10^{-6}`.
  - **Branch 4 (`RESIDUAL_GN_OR_CONFIRM_SHORTFALL [E]`):** Exhaustive complement (`n_cand_confirm < 7` or `697_c22win.confirm_status == "ok_below_1e7"`).

### `Gate 27B-DeconfoundedOdd` (`120`-Run Factorial)
- Check integrity first: any of the `120` runs missing or `exact_valid == False`, any `init_array_sha256` mismatch among the `24` paired `Gentle` vs `D2` (`k_rep = 0`) seeds, or any outward-interval straddle on ANY of the comparisons below → **Branch 3 (`STRADDLE_OR_INELIGIBLE_27B [U]`)**.
- For each `n ∈ {697, 1165, 1395, 1573}`, let `[M_lo(n, cell), M_hi(n, cell)]` be the sound outward median interval across `K = 3` primary `D2` runs, let `[M_odd_max_lo(n), M_odd_max_hi(n)]` be the sound outward max across `{micro3_h025_pi6, micro3_h050_pi6, micro3_h075_pi6, micro3_h100_pi6}`, and let `[B_1573_lo, B_1573_hi]` be the sound outward max across all `D2` runs at `n = 1573`.
- Otherwise (`120/120` valid, zero straddles):
  - **Branch 1 (`CONFIRMED_AXIS_ALIGNED_MICRO_ODD_ADVANTAGE [V]`):**
    - `M_odd_max(n) > M(n, ctrl_peel18_b3_000) + 2/1000` holds on `>= 3/4` sizes **including `n = 1573`**, AND
    - `M(1573, micro3_h050_pi6) > M(1573, micro3_h050_pi12) + 1/100`, AND
    - `B_1573 >= 255/1000` (`B_1573_lo >= 255/1000`).
  - **Branch 2 (`PEEL18_DOMINATED_NULL_ODD_EFFECT [V]`):**
    - `M(n, ctrl_peel18_b3_000) > M(n, ctrl_peel10_s2_bow004) + 5/1000` holds on `>= 3/4` sizes, AND
    - `M_odd_max(n) > M(n, ctrl_peel18_b3_000) + 2/1000` holds on `< 3/4` sizes (or fails at `n = 1573`).
  - **Branch 4 (`MIXED_SIZE_OR_SCHEDULE_INTERACTION [E]`):** Exhaustive complement (note Branch 1 and Branch 2 are strictly mutually exclusive by the `M_odd_max` `>= 3/4` + `n = 1573` predicate!).

### `Gate 27C-GlideAndRelativePockets` (`42` Glide Trials + Scaled Exact Relative Pockets)
- Check integrity first: either matched baseline (`217_c0`, `506_freshwin`) fails `base_step7_status == "ok"` or `exact_valid == False`, any slot has an invalid `dispatch_status` or `exact_valid == False` on a qualifying slot or violates `dist_orig >= 1.0` on a dispatched glide, any exact `Q = 10^{85}` pocket family or `exact_a2_grain_ok` fails validation, or any qualifying glide straddles `c_hi_frac >= c_base_lo - 1/100000` → **Branch 3 (`STRADDLE_OR_BASELINE_FAIL_27C [U]`)**.
- Otherwise (all baselines/slots/pockets valid, zero straddles):
  - **Branch 1 (`EXPULSION_REDUCES_MOBILITY_WITHOUT_DEFECT_LOSS [V]`):** At least `1` qualifying non-self (`dist_orig >= 1.0`) 1D glide slot on `217_c0` or `506_freshwin` satisfies `c_slot_lo >= c_base_hi - 1/100000` AND `n_int_mob_after < n_int_mob_base`.
  - **Branch 2 (`TRAPPED_RATTLERS_AND_SCALED_ASYMMETRIC_POCKETS [V]`):** Zero qualifying non-self glide slots reduce mobility within `10^{-5}` defect, `>= 5` distinct targets (spanning `>= 3` distinct `n` values including `>= 1` target with `n >= 1165`) certify exact `Q = 10^{85}` `IsPocketSwitchFamily` with `k_cert >= 3` and `hull_iso_card == 1` (with `>= 1` target achieving `k_cert == 6`, `64/64` non-congruent), AND exact `g_cov_rel` (`27-1A`, `|d^2 - 1| <= 1e-60`) is non-`None` on `>= 5` targets including `217_c0` and `506_c22win`.
  - **Branch 4 (`PARTIAL_POCKET_SCALING_OR_DIAGNOSTIC [V/E]`):** Exhaustive complement.

---

## 6. Mandatory Zero-I/O Smoke Suite (`--smoke-test`, `SMOKE_ALLOWED_NS = {4, 5, 6, 7, 19, 37, 74, 91}`)

1. **`ST-1`:** `N_CONFIRM` runtime tripwire (`assert n not in N_CONFIRM` raises on all 10 holdout sizes) + allowlist/symlink pre-open firewall check + zero disk reads/writes during `--smoke-test`.
2. **`ST-2`:** `safe_chord_gn(rcond=1e-9, step_guard=1e-3)` convergence (`< 1e-70`) & step-guard non-explosion on synthetic perturbed rank-deficient (`d_f = 1`) `n = 19` cluster.
3. **`ST-3`:** Pure-strut Virial impossibility + Connelly `beta_star < 0` controlled kick vs matched-norm random orthogonal control kick (`‖u_rand‖_2 == kick_disp_norm`, `u_rand ⊥ se(2)`) + full `Q = 2^{40}` frame persistence check on synthetic `n = 19` buckled fixture.
4. **`ST-4`:** `_peel_18_exact_hull` (`beta3 = 0` vs `beta3 > 0`, `phi3 = π/6` vs `π/12`) determinism, bit-exact `init_array_sha256` pairing between `D2` and `Gentle`, and cross-multiplied monotonic `Q = 2^{40}` polish on `n = 37`.
5. **`ST-5`:** Non-self (`dist_orig >= 1.0`, zero `1/d_min` blowup, `infeasible_local_glide` guard) 1D chain glide & 201-point segment-barrier check on synthetic `n = 37` vacancy.
6. **`ST-6`:** Exact `Q = 10^{85}` `IsPocketSwitchFamily` + exact `g_cov_rel` (`6 ∑ sz_i + |T₁(B) \ U| < |T₁(K₀)|`) check on a synthetic `n = 37` crystal where `g_cov_global = None` while `g_cov_rel = 1`!
7. **`ST-7`:** Exhaustive mutual-exclusion, invalid-oracle, and outward-interval straddle unit tests covering all 4 branches of `Gate 27A`, `Gate 27B`, and `Gate 27C` under `warnings.simplefilter("error")`.
