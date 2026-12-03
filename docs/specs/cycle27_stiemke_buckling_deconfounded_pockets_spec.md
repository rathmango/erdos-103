# Cycle 27 Track 27-2 — Pre-Registered Empirical Specification (`audit_c27_stiemke_buckling_deconfounded_pockets.py`, v2)

**Spec ID:** `cycle27_stiemke_buckling_deconfounded_pockets_v2`  
**Base Commit:** `research/cycle27 @ 179491f3828ab3668994a08aaeb0c3dc2c1d84af`  
**Scope & Exposure Accounting (`assay` `I5`):** Development-set follow-up study (`N_CONFIRM` untouched; historical `confirm_peeks = 1` preserved with zero new peeks). Prior Stage 2 development-set pilot diagnostics on `{506, 697, 1483, 1573}` are recorded in `docs/debates/cycle27_abduction_debate.md` and carried into the Cycle 27 assay ledger.  
**Output Artifacts (strictly two files):**
- `experiments/results/cycle27_stiemke_buckling_deconfounded_pockets.json`
- `experiments/results/cycle27_stiemke_buckling_deconfounded_pockets_coords.json.gz`

---

## 1. Hard Firewall, Allowlist, & Exact Representation Contract

1. **Holdout Firewall (`confirm_peeks = 1`):**
   - `N_CONFIRM = frozenset({247, 264, 364, 384, 499, 517, 690, 704, 913, 928})` MUST NEVER be evaluated, optimized, inspected, or loaded at runtime. Every public geometry/experiment/gate entry point enforces an **unconditional** runtime guard `if n in N_CONFIRM: raise RuntimeError(f"Holdout size {n} forbidden")` (NOT `assert`, so `python -O` cannot strip it!).
   - `experiments/results/cycle19_witnesses_and_coords.json.gz` MUST NEVER be opened, read, decompressed, hashed, or stat-probed.
   - Output metadata stores only `"holdout_status": {"confirm_peeks": 1, "evaluated_confirm_sizes": []}`.
2. **SHA-256 Pinned Pre-Open Allowlist (`PINNED_ALLOWLIST`, strictly 5 files; symlink-checked before opening, disabled in `--smoke-test`):**
   - `experiments/results/cycle20_u8_highprec_coords.json.gz`: `daceac01b344cfe6a4160d858f650ad5365ac9640eb47b276966fd96cc29b080`
   - `experiments/results/cycle23_converged_kkt_arch_coords.json.gz`: `8a87f9f22a5a82e6d246ad7069d05a7f83ae40111bfafc75ddfe321025c7ccfb`
   - `experiments/results/cycle24_stiemke_buckle_cap_coords.json.gz`: `7e80c9a7d37c0e5ef73a4e81f52959a4bfb7a23394202a78c77955984f5a7a37`
   - `experiments/results/cycle25_postgn_chiral_pockets_coords.json.gz`: `e923eb8847a65e7c001cbd44acbf4e0ab15e96ff69f763142115c9eebc92993b`
   - `experiments/results/cycle26_stiemke_connelly_pockets_coords.json.gz`: `53dd3199a0c588f6d6e092286bead5f66a92e40e362f3a55291aae9101a034c9`
   - Scientific-notation integer scales (e.g. `"1e85"` in `c24_str` / `c25_str`) MUST be parsed **exactly** as `int` (`Decimal` / exact power-of-10 parser, zero `float` intermediate!).
3. **Warning & SciPy 1.18.1 HiGHS Policy:**
   - Global `warnings.simplefilter("error")`; **strictly narrow** `warnings.catch_warnings()` + `warnings.filterwarnings("ignore", message=_HIGHS_CROSSOVER_REGEX, category=OptimizeWarning)` ONLY around HiGHS calls using `run_crossover="off"`; NEVER pass `threads=1`. Record `scipy_version`, `mpmath_version`, and `unexpected_warnings_count == 0` (also counting unexpected warnings on error paths!).
4. **Similarity-Normalized Exact Ratio Validity vs Raw-Grid Unit Separation (`[V]` Contract):**
   - Because rounded integer grids (`Q = 2^{40}` or `Q = 10^{85}`) can perturb unit struts downward by 1 ULP (`s < Q^2` by `~10^{-12}` or `~10^{-85}`), EVERY coordinate certificate computes and records **two distinct explicit booleans**:
     1. **`exact_ratio_valid`** *(primary validity criterion for all exact certificates & gates)*: `n >= 2`, `len(xs) == len(ys) == n`, all coordinates exact Python `int`, `Q > 0`, and exact all-pairs arbitrary-precision integer minimum squared distance **`min_d2_int = s > 0`** (computed with zero uncertified float pruning and zero coordinate overflow via `(x_i - x_0, y_i - y_0)` translation). This certifies the **exact similarity-normalized real Euclidean unit-separated configuration** `P_norm = P_int / sqrt(s)` (having exact minimum distance `1` and exact diameter `D_norm = sqrt(b / s)` where `b = max_d2_int`).
     2. **`raw_grid_unit_sep`** *(transparent diagnostic field)*: `s >= Q^2` (recorded alongside exact `(s - Q^2) / Q^2` string; NOT required for `exact_ratio_valid`).
   - **Directed Interval Precision & Zero-Float `Fraction` Conversion:**
     - Explicitly set **`mpmath.iv.dps = 100`** (in addition to `mpmath.mp.dps = 100`).
     - Convert exact Python integers `n`, `s`, `b` directly into `mpmath.iv.mpf` (`iv.mpf(int_val)`), evaluate outward enclosure `[c_iv.a, c_iv.b]` for `sqrt((2*sqrt(3)/pi)*n) - sqrt(b / s)`, and convert the directed binary `mpf._mpf_` endpoints `(sign, man, exp, bc)` **directly to exact `fractions.Fraction`** (`(-1)^sign * man * 2^exp`) with **zero `float()` intermediate**!
     - Enforce `c_lo_frac <= c_hi_frac` (`exact_ratio_valid == False` if violated or nonfinite). Serialize exact `c_lo_frac` and `c_hi_frac` as exact `"num/den"` strings (plus human-readable 25-digit decimal previews).
   - **Exact Cross-Multiplied Monotonic `Q = 2^{40}` Polish:**
     - Given positive integer squared extrema `(s_old, b_old)` and `(s_new, b_new)`, accept a polish update strictly when `b_new * s_old < b_old * s_new` (strict improvement; ties `b_new * s_old == b_old * s_new` and worsening steps `>` retain the prior frame). Always recertify the final persisted integer coordinates.
   - **Total Outward-Interval Comparator Contract:**
     - Given exact `Fraction` intervals `X = [X_lo, X_hi]` and `Y = [Y_lo, Y_hi]` (`X_lo <= X_hi`, `Y_lo <= Y_hi`), let `L = X_lo - Y_hi`, `H = X_hi - Y_lo`:
       * Strict `X > Y + δ`: **TRUE** iff `L > δ`; **FALSE** iff `H <= δ`; **STRADDLE** otherwise (`L <= δ < H`).
       * Weak `X >= Y - δ`: **TRUE** iff `L >= -δ`; **FALSE** iff `H < -δ`; **STRADDLE** otherwise (`L < -δ <= H`).
       * Scalar weak `X >= T`: **TRUE** iff `X_lo >= T`; **FALSE** iff `X_hi < T`; **STRADDLE** otherwise (`X_lo < T <= X_hi`).
     - For `K = 3` valid intervals, sound outward median is `[sorted(lo)[1], sorted(hi)[1]]` and sound outward max is `[max(lo), max(hi)]`.
   - **Working Frame Consistency:** All downstream geometric analyses (active pools, Step-7 strict-interior mobility, hull, Arm 27A kicks, Arm 27C glides and pockets) operate in the **similarity-normalized unit-separated frame `P_base = P_int / sqrt(s)`** (exact `d_min(P_base) = 1.0`).

---

## 2. Arm 27A — Resolving the `10^{-23}` GN Wall & 2-vs-2 Controlled Connelly Buckling Escapes (`10` Targets)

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

### 2.2 Sealed Pipeline Per Target
1. **Base exact certification:** Decode exact integers, verify `exact_ratio_valid == True` (recording `raw_grid_unit_sep` separately), obtain exact `[c_base_lo_frac, c_base_hi_frac]`, and form normalized working array `P_base = P_int / sqrt(s)` (zero centroid).
2. **Direct `pool(1e-6)` + `safe_chord_gn(rcond=1e-9, step_guard=1e-3)` + Residual-First Adaptive Batch Drop:**
   - Extract active pool on `P_base`: struts `|d - 1| <= 1e-6`, cables `|D_base - d| <= 1e-6`; iteratively peel degree-`< 3` free vertices to obtain `(V_cur, S_cur, C_cur)`.
   - Run `safe_chord_gn` (100-digit `mpmath.mp` residuals `‖p_i - p_j‖^2 - 1` on struts and `‖p_i - p_j‖^2 - D^2` on cables with `D` as an explicit scalar unknown in `(p_V, D)` so diameter updates consistently at every step; float64 `pinv(J, rcond=1e-9)` refreshed every `6` steps; `max_iter = 24`; step-norm divergence guard `max_abs_dz * max_res <= 1e-3` halving step up to `max_halve = 10`, terminating the pass early if `max_halve` exceeded).
   - If `max_res >= 1e-70`, sort edges strictly by **largest residual first with deterministic tie-break** `(-rf, edge_type_rank, i, j)` (`edge_type_rank = 0` strut, `1` cable; zero unused `w_ms` dependency) and permanently remove `k_batch = min(6 if max_res > 1e-18 else 1, 48 - n_drops)` edges from `(S_cur, C_cur)` (never re-adding dropped edges), re-peeling degree-`< 3` vertices and repeating up to `n_drops <= 48`.
   - Record `gn_status ∈ {"converged", "max_drops_exhausted", "empty_core", "diverged_guard"}`, `gn_converged = (gn_status == "converged" and max_res_pre_q < 1e-70)`, `max_res_pre_q`, `max_res_post_q85` (re-evaluated on persisted `Q = 10^{85}` integers), `n_drops`, and `n_batch_passes`. Persist converged `Q = 10^{85}` frame `27A_gn85_<cid>` (recertifying `exact_ratio_valid == True`) and `(V_core_ids, struts_core, cables_core)`.
3. **Stall-Free Stiemke `confirm` & Exact Modular Lower-Bound vs Float SVD Prestress Analysis:**
   - Run `_stall_free_confirm_loop_norm` directly on the converged `27A_gn85_<cid>` geometry. Explicit allowed `confirm_status` vocabulary:
     * Success: `"ok_below_1e7"` (numerical Stiemke core `[E]` on the active subgraph `(V_core, S_core, C_core)` — explicitly labeled as a numerical tolerance-level subgraph certificate, NOT an exact global stationarity proof on omitted contacts!)
     * Measured non-stationarity failures: `MEASURED_CONFIRM_FAILS = {"failed_eplus_empty", "failed_eplus_lp", "failed_zero_cables", "failed_stiemke_infeasible"}`
     * Non-run (only when `gn_converged == False`): `"skipped_gn_not_converged"`
     * Any other status or exception: `"error_internal"` (routes Gate 27A to Branch 3!).
   - Record modular ranks `rank_mod_p1` (`p = 10^9 + 7`) and `rank_mod_p2` (`p = 10^9 + 9`) on the integer-scaled rigidity matrix explicitly as **exact modular lower bounds on rational rank** (not claiming rational rank equality without an upper certificate).
   - Compute float64 SVD of the normalized rigidity matrix `M_core` on `V_core`: `rank_tol_f64 = count(s_vals > 1e-9 * s_vals[0])`, `d_f = max(0, 2*|V_core| - 3 - rank_tol_f64)`.
   - Whenever `confirm_status == "ok_below_1e7"`:
     * If `d_f == 0`: set `prestress_status = "full_rank_no_soft_mode"`, `beta_star = None`, attempt Branch Ib uncontracted Weyl–Farkas certification with `rcond = 1e-9` stress refinement, and skip the buckling kick cleanly.
     * If `d_f >= 1`: extract the `d_f`-dimensional orthonormal soft subspace `V_soft ⊥ se(2)` (via QR projection against the exact 3 rigid-motion basis vectors on `V_core`), assemble the reduced Connelly Hessian `H_red = V_soft^T K(ω_ipm) V_soft` using the confirmed IPM stress `ω_ipm` (`omega_status == "ok"` required; verify Virial rotational zero-mode residual `vrot_err <= 1e-10` on `K(ω_ipm)`!), select unit eigenvector `v_min` of `H_red` achieving `min_eig_Q_ipm` (deterministic sign convention: first entry with `|entry| >= 1e-8` positive), and solve the numerical `Tensegrity2` blocking LP over the normalized nonnegative equilibrium polytope `W_+ = {ω ≥ 0 : M_core^T ω = 0, ∑_{c ∈ C} ω_c = 1}` (on active edges `S_core ∪ C_core`) for `beta_star = max_{ω ∈ W_+} Q_ω(v_min)` (`prestress_status = "ok"` if HiGHS returns `status == 0` with finite `beta_star`, else `"lp_failed"`).
     * Compute second-order acceleration `a_raw` minimizing `‖M_core a - rhs(v_min)‖` subject to cable contraction / strut opening, then **explicitly orthogonalize against `v_min`**:
       `a_orth = a_raw - (⟨a_raw, v_min⟩ / ‖v_min‖^2) * v_min`
       (preserving `b_2 = ‖Δv‖^2 + ⟨Δp, Δa⟩` identically on all first-order-tight edges where `⟨Δp, Δv⟩ = 0` AND guaranteeing **exact symmetric orientation norms** `‖+t v_min + 0.5 t^2 a_orth‖_2 == ‖-t v_min + 0.5 t^2 a_orth‖_2`!).
4. **2-vs-2 Controlled Saddle-Escape Experiment (Numerical Trigger `[E]`):**
   - Triggered on EVERY candidate target with `confirm_status == "ok_below_1e7"`, `d_f >= 1`, `omega_status == "ok"`, `prestress_status == "ok"`, `vrot_err <= 1e-10`, finite `beta_star < -1e-7`, and finite `a_orth`.
   - At fixed `t_kick = 2e-3`, construct **4 fixed interventions** on the same normalized base cloud `P_base` (keeping peeled rattlers fixed during the kick and feeding all 4 through the identical `r0 = 0.02, max_iter = 120` SLTP + exact cross-multiplied monotonic `Q = 2^{40}` polish):
     * `kick_pos`: `P_core + t_kick * v_min + 0.5 * t_kick^2 * a_orth`
     * `kick_neg`: `P_core - t_kick * v_min + 0.5 * t_kick^2 * a_orth`
     * `kick_rand_0`, `kick_rand_1`: two independent deterministic Gaussian draws on `V_core` (`deterministic_seed("27A_randkick", cid, r_idx)`, `r_idx ∈ {0, 1}`, incrementing subseed if rigid-projected norm `< 1e-12`), projected orthogonally onto `se(2)^⊥` and rescaled to match `kick_disp_norm = ‖t_kick * v_min + 0.5 * t_kick^2 * a_orth‖_2` within relative tolerance `1e-12` (verified on both `kick_pos` and `kick_neg`!).
   - **Mandatory Persistence & 2-vs-2 Comparator:** Persist ALL FOUR final `Q = 2^{40}` frames (`27A_kick_pos_<cid>_q40`, `27A_kick_neg_<cid>_q40`, `27A_kick_rand0_<cid>_q40`, `27A_kick_rand1_<cid>_q40`) with verified `exact_ratio_valid == True` and exact `[c_lo_frac, c_hi_frac]`. Define `c_kick_best = max_interval(kick_pos, kick_neg)` and `c_rand_best = max_interval(kick_rand_0, kick_rand_1)` (matching 2-vs-2 opportunity budget!).

---

## 3. Arm 27B — De-Confounded Micro-Odd × Phase × Hull-Peel × Schedule Factorial (`120` Runs)

- **Dev Sizes (explicitly disjoint from `N_CONFIRM`, including temporary `n + 18` peel sizes):** `n ∈ {697, 1165, 1395, 1573}`.
- **Deterministic Seed & Build Contract:**
  - `deterministic_seed(*parts)` computes `int.from_bytes(hashlib.sha256("|".join(map(str, parts)).encode()).digest()[:8], "little") % (2**32)` (variadic, zero arg-count mismatch!).
  - Lattice origin fixed at `(0.0, 0.0)` for `_peel_18_exact_hull` (`A₂` basis `(1, 0), (1/2, √3/2)`), reference diameter `D_ref = sqrt((2*sqrt(3)/pi) * n)`, effective radial score `r_eff(x, y) = r / (1 + beta3_rel * cos(3*θ + phi3))` where `beta3_rel = amp / (D_ref / 2)` for `amp ∈ {0.000, 0.025, 0.050, 0.075, 0.100}`. Select initial `n + 18` lattice sites sorted deterministically by `(r_eff, round(x, 12), round(y, 12))`, peel `18` hull vertices via `_peel_18_exact_hull(pts_n_plus_18, n)`, apply radial `bow_004` (`0.004`), add deterministic Gaussian jitter `sigma = 1e-3` (`np.random.default_rng(deterministic_seed("27B", n, cell, k_rep))`), normalize to unit `d_min = 1` & zero centroid as C-contiguous `<f8` `(n, 2)` array, and compute `init_array_sha256 = sha256(P_init.tobytes())`.
  - **8 Seed-Phase Cells:** `ctrl_peel10_s2_bow004` (`_exact_a2_diameter_peel` + `bow_004`), `ctrl_peel18_b3_000` (`amp = 0.000, phi3 = π/6`), `micro3_h025_pi6`, `micro3_h050_pi6`, `micro3_h075_pi6`, `micro3_h100_pi6`, `micro3_h025_pi12`, `micro3_h050_pi12`.
- **Replicates & Schedule Pairing (`96 + 24 = 120` Runs Total):**
  - **Primary (`96` runs):** `4` sizes × `8` cells × `K = 3` replicates (`k_rep ∈ {0, 1, 2}`) under `D2_hybrid_v2(r0=0.08, r_max=0.15, r_min=1e-10, max_iter=220, G1_pinned3dof)`.
  - **Paired Gentle-Schedule Diagnostic (`24` runs):** `4` sizes × `6` cells (`{ctrl_peel18_b3_000, micro3_h025_pi6, micro3_h050_pi6, micro3_h075_pi6, micro3_h100_pi6, micro3_h050_pi12}`) × `k_rep = 0`, receiving exact `.copy()` of the matching primary `k_rep = 0` pre-schedule array (`init_array_sha256` equality strictly enforced!) under `Gentle_D2(r0=0.02, r_max=0.04, r_min=1e-10, max_iter=260, G1_pinned3dof)` (same trust-region accept/halve logic as `D2_hybrid_v2`). Note: the 24 Gentle runs are paired schedule diagnostics whose completeness, hash pairing, and `exact_ratio_valid` enter Gate 27B Branch 3, while Branch 1/2 medians evaluate the 96 primary `D2` runs.
- **Certification, Spectra, & Persistence:** All `120` runs receive exact cross-multiplied monotonic `Q = 2^{40}` polish (`exact_ratio_valid == True`). Compute `32` support Fourier spectra (`k = 1..400`) on the best primary `D2` replicate per `(n, cell)` (deterministic tie-break: `(-c_lo_frac, -c_hi_frac, k_rep)`). Persist the best primary `D2` winner per size (`27B_winner_n<n>_q40`) and the best primary `D2` run per `n = 1573` `phi3 = π/6` amplitude (`27B_n1573_<cell>_best_q40`).

---

## 4. Arm 27C — Non-Self 1D Vacancy-Glide, Analytic Segment Check, & Approximate Relative Grain Quotients

### 4.1 Non-Self 1D $A_2$ Chain-Glide Expulsion (`42` Enumerated Slots: `217_c0` × `18`, `506_freshwin` × `24`)
- **Base Frames:** Exact pinned `25A_base_217_c0` (`n = 217`) and `25A_base_506_freshwin` (`n = 506`) decoded from `cycle25_postgn_chiral_pockets_coords.json.gz`, verified `exact_ratio_valid == True`, and normalized to exact `P_base = P_int / sqrt(s)` (`d_min(P_base) = 1.0`). Compute fresh matched baseline exact `det2 > 0` (CCW extreme hull) strict-interior Step-7 mobility (`step7_r_thresh = 1e-6`, `base_step7_status == "ok"` required; require `len(sites) >= 3` on `217_c0` and `>= 4` on `506_freshwin`, selecting the top `3` and `4` strict-interior mobile sites sorted deterministically by `(-rho_step7, idx)`), and persist `27C_base_step7_<bname>`.
- **Non-Self 1D $A_2$ Ray Glide (`slot_id = f"27C_glide_{bname}_s{si}_r{ri}"`, `ri ∈ 0..5`, `θ_r = ri * π/3`):**
  1. Starting from `v_rat`, iteratively hop to the nearest unvisited neighbor `u` satisfying `0.85 <= dist(u, cur) <= 1.35` and `⟪(u - cur) / dist(u, cur), e_r⟫ >= 0.85` (ties broken by `(-cos_align, dist, idx)`), stopping at the last chain vertex `v_end` strictly inside `conv(E_base)` (`det2 > 0` on all CCW hull edges).
  2. Candidate peripheral notch `z_target`: evaluate a deterministic local candidate grid around `v_end + e_r` (radial steps `{0.5, 0.75, 1.0}`, angular offsets `{-15°, 0°, +15°}`) filtered strictly by:
     - **Strict convex-hull containment:** `det2 > 0` on every CCW edge of `E_base` (preserving the frozen extreme hull!),
     - **Non-self exclusion (in `P_base` frame):** `dist^2(z_target, P_base[v_rat]) >= 1.0`, AND
     - **Actual post-shift diameter containment:** after shifting chain vertices inward one hop (re-occupying `P_base[v_rat]` and vacating `P_base[v_end]`), `max_{q ∈ P_retained} dist(z_target, q) <= D_base` where `P_retained` is the actual retained `n - 1` point set (including `P_base[v_rat]`, excluding `P_base[v_end]`).
     Select the candidate maximizing `min_{q ∈ P_retained} dist(z_target, q)` (ties broken by `(-d_min, candidate_idx)`). If no valid chain (`len >= 2`) or notch exists, set `dispatch_status = "no_valid_ray_target"`.
  3. **Local Frozen-Hull Min-Separation LP (up to `5` sequential steps):** Holding all vertices of `E_base` fixed and enforcing cumulative box displacement `|x_i - x_{i,0}|, |y_i - y_{i,0}| <= 0.25` on the chain + 1-ring neighborhood (all vertices within distance `1.35` of any chain site or `z_target`, excluding `E_base`), maximize `t` subject to linearized pairwise distance `>= t` for all pairs within `1.6` (guarding `d_ij > 1e-12`; duplicate collision → `"lp_failed"`) and active cable distance `<= D_base`. Compute exact raw nonlinear `(d_min_post_lp, d_max_post_lp)` on the full `n`-point cloud after the 5 updates (stopping early if HiGHS fails → `"lp_failed"`).
  4. **Qualification & Dedicated No-Dilation SLTP Handoff:**
     - If `d_min_post_lp < 0.985` or `d_max_post_lp > D_base * 1.005`, set `dispatch_status = "infeasible_local_glide"` (no SLTP).
     - Otherwise (`dispatch_status = "qualified"`): run a dedicated **`run_no_dilation_sltp`** (`r0 = 0.02, max_iter = 160, G1_pinned3dof`) that starts directly from the raw unscaled post-LP array (NEVER multiplying by `1 / d_min0` at iteration 0!), enforces linearized separation `>= 1.0`, applies exact cross-multiplied monotonic `Q = 2^{40}` polish (`exact_ratio_valid == True`), records `final_scale_ratio = sqrt(s_final) / Q`, verifies post-SLTP non-self status (recording `post_sltp_min_dist_to_orig_vrat`), runs matched exact `det2 > 0` strict-interior Step-7 mobility (`post_step7_status == "ok"` required, recording `n_int_mob_after`, where `0` strict-interior sites is explicitly `"ok"` with `n_int_mob_after = 0`), and persists `27C_glide_<slot_id>_q40`.

### 4.2 Exact `Q = 10^{85}` `IsPocketSwitchFamily`, Analytic Segment Check, & Approximate Relative Grain Quotient (`g_cov_rel_approx`)
- Runs on **EVERY** Arm 27A candidate target achieving `confirm_status == "ok_below_1e7"` (on its converged `27A_gn85_<cid>` normalized frame `P_gn`).
- **Exact `Q = 10^{85}` `IsPocketSwitchFamily`:**
  - Identify strict-interior mobile sites via Step-7 (`det2 > 0`, `step7_r_thresh = 1e-6`). For each mobile site `i`, construct two distinct `Q = 10^{85}` integer grid states `(z_i^{(0)}, z_i^{(1)})` (`z_i^{(0)}` = baseline integer site, `z_i^{(1)}` = farthest feasible integer point inside the site's linear/Voronoi pocket with `dist^2 >= s_base` to all shell vertices `B` and `dist^2 <= b_base` to all shell vertices `B`).
  - Greedily select a maximal mutually non-interfering independent pocket set (deterministic order `(-step7_rho, idx)`, verifying ALL 4 cross-pocket state pairs satisfy `dist^2 >= s_base` and `<= b_base`), cap explicit enumeration at `k_cert = min(len(indep), 6)` (`2^{k_cert} <= 64` configurations), and explicitly verify **all 6 Lean `IsPocketSwitchFamily` clauses** in exact integer ratio arithmetic (`s_cfg >= s_base`, `b_cfg <= b_base`, distinct states, exact cardinalities, invariant extreme hull `E_exact` with certified `hull_iso_card`, and exact canonical sorted integer distance-multiset non-congruence — plus hull-stabilizer uniqueness fallback when `hull_iso_card == 1`). Record valid `k_cert == 0` as `"ok_zero_pockets"` separately from `"error_oracle"`.
- **Analytic Closed-Form Segment-Barrier Check (`[V]` for Straight Segments):**
  - For each certified pocket `i = 1..k_cert`, minimize the exact quadratic `f_q(t) = ‖(1 - t) z_i^{(0)} + t z_i^{(1)} - q‖^2` analytically on `t ∈ [0, 1]` (`t* = clamp(⟪z_0 - q, z_0 - z_1⟫ / ‖z_0 - z_1‖^2, 0, 1)`) over every `q ∈ B` (and opposing pocket states), recording `min_seg_dist_analytic` (exact straight-segment feasibility witness when `>= 1.0`, exact straight-segment obstruction when `< 1.0`, explicitly noting that `< 1.0` obstructs the straight segment without ruling out curved paths).
- **Approximate Relative Shell-Defect Grain Quotient (`g_cov_rel_approx`, Explicitly Labeled `[E]` vs Exact Euclidean `IsTriangularLatticeSubset`):**
  - Because no rational grid `Z / Q` can contain an exact Euclidean equilateral triangle (`det(u, v) = ±√3/2 ∉ ℚ`), we explicitly define and label the **approximate unit-triangle predicate** on the converged normalized shell `B`: `T_1_approx(B) = { {i,j,k} ⊆ B : all 3 pairs satisfy |d^2/s - 1| <= 1e-60 }` (checked via exact Python integers `|d2_int - s| * 10^60 <= s`! Also log float64 `1e-5` diagnostic count separately).
  - Partition `T_1_approx(B)` deterministically into maximal edge-connected orientation-consistent $A_2$ grains `K_0, K_1, ...` (sorted by `(-|T_1(K_j)|, min_vertex_idx)`), checking `max_fit_err <= 1e-30` against the grain's origin and unit basis `(e_1, e_2)` (`approx_a2_grain_ok == True`).
  - Taking the **actual set union** `U_g = ⋃_{j < g} T_1_approx(K_j)`, record both `g_cov_global_approx` (`2n - 2 <= |T_1_approx(K_0)| + |U_g|`) and **`g_cov_rel_approx`**: smallest `g >= 1` satisfying `|T_1_approx(B) \ U_g| + 6 * k_cert < |T_1_approx(K_0)|` (explicitly `"none_unreachable"` if unreachable; valid `None` observation distinguished from failure!).

---

## 5. Pre-Registered Exhaustive Exact-`Fraction` Decision Gates

### `Gate 27A-CoreBuckling` (9 Candidate Targets + `697_c22win` Control)
- **Integrity Gate (checked first → Branch 3 `STRADDLE_OR_INVALID_ORACLE_27A [U]`):**
  - All 10 exact expected target IDs present, no duplicates; all 10 bases have `exact_ratio_valid == True` and `c_lo_frac <= c_hi_frac`.
  - Every target has `gn_status ∈ {"converged", "max_drops_exhausted", "empty_core", "diverged_guard"}` and `confirm_status ∈ {"ok_below_1e7", "skipped_gn_not_converged"} ∪ MEASURED_CONFIRM_FAILS` (NO `"error_internal"`, NO missing values!).
  - Control `697_c22win` has `confirm_status ∈ {"ok_below_1e7"} ∪ MEASURED_CONFIRM_FAILS` (an unrun/missing/errored control routes to Branch 3, NEVER Branch 1/2!).
  - Every candidate with `confirm_status == "ok_below_1e7"` has valid `omega_status`, finite `vrot_err`, and `prestress_status ∈ {"ok", "full_rank_no_soft_mode"}`.
  - Every triggered kick target (`kick_targets`) has all 4 frames (`kick_pos`, `kick_neg`, `kick_rand_0`, `kick_rand_1`) persisted in `coords.json.gz`, verified `exact_ratio_valid == True`, norm-matched (`<= 1e-12` rel), and zero outward-interval straddles on `c_kick_best > c_base + 1/1000000` or `c_kick_best > c_rand_best + 1/1000000`.
- **Disjoint Exhaustive Decision Branches (when integrity holds):**
  - Let `P = (n_cand_confirm >= 7) and (ctrl["confirm_status"] in MEASURED_CONFIRM_FAILS)` and `K = (count of t in kick_targets where BOTH c_kick_best > c_base + 1/1000000 AND c_kick_best > c_rand_best + 1/1000000 are TRUE >= 2)`.
  - **Branch 1 (`UNIVERSAL_CORE_AND_VALIDATED_BUCKLING [V]`):** `P and K`.
  - **Branch 2 (`CORE_UNLOCKED_MARGINAL_OR_NOISY_KICK [V/E]`):** `P and (not K)`.
  - **Branch 4 (`RESIDUAL_GN_OR_CONFIRM_SHORTFALL [E]`):** `not P`.

### `Gate 27B-DeconfoundedOdd` (`120`-Run Factorial)
- **Integrity Gate (checked first → Branch 3 `STRADDLE_OR_INELIGIBLE_27B [U]`):**
  - Exact `96` expected primary `D2` run IDs and `24` expected paired `Gentle` run IDs present, no duplicates; all `120/120` have `exact_ratio_valid == True` and `c_lo_frac <= c_hi_frac`; all `24/24` paired `Gentle` runs match `init_array_sha256` identically against their matching primary `k_rep = 0` run; all `32` spectra present.
  - Evaluate ALL listed outward-interval comparisons (`M_odd_max(n) > M(n, ctrl_peel18_b3_000) + 2/1000` for all 4 sizes, `M(n, ctrl_peel18_b3_000) > M(n, ctrl_peel10_s2_bow004) + 5/1000` for all 4 sizes, `M(1573, micro3_h050_pi6) > M(1573, micro3_h050_pi12) + 1/100`, and `B_1573 >= 255/1000`); if ANY comparison returns `STRADDLE`, route immediately to Branch 3!
- **Disjoint Exhaustive Decision Branches (when integrity holds):**
  - Let `P = (odd_over_ablated_count >= 3 and odd_over_ablated_at_1573)`.
  - **Branch 1 (`CONFIRMED_AXIS_ALIGNED_MICRO_ODD_ADVANTAGE [V]`):** `P and phase_adv_1573 and B_1573_ge_255`.
  - **Branch 2 (`PEEL18_DOMINATED_NULL_ODD_EFFECT [V]`):** `(not P) and (peel_over_s2_count >= 3)`.
  - **Branch 4 (`MIXED_SIZE_OR_SCHEDULE_INTERACTION [E]`):** Exhaustive complement (`(P and not (phase_adv_1573 and B_1573_ge_255)) or ((not P) and peel_over_s2_count < 3)`).

### `Gate 27C-GlideAndRelativePockets` (`42` Glide Slots + Scaled Exact Pockets & Approximate Relative Grains)
- **Integrity Gate (checked first → Branch 3 `STRADDLE_OR_BASELINE_FAIL_27C [U]`):**
  - Both baselines (`217_c0`, `506_freshwin`) have `exact_ratio_valid == True` and `base_step7_status == "ok"`.
  - All `42` enumerated slot IDs present, no duplicates; every `dispatch_status ∈ {"no_valid_ray_target", "infeasible_local_glide", "lp_failed", "qualified"}`; every `"qualified"` slot satisfies `dist_orig >= 1.0`, `exact_ratio_valid == True`, `post_step7_status == "ok"`, and persisted `Q = 2^{40}` frame.
  - For every `"qualified"` slot with `n_int_mob_after < n_int_mob_base`, evaluate `c_slot >= c_base - 1/100000`: if `STRADDLE` (`c_slot_lo < c_base_hi - 1/100000 and c_slot_hi >= c_base_lo - 1/100000`), route immediately to Branch 3!
  - Every Arm 27A candidate target with `confirm_status == "ok_below_1e7"` has a complete pocket/grain record with `pocket_status ∈ {"ok", "ok_zero_pockets"}` and `approx_a2_grain_ok == True` (whenever grains non-empty).
- **Disjoint Exhaustive Decision Branches (when integrity holds):**
  - Let `R` = exists a `"qualified"` slot with `n_int_mob_after < n_int_mob_base` and `c_slot_lo >= c_base_hi - 1/100000` (TRUE).
  - **Branch 1 (`EXPULSION_REDUCES_MOBILITY_WITHOUT_DEFECT_LOSS [V]`):** `R`.
  - **Branch 2 (`TRAPPED_RATTLERS_AND_SCALED_ASYMMETRIC_POCKETS [V]`):** `(not R)`, `>= 5` distinct confirmed targets (spanning `>= 3` distinct `n` values including `>= 1` target with `n >= 1165`) certify exact `Q = 10^{85}` `IsPocketSwitchFamily` with `k_cert >= 3` and `hull_iso_card == 1` (`>= 1` target achieving `k_cert == 6`, `64/64` non-congruent), AND `g_cov_rel_approx` (`|d^2/s - 1| <= 1e-60` exact-integer check, `[E]` relative to exact Euclidean `IsTriangularLatticeSubset`) is non-`None` on `>= 5` targets including `217_c0` and `506_c22win`.
  - **Branch 4 (`PARTIAL_POCKET_SCALING_OR_DIAGNOSTIC [V/E]`):** Exhaustive complement.

---

## 6. Mandatory Zero-Data-I/O Smoke Suite (`--smoke-test`, `SMOKE_ALLOWED_NS = {4, 5, 6, 7, 19, 37, 74, 91}`)

1. **`ST-1`:** Unconditional `N_CONFIRM` denial (`RuntimeError` on all 10 holdout sizes without entering geometry code; verified active even under `-O` logic), in-memory allowlist & symlink rejection check, zero reads/stats/writes under `experiments/results/`.
2. **`ST-2`:** Sealed synthetic `n = 19` rank-deficient (`d_f = 1`) perturbed fixture: verifies `safe_chord_gn(rcond=1e-9, step_guard=1e-3)` convergence `< 1e-70` AND an explicit step-guard halving-trigger case (`max_abs_dz * max_res > 1e-3`).
3. **`ST-3`:** Virial pure-strut check, `⟨v_min, a_orth⟩ = 0` orientation norm symmetry (`|‖pos‖ - ‖neg‖| <= 1e-14`), 2-vs-2 matched-norm `se(2)^⊥` random kicks (`rel_err <= 1e-12`), in-memory serialization/round-trip of all 4 `Q = 2^{40}` frames, and missing-frame routing to Gate 27A Branch 3.
4. **`ST-4`:** Deterministic `n = 37` `_peel_18_exact_hull` (`beta3 = 0` vs `> 0`, `phi3 = π/6` vs `π/12`), bit-exact `init_array_sha256` pairing + mismatch rejection, and exact cross-multiplied monotonic polish (testing improvement accepted, exact tie retained, worsening rejected).
5. **`ST-5`:** Synthetic `n = 37` vacancy glide testing ALL status paths (`no_valid_ray_target`, `infeasible_local_glide`, `lp_failed`, `qualified`), exact boundary equalities (`dist_orig == 1.0`, `d_min_post_lp == 0.985`), zero-dilation SLTP handoff check (no `1 / d_min0` initial blowup!), and closed-form analytic quadratic segment oracle (both feasible `>= 1` and obstructed `< 1` cases).
6. **`ST-6`:** Synthetic `n = 37` `Q = 10^{85}`-quantized triangular-lattice 2-pocket fixture verifying exact-integer `IsPocketSwitchFamily` + **`g_cov_rel_approx = 1`** (`|d^2/s - 1| <= 1e-60` exact-integer union check) while `g_cov_global_approx = None`!
7. **`ST-7`:** Exhaustive truth-table & edge-case unit tests covering all 4 branches of `Gate 27A`, `Gate 27B`, and `Gate 27C`: strict/weak equalities, nonzero-width straddles, missing/duplicate IDs, invalid `exact_ratio_valid`/`confirm_status`/`Step-7`/persistence, Gate 27A both-comparator requirement, Gate 27B `n = 1573` inclusion + `B_1573` threshold, Gate 27C possible-pass vs straddle distinction, and `warnings.simplefilter("error")` enforcement (verifying non-allowlisted `OptimizeWarning` still raises!).
