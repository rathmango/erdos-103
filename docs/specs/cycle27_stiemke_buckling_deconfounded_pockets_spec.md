# Cycle 27 Track 27-2 — Pre-Registered Empirical Specification (`audit_c27_stiemke_buckling_deconfounded_pockets.py`, v3)

**Spec ID:** `cycle27_stiemke_buckling_deconfounded_pockets_v3`  
**Base Commit:** `research/cycle27 @ 179491f3828ab3668994a08aaeb0c3dc2c1d84af`  
**Scope & Exposure Accounting (`assay` `I5`):** Development-set follow-up study (`N_CONFIRM` untouched; historical `confirm_peeks = 1` preserved with zero new peeks). Prior Stage 2 development-set pilot diagnostics on `{506, 697, 1483, 1573}` are recorded in `docs/debates/cycle27_abduction_debate.md` and will be recorded verbatim in `docs/CYCLE27_SUMMARY.md` alongside cumulative development exposures.  
**Output Artifacts (strictly two files):**
- `experiments/results/cycle27_stiemke_buckling_deconfounded_pockets.json`
- `experiments/results/cycle27_stiemke_buckling_deconfounded_pockets_coords.json.gz`

---

## 1. Hard Firewall, Allowlist, & Exact Representation Contract

1. **Holdout Firewall (`confirm_peeks = 1`):**
   - `N_CONFIRM = frozenset({247, 264, 364, 384, 499, 517, 690, 704, 913, 928})` MUST NEVER be evaluated, optimized, inspected, or loaded at runtime. Every public geometry/experiment/gate entry point enforces an **unconditional** runtime guard `if n in N_CONFIRM: raise RuntimeError(f"Holdout size {n} forbidden")` (never `assert`, surviving `python -O`).
   - `experiments/results/cycle19_witnesses_and_coords.json.gz` MUST NEVER be opened, read, decompressed, hashed, or stat-probed.
   - Output metadata stores only `"holdout_status": {"confirm_peeks": 1, "evaluated_confirm_sizes": []}`.
2. **SHA-256 Pinned Pre-Open Allowlist (`PINNED_ALLOWLIST`, strictly 5 files; symlink-checked before opening, disabled in `--smoke-test`):**
   - `experiments/results/cycle20_u8_highprec_coords.json.gz`: `daceac01b344cfe6a4160d858f650ad5365ac9640eb47b276966fd96cc29b080`
   - `experiments/results/cycle23_converged_kkt_arch_coords.json.gz`: `8a87f9f22a5a82e6d246ad7069d05a7f83ae40111bfafc75ddfe321025c7ccfb`
   - `experiments/results/cycle24_stiemke_buckle_cap_coords.json.gz`: `7e80c9a7d37c0e5ef73a4e81f52959a4bfb7a23394202a78c77955984f5a7a37`
   - `experiments/results/cycle25_postgn_chiral_pockets_coords.json.gz`: `e923eb8847a65e7c001cbd44acbf4e0ab15e96ff69f763142115c9eebc92993b`
   - `experiments/results/cycle26_stiemke_connelly_pockets_coords.json.gz`: `53dd3199a0c588f6d6e092286bead5f66a92e40e362f3a55291aae9101a034c9`
   - Scientific-notation integer scales (e.g. `"1e85"` in `c24_str` / `c25_str`) MUST be parsed **exactly** as `int` (`Decimal` / exact power-of-10 parser, zero `float` intermediate).
3. **Warning & SciPy 1.18.1 HiGHS Policy:**
   - Global `warnings.simplefilter("error")`; **strictly narrow** `warnings.catch_warnings()` + `warnings.filterwarnings("ignore", message=_HIGHS_CROSSOVER_REGEX, category=OptimizeWarning)` ONLY around HiGHS calls using `run_crossover="off"`; NEVER pass `threads=1`. Record `scipy_version`, `mpmath_version`, and `unexpected_warnings_count == 0` (also counting unexpected warnings on error paths).
4. **Similarity-Normalized Exact Ratio Validity vs Raw-Grid Unit Separation (`[V]` Contract):**
   - EVERY coordinate certificate computes and records **two distinct explicit booleans**:
     1. **`exact_ratio_valid`** *(primary validity criterion for all exact certificates & gates)*: `n >= 2`, `len(xs) == len(ys) == n`, all coordinates exact Python `int`, `Q > 0`, and exact all-pairs arbitrary-precision integer minimum squared distance **`min_d2_int = s > 0`** (computed via exact Python integers with `(x_i - x_0, y_i - y_0)` translation and zero uncertified float pruning). This certifies the **exact similarity-normalized real Euclidean unit-separated configuration** `P_norm = P_int / sqrt(s)` (exact minimum distance `1`, exact diameter `D_norm = sqrt(b / s)` where `b = max_d2_int`).
     2. **`raw_grid_unit_sep`** *(transparent diagnostic field)*: `s >= Q^2` (recorded alongside `(s - Q^2) / Q^2`; NOT required for `exact_ratio_valid`).
   - **Exact Tested Directed Interval Endpoint Extraction (`_mpi_` Tuple Decoding, Compatible with `mpmath 1.3.0` and `1.4.1`):**
     - Explicitly set **`mpmath.iv.dps = 100`** (alongside `mpmath.mp.dps = 100`).
     - Convert exact Python integers `n`, `s`, `b` directly into `mpmath.iv.mpf`, compute `c_iv = iv.sqrt(iv.mpf(2) * iv.sqrt(3) / iv.pi * iv.mpf(n)) - iv.sqrt(iv.mpf(b) / iv.mpf(s))`, and unpack the two raw directed binary tuples **`lo_t, hi_t = c_iv._mpi_`** (NEVER calling `c_iv.a._mpf_`, which fails on `mpmath` interval objects!).
     - Decode each 4-tuple `(sign, man, exp, bc)` with an explicit finite-tuple check: if `man == 0 and exp != 0`, raise `ValueError` (`exact_ratio_valid = False`); otherwise compute exact `Fraction(man, 1) * (Fraction(1 << exp, 1) if exp >= 0 else Fraction(1, 1 << (-exp)))` negated when `sign != 0`, with **zero `float()` intermediate**!
     - Enforce `c_lo_frac <= c_hi_frac` (`exact_ratio_valid = False` otherwise). Serialize exact `"num/den"` strings plus 25-digit decimal previews.
   - **Exact Cross-Multiplied Monotonic `Q = 2^{40}` Polish:**
     - Given positive integer squared extrema `(s_old, b_old)` and `(s_new, b_new)`, accept strictly when `b_new * s_old < b_old * s_new` (ties `==` and worsening steps `>` retain the prior frame). Always recertify the persisted integer coordinates.
   - **Total Outward-Interval Comparator Contract:**
     - Given valid exact `Fraction` intervals `X = [X_lo, X_hi]`, `Y = [Y_lo, Y_hi]` (`X_lo <= X_hi`, `Y_lo <= Y_hi`), let `L = X_lo - Y_hi`, `H = X_hi - Y_lo`:
       * Strict `X > Y + δ`: **TRUE** iff `L > δ`; **FALSE** iff `H <= δ`; **STRADDLE** otherwise (`L <= δ < H`).
       * Weak `X >= Y - δ`: **TRUE** iff `L >= -δ`; **FALSE** iff `H < -δ`; **STRADDLE** otherwise (`L < -δ <= H`).
       * Scalar weak `X >= T`: **TRUE** iff `X_lo >= T`; **FALSE** iff `X_hi < T`; **STRADDLE** otherwise (`X_lo < T <= X_hi`).
     - For `K = 3` valid intervals, sound outward median is `[sorted(lo)[1], sorted(hi)[1]]` and sound outward max is `[max(lo), max(hi)]`.
   - **Working Frame Consistency:** All downstream geometric analyses operate in the **similarity-normalized unit-separated frame `P_base = P_int / sqrt(s)`** (exact `d_min(P_base) = 1.0`).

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
   - **GN Gauge, Residual, & Trial Acceptance:** Unknown vector `z = (p_{V_cur}, D)` (`2|V_cur| + 1` variables), residuals `F_s = ‖p_i - p_j‖^2 - 1` on `S_cur` and `F_c = ‖p_i - p_j‖^2 - D^2` on `C_cur` evaluated at 100-digit `mpmath.mp` precision. At each iteration (`max_iter = 24`), compute minimum-norm least-squares step `dz = -pinv(J, rcond=1e-9) @ F` (which automatically fixes the 3-DOF rigid-motion gauge orthogonally to `ker(J)`, refreshing `pinv(J)` every `6` steps). Apply step-norm divergence guard `max_abs_dz * max_res <= 1e-3` and strict residual descent trial acceptance (`max_res_trial < max_res_cur` or `max_res_trial < 1e-70`), halving step `α ← α / 2` up to `max_halve = 10`; if no trial improves after `10` halvings, terminate the pass cleanly (`pass_stop = "halve_exhausted"`).
   - If `max_res >= 1e-70`, sort edges strictly by **largest residual first with deterministic tie-break** `(-rf, edge_type_rank, i, j)` (`edge_type_rank = 0` strut, `1` cable), permanently remove `k_batch = min(6 if max_res > 1e-18 else 1, 48 - n_drops)` edges from `(S_cur, C_cur)`, re-peel degree-`< 3` vertices, and repeat up to `n_drops <= 48`.
   - Record `gn_status ∈ {"converged", "max_drops_exhausted", "empty_core", "diverged_guard"}`, `gn_converged = (gn_status == "converged" and max_res_pre_q < 1e-70)`, `max_res_pre_q`, `max_res_post_q85`, `n_drops`, `n_batch_passes`. For every `gn_converged == True` target, quantize the full cloud (GN-refined `V_cur` + peeled vertices kept at `P_base`) to `Q = 10^{85}`, persist `27A_gn85_<cid>`, recertify `exact_ratio_valid == True` (recording `[c_gn_lo_frac, c_gn_hi_frac]`), and store `(V_core_ids, struts_core, cables_core)`.
3. **Stall-Free Stiemke `confirm` & Exact Status Consistency:**
   - Run `_stall_free_confirm_loop_norm` strictly when `gn_converged == True` (using persisted normalized `P_gn` from `27A_gn85_<cid>`). Strict allowed `confirm_status` partition:
     * **Success:** `"ok_below_1e7"` (numerical tolerance-level Stiemke subgraph certificate `[E]`).
     * **Measured Non-Stationarity Failures (valid negative stationarity outcomes):**
       `MEASURED_CONFIRM_FAILS = frozenset({"failed_eplus_empty", "failed_eplus_cap", "failed_zero_cables", "failed_stiemke_infeasible"})`.
     * **Non-run (allowed ONLY when `gn_converged == False`):** `"skipped_gn_not_converged"`.
     * **Solver/Internal Failure (ALWAYS routes Gate 27A to Branch 3 integrity failure — NEVER counts as measured non-stationarity!):** `"failed_eplus_lp"`, `"error_internal"`, or any unrecognized/missing value!
   - Enforce strict GN/confirm status consistency: `gn_converged == True` MUST have `confirm_status != "skipped_gn_not_converged"`, and `gn_converged == False` MUST have `confirm_status == "skipped_gn_not_converged"`.
4. **Matrix Orientation, Edge-Length-Adjusted Connelly Prestress, & Full-Rank vs Soft-Mode Schemas:**
   - **Explicit Matrix Convention (matching Cycle 26):** Let `M_eq` have shape `(2|V_core|, m)` (`m = |S_core| + |C_core|`), where each strut column puts `+(p_i - p_j) / d_{ij}` at vertex `i` and `-(p_i - p_j) / d_{ij}` at vertex `j`, and each cable column puts `-(p_i - p_j) / d_{ij}` at `i` and `+(p_i - p_j) / d_{ij}` at `j`. Equilibrium is **`M_eq @ omega = 0`**; rigidity map on displacements `v ∈ ℝ^{2|V_core|}` is **`M_eq.T @ v`**.
   - Record exact modular ranks `rank_mod_p1` (`p = 10^9 + 7`) and `rank_mod_p2` (`p = 10^9 + 9`) of integer-scaled `M_eq` explicitly as **exact modular lower bounds on rational rank**.
   - Compute float64 SVD of `M_eq`: `rank_tol_f64 = count(s_vals > 1e-9 * s_vals[0])`, `d_f = max(0, 2*|V_core| - 3 - rank_tol_f64)`.
   - **Typed Schemas for Every Candidate Target with `confirm_status == "ok_below_1e7"`:**
     * **Full-Rank Path (`d_f == 0`):** Attempt Branch Ib uncontracted Weyl–Farkas certification (`rcond = 1e-9` refinement); set explicitly `prestress_schema = "full_rank_skipped"`, `prestress_status = "full_rank_no_soft_mode"`, `omega_status = "skipped_full_rank"`, `vrot_err = None`, `beta_star = None`, `accel_status = "skipped_full_rank"`, `kick_triggered = False`. (Gate 27A integrity explicitly accepts this typed full-rank skipped schema!)
     * **Soft-Mode Path (`d_f >= 1`):**
       - Set `prestress_schema = "soft_mode"`. Require `omega_status == "ok"` (from `_solve_res1_and_ipm_stress_on_graph(M_eq, m_s, m_c)`), build the **edge-length-adjusted stress Laplacian** `Omega_mat` (`+omega_c / d_c` on cables, `-omega_s / d_s` on struts), verify finite Virial rotational zero-mode residual `vrot_err = |v_rot^T Omega_mat v_rot| / max(1, ‖v_rot‖^2) <= 1e-10`.
       - Orthonormalize the `d_f`-dimensional soft subspace `V_soft` (shape `(2|V_core|, d_f)`, `V_soft^T V_soft = I`, `V_soft ⊥ se(2)` via QR against the 3 rigid-motion vectors on `V_core`). Form `H_red = V_soft^T Omega_mat V_soft`, diagonalize via `eigs, evecs = np.linalg.eigh(H_red)` (ascending order; repeated-minimum ties `|eigs[j] - eigs[0]| <= 1e-12` resolved deterministically by taking column `0`), and **lift to full core coordinates**: **`v_min_raw = V_soft @ evecs[:, 0]`**, normalized `v_min = v_min_raw / ‖v_min_raw‖_2`, with deterministic sign convention (first coordinate with `|coord| >= 1e-8` positive).
       - Solve the numerical `Tensegrity2` blocking LP over `W_+ = {ω ≥ 0 : M_eq @ ω = 0, ∑_{c ∈ C_core} ω_c = 1}` with **edge-length-adjusted linear objective** `q_coeff[s] = -‖Δv_s‖^2 / d_s`, `q_coeff[c] = +‖Δv_c‖^2 / d_c` for `beta_star = max_{ω ∈ W_+} q_coeff · ω` (`prestress_status ∈ {"exact", "slack"}` with finite `beta_star`, else `"lp_failed"` → Gate 27A Branch 3!).
       - Whenever `prestress_status ∈ {"exact", "slack"}` and finite `beta_star < -1e-7`, solve the **second-order acceleration LP** (matching Cycle 26):
         ```
         min delta_2   s.t.
           -⟪p_i - p_j, a_i - a_j⟫ <= ‖v_i - v_j‖^2                  ∀ (i, j) ∈ S_core
            ⟪p_i - p_j, a_i - a_j⟫ - D_gn * delta_2 <= -‖v_i - v_j‖^2 ∀ (i, j) ∈ C_core
           |a_ix|, |a_iy| <= 10.0
         ```
         (HiGHS cascade `highs-ds(presolve=True) -> highs-ds(presolve=False)`, recording `accel_status = "ok"` and finite `accel_delta2_opt`, else `"lp_failed"` → Gate 27A Branch 3!). Project `a_raw` orthogonally onto `se(2)^⊥` AND subtract `(⟨a_raw, v_min⟩ / ‖v_min‖^2) * v_min` to obtain **`a_orth`** (`⟨a_orth, v_min⟩ == 0` within `1e-13`, preserving `b_2` on all first-order-tight edges and making `‖+t v_min + 0.5 t^2 a_orth‖_2 == ‖-t v_min + 0.5 t^2 a_orth‖_2` within `1e-13`!).
       - If `beta_star >= -1e-7`: explicitly set `accel_status = "not_needed_nonneg_beta"`, `kick_triggered = False`.
5. **2-vs-2 Controlled Saddle-Escape Experiment (Numerical Trigger `[E]`, Starting Explicitly on Normalized Persisted GN Cloud `P_gn`):**
   - Triggered iff `prestress_schema == "soft_mode"`, `omega_status == "ok"`, `vrot_err <= 1e-10`, `prestress_status ∈ {"exact", "slack"}`, `beta_star < -1e-7`, and `accel_status == "ok"` (`kick_triggered = True`).
   - Start ALL FOUR interventions on the **identical persisted normalized GN cloud `P_gn`** (from `27A_gn85_<cid>`, where `V_core` holds GN-refined coordinates and peeled vertices hold their normalized coordinates), at fixed `t_kick = 2e-3`:
     * `kick_pos`: `P_gn[V_core] + t_kick * v_min + 0.5 * t_kick^2 * a_orth`
     * `kick_neg`: `P_gn[V_core] - t_kick * v_min + 0.5 * t_kick^2 * a_orth`
     * `kick_rand_0`, `kick_rand_1`: two independent deterministic Gaussian draws on `V_core` (`deterministic_seed("27A_randkick", cid, r_idx, subseed)`), projected onto `se(2)^⊥` (retrying `subseed += 1` if projected norm `< 1e-12`) and rescaled to match `kick_disp_norm = ‖t_kick * v_min + 0.5 * t_kick^2 * a_orth‖_2` within relative tolerance `1e-12` (verified against BOTH `kick_pos` and `kick_neg`!).
   - Feed all 4 clouds through the identical `r0 = 0.02, max_iter = 120` SLTP (`D2_hybrid_v2`, `G1_pinned3dof`) + exact cross-multiplied monotonic `Q = 2^{40}` polish. Persist ALL FOUR `Q = 2^{40}` frames (`27A_kick_pos_<cid>_q40`, `27A_kick_neg_<cid>_q40`, `27A_kick_rand0_<cid>_q40`, `27A_kick_rand1_<cid>_q40`) with `exact_ratio_valid == True`.
   - Define `c_kick_best = max_interval(kick_pos, kick_neg)` and `c_rand_best = max_interval(kick_rand_0, kick_rand_1)` (matched 2-vs-2 budget), compared in Gate 27A against the original pinned base `[c_base_lo_frac, c_base_hi_frac]` (while also recording `[c_gn_lo_frac, c_gn_hi_frac]` transparently).

---

## 3. Arm 27B — De-Confounded Micro-Odd × Phase × Hull-Peel × Schedule Factorial (`120` Runs)

- **Dev Sizes (strictly disjoint from `N_CONFIRM`, including temporary `n + 18` peel sizes):** `n ∈ {697, 1165, 1395, 1573}`.
- **Pinned Lattice Centers (`center_uv30`, Matching Cycle 23/26 Verbatim):**
  `CENTER_UV30_BY_N = {697: (0, 4), 1165: (0, 10), 1395: (0, 12), 1573: (0, 8)}`, with `c_shift = ((u30 + 0.5 * v30) / 30.0, (sqrt(3)/2 * v30) / 30.0)`.
- **Deterministic Seed & Build Contract:**
  - `deterministic_seed(*parts)` computes `int.from_bytes(hashlib.sha256("|".join(map(str, parts)).encode()).digest()[:8], "little") % (2**32)`.
  - `D_e = sqrt((2*sqrt(3)/pi) * n)`; `beta3 = 2.0 * amp / D_e` for `amp ∈ {0.000, 0.025, 0.050, 0.075, 0.100}`.
  - `ctrl_peel10_s2_bow004` uses `_exact_a2_diameter_peel(CENTER_UV30_BY_N[n], n, max_steps=10)` + `_apply_radial_bow(P, 0.004)`.
  - All 7 `_peel_18` cells (`ctrl_peel18_b3_000`, `micro3_h025_pi6`, `micro3_h050_pi6`, `micro3_h075_pi6`, `micro3_h100_pi6`, `micro3_h025_pi12`, `micro3_h050_pi12`) use `_select_constant_width_a2_lattice(n + 18, c_shift, beta3, phi3)` + `_peel_18_exact_hull(chosen, n)` + `_apply_radial_bow(P, 0.004)`.
  - Every `(n, cell, k_rep)` receives deterministic Gaussian jitter `sigma = 1e-3` (`np.random.default_rng(deterministic_seed("27B", n, cell, k_rep))`), unit normalization (`d_min = 1`, zero centroid) as C-contiguous `<f8` `(n, 2)` array, and `init_array_sha256 = sha256(P_init.tobytes())`.
- **Replicates & Schedule Pairing (`96 + 24 = 120` Runs Total):**
  - **Primary (`96` runs):** `4` sizes × `8` cells × `K = 3` replicates (`k_rep ∈ {0, 1, 2}`) under `D2_hybrid_v2(r0=0.08, r_max=0.15, r_min=1e-10, max_iter=220, G1_pinned3dof)`.
  - **Paired Gentle-Schedule Diagnostic (`24` runs):** `4` sizes × `6` cells (`{ctrl_peel18_b3_000, micro3_h025_pi6, micro3_h050_pi6, micro3_h075_pi6, micro3_h100_pi6, micro3_h050_pi12}`) × `k_rep = 0`, receiving exact `.copy()` of the matching primary `k_rep = 0` pre-schedule array (`init_array_sha256` equality strictly enforced!) under `Gentle_D2(r0=0.02, r_max=0.04, r_min=1e-10, max_iter=260, G1_pinned3dof)`. Gentle outcomes are paired diagnostics whose completeness/validity/hash-pairing enter Gate 27B Branch 3, while Branch 1/2/4 aggregates evaluate the 96 primary `D2` runs.
- **Certification, Spectra, & Persistence:** All `120` runs receive exact cross-multiplied monotonic `Q = 2^{40}` polish (`exact_ratio_valid == True`). Compute `32` support Fourier spectra (`k = 1..400`) on the best primary `D2` replicate per `(n, cell)` (tie-break: `(-c_lo_frac, -c_hi_frac, k_rep)`). Persist the best primary `D2` winner per size (`27B_winner_n<n>_q40`) and the best primary `D2` run per `n = 1573` `phi3 = π/6` amplitude (`27B_n1573_<cell>_best_q40`).

---

## 4. Arm 27C — Non-Self 1D Vacancy-Glide, Normalized Analytic Segment Check, & Approximate Relative Grain Quotients

### 4.1 Non-Self 1D $A_2$ Chain-Glide Expulsion (`42` Enumerated Slots: `217_c0` × `18`, `506_freshwin` × `24`)
- **Base Frames & Step-7 Contract:** Decode exact pinned `25A_base_217_c0` (`n = 217`) and `25A_base_506_freshwin` (`n = 506`), verify `exact_ratio_valid == True`, and work in the similarity-normalized zero-centroid frame `P_base = P_int / sqrt(s)` (`d_min(P_base) = 1.0`). Run matched exact CCW-hull `det2 > 0` strict-interior Step-7 mobility (`step7_r_thresh = 1e-6`; site `i` is counted as strict-interior mobile iff `i` is strictly interior to `conv(E)` by exact `det2 > 0` on all CCW hull edges AND `rho_step7(i) > 1e-6`), producing typed `base_step7_status == "ok"`, `n_strict_int_base`, `n_int_mob_base`, and selecting the top `3` (`217_c0`) and `4` (`506_freshwin`) mobile sites sorted by `(-rho_step7, idx)`. Persist `27C_base_step7_<bname>`.
- **Deterministic Non-Self 1D $A_2$ Ray Glide (`slot_id = f"27C_glide_{bname}_s{si}_r{ri}"`, `ri ∈ 0..5`, `θ_r = ri * π/3`, `e_r = (cos θ_r, sin θ_r)`):**
  1. **Chain Tracing (Deterministic Order):** Starting at `cur = v_rat` (`visited = {v_rat}`), select among unvisited `u` with `0.85 <= d(u, cur) <= 1.35` and `cos_align = ⟪(u - cur)/d(u, cur), e_r⟫ >= 0.85` the neighbor minimizing **`(-cos_align, d(u, cur), u)`** (best-aligned first, then nearest, then index), stopping when no valid unvisited forward neighbor strictly inside `conv(E_base)` exists (`v_end = chain[-1]`). Require `len(chain) >= 2`.
  2. **Deterministic Notch Grid:** Evaluate the 9 explicit notch candidates `z(ρ, δθ) = P_base[v_end] + ρ * (cos(θ_r + δθ), sin(θ_r + δθ))` for `(ρ, δθ)` in `[(0.5, 0), (0.75, 0), (1.0, 0), (0.5, -π/12), (0.5, +π/12), (0.75, -π/12), (0.75, +π/12), (1.0, -π/12), (1.0, +π/12)]` (indexed `cand_idx = 0..8`). Filter strictly by:
     - strict CCW convex-hull containment (`det2 > 0` on all edges of `E_base`),
     - **dispatch non-self exclusion:** `‖z - P_base[v_rat]‖^2 >= 1.0`, AND
     - **actual post-shift retained diameter containment:** after shifting `chain[m]` to `P_base[chain[m-1]]` (`m = 1..L-1`, re-occupying `P_base[v_rat]` and vacating `P_base[v_end]`), `max_{q ∈ P_retained} ‖z - q‖ <= D_base`.
     Select the candidate maximizing `min_{q ∈ P_retained} ‖z - q‖` (tie-break: `(-d_min, cand_idx)`). Track the inserted vertex explicitly by its array index **`inserted_idx = v_end`** (whose coordinate is now `z_target`)! If no valid chain or notch exists, set `dispatch_status = "no_valid_ray_target"`.
  3. **Local Frozen-Hull Min-Separation LP (up to `5` sequential steps):** Holding all `E_base` vertices fixed and enforcing cumulative box bounds `|x_i - x_{i,0}|, |y_i - y_{i,0}| <= 0.25` on the chain + 1-ring neighborhood (`dist <= 1.35` from any chain site or `z_target`, excluding `E_base`), maximize `t` subject to linearized pairwise distance `>= t` for all pairs within `1.6` (guarding `d_ij > 1e-12`, else `"lp_failed"`) and active cable distance `<= D_base`. Evaluate exact raw nonlinear `(d_min_post_lp, d_max_post_lp)` on the full `n`-point cloud (stopping on HiGHS failure → `"lp_failed"`).
  4. **Qualification, Zero-Dilation SLTP Handoff, & Certified Final Non-Self Expulsion Check:**
     - If `d_min_post_lp < 0.985` or `d_max_post_lp > D_base * 1.005`, set `dispatch_status = "infeasible_local_glide"` (no SLTP).
     - Otherwise (`dispatch_status = "qualified"`): run **`run_no_dilation_sltp`** (`r0 = 0.02, max_iter = 160, G1_pinned3dof`) directly on the raw unscaled post-LP cloud (NEVER multiplying by `1 / d_min0` at iteration 0!), run exact cross-multiplied monotonic `Q = 2^{40}` polish (`exact_ratio_valid == True`), persist `27C_glide_<slot_id>_q40`, and recertify on the **persisted similarity-normalized `P_final = P_q40_int / sqrt(s_final)`**:
       * **Aligned-Frame Identity-Tracked Final Non-Self Check:** Align `P_final` to `P_base` by exact Kabsch rigid motion (`R, t`, `det R = +1`) fitted strictly on the **fixed extreme hull vertices `E_base`** (recording `hull_align_rmsd`), and compute **`final_inserted_dist_to_orig_vrat = ‖(R P_final[inserted_idx] + t) - P_base[v_rat]‖_2`** (tracking the inserted point by identity `inserted_idx`, NOT a cloud-wide minimum!). Define **`final_non_self_ok = (final_inserted_dist_to_orig_vrat >= 1.0)`**. If `final_non_self_ok == False` (the inserted point migrated back inside the unit ball of `P_base[v_rat]` during SLTP!), mark `final_return_to_orig = True` — a valid measured outcome that does **NOT** qualify for Branch 1 expulsion!
       * Run matched exact CCW `det2 > 0` strict-interior Step-7 mobility (`step7_r_thresh = 1e-6`) on `P_final`, recording `post_step7_status == "ok"`, `n_strict_int_after`, and `n_int_mob_after` (`0` strict-interior sites is explicitly `"ok"` with `n_int_mob_after = 0`; any missing count or failed solve routes Gate 27C to Branch 3!).

### 4.2 Exact `Q = 10^{85}` `IsPocketSwitchFamily`, Normalized Analytic Segment Check, & Approximate Relative Grain Quotient (`g_cov_rel_approx`)
- Runs on **EVERY** Arm 27A candidate target achieving `confirm_status == "ok_below_1e7"` (using persisted normalized `27A_gn85_<cid>` integers `(xs85, ys85)` with exact `s_base = min_d2_int`, `b_base = max_d2_int`).
- **Deterministic Pocket State Construction & Final-Shell Recheck:**
  - Identify strict-interior mobile sites via Step-7 (`det2 > 0`, `step7_r_thresh = 1e-6`) on the full cloud. Let `P_prov` be the provisional shell (`all indices \ all_mobile_sites`). For each mobile site `i`, build a bounded deterministic candidate set of `36` rays (`θ_k = k * π/18`, `k = 0..35`) stepped outward by exact bisection (`30` steps) to the maximal `Q = 10^{85}` integer coordinate `z` satisfying `dist_int^2(z, q) >= s_base` and `<= b_base` for all `q ∈ P_prov`, selecting `z_i^{(1)}` maximizing `dist_int^2(z, z_i^{(0)})` (ties broken by `(-dist_int^2, k)`).
  - Greedily select a maximal mutually non-interfering subset `S_indep` (order `(-step7_rho, idx)`, requiring all 4 cross-pocket state pairs satisfy `s_base <= dist_int^2 <= b_base`), cap at `k_cert = min(len(S_indep), 6)`, define the **final frozen shell `B_final = all indices \ S_cert`**, and **recheck ALL 6 Lean `IsPocketSwitchFamily` clauses against `B_final`** in exact integer ratio arithmetic (`s_cfg >= s_base`, `b_cfg <= b_base`, distinct states, exact cardinalities, invariant extreme hull `E_exact` with certified `hull_iso_card`, and exact canonical sorted integer distance-multiset non-congruence + `hull_iso_card == 1` uniqueness). Valid `k_cert == 0` sets `pocket_status = "ok_zero_pockets"`.
- **Normalized Closed-Form Analytic Segment Check (`[V]` for Straight Segments in Normalized Units):**
  - For each certified pocket `i = 1..k_cert` with integer endpoints `(z_0, z_1)` and every shell vertex `q ∈ B_final` (plus opposing pocket states), compute exact raw squared quadratic minimum `min_d2_raw(q) = min_{t ∈ [0,1]} ‖(1 - t) z_0 + t z_1 - q‖^2` analytically in `mpmath` (`mp.dps = 100`), and **divide by `s_base` before comparing to `1.0`**: `min_seg_d2_norm = min_q (min_d2_raw(q) / s_base)` (and `min_seg_dist_norm = sqrt(min_seg_d2_norm)`). Comparing `min_seg_d2_norm >= 1.0` (equivalently `min_d2_raw >= s_base`) certifies straight-segment feasibility in exact similarity-normalized units!
- **Approximate Relative Shell-Defect Grain Quotient (`g_cov_rel_approx: Optional[int]`, Explicitly `[E]` Relative to Exact Euclidean `IsTriangularLatticeSubset`):**
  - On `B_final`, define approximate unit triangles via exact integer check `T_1_approx(B_final) = { {i,j,k} ⊆ B_final : all 3 pairs satisfy |d2_int - s_base| * 10^60 <= s_base }` (also log float64 `1e-5` diagnostic count separately).
  - Extract maximal edge-connected orientation-consistent $A_2$ grains deterministically: orient each triangle's canonical basis edge `(i < j)` with `e_1 = (p_j - p_i)/‖p_j - p_i‖`, `e_2 = rot60(e_1)` (checking both `±60°` so the 3rd vertex matches `(0, 1)` within `1e-30`), BFS-grow each grain adding edge-adjacent triangles whose vertices match integer coordinates `(a, b)` within `<= 1e-30` (`approx_a2_grain_ok == True`), sort grains by `(-|T_1(K_j)|, min_vertex_idx)`.
  - Using **actual set union** `U_g = ⋃_{j < g} T_1_approx(K_j)`, record **typed** `g_cov_global_approx: Optional[int]` (`int >= 1` or `None`) and **`g_cov_rel_approx: Optional[int]`** (`int >= 1` for smallest `g` with `|T_1_approx(B_final) \ U_g| + 6 * k_cert < |T_1_approx(K_0)|`, or Python `None` alongside separate status string `g_cov_rel_status ∈ {"covered", "unreachable", "empty_triangles"}` so `None` can never be mistaken for an integer cover!).

---

## 5. Pre-Registered Exhaustive Exact-`Fraction` Decision Gates

### `Gate 27A-CoreBuckling` (9 Candidate Targets + `697_c22win` Control)
- **Integrity Gate (checked first → Branch 3 `STRADDLE_OR_INVALID_ORACLE_27A [U]`):**
  - All 10 exact expected target IDs present, no duplicates; all 10 bases have `exact_ratio_valid == True` and `c_lo_frac <= c_hi_frac`.
  - Every target has `gn_status ∈ {"converged", "max_drops_exhausted", "empty_core", "diverged_guard"}` and `confirm_status ∈ {"ok_below_1e7", "skipped_gn_not_converged"} ∪ MEASURED_CONFIRM_FAILS` (`"failed_eplus_lp"` and `"error_internal"` FAIL integrity!).
  - Strict GN/confirm consistency: `gn_converged == (confirm_status != "skipped_gn_not_converged")`, and if `gn_converged` then persisted `27A_gn85_<cid>` has `exact_ratio_valid == True`.
  - Control `697_c22win` has `gn_converged == True` and `confirm_status ∈ {"ok_below_1e7"} ∪ MEASURED_CONFIRM_FAILS`.
  - Every confirmed candidate (`confirm_status == "ok_below_1e7"`) matches EITHER the full-rank skipped schema (`prestress_schema == "full_rank_skipped"`, `d_f == 0`, `kick_triggered == False`) OR the soft-mode schema (`prestress_schema == "soft_mode"`, `d_f >= 1`, `omega_status == "ok"`, finite `vrot_err <= 1e-10`, `prestress_status ∈ {"exact", "slack"}`, finite `beta_star`, and `accel_status == "ok"` whenever `beta_star < -1e-7`, else `accel_status == "not_needed_nonneg_beta"`). Any `"lp_failed"`, missing `beta_star`, or missing acceleration fails integrity!
  - Every triggered kick target (`kick_triggered == True`) has all 4 frames (`kick_pos`, `kick_neg`, `kick_rand_0`, `kick_rand_1`) persisted, `exact_ratio_valid == True`, norm-matched (`<= 1e-12` rel on all 4), and zero outward-interval straddles on `c_kick_best > c_base + 1/1000000` or `c_kick_best > c_rand_best + 1/1000000`.
- **Disjoint Exhaustive Decision Branches (when integrity holds):**
  - `n_cand_confirm` = count of valid converged AND `confirm_status == "ok_below_1e7"` candidates (among the 9 candidates).
  - `P = (n_cand_confirm >= 7) and (ctrl["confirm_status"] in MEASURED_CONFIRM_FAILS)`.
  - `K = (count of triggered kick targets where BOTH c_kick_best > c_base + 1/1000000 AND c_kick_best > c_rand_best + 1/1000000 are TRUE >= 2)`.
  - **Branch 1 (`UNIVERSAL_CORE_AND_VALIDATED_BUCKLING [V]`):** `P and K`.
  - **Branch 2 (`CORE_UNLOCKED_MARGINAL_OR_NOISY_KICK [V/E]`):** `P and (not K)`.
  - **Branch 4 (`RESIDUAL_GN_OR_CONFIRM_SHORTFALL [E]`):** `not P`.

### `Gate 27B-DeconfoundedOdd` (`120`-Run Factorial)
- **Explicit Aggregate Definitions (Primary `D2` Pool, `K = 3` Replicates per `(n, cell)`):**
  - `M(n, cell) = [sorted(c_lo_frac_k)[1], sorted(c_hi_frac_k)[1]]`: sound outward median interval across the 3 primary `D2` replicates `k ∈ {0, 1, 2}` for `(n, cell)`.
  - `M_odd_max(n) = [max_c M_lo(n, c), max_c M_hi(n, c)]` over the 4 axis-aligned positive-amplitude cells `c ∈ {micro3_h025_pi6, micro3_h050_pi6, micro3_h075_pi6, micro3_h100_pi6}`.
  - `B_1573 = [max_r c_lo_frac_r, max_r c_hi_frac_r]` over all `24` primary `D2` runs at `n = 1573` (`8` cells × `3` replicates).
- **Integrity Gate (checked first → Branch 3 `STRADDLE_OR_INELIGIBLE_27B [U]`):**
  - Exact `96` expected primary `D2` run IDs and `24` expected paired `Gentle` run IDs present, no duplicates; all `120/120` have `exact_ratio_valid == True` and `c_lo_frac <= c_hi_frac`; all `24/24` paired `Gentle` runs match `init_array_sha256` identically against their matching primary `k_rep = 0` run; all `32` primary spectra present.
  - Evaluate ALL 10 outward-interval comparisons (`M_odd_max(n) > M(n, ctrl_peel18_b3_000) + 2/1000` × 4 sizes, `M(n, ctrl_peel18_b3_000) > M(n, ctrl_peel10_s2_bow004) + 5/1000` × 4 sizes, `M(1573, micro3_h050_pi6) > M(1573, micro3_h050_pi12) + 1/100`, and `B_1573 >= 255/1000`); if ANY comparison returns `STRADDLE`, route immediately to Branch 3!
- **Disjoint Exhaustive Decision Branches (when integrity holds):**
  - `P = (odd_over_ablated_count >= 3 and odd_over_ablated_at_1573)`.
  - **Branch 1 (`CONFIRMED_AXIS_ALIGNED_MICRO_ODD_ADVANTAGE [V]`):** `P and phase_adv_1573 and B_1573_ge_255`.
  - **Branch 2 (`PEEL18_DOMINATED_NULL_ODD_EFFECT [V]`):** `(not P) and (peel_over_s2_count >= 3)`.
  - **Branch 4 (`MIXED_SIZE_OR_PHASE_RESPONSE [E]`):** Exhaustive complement (primary `D2` response neither Branch 1 nor Branch 2; Gentle comparisons remain separate diagnostics).

### `Gate 27C-GlideAndRelativePockets` (`42` Glide Slots + Scaled Exact Pockets & Approximate Relative Grains)
- **Integrity Gate (checked first → Branch 3 `STRADDLE_OR_BASELINE_FAIL_27C [U]`):**
  - Both baselines (`217_c0`, `506_freshwin`) have `exact_ratio_valid == True` and `base_step7_status == "ok"` with integer `n_int_mob_base >= 3` (`217_c0`) and `>= 4` (`506_freshwin`).
  - All `42` enumerated slot IDs present, no duplicates; every `dispatch_status ∈ {"no_valid_ray_target", "infeasible_local_glide", "lp_failed", "qualified"}`.
  - Every `"qualified"` slot has `dist_orig >= 1.0`, `exact_ratio_valid == True`, valid `[c_slot_lo_frac, c_slot_hi_frac]`, persisted `Q = 2^{40}` frame, `post_step7_status == "ok"`, non-negative integer `n_int_mob_after`, finite `final_inserted_dist_to_orig_vrat`, and boolean `final_non_self_ok`.
  - For every `"qualified"` slot satisfying BOTH `final_non_self_ok == True` AND `n_int_mob_after < n_int_mob_base`, evaluate `c_slot >= c_base - 1/100000`: if `STRADDLE` (`c_slot_lo < c_base_hi - 1/100000 and c_slot_hi >= c_base_lo - 1/100000`), route immediately to Branch 3!
  - Every Arm 27A candidate target with `confirm_status == "ok_below_1e7"` has a complete pocket/grain record with `pocket_status ∈ {"ok", "ok_zero_pockets"}`, `g_cov_rel_status ∈ {"covered", "unreachable", "empty_triangles"}`, typed `g_cov_rel_approx` (`int >= 1` iff `"covered"`, `None` otherwise), and `approx_a2_grain_ok == True` whenever grains are non-empty.
- **Disjoint Exhaustive Decision Branches (when integrity holds):**
  - Let `R` = exists a `"qualified"` slot satisfying ALL THREE of: `final_non_self_ok == True` (certified non-self in aligned final persisted `Q = 2^{40}` frame!), `n_int_mob_after < n_int_mob_base`, AND `c_slot_lo >= c_base_hi - 1/100000` (TRUE).
  - **Branch 1 (`EXPULSION_REDUCES_MOBILITY_WITHOUT_DEFECT_LOSS [V]`):** `R`.
  - **Branch 2 (`NO_GLIDE_EXPULSION_AND_SCALED_POCKETS_APPROX_GRAINS [V/E]`):** `(not R)` (finite 42-trial glide observation — not a general impossibility proof!), `>= 5` distinct confirmed targets (spanning `>= 3` distinct `n` values including `>= 1` target with `n >= 1165`) certify exact `Q = 10^{85}` `IsPocketSwitchFamily` with `k_cert >= 3` and `hull_iso_card == 1` (`>= 1` target achieving `k_cert == 6`, `64/64` non-congruent), AND separately `>= 5` distinct confirmed targets (including `217_c0` and `506_c22win`) achieve `g_cov_rel_status == "covered"` (`isinstance(g_cov_rel_approx, int) and g_cov_rel_approx >= 1`, carrying `[E]` approximate-grain evidence level; both target sets are reported explicitly!).
  - **Branch 4 (`PARTIAL_POCKET_SCALING_OR_DIAGNOSTIC [V/E]`):** Exhaustive complement.

---

## 6. Mandatory Zero-Data-I/O Smoke Suite (`--smoke-test`, `SMOKE_ALLOWED_NS = {4, 5, 6, 7, 19, 37, 74, 91}`)

1. **`ST-1`:** Unconditional `N_CONFIRM` denial (`RuntimeError` on all 10 holdout sizes without entering geometry code), `_mpi_` exact binary-tuple extraction + nonfinite-tuple error test (mpmath `1.3.0`/`1.4.1`), in-memory allowlist & symlink rejection check, zero reads/stats/writes under `experiments/results/`.
2. **`ST-2`:** Deterministic frozen `n = 19` hexagonal-shell-plus-1-flex-arch fixture (explicit deterministic lattice coordinates constructed inline, perturbed by `10^{-12}`): verifies `safe_chord_gn(rcond=1e-9, step_guard=1e-3)` convergence `< 1e-70` AND an explicit step-guard halving-trigger case (`max_abs_dz * max_res > 1e-3`).
3. **`ST-3`:** Virial pure-strut check, `⟨v_min, a_orth⟩ = 0` symmetric orientation norm check (`<= 1e-13`), 2-vs-2 matched-norm `se(2)^⊥` random kicks (`rel_err <= 1e-12`), in-memory serialization/round-trip of all 4 `Q = 2^{40}` frames, and Gate 27A regressions for `failed_eplus_lp` control (→ Branch 3), full-rank skipped schema (→ accepted!), and missing-frame/missing-`beta_star` routing (→ Branch 3).
4. **`ST-4`:** Deterministic `n = 37` `_peel_18_exact_hull` (`beta3 = 0` vs `> 0`, `phi3 = π/6` vs `π/12`), bit-exact `init_array_sha256` pairing + mismatch rejection, exact cross-multiplied monotonic polish (improvement / tie / worsening), AND Gate 27B median-vs-best aggregate regression (`[0.245, 0.245, 0.256]` vs control `0.250` MUST FAIL the `+0.002` median margin!).
5. **`ST-5`:** Synthetic `n = 37` vacancy glide testing ALL status paths (`no_valid_ray_target`, `infeasible_local_glide`, `lp_failed`, `qualified`), boundary equalities (`dist_orig == 1.0`, `d_min_post_lp == 0.985`), zero-dilation SLTP handoff check, **final-return-to-original-site regression** (`dist_orig >= 1.0` at dispatch, `final_inserted_dist_to_orig_vrat < 1.0` after SLTP → MUST NOT trigger Branch 1!), and **normalized analytic quadratic segment regression** (raw squared min `4` with `s_base = 16` → normalized `1/4 < 1.0` obstructed, vs `>= s_base` feasible!).
6. **`ST-6`:** Deterministic inline `n = 37` `Q = 10^{85}`-quantized `A₂` 2-pocket crystal fixture verifying all 6 exact-integer `IsPocketSwitchFamily` clauses + typed **`g_cov_rel_approx == 1`** (`g_cov_rel_status == "covered"`, actual union check) while `g_cov_global_approx is None` (`"unreachable"`), plus regression confirming string `"none_unreachable"` cannot pass typed `int` cover checks!
7. **`ST-7`:** Exhaustive truth-table & edge-case unit tests covering all 4 branches of `Gate 27A`, `Gate 27B`, and `Gate 27C`: strict/weak equalities, nonzero-width straddles, missing/duplicate IDs, invalid `exact_ratio_valid`/`confirm_status`/`Step-7`/persistence, Gate 27A both-comparator requirement, Gate 27B `n = 1573` inclusion + `B_1573` threshold, Gate 27C possible-pass vs straddle distinction, and `warnings.simplefilter("error")` enforcement (verifying non-allowlisted `OptimizeWarning` still raises!).
