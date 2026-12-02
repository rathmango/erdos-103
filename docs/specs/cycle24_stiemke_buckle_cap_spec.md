# Cycle 24 Track 2 Pre-Registered Specification (`cycle24-stiemke-buckle-cap-v2`)

- **Spec ID:** `cycle24-stiemke-buckle-cap-v2` *(replaces `v1`, resolving all Phase 1 independent audit blockers `B-B1`–`B-B7`, co-seal pins `B-P1`–`B-P6`, and reporting notes `B-N1`–`B-N2` in `docs/verifications/cycle24_phase1_codex_audit.md`)*
- **Branch:** `research/cycle24`
- **Target Script:** `experiments/audit_c24_stiemke_buckle_cap.py`
- **Result Artifacts (committed ONLY after sealed execution):**
  - `experiments/results/cycle24_stiemke_buckle_cap.json`
  - `experiments/results/cycle24_stiemke_buckle_cap_coords.json.gz`
- **Holdout Firewall (`assay I4.a`, `I5.b–c`, `I9.d`):**
  - `N_CONFIRM = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` is strictly forbidden (hard runtime assertion `assert n not in N_CONFIRM` before every seed generation, optimization, certificate decode, or diagnostic).
  - `experiments/results/cycle19_witnesses_and_coords.json.gz` is strictly forbidden (never imported, opened, read, or stat-probed). `confirm_peeks = 1` remains untouched.
  - Zero imports from `audit_c19_*` or any prior experiment script (`audit_c24_stiemke_buckle_cap.py` is 100% self-contained).

---

## 1. Provenance, Pinned Input Schemas, Smoke Mode & Determinism (`B-B1`, `B-N2`)

### 1.1 Strict `open_tracked` File, Hash & Schema Allowlist
Every read of an existing repository file MUST pass through `open_tracked(rel_path)` which resolves the canonical path inside the repository root, reads the exact raw bytes once, computes `sha256(raw_bytes)`, asserts exact match against the pinned table below (raising `PermissionError` or `ValueError` on any mismatch or unlisted path), records `(rel_path, sha256)` in `meta.sealed_inputs`, and decodes strictly from those same hashed raw bytes:

| Allowlisted Relative Path | Pinned SHA-256 (Committed Bytes) | Allowed Keys & Verified Schema | Key → `n` |
| :--- | :--- | :--- | :--- |
| `experiments/results/cycle20_u8_highprec_coords.json.gz` | `daceac01b344cfe6a4160d858f650ad5365ac9640eb47b276966fd96cc29b080` | **Root-level** key `"C15_n217_a2_reul3_1"` (no `"certificates"` parent): `xs_int_str`, `ys_int_str` (lists of 217 decimal strings), `rat_denom_pow10 == 85` (Arm 24D-2 only) | `217` |
| `experiments/results/cycle22_vacancy_d6_cliff_coords.json.gz` | `e2454a5848459bb209c62506f708ac0aeff7a850cd23ccf084e56066569b559d` | `certificates["armB1_n1483_d6_winner"]`: `Q == 2^40`, `xs_int`, `ys_int` (1483 ints), string `min_d2_int`, string `max_d2_int` | `1483` |
| `experiments/results/cycle22_vacancy_d6_cliff.json` | `06ce6aca9c492a7a3f0df028956870089bdf24b77652bce55472d797a88c32cc` | Read-only baseline lists `arm_b1.target_summaries`, `arm_b2.cliff_summaries` | metadata only |
| `experiments/results/cycle23_converged_kkt_arch_coords.json.gz` | `8a87f9f22a5a82e6d246ad7069d05a7f83ae40111bfafc75ddfe321025c7ccfb` | `certificates[k]` for `k ∈ {"arm2a_n506_c22win_q40", "arm2b_n506_fresh_winner_q40", "arm2a_n697_c22win_q40", "2C-B1-uncon_n1261_winner_q40"}`: `Q == 2^40`, `xs_int`, `ys_int`, int `min_d2_int`, int `max_d2_int`, string `D_ratio_str`, string `c_exact_str` | `506, 506, 697, 1261` |
| `experiments/results/cycle23_converged_kkt_arch.json` | `b9f1fc63f58a0728ac7011ae0d7cbc8d94f427af8fffc0ad28b3367b2529644b` | Read-only `baselines.grid228_verified[str(n)]` (`q_max` int, `center_uv30` 2-int list, `c_grid228` float) for `n ∈ {697, 1165, 1395, 1573}` | metadata only |

Decoding assertions: for every decoded coordinate entry, assert `len(xs) == len(ys) == expected_n`, `expected_n not in N_CONFIRM`, exact big-integer re-computation of `(s, b)` matches stored `(min_d2_int, max_d2_int)` when present, and record any schema mismatch as a hard abort before optimization.

### 1.2 Smoke Test Mode (`--smoke-test`)
- Must execute and pass cleanly BEFORE committing the pre-execution co-seal.
- Enforces **ZERO reads of ALL 5 allowlisted files** (hard-disabled `open_tracked` in smoke mode!) and **ZERO writes of any output or temporary files** (including worker scratch files).
- Exercises synthetic in-memory fixtures strictly for `n ∈ {4, 7, 91, 151}` (`n ∉ N_CONFIRM`, `n ∉ {217, 506, 697, 1165, 1261, 1395, 1483, 1573}`):
  1. Exact `M_raw_int` mod-`p` rank on the unit square `(0,0),(3,4),(-4,3),(-1,7)` (asserting exact rank `5`, confirming immunity to the `B-B3` rounding counterexample!).
  2. Adversarial signed limb-split matrix-multiply vs pure-Python big-int oracle at both `b = 28` (`L_UVM = 2, L_T = 5`) and `b = 42` (`L_UVM = 3, L_T = 7`), asserting exact bit-for-bit equality!
  3. Exact `Fraction` `rho_indiv` unit tests on planted tangent-strut, tangent-cable, zero-discriminant, 0-ray, 1-ray, and antipodal-`π` cases.
  4. Exact `s0_a2disk_concentric_rings` and `s1_hex_lenticular_arcs` generation on `n = 151` (asserting exact cardinality `151`, finite coords, `d_min > 0`, `norm_mult ≤ 1.25`).
  5. Synthetic `n = 91` end-to-end pipeline: SLTP + L-BFGS-B + `Q = 2^40` oracle + 2-stage Stiemke LP + 100-digit Chord-GN + iterative `E^+` stripping + 120-digit `M_pinv` projection + joint LP pocket re-placement + `Q = 10^{85}` exact cert + outward `certify_weyl_rank` + `rho_indiv` + `unilateral_open` classifier + `$D_6$` equivariant SLTP + `η`-spectrum + fixed-hull re-packing + planted gate unit tests covering success, missing-control, failed-cert, and tie branches.

### 1.3 Determinism, Threading & Metadata Separation (`B-N2`)
- Set `OMP_NUM_THREADS=1`, `OPENBLAS_NUM_THREADS=1`, `MKL_NUM_THREADS=1`, `VECLIB_MAXIMUM_THREADS=1`, `NUMEXPR_NUM_THREADS=1` prior to importing NumPy/SciPy.
- All `scipy.optimize.linprog(..., method="highs")` calls pin `options={"threads": 1, "presolve": True, "primal_feasibility_tolerance": 1e-9, "dual_feasibility_tolerance": 1e-9, "simplex_iteration_limit": 50000, "ipm_iteration_limit": 500}`.
- **Stable deterministic RNG seeds (`B-B6`):** For any run identified by `(arm_id, n, run_label)`, derive `seed_int = int(hashlib.sha256(f"c24:{arm_id}:{n}:{run_label}".encode("utf-8")).hexdigest()[:16], 16) % (2**31 - 1)` and use `np.random.default_rng(seed_int)`. Never use Python's process-salted `hash()`.
- **JSON `meta` structure (`B-N2`):** Separate `meta.sealed` (`spec_id`, `git_head_sha`, `script_sha256`, `spec_sha256`, `inputs_sha256`) cleanly from `meta.execution` (`utc_started`, `utc_finished`, `wall_time_sec`, `workers`, `confirm_peeks = 1`, `python_version`, `scipy_version`, `numpy_version`, `mpmath_version`).

---

## 2. Exact Oracles, Directed Enclosures & Certification Pipeline (`B-B2`, `B-B3`, `B-B4`, `B-P1`–`B-P3`, `B-N1`)

### 2.1 Single-Scale Exact Integer Oracle (`Q = 2^40` & `Q = 10^{85}`) + Directed Interval Comparison (`B-B2`)
For any quantization scale `Q ∈ {2**40, 10**85}` and float64/mpmath input `P ∈ ℝ^{n × 2}`:
1. Validate all entries finite (`all(isfinite)`). Compute float64 `d_min_f64`; abort with status `"invalid_coincident"` if `d_min_f64 ≤ 1e-12` or nonfinite. Pre-scale `P ← P / d_min_f64` if `d_min_f64 < 1.0`.
2. Quantize directly to **arbitrary-precision Python `int`** coordinates `X_i = (x_i, y_i)` (`x_i = int(round(P_{i,0} * Q))` in float64 for `Q = 2^40`, or `int(mp.nint(P_mp[i,0] * Q))` in `mp.dps = 120` for `Q = 10^{85}`).
3. Promote to Python `int` **before** subtraction and squaring, computing exact `d2_int(i, j) = (x_i - x_j)^2 + (y_i - y_j)^2` for all $0 \le i < j < n$ (zero `int64` overflow possible). Define:
   $$s := \min_{i < j} d2_{\text{int}}(i, j), \qquad b := \max_{i < j} d2_{\text{int}}(i, j).$$
   Assert `s > 0` and `b ≥ s`.
4. **Unified Exact Realization (`P_norm`):** The certificate represents the exact unit-separated point set $P_{\text{norm}} := \{X_i / \sqrt{s}\}_{i=0}^{n-1} \subset \mathbb{R}^2$, whose exact minimum pairwise distance is identically $1$ and exact squared diameter is identically $D_{\text{exact}}^2 = b / s$. *(Never use an independently rounded rational `D` or separate inflation scale!)*
5. **Directed Interval Enclosure (`mp.iv.dps = 120`):** Evaluate exact `D_iv = iv.sqrt(iv.mpf(b) / iv.mpf(s))` and `c_iv = iv.sqrt(iv.mpf(2) * iv.sqrt(3) * n / iv.pi) - D_iv`, yielding `[c_lo, c_hi]` (`c_lo ≤ c_exact ≤ c_hi`, width `< 10^{-110}`). Persist exact `s` (`min_d2_int`), `b` (`max_d2_int`), `c_lo_str` (downward-rounded 40-digit decimal guaranteed `≤ c_exact`), `c_hi_str`, `D_lo_str`, `D_hi_str`, and float64 `c_lo`.
6. **Directed Threshold Comparisons:** Any lower-bound inequality `c_exact ≥ τ` requires `c_lo ≥ τ`; any upper-bound inequality `c_exact < τ` requires `c_hi < τ`. If `c_lo < τ ≤ c_hi`, classify the comparison explicitly as `"unresolved_interval"`.

### 2.2 All-Pairs-Checked Converged SLTP + L-BFGS-B Optimizer (`B-P3`)
- **Objective:** Minimize exact normalized diameter $f(P) := D(P) / d_{\min}(P)$ (with scale-invariant centering `P ← P - mean(P)` after normalization).
- **Screening windows (`B-P3`):** At trust-region box half-width `r` (`‖Δp_i‖_∞ ≤ r`), include all strut pairs with `dist ≤ 1 + max(0.25, 8 * r)` (via `cKDTree`, covering worst-case pair variation `2√2 r ≈ 2.83 r` plus diameter decrease `2√2 r` with margin `8 r > 4√2 r ≈ 5.66 r`) and all cable pairs with `dist ≥ D - max(0.25, 8 * r)` (computed directly from exact all-pairs distances `pdist`!).
- **All-pairs verification on EVERY accepted step:** On each LP step `ΔP`, compute exact float64 all-pairs `d_min_new`, `d_max_new` via `scipy.spatial.distance.pdist`. Define exact ratio `R_old = d_max_old / d_min_old` and `R_new = d_max_new / d_min_new`.
  - Accept iff `R_new < R_old - 1e-15` (and finite, `d_min_new > 1e-6`), then normalize `P ← (P + ΔP) / d_min_new` (`d_min = 1.0`, `D = R_new`).
  - Let `actual_gain = R_old - R_new` and `pred_gain = D_old - D_lp` (predicted LP diameter reduction).
  - **Strong acceptance:** if accepted AND `pred_gain > 0` AND `actual_gain ≥ 0.25 * pred_gain`, grow `r ← min(r_max, 1.35 * r)` with `r_max = 0.15`; if accepted weakly, keep `r`; if rejected, shrink `r ← 0.5 * r`.
- **Exact `stop_reason` vocabulary:**
  - `"r_conv_tol"`: `r < r_conv_tol = 1e-10`.
  - `"pred_tol"`: `0 ≤ pred_gain < 1e-13` for 2 consecutive iterations.
  - `"lp_fail_collapse"`: HiGHS LP fails/infeasible at `r < 1e-9` (if LP fails at `r ≥ 1e-9`, shrink `r ← 0.5 * r` and retry).
  - `"max_iter"`: reached iteration budget (`120` in Arm 24A-Buckle, `150` in Arms 24B/24C).
  - `"error_nonfinite"`: nonfinite coordinates or coincident points encountered (excluded from eligible winners).
- **L-BFGS-B Polish:** Run `scipy.optimize.minimize(..., method="L-BFGS-B", options={"maxfun": 150, "ftol": 1e-15, "gtol": 1e-12})` minimizing the smooth exact-scale log-sum-exp / hinge penalty on true all-pairs `s_min` and `c_max` (accepting polished coordinates ONLY if exact `Q = 2^40` `c_lo` strictly improves over pre-polish `Q = 2^40` `c_lo`!), followed by the `Q = 2^40` oracle.

### 2.3 Two-Stage 100-Digit Stiemke Core Extraction & Exact `Q = 10^{85}` Certification (`B-B2`, `B-B3`, `B-B4`, `B-P1`, `B-P2`, `B-N1`)
Given exact input `(X_0, s_0, b_0)` with normalized float64 view `P_0 = X_0 / √s_0`, `D_0 = √(b_0 / s_0)`:
1. **Step 1 — Float64 Stiemke Heuristic Candidate Selector (`[E]`):**
   - Collect candidate active struts `dist ≤ 1 + 1e-6` and candidate active cables `dist ≥ D_0 - 1e-6` (also logging micro-gap census at `{1e-9, 1e-8, 1e-7, 1e-6}`). Guard: if `|E_c| == 0` or `|E_s| == 0`, return `stage2_status = "failed_step1_empty"`.
   - Solve `min t` s.t. `‖M_f64 ω‖_∞ ≤ t`, `ω ≥ 0`, `∑_{e ∈ E_c} ω_e = 2`. If LP fails or `t_min > 1e-3`, return `stage2_status = "failed_step1_lp"`.
   - Solve capped support LP `max ∑_e u_e` s.t. `0 ≤ u_e ≤ ω_e`, `u_e ≤ 1e-3`, `‖M_f64 ω‖_∞ ≤ max(5 * t_min, 1e-10)`, `ω ≥ 0`, `∑_{e ∈ E_c} ω_e = 2`.
   - Define `E_cand := {e : gap(e) ≤ 1e-9 or ω_e ≥ 1e-11}` and `V_cand` as vertices incident to `E_cand`. Record heuristic `n_rat_stiemke_f64 = n - |V_cand|` (`[E]`) alongside strict Stage-1 peeling `n_rat_peel_strict` (`[E]`).
2. **Step 2 — 100-Digit Chord-Gauss-Newton Polish (`mp.dps = 120`, Non-Degenerate Gauge, `B-B4`):**
   - Select gauge pair `(a, b)` in `V_cand`: prefer the active cable pair `(a, b) ∈ E_cand_cables` with largest `max(|x_b - x_a|, |y_b - y_a|)` (fallback: max-distance pair in `V_cand`). Fix `x_a, y_a`; if `|x_b - x_a| ≥ |y_b - y_a|` fix `y_b`, else fix `x_b` (guaranteeing transverse lever arm `≥ D / √2 > 0`, cleanly eliminating all 3 rigid motions!).
   - Nonlinear system `F(P_{V_cand}, D) = 0`: `‖p_i - p_j‖^2 - 1 = 0` for `(i, j) ∈ E_cand_struts`, `‖p_i - p_j‖^2 - D^2 = 0` for `(i, j) ∈ E_cand_cables`.
   - Compute `J_pinv = np.linalg.pinv(J_f64, rcond=1e-12)` and run up to `15` Chord-GN steps in `mp.dps = 120` until `max |F| < 10^{-75}` (success threshold `< 10^{-70}`).
   - *Outlier drop (rebuilding `J_pinv` each time):* If `max |F| > 10^{-50}` after 8 steps, drop the single edge in `E_cand` with Step-1 `ω_e < 1e-9` having largest `|F_e|` (up to 3 drops), update `V_cand`, re-select gauge if needed, rebuild `J_pinv`, and re-polish. If still `≥ 10^{-70}`, return `stage2_status = "failed_gn"`.
3. **Step 3 — Complete Iterative Primal `E^+` Support-Union Stripping (`B-B4`):**
   - On the 100-digit polished core `(P_{V_cand}, D)`, initialize `E_rem = E_cand`, `E_dropped = ∅`.
   - Loop up to `20` passes: solve the primal Gordan LP `max ∑_{e ∈ E_rem} z_e` s.t. `0 ≤ z_e ≤ 1`, `-1 ≤ v ≤ 1` (with the 3 non-degenerate gauge pins `v_pin = 0`), `(p - q)·(v_p - v_q) ≥ z_e` (all `e ∈ E_rem_struts`), `(p - q)·(v_p - v_q) ≤ -z_e` (all `e ∈ E_rem_cables`). *(Every pass finds a maximal subset of edges in `E_rem` simultaneously opening; dropping them and repeating finds the COMPLETE union `E^+`, defeating single-pass counterexamples like `(v, v, -v+w)`!)*
   - If LP fails: return `stage2_status = "failed_eplus"`. Let `S_pos = {e ∈ E_rem : z_e > 1e-9}`. If `S_pos == ∅`: break (checking `max z_e ≤ 1e-11`, else flag `"failed_eplus_gap"`). Otherwise `E_rem ← E_rem \ S_pos`, `E_dropped ← E_dropped ∪ S_pos`.
   - Let `V_stress` be the vertices incident to `E_rem`, `E_stress = E_rem`, `R_stress = A \ V_stress`. If `|E_dropped| > 0`, rebuild gauge and `J_pinv` on `(V_stress, E_stress)`, re-polish with 100-digit Chord-GN to `max |F| < 10^{-75}`, and run one confirmation pass of the `E^+` LP asserting `max z_e ≤ 1e-11`.
4. **Step 4 — Uncapped Interior Self-Stress LP & 120-Digit `M_pinv` Refinement (`B-B4`):**
   - On `(V_stress, E_stress)`, solve `max τ` s.t. `M_f64 ω = 0`, `∑_{e ∈ E_stress_cables} ω_e = 2`, `ω_e ≥ τ` (**no artificial `ω_e ≤ 1` upper cap!**). Assert LP succeeds and `τ > 0` (else return `stage2_status = "failed_stress_lp"`).
   - Compute `M_pinv = np.linalg.pinv(M_f64, rcond=1e-12)`. Run up to `12` steps in `mp.dps = 120`: compute `r_mp = M_unit_mp(P_{V_stress}) @ ω_mp`, `s_res = max |r_mp|`; if `s_res == 0` or `‖r_mp‖_2 < 10^{-90}`, short-circuit and break; else `ω_mp ← ω_mp - s_res * (M_pinv @ float64(r_mp / s_res))`. Assert `min(ω_mp) > 0`.
   - Convert `ω_mp` to exact rational `ω_rat = [Fraction(int(mp.nint(w * 10**100)), 10**100) for w in ω_mp]` (asserting every numerator `> 0`) and serialize exact `(num_str, den_str)` for replay (`B-N1`).
5. **Step 5 — Joint Multi-Rattler Max-Margin LP Pocket Re-Placement (`B-P1`):**
   - Freeze 100-digit polished core `(P_{V_stress}, D)`. If `R_stress` is nonempty, run up to 3 rounds with box half-widths `b_iter ∈ [1e-5, 1e-7, 1e-9]`:
     * Rebuild candidate pairs involving `R_stress` from current coordinates (`dist ≤ 1 + 1e-3` for struts; `dist ≥ D - 1e-2` for cables; `2√2 * b_iter ≪ 1e-3`).
     * If candidate list is empty, set `ΔP_R = 0` and break. Otherwise solve joint LP maximizing `μ` (capped by `μ ≤ 1.0` to prevent unboundedness) subject to `‖Δp_r‖_∞ ≤ b_iter`:
       - Candidate struts `(r, q)`: `‖p_r - p_q‖^2 + 2(p_r - p_q)·(Δp_r - Δp_q) ≥ 1 + μ` (nonlinearly conservative by `+‖Δp_r - Δp_q‖^2 ≥ 0`).
       - Candidate cables `(r, q)`: `‖p_r - p_q‖^2 + 2(p_r - p_q)·(Δp_r - Δp_q) + 8 * b_iter^2 ≤ D^2 - μ` (exact uniform upper bound on `‖Δp_r - Δp_q‖^2 ≤ 8 b_iter^2`, valid for both core–rattler `2 b_iter^2` and rattler–rattler `8 b_iter^2`!).
     * Post-check actual nonlinear distances after applying `ΔP_R`; accept move only if all-pairs feasibility improves/holds strictly; stop once min non-core clearance exceeds `1e-12` (if infeasible/failed, retain original `P_{R_stress}` and log `rattler_lp_status`).
6. **Step 6 — Exact `Q = 10^{85}` Certification, Unrounded `M_raw_int` Mod-`p` Rank & Outward Weyl/Farkas Enclosure (`B-B2`, `B-B3`, `B-N1`):**
   - Quantize ALL `n` points `(P_{V_stress}, P_{R_stress})` via Section 2.1 at `Q = 10**85` → exact integer `(X_i, s, b)` and unified normalized realization `P_norm = X_i / √s`, `D_exact = √(b / s)`.
   - **Exact core activity residual check (`[V]`):** Verify in exact big-integer / directed interval arithmetic:
     * `max_{e ∈ E_stress_struts} (d2_int(e) - s) / s ≤ 10^{-70}` (and `d2_int(e) ≥ s` for ALL pairs),
     * `max_{e ∈ E_stress_cables} (b - d2_int(e)) / s ≤ 10^{-70}` (and `d2_int(e) ≤ b` for ALL pairs).
     * Assert `|c_lo - c_input_exact| ≤ 1e-7` and `|c_hi - c_input_exact| ≤ 1e-7` (comparing against the input's own exact `Q = 2^40` `(s_0, b_0)` `c_iv`).
   - **Exact Unrounded Mod-`p` Rank Cross-Check (`B-B3`):** Build the exact integer difference matrix `M_raw_int` directly from `X_i` (`±(X_p - X_q) mod p` on `V_stress` and `E_stress`, **ZERO rounding, ZERO normalization**, preserving exact translational AND rotational kernel `(-y, x)` over `ℤ` and `𝔽_p`!). Run `int64` modular Gaussian elimination with fully reduced products `(a * b) % p` over deterministic primes `[1000000007, 1000000009, 1000000021]`, stopping at the first prime achieving `rank_mod_p == 2|V_stress| - 3` (which rigorously proves `rank_ℚ(M_raw) = rank_ℝ(M_unit(P_norm)) = 2|V_stress| - 3`!). Record prime used and rank.
   - **Exact Outward Rectangular `certify_weyl_rank` (`B-B3`):**
     * Define exact `M_unit(P_norm)` in `mp.iv` (`mp.dps = 120`, unit vectors `(X_p - X_q) / √d2_int(p, q)`).
     * Attempt `b_bits = 28` (`q = 2**28`, `LIMB_BITS = 15`, `L_UVM = 2`, `L_T = 5`); if `λ_lo ≤ 0` or `σ_low ≤ 0`, automatically run fallback `b_bits = 42` (`q = 2**42`, `LIMB_BITS = 15`, `L_UVM = 3`, `L_T = 7`).
     * Quantize `M_hat = round(M_unit * q)` (nearest int), compute thin float64 SVD `U, s_f64, Vt` of `M_hat / q` (`r = 2|V_stress| - 3`), quantize `U_hat = round(U[:, :r] * q)`, `V_hat = round(Vt[:r, :].T * q)`.
     * **Runtime overflow assertions:** Assert `max(2*|V_stress|, |E_stress|) * (2**15 - 1)**2 < 2**52`, `max(|U_hat|, |V_hat|, |M_hat|) < 2**(L_UVM * 15)`, and after computing exact sparse `T_int = U_hat^T M_hat` (in Python `int`), assert `max(|T_int|) < 2**(L_T * 15)`.
     * **Signed-magnitude limb BLAS + Python big-int recombination:** Split `A = sign(A) * ∑_k limb_k * 2^{15 k}` propagating sign to every limb; compute limb-pair products in float64 BLAS (`exact` in binary64 since `< 2^52`) and accumulate **every** recombined matrix (`G_U = U_hat^T U_hat`, `G_V = V_hat^T V_hat`, `B_int = T_int V_hat`) and **every** Gershgorin row sum strictly in **Python arbitrary-precision `int`**!
     * **Directed outward Fan–Hoffman + Gershgorin enclosure (`mp.iv.dps = 120`):**
       - `λ_lo`: exact lower bound on `λ_min(sym(B_int) / q^3)` via Gershgorin `min_i (B_ii - (1/2) ∑_{j ≠ i} |B_ij + B_ji|) / q^3`.
       - `u_hi`: exact upper bound on `‖U_hat / q‖_2` via `√(max_i (∑_j |G_U[i,j]|) / q^2)`.
       - `v_hi`: exact upper bound on `‖V_hat / q‖_2` via `√(max_i (∑_j |G_V[i,j]|) / q^2)`.
       - `e_hi`: exact directed Frobenius upper bound on `‖M_unit(P_norm) - M_hat / q‖_F` in `mp.iv`.
       - `σ_low := max(0, λ_lo / (u_hi * v_hi) - e_hi)` evaluated strictly outward (`σ_low > 0` required!).
   - **Exact Directed Farkas Margin (`B-B2`, `B-N1`):** Compute directed interval upper bound `R_hi ≥ ‖M_unit(P_norm) @ ω_rat‖_2` in `mp.iv.dps = 120`, and outward lower bound `delta_cert := min(ω_rat) - R_hi / σ_low`. Require `delta_cert > 0`!
   - **Evidentiary Tag Discipline (`B-B2`):**
     * Certified **`[V]`**: exact `Q = 10^{85}` unit-separated `c_exact` lower bound `[c_lo, c_hi]`, exact core activity residuals `≤ 10^{-70}`, exact rank `2|V_stress| - 3`, and exact labelled Gordan/Farkas certificate **`E^+(M_unit(P_norm)) = ∅ [V]`**.
     * Explicitly tagged **`[E-hp]`**: `first_order_rigid_core_algebraic` (the nearby exact algebraic realization with exact `= 1` / `= D` core equalities, recognizing that rational Cartesian coordinates cannot represent `√3` equilateral triangles identically).
     * Any failure in Steps 1–6 returns an explicit non-certified `stage2_status` (treated as `"unknown"`, never as proof of mobility or absence of stress!).
7. **Step 7 — Exact `Fraction` Full-Segment `rho_indiv` on `R_stress` (`B-P2`):**
   - For every `p ∈ R_stress`, collect active signed rays from `X_i` (struts within `d2_int ≤ s * (1 + 1e-6)^2` give `X_p - X_q`; cables within `d2_int ≥ b * (1 - 1e-6)^2` give `X_q - X_p`).
   - Construct exact rational escape direction `u_rat = (u_x, u_y) ∈ ℤ^2 \ {(0, 0)}` (`Q_dir = 2**30`):
     * `0` rays → `u_rat = (1, 0)`.
     * `1` ray `r` → `u_rat = round_nonzero(r / ‖r‖ * Q_dir)`.
     * `≥ 2` rays → sort angles deterministically `(atan2, vertex_idx)`, find largest cyclic gap `[θ_a, θ_b]` (`θ_b := θ_a + gap`, tie-break by smallest `θ_a`): if `gap > π + 1e-12`, take `θ_esc = θ_a + gap/2 + π`; if `|gap - π| ≤ 1e-12` (two antipodal struts, zero opposing cables), ALSO evaluate exact perpendicular integer candidates `±(-(X_{q_1,y} - X_{p,y}), X_{q_1,x} - X_{p,x})` (checking all active cables immediately!).
   - Certify the **full continuous segment** `[0, T_cert]` in exact `Fraction` arithmetic directly on the raw integer frame `(X_i, s, b)`:
     * For every `q ≠ p`, `f_q(t) := A t^2 + 2 B_q t + C_q` with `A = u_x^2 + u_y^2 > 0`, `B_q = (X_p - X_q)·u_rat`, `C_q = ‖X_p - X_q‖^2`.
     * Compute exact maximal feasible `T_q` per pair (for struts: exact minimum on `[0, T]` is `f_q(clamp(-B_q / A, 0, T)) ≥ s`; for cables: exact maximum on `[0, T]` is `max(f_q(0), f_q(T)) ≤ b`), round `T_max = min_q T_q` **downward** onto a dyadic rational grid `floor(T_max * 2^40) / 2^40` (`T_cert ≥ 0`), and run a final **exact `Fraction` full-segment verification** over ALL `n - 1` vertices `q ≠ p` (`f_q(clamp(-B_q/A, 0, T_cert)) ≥ s` AND `f_q(0) ≤ b` AND `f_q(T_cert) ≤ b`)!
     * Exact normalized displacement `rho_exact^2 = (T_cert^2 * A) / s` (`Fraction`), yielding directed interval `[rho_lo, rho_hi]` (`mp.iv.dps = 120`).
   - Report BOTH `n_outside_core = |R_stress| = n - |V_stress|` AND `n_certified_mobile = |{p ∈ R_stress : rho_lo(p) > 0}|` separately (`B-P1`). Note: `rho_lo(p) == 0` does not prove immobility (`B-P2`).

---

## 3. Run Matrix, Exact Seed Specifications & Runtime Budget (`B-B5`, `B-B6`, `B-P4`–`B-P6`)

### 3.1 Arm 24A-Cert (`5` Persisted Record Inputs — Exact `Q = 10^{85}` Certification)
- Inputs: `506_c22win` (diagnostic comparison to C23), plus primary evaluation set `T_24A = {506_freshwin, 697_c22win, 1261_uncon_win, 1483_d6_c22win}`.
- Persist all 5 exact `Q = 10^{85}` certificates (`X_i`, `s`, `b`, `V_stress`, `E_stress`, `omega_rat`, `rho_indiv` witnesses, Weyl/Farkas & mod-`p` audit numbers) to `cycle24_stiemke_buckle_cap_coords.json.gz`.

### 3.2 Arm 24A-Buckle (`4` Targets in `T_24A` × (`1` Matched Un-Kicked Control + `≤ 4` `unilateral_open` Kicks) = `≤ 20` Runs, `B-P4`)
- **Stress-Weighted Buckling Candidate Classifier (`[E]` Heuristic, Canonical Ordering):**
  - On each `t ∈ T_24A` using Arm 24A-Cert `(V_stress, E_stress, ω_rat)` plus ALL active contacts `E_act(1e-6)` on `P_norm`:
  - For each `p ∈ V_stress`, consider all canonically ordered pairs `(q_1, q_2)` (`q_1 < q_2`) of stressed struts incident to `p` with angle `≥ π - 1e-2` and `ω_arch := min(ω_{pq_1}, ω_{pq_2}) ≥ 1e-4` (choosing the pair with maximum `ω_arch`, tie-breaking by smallest `(q_1, q_2)`).
  - Let `e_perp` be unit perpendicular to `q_2 - q_1` oriented with `e_perp_x > 0` (or `e_perp_x == 0` and `e_perp_y > 0`).
  - A transverse motion direction `u = s * e_perp` (`s ∈ {+1, -1}`) is **open** iff:
    1. Every active strut `r ∈ E_act_struts(p) \ {q_1, q_2}` with `⟨r - p, u⟩ > 1e-3` (moving *into* `r`) has stress `ω_{pr} < 1e-4 * ω_arch` (where `ω_{pr} := 0` if `r ∉ E_stress`), AND
    2. Every active cable `r ∈ E_act_cables(p)` with `⟨r - p, u⟩ < -1e-3` (moving *away from* `r`, lengthening the cable!) has stress `ω_{pr} < 1e-4 * ω_arch`.
  - Log `n_open_sides ∈ {0, 1, 2}`. If `0`: `bilateral_blocked`. If `≥ 1`: `unilateral_open` (selecting `s ∈ {+1, -1}` minimizing max opposing active stress, empty max `= 0.0`, tie-breaking by larger outward radial projection `⟨p - μ, s e_perp⟩`, then `s = +1`). Rank `unilateral_open` vertices descending by `(ω_arch, -p_idx)`.
- **Runs per target `t ∈ T_24A` (`r0 = 0.02`, `max_iter = 120`, `r_conv_tol = 1e-10`, L-BFGS-B `150` evals, `Q = 2^40` oracle):**
  0. `buckle_ctrl_nokick`: **Matched un-kicked control** (zero displacement, identical optimizer budget — distinguishes kick effect from extra optimization budget!).
  1. `buckle_top1_2e3`: rank-1 `unilateral_open` vertex `+2e-3 * n_perp` (skipped if `n_unilateral_open == 0`).
  2. `buckle_top2_2e3`: top-2 `unilateral_open` vertices `+2e-3 * n_perp` (skipped if `n_unilateral_open < 2`).
  3. `buckle_all_1e3`: all `unilateral_open` vertices `+1e-3 * n_perp` (skipped if `n_unilateral_open == 0`).
  4. `buckle_all_4e3`: all `unilateral_open` vertices `+4e-3 * n_perp` (skipped if `n_unilateral_open == 0`).
- **Mandatory Stage-2 Upgrade Rule (`B-B7`):** EVERY Arm 24A-Buckle run (including controls) achieving `c_lo ≥ c_input_hi - 1e-4` OR `n_rat_stiemke_f64 == 0` undergoes full Section 2.3 Stage-2 `Q = 10^{85}` certification so EVERY gate-relevant outcome is certified (zero reliance on float64 heuristics!).

### 3.3 Arm 24B (`n = 1483` Symmetric Caveat 6 & `H24-3` Closure = `13` Runs, `B-B5`)
- **Explicit Witness Scope (`B-B5`):** Because exact $60^\circ$ rotation introduces $\sqrt{3} \notin \mathbb{Q}$, rational Cartesian certificates establish `[V]` exact feasibility and `c_exact` lower bounds for configurations generated by a **`$D_6$`-constrained optimizer (`[E]` orbit symmetry)** vs an unconstrained optimizer.
- **Deterministic `$D_6$` Orbit Extraction on `armB1_n1483_d6_winner` (`1483 = 1 + 6a + 12b`, `a + 2b = 247`):**
  - Center `P` at `mean(P)`. Locate unique origin vertex (`min ‖p‖ < 1e-6`).
  - Find the smallest angular offset `θ_0 ∈ [0, π/3)` aligning the `mod (π/3)` angle clusters of all 6-element radial shells (`count == 6` within `Δr < 1e-5`) to `θ = 0` or `θ = π/6`; rotate `P` by `-θ_0`.
  - Map every point into the fundamental wedge `[0, π/6]` via the 12 `$D_6$` symmetries, cluster within `1e-5` to extract generator types (`origin`: 1, `ray0`: `y = 0, r > 0`, `ray30`: `θ = π/6, r > 0`, `interior`: `0 < θ < π/6`), and assert reconstruction residual `max_i ‖P_reconstructed[i] - P[i]‖ < 1e-7` and exact cardinality `1483` (aborting Arm 24B warm `$D_6$` with explicit status `"d6_fit_failed"` if violated!).
  - During `$D_6$`-equivariant SLTP/L-BFGS-B, optimize strictly in generator coordinates `(r_ray0, r_ray30, x_int, y_int)` subject to strict wedge bounds (`r ≥ 0.4`, `y_int ≥ 1e-6`, `x_int * tan(π/6) - y_int ≥ 1e-6`), asserting exact `n = 1483` distinct points (`d_min > 0`) on every step.
- **13 Matched Runs (`r0 = 0.08`, `max_iter = 150`, `r_conv_tol = 1e-10`, L-BFGS-B `150` evals, `Q = 2^40` oracle):**
  - **Warm from `armB1_n1483_d6_winner` (`7` runs — kick size matched across `$D_6$` vs unconstrained!):**
    * `24B_warm_d6_s0` (`sigma = 0`), `24B_warm_d6_1e5`, `24B_warm_d6_1e3`, `24B_warm_d6_1e2` (`$D_6$`-equivariant generator kicks `sigma ∈ {0, 1e-5, 1e-3, 1e-2}`)
    * `24B_warm_uncon_1e5`, `24B_warm_uncon_1e3`, `24B_warm_uncon_1e2` (unconstrained Cartesian kicks `sigma ∈ {1e-5, 1e-3, 1e-2}`)
  - **Cold from `d6_radial_compress` (`6` runs — starting from exact `$D_6$` origin shell `1483` `q_max = 1612` compressed radially `r ← r * (1 - coeff * (r / R_max)^2)`):**
    * `24B_cold_d6_005`, `24B_cold_d6_008` (`coeff ∈ {0.005, 0.008}`, `sigma = 0`, `$D_6$`-equivariant)
    * `24B_cold_uncon_005_1e4`, `24B_cold_uncon_005_1e2`, `24B_cold_uncon_008_1e4`, `24B_cold_uncon_008_1e2` (identical two bases, unconstrained, `sigma ∈ {1e-4, 1e-2}`)
- **Mandatory Stage-2 Upgrade Rule (`B-B7`):** Run full Section 2.3 Stage-2 `Q = 10^{85}` certification on: (i) historical `armB1_n1483_d6_winner` (already in Arm 24A-Cert), (ii) EVERY Arm 24B `$D_6$` run with `c_hi ≥ c_d6_1483_lo - 1e-5`, and (iii) the best Arm 24B `unconstrained` run (persist all certified winners to `coords.json.gz`).

### 3.4 Arm 24C (`n = 697` Positive Control + Cliffs `{1165, 1395, 1573}` = `32` Runs, `B-B6`)
- Identical 8-seed deterministic suite per target `n ∈ {697, 1165, 1395, 1573}` (`r0 = 0.08`, `max_iter = 150`, `r_conv_tol = 1e-10`, L-BFGS-B `150` evals, `Q = 2^40` oracle). Let $e_1 = (1, 0)$, $e_2 = (\frac{1}{2}, \frac{\sqrt{3}}{2})$, $R_0 = \sqrt{\frac{\sqrt{3}}{2\pi} n}$, and deterministic sort key `(round(r^2, 12), round(x, 12), round(y, 12))`:
  1. **`s0_a2disk_concentric_rings` (`B-B6`):**
     - Core: all $A_2$ points with $\|x\| \le R_{\text{core}} - 0.52$ where $R_{\text{core}} = R_0 - \sqrt{3}$, sorted by deterministic key (truncated to at most $n - 12$).
     - Remaining $m = n - |C_{\text{core}}|$ points allocated to $r_1 = R_{\text{core}} + 0.40$ and $r_2 = R_{\text{core}} + 1.28$ by **largest-remainder rounding** proportional to $(r_1, r_2)$ (tie-break to outer ring $r_2$): $m_1$ points at angles $2\pi j / m_1$ ($\theta_0 = 0$), $m_2$ points at angles $(2j + 1)\pi / m_2$.
     - Run 25-iteration L-BFGS soft-core pre-relaxation (`min ∑_{d < 1.01} (1.01 - d)^2 + 1e-3 ∑ ‖x_i‖^2`), add deterministic `normal(0, 1e-3)`, normalize by `1 / d_min`.
  2. **`s1_hex_lenticular_arcs` (`B-B6` — Fixed Exact Chord-Spacing Multi-Ring Fill):**
     - Core: exact $A_2$ hexagon $H_M = \{a e_1 + b e_2 : \max(|a|, |b|, |a+b|) \le M\}$ with largest integer $M$ satisfying $1 + 3M(M+1) \le n - 6$ and $M \le \lfloor R_0 - 1 \rfloor$.
     - Deterministic outer-ring loop `k = 0, 1, 2, ..., 50` at radius $r_k = \frac{\sqrt{3}}{2} M + 0.90 + 0.866 k$ until accepted set `P` reaches exact size `n`:
       * Compute exact chord angular step $\Delta\theta_k = 2 \arcsin(\min(0.99, 0.92 / (2 r_k)))$, count $m_k = \max(1, \lfloor 2\pi / \Delta\theta_k \rfloor)$ evenly spaced angles $\theta_j = 2\pi j / m_k$ ($j = 0, \dots, m_k - 1$, guaranteeing actual wraparound chord $\ge 0.92$!).
       * Iterate $j = 0, \dots, m_k - 1$ in fixed order: accept $x = (r_k \cos\theta_j, r_k \sin\theta_j)$ iff $\min_{y \in P} \|x - y\| \ge 0.92$ (checking clearance against **ALL** already-accepted points in $H_M$ and all prior/current rings!), stopping immediately when $|P| = n$.
     - Run identical 25-iteration L-BFGS soft-core pre-relaxation + `normal(0, 1e-3)` + `normalize_unit_sep`.
  3. **`s2_grid228_w0`, `s3_grid228_w1`, `s4_grid228_w2`:** Nearest `n` points of $A_2$ shifted by `-((u/30) e_1 + (v/30) e_2)` (where `[u, v] = baselines.grid228_verified[str(n)]["center_uv30"]`, deterministic sort key) + `normal(0, 0.02)` + `normalize_unit_sep`.
  4. **`s5_armchair_w0`, `s6_armchair_w1`:** Nearest `n` points of $A_2$ shifted by `-(0.5, 0.0)` (deterministic sort key) + `normal(0, 0.015)` + `normalize_unit_sep`.
  5. **`s7_radial_bow_w0`:** `grid228` base centered at its centroid, radially compressed `r ← r * (1 - 0.006 * (r / R_max)^2)` + `normal(0, 0.015)` + `normalize_unit_sep`.
- **Pre-dispatch seed assertions (`B-B6`):** Every seed MUST satisfy `len(P) == n`, all finite, `d_min_before_norm > 0`, and `norm_mult = 1 / d_min_before_norm ≤ 1.25` (hard abort if violated!).
- Persist every per-target winner (`697, 1165, 1395, 1573`) at `Q = 2^40` to `coords.json.gz`.

### 3.5 Arm 24D (Exploratory Non-Gate Diagnostics, `B-P5`, `B-P6`)
- **`24D-1` (Exact Integer Multi-Scale `η`-Spectrum, `B-P5`):** On the 5 Arm 24A-Cert winners + Arm 24C `1573` winner, for exact rational `η = p_η / q_η ∈ {0, 1/10^8, 1/10^6, 1/10^4, 1/10^3, 1/10^2, 1/20, 1/10, 1/7}`, test near-adjacency strictly via exact big-integer squared inequality `d2_int(i, j) * q_η^2 ≤ s * (q_η + p_η)^2` (`[V]`!). Compute exact `|nearDegSix|/n`, `|nearDegLeFour|/n`, `|nearUnitEdges|/n`, and `max_{v ∈ frontier(conv(A))} |nearNeighbors A η v|` (including ALL collinear boundary points on hull edges, checking the unconditional Lean Track 1A `≤ 4` frontier theorem and `≤ 6` degree cap!). Report the Track 1A `IsMinimiser` low-degree and Harborth expressions strictly as **empirical diagnostics** (`[E]`, since global `IsMinimiser` status is unknown!).
- **`24D-2` (Fixed-Hull Interior Re-Packing Probe, `B-P6`):** On `217 c0` (`C15_n217_a2_reul3_1`) and `506 freshwin` (`arm2b_n506_fresh_winner_q40`), freeze exact integer coordinates `(X_E, s_0, b_0)` of `E := extremePts A` (in exact `CyclicPoly` CCW order) **without rescaling `E`**. Perturb strictly `A \ E` (`4` deterministic seeds, `sigma ∈ {0.03, 0.08, 0.15, 0.25}`), optimize strictly `A \ E` keeping `E` frozen (`min ∑_{d < 1} (1 - d)^2 + ∑_{i, v} max(0, -det2(e_{i+1}-e_i, p_v - e_i))^2`), then quantize back onto the **exact same baseline integer scale** (`Q_orig`) and verify exact `s_new ≥ s_0`, exact `b_new == b_0` (same exact diameter!), and exact integer `det2(X_{e_{i+1}} - X_{e_i}, X_v - X_{e_i}) ≥ 0` for all `v ∈ A \ E`! Among exact feasible fixed-hull packings, report BOTH exact full contact-graph + rounded pairwise-distance-spectrum congruence invariants (`[V]` distinct feasible configurations at equal diameter!) AND extracted Step-1 Stiemke-core signatures (`|V_stress|, |E_stress|, sorted_deg_seq, sorted_K3_component_sizes`, `[E]`). Note explicitly that connecting distinct packings to $h(n)$ requires global minimality (unknown).

---

## 4. Mutually Exclusive, Exhaustive Pre-Registered Decision Gates (`First Match Wins`, `B-B7`)

Every run records explicit `dispatch_status`, `opt_status`, `exact_valid`, `eligible`, and `stage2_status` (`certified` vs explicit failure reason). Missing/failed runs or failed certifications NEVER fall through into structural verdicts. All comparisons use directed `[c_lo, c_hi]` intervals.

### Gate 24A (Arm 24A — Certified Stiemke Cores vs Unilateral Snap-Through Buckling)
Evaluated strictly over `T_24A = {506_freshwin, 697_c22win, 1261_uncon_win, 1483_d6_c22win}` (`506_c22win` and matched `buckle_ctrl_nokick` comparisons co-reported separately):
1. **`UNRESOLVED_Arm24A_CertOrDispatchFailed [E]`:** Any of the 4 Arm 24A-Cert runs fails Stage-2 certification (`stage2_status != "certified"`), OR any dispatched Arm 24A-Buckle run fails `exact_valid`, OR any gate-upgraded Arm 24A-Buckle run (`c_lo ≥ c_input_hi - 1e-4` or `n_rat_stiemke_f64 == 0`) fails Stage-2 certification (`stage2_status != "certified"`), OR any threshold comparison is `"unresolved_interval"`.
2. **`SUPPORT_H24_4_BucklingFindsJammedImprovement [V/E-hp]`:** (1) fails, AND for at least one `t ∈ T_24A`, a kicked Arm 24A-Buckle run achieves `c_lo ≥ c_input_hi + 1e-5` (and exceeds its matched `buckle_ctrl_nokick` `c_hi + 1e-5`) AND its Stage-2 `Q = 10^{85}` certificate verifies `|R_stress| == 0` (`V_stress == A`, `E^+(M_unit(P_norm)) = ∅ [V]`, `first_order_rigid_core_algebraic [E-hp]`).
3. **`PARTIAL_H24_4_BucklingImprovesDefect_VerifiedPorous [V/E]`:** (1) and (2) fail, AND for at least one `t ∈ T_24A`, a kicked Arm 24A-Buckle run achieves `c_lo ≥ c_input_hi + 1e-5` (and exceeds `buckle_ctrl_nokick` `c_hi + 1e-5`) while its Stage-2 `Q = 10^{85}` certificate retains `|R_stress| ≥ 1` and `n_certified_mobile ≥ 1` (`[V]` exact improvement + `[V]` continuous mobility).
4. **`SUPPORT_H24_1_and_H24_5_CertifiedPorousStiemkeCores [V/E-hp]`:** (1)–(3) fail, AND:
   - On **all 4** targets `t ∈ T_24A`, Arm 24A-Cert certifies `|c_1e85 - c_input| ≤ 1e-7`, exact rank `2|V_stress| - 3` (mod-`p` on `M_raw_int` + outward Weyl `σ_low > 0`), `delta_cert > 0` (`E^+(M_unit(P_norm)) = ∅ [V]`, `first_order_rigid_core_algebraic [E-hp]`), `|R_stress| ≥ 5`, and `max_{p ∈ R_stress} rho_lo(p) ≥ 1e-6` (`[V]` exact continuous mobility); AND
   - At least one target `t ∈ T_24A` had `n_unilateral_open ≥ 1` (non-vacuous buckling trial!), AND every kicked Arm 24A-Buckle run across `T_24A` with `c_lo ≥ c_input_hi - 1e-4` satisfies `c_hi < c_input_lo + 1e-5` AND Stage-2 certified `|R_stress| ≥ 5` and `n_certified_mobile ≥ 1`.
5. **`INCONCLUSIVE_Arm24A_MixedOrVacuous [E]`:** Exact complement of (1)–(4) (logged with explicit per-target sub-reasons, e.g., control matched kick gain, `|R_stress| ∈ {1..4}`, or zero `unilateral_open` vertices across all 4 targets).

### Gate 24B (`n = 1483` Finite-Matrix Record Comparison & `H24-3` Audit)
Let `S_d6` be `{armB1_n1483_d6_winner}` union all `exact_valid` Arm 24B `$D_6$` runs, and `S_uncon` be all `exact_valid` Arm 24B `unconstrained` runs (`ε = 1e-5`):
1. **`UNRESOLVED_Arm24B_MissingOrCertFailed [E]`:** `S_d6` or `S_uncon` is empty, OR any Arm 24B run fails `exact_valid`, OR the Stage-2 certification fails on `armB1_n1483_d6_winner`, the best `S_uncon` run, or ANY `$D_6$` run in `S_d6` with `c_hi ≥ c_d6_1483_lo - 1e-5`, OR any threshold comparison is `"unresolved_interval"`.
2. **`SUPPORT_H24_3_D6_JammedRecordLead [V/E-hp]`:** (1) fails, AND `c_d6_1483_lo ≥ c_uncon_1483_hi - 1e-5` AND some run in `S_d6` with `c_hi ≥ c_d6_1483_lo - 1e-5` achieves Stage-2 verified `|R_stress| == 0` (`E^+(M_unit(P_norm)) = ∅ [V]`, `first_order_rigid_core_algebraic [E-hp]`, `$D_6$`-optimizer origin `[E]`).
3. **`FALSIFY_D6_RecordSuperiority_Caveat6Closed [V]`:** (1) and (2) fail, AND `c_uncon_1483_lo ≥ c_d6_1483_hi + 1e-5` (`[V]` exact lower-bound record beats C22's `0.315810` `$D_6$`-optimizer record!).
4. **`POROUS_D6_RecordLeadOrTie_H24_3_Undermined [V/E]`:** (1)–(3) fail (hence `c_uncon_1483_hi < c_d6_1483_lo + 1e-5` and EVERY run in `S_d6` within `1e-5` of `c_d6_1483` is Stage-2 certified with `|R_stress| ≥ 1`!), AND every such near-best `$D_6$` run has Stage-2 certified `n_certified_mobile ≥ 1` (`[V]` continuous mobility on the leading `$D_6$`-optimizer basin; `[E]` inference against `H24-3` global uniqueness).
5. **`INCONCLUSIVE_Arm24B_UnverifiedMobilityOrTie [E]`:** Exact complement of (1)–(4) (e.g., near-best `$D_6$` run has `|R_stress| ≥ 1` with `n_certified_mobile == 0`).

### Gate 24C (Arm 24C — `n = 697`-Calibrated Cliff Test at `n = 1573`)
Eligible run definition: `exact_valid == True` AND `stop_reason ∈ {"r_conv_tol", "pred_tol"}` AND `n_active_cables_1e7_final ≥ 2` (measured on the final `Q = 2^40` exact normalized configuration; ineligible fallback maxima are logged descriptively ONLY and NEVER enter gated metrics!):
1. **`UNRESOLVED_Arm24C_MissingControlOrTest [E]`:** Zero eligible runs at `n = 697`, OR zero eligible runs at `n = 1573`, OR any threshold comparison is `"unresolved_interval"`.
2. **`INCONCLUSIVE_Control697Failed [E]`:** (1) fails, AND eligible `c_best_24c_lo(697) < 0.295`.
3. **`ATTAINED_1573_Above_025_Supports_H24_4 [V/E]`:** (1)–(2) fail (`c_best_24c_lo(697) ≥ 0.295`), AND eligible `c_best_24c_lo(1573) ≥ 0.250` (`[V]` exact `Q = 2^40` lower-bound attainment `≥ 0.250` at `n = 1573`; `[E]` attribution to cold-cap trapping).
4. **`PERSISTENT_1573_Below_023_ConsistentWith_H24_6 [E]`:** (1)–(3) fail (`c_best_24c_lo(697) ≥ 0.295`), AND eligible `c_best_24c_hi(1573) < 0.230` (`[E]` finite-budget evidence only — does NOT establish an upper bound on true $c_{1573}$!).
5. **`INTERMEDIATE_1573_023_to_025 [V/E]`:** Exact complement of (1)–(4) (`c_best_24c_lo(697) ≥ 0.295` AND `0.230 ≤ c_best_24c_lo(1573)` and `c_best_24c_hi(1573) < 0.250`).
