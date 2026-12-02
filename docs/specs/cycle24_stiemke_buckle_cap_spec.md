# Cycle 24 Track 2 Pre-Registered Specification (`cycle24-stiemke-buckle-cap-v3`)

- **Spec ID:** `cycle24-stiemke-buckle-cap-v3` *(supersedes `v2`, resolving all 3 remaining delta blockers `V3-B1`–`V3-B3` and all implementation table pins in `docs/verifications/cycle24_phase1_codex_v2_reaudit.md`)*
- **Branch:** `research/cycle24`
- **Target Script:** `experiments/audit_c24_stiemke_buckle_cap.py`
- **Result Artifacts (committed ONLY after sealed execution):**
  - `experiments/results/cycle24_stiemke_buckle_cap.json`
  - `experiments/results/cycle24_stiemke_buckle_cap_coords.json.gz`
- **Holdout Firewall (`assay I4.a`, `I5.b–c`, `I9.d`):**
  - `N_CONFIRM = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` is strictly forbidden (`assert n not in N_CONFIRM` before every seed generation, optimization, certificate decode, or diagnostic).
  - `experiments/results/cycle19_witnesses_and_coords.json.gz` is strictly forbidden (never imported, opened, read, or stat-probed). `confirm_peeks = 1` remains untouched.
  - Zero imports from `audit_c19_*` or any prior experiment script (`audit_c24_stiemke_buckle_cap.py` is 100% self-contained).

---

## 1. Provenance, Pre-Open Firewall, Smoke Mode & Determinism

### 1.1 Strict `open_tracked` Pre-Open Path Guard, Hash & Schema Allowlist (`B-B1`)
Every read of an existing repository file MUST pass through `open_tracked(rel_path)` which, **BEFORE calling `open()`**:
1. Asserts `rel_path` is an exact string key in the pinned 5-file `ALLOWLIST` below (immediately raising `PermissionError` otherwise, including in `--smoke-test` mode where `ALLOWLIST` is empty!).
2. Resolves `full_path = repo_root / rel_path`, checks `not full_path.is_symlink()`, checks `not any(p.is_symlink() for p in full_path.parents if repo_root in p.parents)`, and asserts `full_path.resolve() == full_path`.
3. Reads raw bytes once, computes `sha256(raw_bytes)`, asserts exact equality against the pinned SHA-256 below, records `(rel_path, sha256)` in `meta.sealed.inputs_sha256`, and decodes strictly from those same hashed raw bytes:

| Allowlisted Relative Path | Pinned SHA-256 (Committed Bytes) | Allowed Keys & Verified Schema | Key → `n` |
| :--- | :--- | :--- | :--- |
| `experiments/results/cycle20_u8_highprec_coords.json.gz` | `daceac01b344cfe6a4160d858f650ad5365ac9640eb47b276966fd96cc29b080` | **Root-level** key `"C15_n217_a2_reul3_1"` (no `"certificates"` parent): `xs_int_str`, `ys_int_str` (217 decimal strings), `rat_denom_pow10 == 85` (Arm 24D-2 only) | `217` |
| `experiments/results/cycle22_vacancy_d6_cliff_coords.json.gz` | `e2454a5848459bb209c62506f708ac0aeff7a850cd23ccf084e56066569b559d` | `certificates["armB1_n1483_d6_winner"]`: `Q == 2^40`, `xs_int`, `ys_int` (1483 ints), string `min_d2_int`, string `max_d2_int` | `1483` |
| `experiments/results/cycle22_vacancy_d6_cliff.json` | `06ce6aca9c492a7a3f0df028956870089bdf24b77652bce55472d797a88c32cc` | Read-only baseline lists `arm_b1.target_summaries`, `arm_b2.cliff_summaries` | metadata only |
| `experiments/results/cycle23_converged_kkt_arch_coords.json.gz` | `8a87f9f22a5a82e6d246ad7069d05a7f83ae40111bfafc75ddfe321025c7ccfb` | `certificates[k]` for `k ∈ {"arm2a_n506_c22win_q40", "arm2b_n506_fresh_winner_q40", "arm2a_n697_c22win_q40", "2C-B1-uncon_n1261_winner_q40"}`: `Q == 2^40`, `xs_int`, `ys_int`, int `min_d2_int`, int `max_d2_int`, string `D_ratio_str`, string `c_exact_str` | `506, 506, 697, 1261` |
| `experiments/results/cycle23_converged_kkt_arch.json` | `b9f1fc63f58a0728ac7011ae0d7cbc8d94f427af8fffc0ad28b3367b2529644b` | Read-only `baselines.grid228_verified[str(n)]` (`q_max` int, `center_uv30` 2-int list, `c_grid228` float) for `n ∈ {697, 1165, 1395, 1573}` | metadata only |

Decoding assertions: for every decoded coordinate entry, assert `len(xs) == len(ys) == expected_n`, `expected_n not in N_CONFIRM`, and exact big-integer re-computation of `(s, b)` matches stored `(int(min_d2_int), int(max_d2_int))` when present.

### 1.2 Smoke Test Mode (`--smoke-test`)
- Must execute and pass cleanly BEFORE committing the pre-execution co-seal.
- Hard-disables `open_tracked` (**ZERO reads of ALL 5 allowlisted files**) and writes **ZERO files** (no results, no temp/worker artifacts).
- Exercises synthetic in-memory fixtures strictly for `n ∈ {4, 7, 91, 151}` (`n ∉ N_CONFIRM`, `n ∉ {217, 506, 697, 1165, 1261, 1395, 1483, 1573}`):
  1. Unrounded `M_raw_int` mod-`p` rank on unit square `(0,0),(3,4),(-4,3),(-1,7)` across `[1000000007, 1000000009, 1000000021]` (asserting exact rank `5`).
  2. Adversarial signed limb-split matrix-multiply vs pure-Python big-int oracle at both `b = 28` (`L_UVM = 2, L_T = 5`) and `b = 42` (`L_UVM = 3, L_T = 7`), asserting exact bit-for-bit equality for `G_U`, `G_V`, `T_int`, and `B_int`.
  3. Exact `Fraction` `rho_indiv` tests on planted tangent-strut, tangent-cable, zero-discriminant, 0-ray, 1-ray, antipodal-`π`, and `gap < π` (`T_cert == 0`) cases.
  4. Exact `s0_a2disk_concentric_rings`, `s1_hex_lenticular_arcs` on `n = 151` (`len == 151`, finite, `d_min > 0`, `norm_mult ≤ 1.25`), plus `build_d6_origin_cut(151)` (`q = 43`, exact `151` points).
  5. Synthetic `n = 91` end-to-end pipeline + planted unit tests for ALL branches of `Gate 24A`, `Gate 24B`, and `Gate 24C` (including `UNRESOLVED`, `IntervalStraddle`, `ControlFailed`, and `FullLabelledNearCore` vs `VerifiedPorous`).

### 1.3 Determinism, Threading & Metadata Separation (`B-N2`)
- Pin `OMP_NUM_THREADS=1`, `OPENBLAS_NUM_THREADS=1`, `MKL_NUM_THREADS=1`, `VECLIB_MAXIMUM_THREADS=1`, `NUMEXPR_NUM_THREADS=1` before importing NumPy/SciPy.
- All HiGHS LP calls pin `options={"threads": 1, "presolve": True, "primal_feasibility_tolerance": 1e-9, "dual_feasibility_tolerance": 1e-9, "simplex_iteration_limit": 50000, "ipm_iteration_limit": 500}`.
- Deterministic RNG seed: `seed_int = int(hashlib.sha256(f"c24:{arm_id}:{n}:{run_label}".encode("utf-8")).hexdigest()[:16], 16) % (2**31 - 1)` via `np.random.default_rng(seed_int)`.
- Separate `meta.sealed` (`spec_id`, `git_head_sha`, `script_sha256`, `spec_sha256`, `inputs_sha256`) from `meta.execution` (`utc_started`, `utc_finished`, `wall_time_sec`, `workers`, `confirm_peeks = 1`, library versions).

---

## 2. Exact Oracles, Directed Intervals & Labelled-Core Certification (`V3-B1`, `B-B2`–`B-B4`, `B-P1`–`B-P3`)

### 2.1 Single-Scale Exact Integer Oracle (`Q = 2^40` & `Q = 10^{85}`) + Directed Interval Arithmetic
For any quantization scale `Q ∈ {2**40, 10**85}` and coordinate array `P ∈ ℝ^{n × 2}`:
1. Validate finiteness (`all(isfinite)`) and float64 `d_min_f64 > 1e-12` (else `"invalid_coincident"`). Pre-scale `P ← P / d_min_f64` if `d_min_f64 < 1.0`.
2. Quantize directly to **Python `int`** `X_i = (x_i, y_i)` (`round(P * Q)` for `Q = 2^40`; `int(mp.nint(P_mp * Q))` at `mp.dps = 120` for `Q = 10^{85}`).
3. Promote to Python `int` **before** subtraction and squaring, computing exact `d2_int(i, j) = (x_i - x_j)^2 + (y_i - y_j)^2` over all $i < j$:
   $$s := \min_{i < j} d2_{\text{int}}(i, j) > 0, \qquad b := \max_{i < j} d2_{\text{int}}(i, j) \ge s.$$
4. **Unified Exact Realization (`P_norm`):** $P_{\text{norm}} := \{X_i / \sqrt{s}\}_{i=0}^{n-1}$ has exact $d_{\min}(P_{\text{norm}}) = 1$ and exact $D_{\text{exact}}^2 = b / s$.
5. **Directed Interval Enclosure (`mp.iv.dps = 120`):** Evaluate `D_iv = iv.sqrt(iv.mpf(b) / iv.mpf(s))` and `c_iv = iv.sqrt(iv.mpf(2) * iv.sqrt(3) * n / iv.pi) - D_iv`, with exact directed endpoints `c_lo := c_iv.a` (`≤ c_exact`) and `c_hi := c_iv.b` (`≥ c_exact`). Perform **all** gate threshold and difference comparisons directly in `mp.iv` (NEVER rounding endpoints inward into float64!). For JSON serialization, format `c_lo_str` using `mp.nstr(c_iv.a, 45, rounding='d')` (directed downward) and `c_hi_str` using `mp.nstr(c_iv.b, 45, rounding='u')` (directed upward), alongside exact integer strings `s`, `b`, and convenience float64 `c_lo_f64 = math.nextafter(float(c_iv.a), -math.inf)` (guaranteed `≤ c_lo`!).
6. **Directed Comparison Policy:** For intervals `A = [a_lo, a_hi]`, `B = [b_lo, b_hi]` (including exact constants `τ = [τ, τ]`):
   - `A ≥ B` is `TRUE` iff `a_lo ≥ b_hi`, `FALSE` iff `a_hi < b_lo`, and `"UNRESOLVED_INTERVAL"` otherwise.
   - `A < B` is `TRUE` iff `a_hi < b_lo`, `FALSE` iff `a_lo ≥ b_hi`, and `"UNRESOLVED_INTERVAL"` otherwise.
   - The maximum of a finite set of intervals `{[l_i, u_i]}` is enclosed by `[max_i l_i, max_i u_i]`.

### 2.2 All-Pairs-Checked Converged SLTP + L-BFGS-B Optimizer (`B-P3`)
- **Objective:** Minimize exact normalized diameter $f(P) := D(P) / d_{\min}(P)$ (centered at centroid after normalization).
- **SLTP Subproblem at trust box `r`:**
  - Strut screen (`cKDTree`): all pairs with `d_ij ≤ 1 + max(0.25, 8 * r)` → linear constraint `(p_i - p_j)·(Δp_i - Δp_j) ≥ (1 - d_ij^2) / 2`.
  - Cable screen (exact all-pairs `pdist`): all pairs with `d_ij ≥ D - max(0.25, 8 * r)` → linear constraint `(p_i - p_j)·(Δp_i - Δp_j) - D·ΔD ≤ (D^2 - d_ij^2) / 2`.
  - Minimize `ΔD` subject to `‖Δp_i‖_∞ ≤ r` (in `$D_6$` lift `ΔP = L Δθ`, enforce the ambient trust box `-r ≤ (L Δθ)_k ≤ r` directly on lifted displacements!).
- **All-Pairs Acceptance on EVERY Step:** Compute exact float64 all-pairs `d_min_new`, `d_max_new` via `pdist`; `R_old = D_old`, `R_new = d_max_new / d_min_new`.
  - Accept iff finite, `d_min_new > 1e-6`, and `R_new < R_old - 1e-15`; then normalize `P ← (P + ΔP) / d_min_new`, recenter.
  - Strong acceptance: `actual_gain = R_old - R_new`, `pred_gain = -ΔD`; if accepted and `pred_gain > 0` and `actual_gain ≥ 0.25 * pred_gain`, grow `r ← min(0.15, 1.35 * r)`; if weak accept, keep `r`; if rejected, shrink `r ← 0.5 * r`.
- **Exact `stop_reason` vocabulary:** `"r_conv_tol"` (`r < 1e-10`), `"pred_tol"` (`0 ≤ pred_gain < 1e-13` for 2 consecutive iterations), `"lp_fail_collapse"` (HiGHS LP fails at `r < 1e-9`; at `r ≥ 1e-9` shrink `r ← 0.5 * r`), `"max_iter"`, `"error_nonfinite"`.
- **L-BFGS-B Active-Set Polish:** Minimize smooth exact-scale penalty $\Phi(P) := \frac{1}{\beta}\log\sum_{(i,j)\in C_{\text{win}}} \exp(\beta(d_{ij}^2 - D_0^2)) + 100 \sum_{d_{ij} < 1}(1 - d_{ij}^2)^2$ ($\beta = 500$, `C_win`: pairs with `d_ij ≥ D_0 - 0.1`, `options={"maxfun": 150, "ftol": 1e-15, "gtol": 1e-12}`), then evaluate `Q = 2^40` oracle on both pre-polish and post-polish states, keeping post-polish **iff** post-polish `c40_lo > pre-polish c40_hi` (strictly improved in `mp.iv`!).

### 2.3 Two-Stage 100-Digit Stiemke Extraction & Exact `Q = 10^{85}` Labelled Near-Core Certification (`V3-B1`, `B-B2`–`B-B4`)
> **Evidentiary Scope (`V3-B1`, `B-B2`):** Steps 1–4 are numerical heuristics (`[E]`) that propose a candidate labelled edge set `(V_stress, E_stress)` and self-stress `ω_rat`. **Step 6 alone** carries the exact `[V]` certificates on the quantized witness `P_norm = X_i / √s`:
> 1. `[V]` exact unit-separated lower bound `[c85_lo, c85_hi]`;
> 2. `[V]` exact core near-activity residuals `≤ 10^{-70}` (`max_struts (d2_int - s)/s ≤ 10^{-70}`, `max_cables (b - d2_int)/s ≤ 10^{-70}`);
> 3. `[V]` exact characteristic-zero full rank `2|V_stress| - 3` (mod-`p` on unrounded `M_raw_int` + outward Fan–Hoffman `σ_low > 0`);
> 4. `[V]` exact labelled Gordan/Farkas certificate **`E^+(M_unit(P_norm)) = ∅ [V]`** (`delta_cert = min(ω_rat) - R_hi / σ_low > 0`).
> 5. `[V]` exact individual continuous mobility **`rho_indiv_cert(p) > 0 [V]`** on raw integer `(X_i, s, b)` (Step 7).
>
> **Explicit Non-Claim (`V3-B1`):** Because rational Cartesian coordinates cannot satisfy exact equilateral (`√3`) equalities, **no exact-active algebraic realization is proved here**. First-order rigidity of a nearby exact algebraic configuration (`first_order_rigid_core_algebraic`) is **explicitly conjectural (`[E-hp]`)**, and **`|R_stress| == 0` certifies full edge coverage by the selected labelled near-core ONLY — it does NOT certify geometric jamming or zero mobility!**

Steps on exact input `(X_0, s_0, b_0)` (`P_0 = X_0 / √s_0`, `D_0 = √(b_0 / s_0)`):
1. **Step 1 (`[E]` Heuristic Candidate Selector):** Active pool `dist ≤ 1 + 1e-6` (struts), `dist ≥ D_0 - 1e-6` (cables); guard `|E_c| > 0` and `|E_s| > 0`. Min-residual LP `min t` s.t. `‖M_f64 ω‖_∞ ≤ t, ω ≥ 0, ∑_C ω = 2` (abort `"failed_step1_lp"` if infeasible or `t_min > 1e-3`), then capped support LP `max ∑ u_e` s.t. `0 ≤ u_e ≤ ω_e, u_e ≤ 1e-3, ‖M_f64 ω‖_∞ ≤ max(5 t_min, 1e-10), ∑_C ω = 2`. `E_cand = {e : gap(e) ≤ 1e-9 or ω_e ≥ 1e-11}`, `V_cand = incident(E_cand)`. Record heuristic `n_rat_stiemke_f64 = n - |V_cand|` and strict peeling `n_rat_peel_strict`.
2. **Step 2 (`[E]` 100-Digit Chord-GN Polish, Non-Degenerate Gauge):** Pick gauge pair `(a, b) ∈ E_cand_cables` with largest `max(|x_b - x_a|, |y_b - y_a|)` (fallback: max-distance pair in `V_cand`, distinct so lever arm `≥ dist(a, b) / √2 > 0`). Fix `x_a, y_a`, and fix `y_b` if `|x_b - x_a| ≥ |y_b - y_a|` else `x_b`. Solve `F(P_{V_cand}, D) = 0` (`mp.dps = 120`, `≤ 15` steps via `J_pinv = np.linalg.pinv(J_f64, rcond=1e-12)`) to `max |F| < 10^{-75}` (pass `< 10^{-70}`). Up to 3 single-edge drops (`ω_e < 1e-9`, max `|F_e|`) rebuilding gauge and `J_pinv` each time if stalled `> 10^{-50}`; else return `stage2_status = "failed_gn"`.
3. **Step 3 (`[E]` Iterative `E^+` Stripping Heuristic):** Initialize `E_rem = E_cand`. Up to `20` passes: solve primal Gordan LP `max ∑_{e ∈ E_rem} z_e` s.t. `0 ≤ z_e ≤ 1, -1 ≤ v ≤ 1`, gauge `v_pin = 0`, `(p - q)·(v_p - v_q) ≥ z_e` (struts), `≤ -z_e` (cables). Drop all `z_e > 1e-9`; stop when empty and `max z_e ≤ 1e-11` (abort `"failed_eplus_cap"` if 20 passes exhausted, `"failed_eplus_gap"` if `1e-11 < max z_e ≤ 1e-9`, `"failed_eplus_lp"` on LP failure). Set `V_stress = incident(E_rem)`, `E_stress = E_rem`, `R_stress = A \ V_stress`; if any edge dropped, rebuild gauge/`J_pinv`, re-polish to `< 10^{-75}`, and verify one clean `max z_e ≤ 1e-11` pass.
4. **Step 4 (`[E]` Uncapped Self-Stress LP & 120-Digit `M_pinv` Refinement):** Solve `max τ` s.t. `M_f64 ω = 0, ∑_C ω = 2, ω_e ≥ τ` (no upper cap; require `τ > 0`, else `"failed_stress_lp"`). Refine in `mp.dps = 120` (`≤ 12` steps, short-circuiting if `s_res == 0` or `‖r_mp‖_2 < 10^{-90}`). Require `min(ω_mp) > 0`; quantize to exact `ω_rat = Fraction(int(mp.nint(w * 10**100)), 10**100)` (`num > 0`) and serialize exact `(num_str, den_str)`.
5. **Step 5 (Joint Multi-Rattler Max-Margin LP Re-Placement, `B-P1`):** Freeze 100-digit core `(P_{V_stress}, D)`. For nonempty `R_stress`, run up to 3 rounds `b_iter ∈ [1e-5, 1e-7, 1e-9]`, rebuilding pairs (`dist ≤ 1 + 1e-3`, `dist ≥ D - 1e-2`), maximizing `μ ≤ 1.0` s.t. `‖Δp_r‖_∞ ≤ b_iter`, strut `‖p_r-p_q‖^2 + 2(p_r-p_q)·(Δp_r-Δp_q) ≥ 1 + μ`, cable `‖p_r-p_q‖^2 + 2(p_r-p_q)·(Δp_r-Δp_q) + 8 b_iter^2 ≤ D^2 - μ`. Post-check exact nonlinear margin `min(min_strut_d2 - 1, D^2 - max_cable_d2)` over all pairs involving `R_stress`: accept move **iff** the post-check nonlinear margin strictly increases; stop when margin `> 1e-12` (log `rattler_lp_status`).
6. **Step 6 (`[V]` Exact `Q = 10^{85}` Certification, Unrounded `M_raw_int` Mod-`p` Rank & Outward Weyl/Farkas Enclosure):**
   - Quantize ALL `n` points at `Q = 10**85` via §2.1 → exact `(X_i, s, b)`, unified `P_norm = X_i / √s`, directed `[c85_lo, c85_hi]`.
   - **Directed retention check (`V3-B2`):** Verify `max(c85_hi - c40_lo, c40_hi - c85_lo) ≤ 1e-7` against the run's own `Q = 2^40` pre-Stage-2 witness (else `stage2_status = "failed_retention"`).
   - **Exact core near-activity check (`[V]`):** Verify in exact big-integer / `mp.iv` arithmetic: `max_{e ∈ E_stress_struts} (d2_int(e) - s)/s ≤ 10^{-70}` and `max_{e ∈ E_stress_cables} (b - d2_int(e))/s ≤ 10^{-70}` (else `stage2_status = "failed_activity_res"`).
   - **Exact Unrounded Mod-`p` Rank (`B-B3`):** Build `M_raw_int` directly from exact Python big integers `X_i` (`±(X_p - X_q) % p` reduced mod `p` **BEFORE** any `int64` cast!), test primes `[1000000007, 1000000009, 1000000021]` with fully reduced modular products `(a * b) % p`, stopping at the first prime achieving `rank_mod_p == 2|V_stress| - 3` (else `stage2_status = "failed_modp_rank"`).
   - **Exact Outward Rectangular `certify_weyl_rank` (`B-B3`):** Primary `b_bits = 28` (`LIMB_BITS = 15, L_UVM = 2, L_T = 5`), automatic fallback `b_bits = 42` (`LIMB_BITS = 15, L_UVM = 3, L_T = 7`) if `b_bits = 28` fails or `σ_low ≤ 0`. Runtime assertions check `max_inner_dim * (2**15 - 1)**2 < 2**52`, `max(|U_hat|,|V_hat|,|M_hat|) < 2**(L_UVM * 15)`, `max(|T_int|) < 2**(L_T * 15)`. Signed-magnitude limb BLAS + **Python big-int** accumulation for `G_U, G_V, T_int, B_int` and all Gershgorin row sums; directed `mp.iv.dps = 120` Fan–Hoffman enclosure `σ_low := max(0, λ_lo / (u_hi * v_hi) - e_hi) > 0` (else `stage2_status = "failed_weyl"`).
   - **Exact Directed Farkas Margin (`B-N1`):** Compute directed upper bound `R_hi ≥ ‖M_unit(P_norm) @ ω_rat‖_2` in `mp.iv.dps = 120` and outward `delta_cert := min(ω_rat) - R_hi / σ_low > 0` (else `stage2_status = "failed_farkas"`).
   - Set `stage2_status = "certified"` **iff** every check in Step 6 passes!
7. **Step 7 (`[V]` Exact `Fraction` Full-Segment `rho_indiv` on `R_stress`, `B-P2`):**
   - Collect signed active rays on `(X_i, s, b)` (`d2_int * 10**12 ≤ s * (10**6 + 1)**2` → `X_p - X_q`; `d2_int * 10**12 ≥ b * (10**6 - 1)**2` → `X_q - X_p`).
   - Direction selection (`Q_dir = 2**30`): `0` rays → `(1, 0)`; `1` ray → quantized ray; `≥ 2` rays → deterministic angle sort `(atan2, idx)`, largest gap `[θ_a, θ_b]`:
     * If `gap < π - 1e-12`: return `T_cert = Fraction(0)`, `rho_lo = 0` immediately (logged as `"no_single_ray_gap"`, NOT a claim of immobility!).
     * If `|gap - π| ≤ 1e-12`: evaluate exact perpendicular integer candidates `±(-(X_{q_1,y}-X_{p,y}), X_{q_1,x}-X_{p,x})` (picking largest exact certified `T_cert`).
     * If `gap > π + 1e-12`: `θ_esc = θ_a + gap/2 + π`, quantized to `u_rat ∈ ℤ^2 \ {0}`.
   - Exact integer/algebraic dyadic floor: for each `q ≠ p`, solve exact `f_q(t) = A t^2 + 2 B_q t + C_q` (`A = ‖u_rat‖^2`, `B_q = (X_p - X_q)·u_rat`, `C_q = ‖X_p - X_q‖^2`) using exact integer `isqrt` floor bounds on the quadratic roots to obtain integer `k_q = floor(T_q * 2^40)` (no float rounding of irrational roots!), take `k_cert = max(0, min_q k_q)`, `T_cert = Fraction(k_cert, 2**40)`, and verify **every** `q ≠ p` in exact `Fraction` arithmetic (`f_q(clamp(-B_q/A, 0, T_cert)) ≥ s` AND `f_q(0) ≤ b` AND `f_q(T_cert) ≤ b`).
   - Exact squared displacement `rho_sq_frac = Fraction(k_cert**2 * A, (2**80) * s)`, directed `[rho_lo, rho_hi] = iv.sqrt(iv.mpf(num) / iv.mpf(den))`.
   - Report `n_outside_core = |R_stress|` and `n_certified_mobile = |{p ∈ R_stress : rho_lo(p) > 0}|` separately.

---

## 3. Exact Run Matrix, Seed Definitions & Required Run IDs (`V3-B2`, `V3-B3`, `B-B5`, `B-B6`)

### 3.1 Arm 24A-Cert (`5` Required Run IDs)
- `24A_cert_506_c22win` (diagnostic comparison to C23), plus primary set `T_24A`: `24A_cert_506_freshwin`, `24A_cert_697_c22win`, `24A_cert_1261_uncon_win`, `24A_cert_1483_d6_c22win`.

### 3.2 Arm 24A-Buckle (`20` Required Run IDs: `4` targets in `T_24A` × `5` slots, `B-P4`)
- Classifier (`[E]` Stress-Weighted Buckling Candidate Heuristic): canonically ordered pairs `(q_1 < q_2)` of stressed struts in `E_stress` with angle `≥ π - 1e-2` and `ω_arch = min(ω_{pq_1}, ω_{pq_2}) ≥ 1e-4` (select max `ω_arch`, tie-break smallest `(q_1, q_2)`). Unit normal `e_perp ⊥ (q_2 - q_1)` oriented with `e_perp_x > 0` (or `e_perp_x == 0, e_perp_y > 0`). Direction `u = s e_perp` (`s ∈ {+1, -1}`) is open iff every active strut `r ∈ E_act(1e-6) \ {q_1, q_2}` with `⟨r - p, u⟩ > 1e-3` has `ω_{pr} < 1e-4 ω_arch` AND every active cable `r ∈ E_act(1e-6)` with `⟨r - p, u⟩ < -1e-3` has `ω_{pr} < 1e-4 ω_arch`. Log `n_open_sides ∈ {0, 1, 2}`; select `s` minimizing max opposing stress (empty max `= 0.0`), tie-breaking by larger `⟨p - μ, s e_perp⟩`, then `s = +1`. Rank descending by `(ω_arch, -p_idx)`.
- Exact 5 required `run_id` slots per `t ∈ T_24A` (`r0 = 0.02`, `max_iter = 120`, L-BFGS-B `150` evals):
  1. `24A_bkl_{t}_ctrl_nokick` (always dispatched — matched zero-kick control!)
  2. `24A_bkl_{t}_top1_2e3` (`dispatch_status = "skipped_zero_open"` if `n_unilateral_open == 0`)
  3. `24A_bkl_{t}_top2_2e3` (`dispatch_status = "skipped_lt2_open"` if `n_unilateral_open < 2`)
  4. `24A_bkl_{t}_all_1e3` (`dispatch_status = "skipped_zero_open"` if `n_unilateral_open == 0`)
  5. `24A_bkl_{t}_all_4e3` (`dispatch_status = "skipped_zero_open"` if `n_unilateral_open == 0`)
- **Mandatory Stage-2 Upgrade Rule (`V3-B2`):** Every dispatched Arm 24A-Buckle run (including controls!) whose `Q = 2^40` interval satisfies `c40_hi ≥ c_input_85_lo - 1e-4` OR `n_rat_stiemke_f64 == 0` undergoes full §2.3 Stage-2 `Q = 10^{85}` certification.

### 3.3 Arm 24B (`n = 1483` Paired Optimizer-Restriction + Symmetry-Breaking Matrix = `16` Required Run IDs, `V3-B3`)
- **Exact Whole-Orbit Cold `$D_6$` Shell (`build_d6_origin_cut(1483)`):** Enumerate `$D_6$` orbits on $q = a^2 + ab + b^2$ (canonical wedge representative $a \ge b \ge 0$, sorted by `(orbit_size_asc, rep)`). Include all complete shells with $q < 403$, and fill outer shell **$q = 403$** ($D^2 = 4q = 1612$, $D = 2\sqrt{403}$) with exact whole `$D_6$` orbits (`size-6` first since `rem % 12 == 6`, then pairs of `size-6`, then `size-12` by canonical rep) to exact `n = 1483 = 1 + 6 * 247` (assert `len == 1483`, exact `$D_6$` closure, exact `q_shell = 403`).
- **Deterministic Warm `$D_6$` Orbit Fit on `armB1_n1483_d6_winner` (`V3-B3`):** Center at `mean(P)`; pick origin `i_0 = argmin_i ‖p_i‖` (require `‖p_{i_0}‖ < 1e-6`, else `"d6_fit_failed"`); group remaining `1482` points into radial shells (gap `> 1e-5` starts new shell); pick the smallest-radius shell of exact cardinality `6` (if none exists, `"d6_fit_failed"`); take `θ_ref = min((atan2(y, x) % (π/3)))`; test `θ_0 ∈ {θ_ref, (θ_ref - π/6) % (π/3)}`, choosing the one minimizing max `$D_6$` orbit-reconstruction error (tie-break smaller `θ_0`); fold into fundamental wedge `[0, π/6]`, cluster within `1e-5` (deterministic `(r, θ)` order), and assert max reconstruction error `< 1e-7` and exact `1483` points.
- **Exact `16` Required Run IDs (`r0 = 0.08`, `max_iter = 150`, L-BFGS-B `150` evals, `Q = 2^40` oracle):**
  - **Sub-Arm 24B-Paired (`12` runs = `6` shared exact `$D_6$`-symmetric starting arrays × `{d6_opt, uncon_opt}` — isolates optimizer restriction cleanly!):**
    * Warm shared starts (`4` `$D_6$` generator perturbations `sigma ∈ {0, 1e-5, 1e-3, 1e-2}` expanded to exact `1483` points):
      - `24B_pair_warm_s0_d6`, `24B_pair_warm_s0_uncon`
      - `24B_pair_warm_1e5_d6`, `24B_pair_warm_1e5_uncon`
      - `24B_pair_warm_1e3_d6`, `24B_pair_warm_1e3_uncon`
      - `24B_pair_warm_1e2_d6`, `24B_pair_warm_1e2_uncon`
    * Cold shared starts (`2` `build_d6_origin_cut(1483)` radially compressed `r ← r * (1 - coeff * (r / R_max)^2)`, `coeff ∈ {0.005, 0.008}`, `sigma = 0`, expanded to exact `1483` points):
      - `24B_pair_cold_005_d6`, `24B_pair_cold_005_uncon`
      - `24B_pair_cold_008_d6`, `24B_pair_cold_008_uncon`
  - **Sub-Arm 24B-SymBreak (`4` runs — unconstrained Cartesian symmetry-breaking kicks):**
    * `24B_symbrk_warm_1e5`, `24B_symbrk_warm_1e3`, `24B_symbrk_warm_1e2` (Cartesian Gaussian kicks on `armB1_n1483_d6_winner`)
    * `24B_symbrk_cold_005_1e3` (Cartesian Gaussian kick `1e-3` on `cold_005`)
- **Mandatory Stage-2 Upgrade Rule (`V3-B2`):** Let `S_d6_40 = {armB1_n1483_d6_winner} ∪ {6 d6_opt runs}` and `S_uncon_40 = {10 uncon_opt + symbrk runs}`. Upgrade to full §2.3 Stage-2 `Q = 10^{85}` certification:
  1. Historical `armB1_n1483_d6_winner` (from Arm 24A-Cert),
  2. **EVERY** run in `S_d6_40` passing the possible-near-best screen `c40_hi ≥ max_lo(S_d6_40) - 1e-5` (or `n_rat_stiemke_f64 == 0`), AND
  3. **EVERY** run in `S_uncon_40` passing `c40_hi ≥ max_lo(S_uncon_40) - 1e-5` (guaranteeing exact `Q = 10^{85}` binding for the unconstrained winner and all close runners-up!).

### 3.4 Arm 24C (`n = 697` Positive Control + Cliffs `{1165, 1395, 1573}` = `32` Required Run IDs, `B-B6`)
- Exact 8 required `run_id`s per `n ∈ {697, 1165, 1395, 1573}` (`r0 = 0.08`, `max_iter = 150`, L-BFGS-B `150` evals):
  1. `24C_{n}_s0_a2disk_concentric_rings`: $A_2$ disk $\|x\| \le R_0 - \sqrt{3} - 0.52$ (capped at $n - 12$), largest-remainder rounding onto 2 staggered rings ($r_1 = R_{\text{core}} + 0.40$, $r_2 = R_{\text{core}} + 1.28$, tie-break outer ring, $\theta_0 = 0$, outer offset $\pi/m_2$), 25-step soft-core L-BFGS + `normal(0, 1e-3)` + normalize.
  2. `24C_{n}_s1_hex_lenticular_arcs`: $H_M$ ($1 + 3M(M+1) \le n - 6$, $M \le \lfloor R_0 - 1 \rfloor$), outer-ring loop `k = 0..50` at $r_k = \frac{\sqrt{3}}{2}M + 0.90 + 0.866 k$, exact chord angle $\Delta\theta_k = 2 \arcsin(\min(0.99, 0.92 / (2 r_k)))$, $m_k = \max(1, \lfloor 2\pi / \Delta\theta_k \rfloor)$ evenly spaced angles ($\theta_0 = 0$), accept iff $\min_{y \in P} \|x - y\| \ge 0.92$ across ALL accepted points until $|P| = n$, 25-step soft-core L-BFGS + `normal(0, 1e-3)` + normalize.
  3. `24C_{n}_s2_grid228_w0`, `24C_{n}_s3_grid228_w1`, `24C_{n}_s4_grid228_w2`: **center-based** nearest-`n` $A_2$ cut shifted by `center_uv30` (`baselines.grid228_verified[str(n)]`, deterministic sort key `(round(r^2, 12), round(x, 12), round(y, 12))`) + `normal(0, 0.02)` + normalize *(explicitly center-based, distinct from C23's diameter-peeled baseline!)*.
  4. `24C_{n}_s5_armchair_w0`, `24C_{n}_s6_armchair_w1`: center-based $A_2$ cut shifted by `-(0.5, 0.0)` + `normal(0, 0.015)` + normalize.
  5. `24C_{n}_s7_radial_bow_w0`: center-based `grid228` cut recentered at centroid, radially compressed `coeff = 0.006` + `normal(0, 0.015)` + normalize.
- Pre-dispatch assertions on EVERY seed: `len(P) == n`, all finite, `d_min > 0`, `norm_mult ≤ 1.25`.
- Exact eligibility check on final `Q = 2^40` `(X_i, s, b)`: `exact_valid == True` AND `stop_reason ∈ {"r_conv_tol", "pred_tol"}` AND exact integer active-cable count `|{i < j : d2_int(i, j) * 10**14 ≥ b * (10**7 - 1)**2}| ≥ 2`. Winner selection: highest `c40_lo` (tie-break smallest `run_id`). Persist all 4 per-target winners at `Q = 2^40`.

### 3.5 Arm 24D (Exploratory Non-Gate Diagnostics, `B-P5`, `B-P6`)
- **`24D-1` (Exact Integer Multi-Scale `η`-Spectrum):** On the 5 Arm 24A-Cert witnesses + Arm 24C `1573` winner, exact integer squared inequality `d2_int * q_η^2 ≤ s * (q_η + p_η)^2` for `η ∈ {0, 1/10^8, 1/10^6, 1/10^4, 1/10^3, 1/10^2, 1/20, 1/10, 1/7}`, including ALL convex-hull frontier vertices (checking unconditional Track 1A `≤ 4` frontier and `≤ 6` degree caps `[V]`; reporting `IsMinimiser` low-degree/Harborth comparisons strictly as `[E]` empirical diagnostics).
- **`24D-2` (Fixed-Hull Interior Re-Packing in Common Fixed Baseline Scale, `B-P6`):** On `217 c0` (`C15_n217_a2_reul3_1`) and `506 freshwin` (`arm2b_n506_fresh_winner_q40`), freeze exact integer coordinates `(X_E, s_0, b_0)` of `E := extremePts A` in **fixed baseline scale `s_0`** (NEVER re-normalizing by `√s_new`!). Optimize strictly `A \ E` (4 seeds, `sigma ∈ {0.03, 0.08, 0.15, 0.25}`), quantize strictly back onto the **same baseline integer lattice `Q_orig`**, and accept ONLY packings satisfying exact integer `s_new ≥ s_0`, exact `b_new == b_0` (strictly equal diameter in the fixed `s_0` scale!), and exact integer `det2(X_{e_{i+1}} - X_{e_i}, X_v - X_{e_i}) ≥ 0` for all `v ∈ A \ E`. Report exact sorted integer squared-distance multisets in the common `s_0` scale (any difference certifies `[V]` non-congruent equal-diameter feasible packings; equality is inconclusive!) alongside Step-1 Stiemke-core signatures (`[E]` heuristic). Global minimality (`h(n)`) remains unknown.

---

## 4. Mutually Exclusive, Exhaustive Single-Witness Pre-Registered Decision Gates (`First Match Wins`, `V3-B1`, `V3-B2`)

All gates verify complete required `run_id` coverage (distinguishing intentional skips from missing rows), evaluate ALL joint performance + structure clauses on the **SAME `Q = 10^{85}` certified witness** (`[c85_lo, c85_hi]`), and route any `"UNRESOLVED_INTERVAL"` comparison directly to an explicit `UNRESOLVED` outcome!

### Gate 24A (Arm 24A — `Q = 10^{85}` Labelled Near-Cores vs Unilateral Buckling, Single-Witness Bound)
Evaluated strictly over `T_24A = {506_freshwin, 697_c22win, 1261_uncon_win, 1483_d6_c22win}` (using each target's own Arm 24A-Cert `Q = 10^{85}` interval `[c_base_lo(t), c_base_hi(t)]` and its matched `ctrl_nokick` `Q = 10^{85}` interval `[c_ctrl_lo(t), c_ctrl_hi(t)]`):
1. **`UNRESOLVED_Arm24A_MissingCertOrInterval [E]`:** Any required Arm 24A-Cert or Arm 24A-Buckle `run_id` is missing (not intentionally skipped), OR any dispatched run fails `exact_valid`, OR any Arm 24A-Cert or gate-upgraded Arm 24A-Buckle run (`c40_hi ≥ c_base_lo - 1e-4` or `n_rat_stiemke_f64 == 0`, including all 4 controls) fails `stage2_status == "certified"`, OR any required directed comparison below yields `"UNRESOLVED_INTERVAL"`.
2. **`SUPPORT_H24_4_BucklingImproves_FullLabelledNearCore [V/E-hp]`:** (1) fails, AND for at least one `t ∈ T_24A`, a kicked Arm 24A-Buckle run's **`Q = 10^{85}` certified witness** satisfies `c85_lo ≥ c_base_hi(t) + 1e-5` AND `c85_lo ≥ c_ctrl_hi(t) + 1e-5` AND `|R_stress| == 0` (`E^+(M_unit(P_norm)) = ∅ [V]`, `≤ 10^{-70}` core residual `[V]`; algebraic rigidity conjectural `[E-hp]`, NOT a zero-mobility proof!).
3. **`PARTIAL_H24_4_BucklingImprovesDefect_VerifiedPorous [V/E]`:** (1)–(2) fail, AND for at least one `t ∈ T_24A`, a kicked Arm 24A-Buckle run's **`Q = 10^{85}` certified witness** satisfies `c85_lo ≥ c_base_hi(t) + 1e-5` AND `c85_lo ≥ c_ctrl_hi(t) + 1e-5` AND retains `|R_stress| ≥ 1` with `n_certified_mobile ≥ 1` (`[V]` exact improvement + `[V]` continuous mobility).
4. **`SUPPORT_H24_1_and_H24_5_CertifiedPorousLabelledNearCores [V/E-hp]`:** (1)–(3) fail, AND:
   - On **all 4** targets `t ∈ T_24A`, Arm 24A-Cert satisfies exact rank `2|V_stress| - 3`, `delta_cert > 0` (`E^+(M_unit(P_norm)) = ∅ [V]`, `≤ 10^{-70}` residual `[V]`, algebraic rigidity `[E-hp]`), `|R_stress| ≥ 5`, and `max_{p ∈ R_stress} rho_lo(p) ≥ 1e-6` (`[V]` exact continuous mobility); AND
   - At least one `t ∈ T_24A` has `n_unilateral_open ≥ 1` (non-vacuous buckling trial!), AND every kicked Arm 24A-Buckle run upgraded to `Q = 10^{85}` satisfies `c85_hi < c_base_lo(t) + 1e-5` AND retains `|R_stress| ≥ 5` with `n_certified_mobile ≥ 1`.
5. **`INCONCLUSIVE_Arm24A_MixedOrControlMatched [E]`:** Exact complement of (1)–(4) (logged with explicit per-target sub-reasons).

### Gate 24B (`n = 1483` Single-Witness `Q = 10^{85}` Record Comparison & `H24-3` Audit)
Let `S_d6_85` be the `Q = 10^{85}` certified near-best `$D_6$`-optimizer set (`armB1_n1483_d6_winner` plus all screened `S_d6_40` runs) with maximum interval `[d6_max_lo, d6_max_hi]`, and `S_uncon_85` be the `Q = 10^{85}` certified near-best unconstrained set with maximum interval `[unc_max_lo, unc_max_hi]` (`ε = 1e-5`):
1. **`UNRESOLVED_Arm24B_MissingCertOrInterval [E]`:** Any of the 16 required Arm 24B `run_id`s is missing or fails `exact_valid`, OR `"d6_fit_failed"`, OR any upgraded run in `S_d6_85` or `S_uncon_85` fails `stage2_status == "certified"`, OR any run in `S_d6_85` straddles the near-best band (`c85_hi ≥ d6_max_lo - ε` AND `c85_lo < d6_max_hi - ε`), OR `[unc_max_lo, unc_max_hi]` straddles `[d6_max_lo - ε, d6_max_hi - ε]` or `[d6_max_lo + ε, d6_max_hi + ε]`.
2. **`D6_FullLabelledNearCore_RecordLead [V/E-hp]`:** (1) fails, AND `d6_max_lo ≥ unc_max_hi - ε`, AND some run `r ∈ S_d6_85` confirmed near-best (`c85_lo(r) ≥ d6_max_hi - ε`) satisfies `|R_stress| == 0` (`E^+(M_unit(P_norm)) = ∅ [V]`, `≤ 10^{-70}` residual `[V]`; `$D_6$`-optimizer origin `[E]`, algebraic rigidity conjectural `[E-hp]`).
3. **`FALSIFY_D6_RecordSuperiority_Caveat6Closed [V]`:** (1)–(2) fail, AND `unc_max_lo ≥ d6_max_hi + ε` (`[V]` exact `Q = 10^{85}` unconstrained lower bound beats C22's `0.315810` `$D_6$`-optimizer record!).
4. **`POROUS_D6_RecordLeadOrTie_H24_3_Undermined [V/E]`:** (1)–(3) fail (hence by Branch 1 non-straddling, `unc_max_hi < d6_max_lo + ε` AND every near-best run `r ∈ S_d6_85` has `|R_stress| ≥ 1`), AND every confirmed near-best run `r ∈ S_d6_85` certifies `n_certified_mobile ≥ 1` (`[V]` continuous mobility on every near-best `$D_6$`-optimizer basin; `[E]` inference against `H24-3` uniqueness).
5. **`INCONCLUSIVE_Arm24B_UnverifiedMobility [E]`:** Exact complement of (1)–(4) (some confirmed near-best `$D_6$` run has `|R_stress| ≥ 1` with `n_certified_mobile == 0`).

### Gate 24C (Arm 24C — `n = 697`-Calibrated Finite-Budget Cliff Test at `n = 1573`)
Evaluated strictly over eligible runs (`exact_valid == True`, `stop_reason ∈ {"r_conv_tol", "pred_tol"}`, exact integer final active-cable count `≥ 2`, all 32 required `run_id`s present; ineligible fallback maxima logged descriptively ONLY):
1. **`UNRESOLVED_Arm24C_MissingControlTestOrInterval [E]`:** Any required Arm 24C `run_id` is missing, OR zero eligible runs at `n = 697`, OR zero eligible runs at `n = 1573`, OR the enclosed maximum `[c697_lo, c697_hi]` straddles `0.295`, OR `[c1573_lo, c1573_hi]` straddles `0.230` or `0.250`.
2. **`INCONCLUSIVE_Control697Failed [E]`:** (1) fails, AND `c697_hi < 0.295`.
3. **`ATTAINED_1573_Above_025_Supports_H24_4 [V/E]`:** (1)–(2) fail (`c697_lo ≥ 0.295`), AND `c1573_lo ≥ 0.250` (`[V]` exact `Q = 2^40` lower bound `≥ 0.250` at `n = 1573`; `[E]` attribution to cold-cap trapping).
4. **`PERSISTENT_1573_Below_023_ConsistentWith_H24_6 [E]`:** (1)–(3) fail (`c697_lo ≥ 0.295`), AND `c1573_hi < 0.230` (`[E]` finite-budget search only — supplies NO upper bound on true $c_{1573}$!).
5. **`INTERMEDIATE_1573_023_to_025 [V/E]`:** Exact complement of (1)–(4) (`c697_lo ≥ 0.295`, `c1573_lo ≥ 0.230`, and `c1573_hi < 0.250`).
