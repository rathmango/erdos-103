# Cycle 24 Track 2 Pre-Registered Specification (`cycle24-stiemke-buckle-cap-v5`)

- **Spec ID:** `cycle24-stiemke-buckle-cap-v5` *(supersedes `v4`, resolving the 2 live-API/numeric items `V4-B3` and `V4-B4` plus `V4-B1`/`V4-B2` clarifications in `docs/verifications/cycle24_phase1_codex_v4_reaudit.md`)*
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
1. Asserts `rel_path` is an exact string key in the pinned 5-file `ALLOWLIST` below (raising `PermissionError` otherwise; in `--smoke-test` mode `ALLOWLIST` is empty!).
2. Resolves `full_path = repo_root / rel_path`, asserts `not full_path.is_symlink()`, asserts no ancestor component between `repo_root` and `full_path` is a symlink, and asserts `full_path.resolve() == full_path`.
3. Reads raw bytes once, computes `sha256(raw_bytes)`, asserts exact equality against the pinned SHA-256 below, records `(rel_path, sha256)` in `meta.sealed.inputs_sha256`, and decodes strictly from those same hashed raw bytes:

| Allowlisted Relative Path | Pinned SHA-256 (Committed Bytes) | Allowed Keys & Verified Schema | Key → `n` |
| :--- | :--- | :--- | :--- |
| `experiments/results/cycle20_u8_highprec_coords.json.gz` | `daceac01b344cfe6a4160d858f650ad5365ac9640eb47b276966fd96cc29b080` | **Root-level** key `"C15_n217_a2_reul3_1"` (no `"certificates"` parent): `xs_int_str`, `ys_int_str` (217 decimal strings), `rat_denom_pow10 == 85` (Arm 24D-2 only) | `217` |
| `experiments/results/cycle22_vacancy_d6_cliff_coords.json.gz` | `e2454a5848459bb209c62506f708ac0aeff7a850cd23ccf084e56066569b559d` | `certificates["armB1_n1483_d6_winner"]`: `Q == 2^40`, `xs_int`, `ys_int` (1483 ints), string `min_d2_int`, string `max_d2_int` | `1483` |
| `experiments/results/cycle22_vacancy_d6_cliff.json` | `06ce6aca9c492a7a3f0df028956870089bdf24b77652bce55472d797a88c32cc` | Read-only baseline lists `arm_b1.target_summaries`, `arm_b2.cliff_summaries` | metadata only |
| `experiments/results/cycle23_converged_kkt_arch_coords.json.gz` | `8a87f9f22a5a82e6d246ad7069d05a7f83ae40111bfafc75ddfe321025c7ccfb` | `certificates[k]` for `k ∈ {"arm2a_n506_c22win_q40", "arm2b_n506_fresh_winner_q40", "arm2a_n697_c22win_q40", "2C-B1-uncon_n1261_winner_q40"}`: `Q == 2^40`, `xs_int`, `ys_int`, int `min_d2_int`, int `max_d2_int`, string `D_ratio_str`, string `c_exact_str` | `506, 506, 697, 1261` |
| `experiments/results/cycle23_converged_kkt_arch.json` | `b9f1fc63f58a0728ac7011ae0d7cbc8d94f427af8fffc0ad28b3367b2529644b` | Read-only `baselines.grid228_verified[str(n)]` (`q_max` int, `center_uv30` 2-int list, `c_grid228` float) for `n ∈ {697, 1165, 1395, 1573}` | metadata only |

Decoding assertions: for every decoded coordinate entry, assert `len(xs) == len(ys) == expected_n`, `expected_n not in N_CONFIRM`, and exact big-integer re-computation of `(s, b)` matches stored `(int(min_d2_int), int(max_d2_int))` when present.

### 1.2 Smoke Test Mode (`--smoke-test`, `V4-B1`–`V4-B3`)
- Must execute and pass cleanly BEFORE committing the pre-execution co-seal.
- Hard-disables `open_tracked` (**ZERO reads of ALL 5 allowlisted files**) and writes **ZERO files** (no results, no temp/worker artifacts).
- Exercises synthetic in-memory fixtures strictly for `n ∈ {4, 7, 91, 151}` (`n ∉ N_CONFIRM`, `n ∉ {217, 506, 697, 1165, 1261, 1395, 1483, 1573}`):
  1. Unrounded `M_raw_int` mod-`p` rank on unit square `(0,0),(3,4),(-4,3),(-1,7)` across `[1000000007, 1000000009, 1000000021]` (asserting exact rank `5`).
  2. Adversarial signed limb-split matrix-multiply vs pure-Python big-int oracle at both `b = 28` (`L_UVM = 2, L_T = 5`) and `b = 42` (`L_UVM = 3, L_T = 7`), asserting exact bit-for-bit equality for `G_U`, `G_V`, `T_int`, and `B_int`.
  3. Directed endpoint serializer (`V4-B3`): verify on `+√2` and `-√2` (`mp.iv.dps = 120`) using exact `iv_val._mpi_` binary tuple extraction (`lo_t, hi_t`) → Python `Fraction` → 45-digit `ROUND_FLOOR` / `ROUND_CEILING` `Decimal` strings that parsing back as exact `Fraction` satisfies `Fraction(lo_str) ≤ exact_lo_frac ≤ exact_hi_frac ≤ Fraction(hi_str)` on both signs, and test `iv.sqrt(iv.mpf(num) / iv.mpf(den))` on exact `Fraction` inputs!
  4. Exact `Fraction` `rho_indiv` tests on planted tangent-strut, tangent-cable, zero-discriminant, 0-ray, 1-ray, antipodal-`π`, `gap < π` (`T_cert == 0`), and multi-candidate displacement-ranking cases.
  5. Exact `s0_a2disk_concentric_rings`, `s1_hex_lenticular_arcs` on `n = 151` (`len == 151`, finite, `d_min > 0`, `norm_mult ≤ 1.25`), `build_d6_origin_cut(151)` asserting `q_shell == 39` (`139` below + `12`-orbit `(5, 2)` on `q = 39`, exact `151` points), and the **scalar-only shell-counting helper** `count_d6_shells_scalar(1483)` asserting `q_shell == 403`, `1459` below + `24` (`(19, 2), (14, 9)`) on `q = 403` (**zero `1483`-point coordinate array generated in smoke mode!**).
  6. Synthetic `n = 91` end-to-end pipeline (exercising the exact `iv_val._mpi_` serializer, Python-`int` `U_hat/V_hat/M_hat` limb-split & directed `iv.mpf(num)/iv.mpf(den)` Gershgorin/Weyl path, AND oblique-wedge `$D_6$` SLTP + `L-BFGS-B` box-bounds polish with zero SciPy warnings!) + planted gate unit tests covering ALL branches of `Gate 24A`, `Gate 24B`, and `Gate 24C`: retention-band crossing, mixed-witness lead (`U = 1, D = 1 - ε`, covered witness `1 - 2ε` MUST NOT trigger Gate 24B.2!), failed planned upgrade, missing Step-7 mobility, `UNRESOLVED_INTERVAL`, `ControlFailed`, and `FullLabelledNearCore` vs `VerifiedPorous`.

### 1.3 Determinism, Threading & Metadata Separation (`B-N2`)
- Pin `OMP_NUM_THREADS=1`, `OPENBLAS_NUM_THREADS=1`, `MKL_NUM_THREADS=1`, `VECLIB_MAXIMUM_THREADS=1`, `NUMEXPR_NUM_THREADS=1` before importing NumPy/SciPy.
- All HiGHS LP calls pin `options={"threads": 1, "presolve": True, "primal_feasibility_tolerance": 1e-9, "dual_feasibility_tolerance": 1e-9, "simplex_iteration_limit": 50000, "ipm_iteration_limit": 500}`.
- Deterministic RNG seed: `seed_int = int(hashlib.sha256(f"c24:{arm_id}:{n}:{run_label}".encode("utf-8")).hexdigest()[:16], 16) % (2**31 - 1)` via `np.random.default_rng(seed_int)`.
- Separate `meta.sealed` (`spec_id`, `git_head_sha`, `script_sha256`, `spec_sha256`, `inputs_sha256`) from `meta.execution` (`utc_started`, `utc_finished`, `wall_time_sec`, `workers`, `confirm_peeks = 1`, library versions).

---

## 2. Exact Oracles, Directed Serialization & Labelled-Core Certification (`V4-B3`, `V4-B4`)

### 2.1 Single-Scale Exact Integer Oracle (`Q = 2^40` & `Q = 10^{85}`) + Exact Endpoint Serialization (`V4-B3`)
For any quantization scale `Q ∈ {2**40, 10**85}` and coordinate array `P ∈ ℝ^{n × 2}`:
1. Validate finiteness (`all(isfinite)`) and float64 `d_min_f64 > 1e-12` (else `"invalid_coincident"`). Pre-scale `P ← P / d_min_f64` if `d_min_f64 < 1.0`.
2. Quantize directly to **Python `int`** `X_i = (x_i, y_i)` (`round(P * Q)` for `Q = 2^40`; `int(mp.nint(P_mp * Q))` at `mp.dps = 120` for `Q = 10^{85}`).
3. Promote to Python `int` **before** subtraction and squaring, computing exact `d2_int(i, j) = (x_i - x_j)^2 + (y_i - y_j)^2` over all $i < j$:
   $$s := \min_{i < j} d2_{\text{int}}(i, j) > 0, \qquad b := \max_{i < j} d2_{\text{int}}(i, j) \ge s.$$
4. **Unified Exact Realization (`P_norm`):** $P_{\text{norm}} := \{X_i / \sqrt{s}\}_{i=0}^{n-1}$ has exact $d_{\min}(P_{\text{norm}}) = 1$ and exact $D_{\text{exact}}^2 = b / s$.
5. **Exact Binary Endpoint Extraction & Sign-Safe Directed Decimal Serialization (`V4-B3`, Live-Verified in `mpmath 1.3.0`):**
   - Evaluate `D_iv = iv.sqrt(iv.mpf(b) / iv.mpf(s))` and `c_iv = iv.sqrt(iv.mpf(2) * iv.sqrt(3) * iv.mpf(n) / iv.pi) - D_iv` at `mp.iv.dps = 120`.
   - Extract the exact underlying binary rational pair directly from **`lo_t, hi_t = iv_val._mpi_`** (zero intermediate context-rounded scalar conversion!): for each 4-tuple `(sign, man, exp, _bc)`,
     `val = Fraction(int(man)) * (Fraction(2) ** int(exp)) if exp >= 0 else Fraction(int(man), 1 << (-int(exp)))`; return `-val if sign else val`.
   - **All gate arithmetic** (thresholds, differences, maxima, retention checks) runs directly in **exact Python `Fraction`** on these extracted exact binary endpoints `[c_lo_frac, c_hi_frac]` (zero floating-point or string rounding error, guaranteed `c_lo_frac ≤ c_exact ≤ c_hi_frac`!).
   - **Directed 45-digit Decimal Serialization (`decimal` module):** Inside `decimal.localcontext()` with `ctx.prec = 45` and `ctx.rounding = ROUND_FLOOR` (for `lo`) or `ROUND_CEILING` (for `hi`), compute `Decimal(fr.numerator) / Decimal(fr.denominator)` — explicitly sign-safe for both positive and negative values! `c_lo_str` satisfies `Fraction(c_lo_str) ≤ c_lo_frac ≤ c_exact`, and `c_hi_str` satisfies `c_exact ≤ c_hi_frac ≤ Fraction(c_hi_str)`. Also emit exact `s`, `b` (int strings) and convenience downward float64 `c_lo_f64 = math.nextafter(float(c_lo_frac), -math.inf)`.
6. **Three-Way Directed Comparison Policy (Exact `Fraction` Intervals):** For `A = [a_lo, a_hi]`, `B = [b_lo, b_hi]` (with exact rational constants `τ = [τ, τ]`):
   - `cmp_ge(A, B)`: `"TRUE"` iff `a_lo ≥ b_hi`; `"FALSE"` iff `a_hi < b_lo`; `"UNRESOLVED_INTERVAL"` otherwise.
   - `cmp_lt(A, B)`: `"TRUE"` iff `a_hi < b_lo`; `"FALSE"` iff `a_lo ≥ b_hi`; `"UNRESOLVED_INTERVAL"` otherwise.
   - Enclosure of finite maximum: `max_iv(S) = [max(r.lo for r in S), max(r.hi for r in S)]`.

### 2.2 All-Pairs-Checked Converged SLTP + L-BFGS-B Optimizer (`B-P3`, `V4-B4`)
- **Objective:** Minimize exact normalized diameter $f(P) := D(P) / d_{\min}(P)$ (recentered at centroid after normalization).
- **SLTP Subproblem at trust box `r`:**
  - Strut screen (`cKDTree`): all pairs with `d_ij ≤ 1 + max(0.25, 8 * r)` → linear constraint `(p_i - p_j)·(Δp_i - Δp_j) ≥ (1 - d_ij^2) / 2`.
  - Cable screen (exact all-pairs `pdist`): all pairs with `d_ij ≥ D - max(0.25, 8 * r)` → linear constraint `(p_i - p_j)·(Δp_i - Δp_j) - D·ΔD ≤ (D^2 - d_ij^2) / 2`.
  - Unconstrained: minimize `ΔD` s.t. `-r ≤ Δp_{i,c} ≤ r`.
  - **`$D_6$`-Equivariant Linear Oblique-Wedge Lift (`d6_opt`, `V4-B4`):** Represent each interior fundamental-wedge generator linearly in the oblique wedge basis $e_0 = (1, 0)$, $e_{30} = (\frac{\sqrt{3}}{2}, \frac{1}{2})$ as $p(u, v) = u\, e_0 + v\, e_{30} = (u + \frac{\sqrt{3}}{2}v,\, \frac{1}{2}v)$, and axis generators as $r_{\text{ray0}}\, e_0$, $r_{\text{ray30}}\, e_{30}$ (origin fixed at $(0, 0)$). Then the orbit lift `P(θ) = L θ` (`ΔP = L Δθ`) is **100% linear** in `θ`, AND all orbit-cardinality-preserving wedge constraints become **exact independent box bounds**:
    $$r_{\text{ray0}} \ge 0.4, \qquad r_{\text{ray30}} \ge 0.4, \qquad u \ge 10^{-5}, \qquad v \ge 10^{-5}$$
    (since $y = v/2 > 0$ and $x\sin\frac{\pi}{6} - y\cos\frac{\pi}{6} = u/2 > 0$, keeping every 12-orbit strictly inside the open wedge with zero nonlinear constraints!).
    * In `d6_opt` SLTP: enforce lifted ambient trust box `-r ≤ (L Δθ)_{i,c} ≤ r` (linear in `Δθ`) AND the linear generator box bounds `θ + Δθ ≥ θ_lb`.
    * In `d6_opt` L-BFGS-B polish: optimize strictly in `θ` with native SciPy `bounds=[(lb_k, None), ...]` (`P = L θ`, `∇_θ Φ = L^T ∇_P Φ`; distance from the fixed origin vertex `(0, 0)` and between orbit copies is enforced by `100 ∑_{d < 1} (1 - d^2)^2` plus exact post-step `d_min > 1e-6` and `len(P) == n` assertions; zero nonlinear constraints, zero SciPy warnings!).
- **All-Pairs Acceptance on EVERY Step:** Compute exact float64 all-pairs `d_min_new`, `d_max_new` via `pdist`; `R_old = D_old`, `R_new = d_max_new / d_min_new`.
  - Accept iff finite, `d_min_new > 1e-6`, and `R_new < R_old - 1e-15`; then normalize `P ← (P + ΔP) / d_min_new` (in `d6_opt`, uniformly scale `θ ← θ / d_min_new`, preserving exact `$D_6$` origin symmetry!), recenter (`uncon` only; `d6_opt` is already origin-centered!).
  - Strong acceptance: `actual_gain = R_old - R_new`, `pred_gain = -ΔD`; if accepted and `pred_gain > 0` and `actual_gain ≥ 0.25 * pred_gain`, grow `r ← min(0.15, 1.35 * r)`; if weak accept, keep `r`; if rejected, shrink `r ← 0.5 * r`.
- **Exact `stop_reason` vocabulary:** `"r_conv_tol"` (`r < 1e-10`), `"pred_tol"` (`0 ≤ pred_gain < 1e-13` for 2 consecutive iterations), `"lp_fail_collapse"` (HiGHS LP fails at `r < 1e-9`; at `r ≥ 1e-9` shrink `r ← 0.5 * r`), `"max_iter"`, `"error_nonfinite"`.
- **L-BFGS-B Active-Set Polish:** Minimize smooth penalty $\Phi(P) := \frac{1}{\beta}\log\sum_{(i,j)\in C_{\text{win}}} \exp(\beta(d_{ij}^2 - D_0^2)) + 100 \sum_{d_{ij} < 1}(1 - d_{ij}^2)^2$ ($\beta = 500$, `C_win`: pairs with `d_ij ≥ D_0 - 0.1`, `options={"maxfun": 150, "ftol": 1e-15, "gtol": 1e-12}`), strictly within `θ` and its wedge box bounds for `d6_opt` (`P = L θ`, `∇_θ Φ = L^T ∇_P Φ`) and in Cartesian `P` for `uncon_opt`. Evaluate `Q = 2^40` oracle before and after polish, keeping post-polish **iff** `cmp_gt(c40_post, c40_pre) == "TRUE"` (`c40_post_lo > c40_pre_hi`)!

### 2.3 Two-Stage 100-Digit Stiemke Extraction & Exact `Q = 10^{85}` Labelled Near-Core Certification (`V3-B1`, `V4-B4`, `B-B2`–`B-B4`)
> **Evidentiary Scope (`V3-B1`, `B-B2`):** Steps 1–4 are numerical heuristics (`[E]`) proposing `(V_stress, E_stress, ω_rat)`. **Step 6 alone** establishes `[V]` certificates on `P_norm = X_i / √s`: (1) `[V]` unit-separated `[c85_lo, c85_hi]`; (2) `[V]` core near-activity residuals `≤ 10^{-70}`; (3) `[V]` characteristic-zero rank `2|V_stress| - 3`; (4) `[V]` labelled Gordan/Farkas **`E^+(M_unit(P_norm)) = ∅ [V]`**. **Step 7** independently establishes `[V]` individual continuous mobility `rho_indiv_cert(p) > 0` (`step7_status` kept strictly separate from `step6_status`!).
> **Explicit Non-Claim:** No exact-active algebraic realization is proved; `first_order_rigid_core_algebraic` is explicitly conjectural (`[E-hp]`), and `|R_stress| == 0` certifies full edge coverage by the labelled near-core ONLY (NOT geometric jamming or zero mobility!).

Steps on exact input `(X_0, s_0, b_0)` (`P_0 = X_0 / √s_0`, `D_0 = √(b_0 / s_0)`):
1. **Step 1 (`[E]` Heuristic Candidate Selector):** Active pool `dist ≤ 1 + 1e-6` (struts), `dist ≥ D_0 - 1e-6` (cables); guard `|E_c| > 0` and `|E_s| > 0`. Min-residual LP `min t` s.t. `‖M_f64 ω‖_∞ ≤ t, ω ≥ 0, ∑_C ω = 2` (abort `"failed_step1_lp"` if infeasible or `t_min > 1e-3`), then capped support LP `max ∑ u_e` s.t. `0 ≤ u_e ≤ ω_e, u_e ≤ 1e-3, ‖M_f64 ω‖_∞ ≤ max(5 t_min, 1e-10), ∑_C ω = 2`. `E_cand = {e : gap(e) ≤ 1e-9 or ω_e ≥ 1e-11}`, `V_cand = incident(E_cand)`. Record heuristic `n_rat_stiemke_f64 = n - |V_cand|` and strict peeling `n_rat_peel_strict`.
2. **Step 2 (`[E]` 100-Digit Chord-GN Polish, Non-Degenerate Gauge, `V4-B4`):**
   - Pick gauge pair `(a, b) ∈ E_cand_cables` maximizing `max(|x_b - x_a|, |y_b - y_a|)` (fallback: max-distance pair in `V_cand`, distinct so lever arm `≥ dist(a, b) / √2 > 0`). Fix `x_a, y_a`; if `|x_b - x_a| ≥ |y_b - y_a|` fix `y_b`, else fix `x_b`.
   - **Normative Nonlinear Residual `F(z) = 0` (`z = (P_{V_cand}^{free}, D) ∈ ℝ^{2|V_cand| - 2}`):**
     * Strut equation for each `(i, j) ∈ E_cand_struts`: $F_e(z) := \|p_i - p_j\|^2 - 1 = 0$.
     * Cable equation for each `(i, j) ∈ E_cand_cables`: $F_e(z) := \|p_i - p_j\|^2 - D^2 = 0$.
   - Compute analytical Jacobian `J_f64 = ∂F/∂z` in float64 and `J_pinv = np.linalg.pinv(J_f64, rcond=1e-12)`. Run up to `15` Chord-GN iterations in `mp.dps = 120`: `z ← z - J_pinv @ F_mp(z)`, stopping when `max_e |F_e(z)| < 10^{-75}` (success threshold `< 10^{-70}`).
   - *Outlier fallback:* If `max_e |F_e| > 10^{-50}` after 8 steps, drop the single edge in `E_cand` with Step-1 `ω_e < 1e-9` having largest `|F_e|` (up to 3 drops), update `V_cand`, re-select gauge if needed, rebuild `J_pinv`, and re-polish; else return `step6_status = "failed_gn"`.
3. **Step 3 (`[E]` Iterative `E^+` Stripping Heuristic):** Initialize `E_rem = E_cand`. Up to `20` passes: solve primal Gordan LP `max ∑_{e ∈ E_rem} z_e` s.t. `0 ≤ z_e ≤ 1, -1 ≤ v ≤ 1`, gauge `v_pin = 0`, `(p - q)·(v_p - v_q) ≥ z_e` (struts), `≤ -z_e` (cables). Drop all `z_e > 1e-9`; break when empty and `max z_e ≤ 1e-11` (abort `"failed_eplus_cap"` if 20 passes exhausted, `"failed_eplus_gap"` if `1e-11 < max z_e ≤ 1e-9`, `"failed_eplus_lp"` on LP failure). Set `V_stress = incident(E_rem)`, `E_stress = E_rem`, `R_stress = A \ V_stress`; if any edge dropped, rebuild gauge/`J_pinv`, re-polish to `< 10^{-75}`, and confirm one pass `max z_e ≤ 1e-11`.
4. **Step 4 (`[E]` Uncapped Self-Stress LP & 120-Digit `M_pinv` Refinement, `V4-B4`):**
   - Solve `max τ` s.t. `M_f64 ω = 0, ∑_{e ∈ E_stress_cables} ω_e = 2, ω_e ≥ τ` (no upper cap; require `τ > 0`, else `"failed_stress_lp"`).
   - Compute `M_pinv = np.linalg.pinv(M_f64, rcond=1e-12)`. Initialize `ω_mp` in `mp.dps = 120` from float64 `ω`. Run up to `12` steps: compute `r_mp = M_unit_mp(P_{V_stress}) @ ω_mp`, `s_res = max_k |r_mp[k]|`; if `s_res == 0` or `‖r_mp‖_2 < 10^{-90}`, short-circuit and break; else update `ω_mp ← ω_mp - s_res * (M_pinv @ np.array([float(x / s_res) for x in r_mp]))`. Require `min(ω_mp) > 0`; quantize to `ω_rat = [Fraction(int(mp.nint(w * 10**100)), 10**100) for w in ω_mp]` (`num > 0`) and serialize exact `(num_str, den_str)`.
5. **Step 5 (Joint Multi-Rattler Max-Margin LP Re-Placement, `B-P1`):** Freeze 100-digit core `(P_{V_stress}, D)`. For nonempty `R_stress`, run up to 3 rounds `b_iter ∈ [1e-5, 1e-7, 1e-9]`, rebuilding pairs (`dist ≤ 1 + 1e-3`, `dist ≥ D - 1e-2`), maximizing `μ ≤ 1.0` s.t. `‖Δp_r‖_∞ ≤ b_iter`, strut `‖p_r-p_q‖^2 + 2(p_r-p_q)·(Δp_r-Δp_q) ≥ 1 + μ`, cable `‖p_r-p_q‖^2 + 2(p_r-p_q)·(Δp_r-Δp_q) + 8 b_iter^2 ≤ D^2 - μ`. Post-check exact nonlinear margin `min(min_strut_d2 - 1, D^2 - max_cable_d2)` over all pairs involving `R_stress`: accept move **iff** post-check nonlinear margin strictly increases; stop once margin `> 1e-12` (log `rattler_lp_status`).
6. **Step 6 (`[V]` Exact `Q = 10^{85}` Certification, Unrounded `M_raw_int` Mod-`p` Rank & Outward Weyl/Farkas Enclosure, `V4-B4`):**
   - Quantize ALL `n` points at `Q = 10**85` via §2.1 → exact `(X_i, s, b)`, unified `P_norm = X_i / √s`, exact binary intervals `[c85_lo, c85_hi]`.
   - **Directed retention check (`V3-B2`):** Verify `max(c85_hi - c40_lo, c40_hi - c85_lo) ≤ Fraction(1, 10**7)` against the run's own `Q = 2^40` pre-Stage-2 exact interval `[c40_lo, c40_hi]` (else `step6_status = "failed_retention"`).
   - **Exact core near-activity check (`[V]`):** Verify in exact integer arithmetic:
     `max_{e ∈ E_stress_struts} (d2_int(e) - s) * 10**70 ≤ s` AND `max_{e ∈ E_stress_cables} (b - d2_int(e)) * 10**70 ≤ s` (else `step6_status = "failed_activity_res"`).
   - **Exact Unrounded Mod-`p` Rank (`B-B3`):** Build `M_raw_int` directly from exact Python big integers `X_i` (strut column `e=(p,q)`: `+(X_p - X_q)` at `p`, `-(X_p - X_q)` at `q`; cable column: opposite signs), reduce **every** entry modulo `p` in Python `int` **BEFORE** casting to `int64`, and run modular Gaussian elimination with fully reduced `(a * b) % p` over `[1000000007, 1000000009, 1000000021]`, stopping at the first prime achieving `rank_mod_p == 2|V_stress| - 3` (else `step6_status = "failed_modp_rank"`).
   - **Normative Outward Rectangular `certify_weyl_rank` (`B-B3`, `V4-B4`):**
     * Define exact `M_unit(P_norm) ∈ ℝ^{2|V_stress| × |E_stress|}` in `mp.iv` (`mp.dps = 120`): for each strut column `e=(p,q)`, entries `±iv.mpf(X_p - X_q) / iv.sqrt(iv.mpf(d2_int(p, q)))`; for each cable column, opposite signs (`r := 2|V_stress| - 3`).
     * Try `b_bits = 28` (`q = 2**28`, `LIMB_BITS = 15, L_UVM = 2, L_T = 5`); if `λ_lo ≤ 0` or `σ_low ≤ 0`, run fallback `b_bits = 42` (`q = 2**42`, `LIMB_BITS = 15, L_UVM = 3, L_T = 7`).
     * **Construction & scaling of `M_hat, U_hat, V_hat` (Explicit Python `int`, ZERO Float Boxing, `V4-B4`):**
       - `M_hat[i, j] = int(mp.nint(M_unit_mid[i, j] * q))` (exact Python `int`, scaled matrix `M_tilde := M_hat / q`).
       - Compute thin float64 SVD `U_f64, s_f64, Vt_f64 = np.linalg.svd(M_hat_f64 / float(q), full_matrices=False)`.
       - Convert `U_hat = [[int(x) for x in row] for row in np.rint(U_f64[:, :r] * q).astype(np.int64)]` and `V_hat = [[int(x) for x in row] for row in np.rint(Vt_f64[:r, :].T * q).astype(np.int64)]` (**strictly Python `int`**, never boxed floats via `.astype(object)`!; note `|U_hat|, |V_hat| ≤ 2^{42} ≪ 2^{63}` fits `np.int64` exactly before `.tolist()` / `int()`!).
     * **Runtime overflow guards & signed-magnitude big-int recombination:**
       - Assert `max(2*|V_stress|, |E_stress|) * (2**15 - 1)**2 < 2**52`, `max(|U_hat|,|V_hat|,|M_hat|) < 2**(L_UVM * 15)`.
       - Compute exact sparse `T_int = U_hat^T M_hat` (`r × |E_stress|`) directly in Python `int` (4 nonzeros per column of `M_hat`), and assert `max(|T_int|) < 2**(L_T * 15)`.
       - Split signed-magnitude matrices into `LIMB_BITS = 15` limbs propagating sign to every limb; compute exact limb-pair products via float64 BLAS (`exact` in binary64 since `< 2^52`) and accumulate **every** entry of `G_U = U_hat^T U_hat`, `G_V = V_hat^T V_hat`, `B_int = T_int V_hat`, and **every** Gershgorin row sum strictly in **Python arbitrary-precision `int`**!
     * **Normative Directed Outward Enclosures (`mp.iv.dps = 120` + Exact `Fraction`, ZERO Python Float Division, `V4-B4`):**
       Enclose EVERY integer/Fraction numerator and denominator in `iv.mpf(...)` **BEFORE** dividing!
       - `λ_lo_frac = Fraction(min_i (2 * B_int[i, i] - ∑_{j ≠ i} |B_int[i, j] + B_int[j, i]|), 2 * q**3)` (exact Python `Fraction` Gershgorin lower bound on `λ_min(sym(U_tilde^T M_tilde V_tilde))`).
       - `u_hi_frac`: upper binary endpoint (`_mpi_[1]`) of `iv.sqrt(iv.mpf(max_i (∑_j |G_U[i, j]|)) / iv.mpf(q**2))` (exact `Fraction ≥ ‖U_tilde‖_2`).
       - `v_hi_frac`: upper binary endpoint (`_mpi_[1]`) of `iv.sqrt(iv.mpf(max_i (∑_j |G_V[i, j]|)) / iv.mpf(q**2))` (exact `Fraction ≥ ‖V_tilde‖_2`).
       - `e_hi_frac`: upper binary endpoint (`_mpi_[1]`) of `iv.sqrt(∑_{i, j} (M_unit_iv[i, j] - iv.mpf(M_hat[i, j]) / iv.mpf(q))**2)` (exact `Fraction ≥ ‖M_unit(P_norm) - M_tilde‖_F`).
       - `σ_low_frac = max(Fraction(0), λ_lo_frac / (u_hi_frac * v_hi_frac) - e_hi_frac)` when `λ_lo_frac > 0` else `Fraction(0)` (exact Python `Fraction` arithmetic, guaranteed `≤ σ_r(M_unit(P_norm))`; require `σ_low_frac > 0`, else `step6_status = "failed_weyl"`).
   - **Exact Directed Farkas Margin (`B-N1`):** Enclose every rational weight via `ω_rat_iv[e] = iv.mpf(w.numerator) / iv.mpf(w.denominator)` before any arithmetic; compute upper binary endpoint `R_hi_frac` (`_mpi_[1]`) of `iv.sqrt(∑_k (∑_e M_unit_iv[k, e] * ω_rat_iv[e])**2)` in `mp.iv.dps = 120`, and exact Python `Fraction` margin `delta_cert_frac = min(ω_rat) - R_hi_frac / σ_low_frac`. Require `delta_cert_frac > 0` (else `step6_status = "failed_farkas"`).
   - Set `step6_status = "certified"` **iff** all Step-6 checks pass!
7. **Step 7 (`[V]` Exact `Fraction` Full-Segment `rho_indiv` on `R_stress`, `B-P2`, `V4-B2`, `V4-B3`):**
   - Executed independently when `step6_status == "certified"` (`step7_status ∈ {"ok", "skipped_empty_R", "failed_step7"}`, where `"skipped_empty_R"` is permitted **iff** `|R_stress| == 0`, strictly separate from `step6_status`!).
   - Active signed rays on `(X_i, s, b)`: struts `d2_int * 10**12 ≤ s * (10**6 + 1)**2` → `X_p - X_q`; cables `d2_int * 10**12 ≥ b * (10**6 - 1)**2` → `X_q - X_p`.
   - Candidate directions `u_rat ∈ ℤ^2 \ {0}` (`Q_dir = 2**30`): `0` rays → `[(1, 0)]`; `1` ray → `[quantized ray]`; `≥ 2` rays → deterministic angle sort `(atan2, idx)`, largest cyclic gap `[θ_a, θ_b]`:
     * `gap < π - 1e-12`: return `T_cert = Fraction(0)`, `rho_lo = Fraction(0)` (`"no_single_ray_gap"`, NOT immobility!).
     * `|gap - π| ≤ 1e-12`: candidate list = exact perpendicular integer vectors `[(-(X_{q_1,y}-X_{p,y}), X_{q_1,x}-X_{p,x}), ((X_{q_1,y}-X_{p,y}), -(X_{q_1,x}-X_{p,x}))]`.
     * `gap > π + 1e-12`: `[quantized(θ_a + gap/2 + π)]`.
   - **Exact Integer Radical Dyadic Floor (`S = 2**40`, per candidate `u_rat`, `A = ‖u_rat‖^2 > 0`):**
     For each `q ≠ p`, let `B_q = (X_p - X_q)·u_rat`, `C_q = ‖X_p - X_q‖^2` (all exact Python `int`):
     * **Strut limit (`f_q(t) = A t^2 + 2 B_q t + C_q ≥ s` on `[0, T]`):**
       - If `B_q ≥ 0`: `f_q` is strictly increasing on `[0, ∞)` and `C_q ≥ s` → **no strut limit** (`k_strut_q = None`).
       - If `B_q < 0`: discriminant `Δ_s = B_q^2 - A (C_q - s)`. If `Δ_s ≤ 0`, `f_q(t) ≥ s` for all `t` → **no strut limit** (`k_strut_q = None`). If `Δ_s > 0`, the **first violating root** is `t_- = (-B_q - √Δ_s) / A ≥ 0`: compute `r_ceil = isqrt(Δ_s * S**2 - 1) + 1` (exact `ceil(√(Δ_s) * S)`), giving exact conservative floor `k_strut_q = max(0, ((-B_q) * S - r_ceil) // A)`.
     * **Cable limit (`f_q(t) ≤ b` on `[0, T]`):**
       - Discriminant `Δ_c = B_q^2 + A (b - C_q) ≥ 0` (since `C_q ≤ b`); positive root is `t_+ = (-B_q + √Δ_c) / A ≥ 0`: compute `r_floor = isqrt(Δ_c * S**2)` (exact `floor(√(Δ_c) * S)`), giving exact conservative floor `k_cable_q = max(0, ((-B_q) * S + r_floor) // A)`.
     * Take `k_cert = min` over all non-`None` limits `k_strut_q, k_cable_q` (guaranteed finite since `k_cable_q` exists for all `n - 1` vertices!), `T_cert = Fraction(k_cert, S)`, and run a **mandatory exact `Fraction` full-segment verification** over all `q ≠ p`: `f_q(clamp(-B_q/A, 0, T_cert)) ≥ s` AND `f_q(0) ≤ b` AND `f_q(T_cert) ≤ b` (decrementing `k_cert` by 1 if boundary rounding ever tripped; asserting verification passes!).
     * Exact squared normalized displacement `rho_sq_frac = Fraction(k_cert**2 * A, S**2 * s)`. Across multiple candidates (e.g., `±e_perp`), rank strictly by **exact `rho_sq_frac`** (certified displacement, invariant to `‖u_rat‖`!). Extract exact directed binary endpoints `[rho_lo, rho_hi]` from `iv.sqrt(iv.mpf(rho_sq_frac.numerator) / iv.mpf(rho_sq_frac.denominator))._mpi_` (`V4-B3`!).
   - Report `n_outside_core = |R_stress|` and `n_certified_mobile = |{p ∈ R_stress : rho_lo(p) > 0}|` separately.

---

## 3. Exact Run Matrix, Seed Definitions & Required Run IDs (`V4-B1`, `V4-B2`, `V4-B4`)

### 3.1 Arm 24A-Cert (`5` Required Run IDs)
- `24A_cert_506_c22win` (diagnostic comparison to C23), plus primary set `T_24A = {506_freshwin, 697_c22win, 1261_uncon_win, 1483_d6_c22win}` (`24A_cert_{t}`).

### 3.2 Arm 24A-Buckle (`20` Required Run IDs: `4` targets in `T_24A` × `5` slots)
- Stress-weighted buckling candidate classifier (`[E]` heuristic): identical to `v3` §3.2 (`q_1 < q_2`, angle `≥ π - 1e-2`, `ω_arch ≥ 1e-4`, signed strut/cable open-side checks over all `E_act(1e-6)`, canonical tie-breaks).
- 5 required `run_id` slots per `t ∈ T_24A` (`r0 = 0.02`, `max_iter = 120`, L-BFGS-B `150` evals): `24A_bkl_{t}_ctrl_nokick` (always dispatched), `24A_bkl_{t}_top1_2e3`, `24A_bkl_{t}_top2_2e3`, `24A_bkl_{t}_all_1e3`, `24A_bkl_{t}_all_4e3` (intentional skips recorded as `"skipped_zero_open"` / `"skipped_lt2_open"`).
- **Planned Stage-2 Upgrade Set `U_24A` (formed strictly AFTER Arm 24A-Cert completes and BEFORE candidate upgrades run, `V4-B2`):**
  1. **Unconditionally** all `4` matched controls `24A_bkl_{t}_ctrl_nokick` (`t ∈ T_24A`), PLUS
  2. Every dispatched kicked run whose `Q = 2^40` interval satisfies `c40_hi ≥ c_base_85_lo(t) - 1e-4 - 2e-7` (widened by `2δ`!) OR `n_rat_stiemke_f64 == 0`.

### 3.3 Arm 24B (`n = 1483` Paired Optimizer-Restriction + Symmetry-Breaking Matrix = `16` Required Run IDs, `V4-B1`, `V4-B2`)
- **Exact Whole-Orbit Cold `$D_6$` Shell (`build_d6_origin_cut(n)`, `V4-B1`):**
  - Enumerate `$D_6$` integer orbits on $q = a^2 + ab + b^2$ (fundamental wedge rep $a \ge b \ge 0$, sorted within each $q$ by `(orbit_size_asc, rep)`).
  - Include all complete shells $q < q_{\text{cut}}$ whose cumulative count is $< n$, then fill outer shell $q = q_{\text{cut}}$ using the generic C22 whole-orbit rule (`rem = n - cum`: require `rem % 6 == 0`; take one `size-6` orbit first iff `rem % 12 == 6`, then pairs of `size-6`, then `size-12` orbits in canonical `(rep)` order).
  - **Exact Verified Counts (`[V]`):** For `n = 1483`, `1459` points lie strictly below **`q = 403`** and **`rem = 24 ≡ 0 (mod 12)`** lie on `q = 403` (both strictly interior 12-orbits `(19, 2)` and `(14, 9)`, NO size-6 orbit on `q = 403`; uncompressed `D^2 = 4 * 403 = 1612`, `D = 2√403`). For smoke fixture `n = 151`, `139` points lie below **`q = 39`** and `12` on `q = 39` (`(5, 2)`).
- **Deterministic Warm `$D_6$` Orbit Fit on `armB1_n1483_d6_winner`:** Exact same deterministic origin/radial-shell/6-orbit/angle/wedge-cluster rule as `v3` §3.3 (assert max reconstruction error `< 1e-7`, exact `1483` points, else `"d6_fit_failed"`).
- **Exact `16` Required Run IDs (`r0 = 0.08`, `max_iter = 150`, L-BFGS-B `150` evals):**
  - **Sub-Arm 24B-Paired (`12` runs = `6` shared `$D_6$`-symmetric starting arrays × `{d6_opt, uncon_opt}`):** Generate ONE normalized, deterministically ordered `1483 × 2` array per shared start (`4` warm generator kicks `sigma ∈ {0, 1e-5, 1e-3, 1e-2}` + `2` cold `build_d6_origin_cut(1483)` radial compressions `coeff ∈ {0.005, 0.008}, sigma = 0`), log the SHA-256 hash of the **actual initialized coordinate array presented to each optimizer** at BOTH dispatches (asserting bit-exact equality!), and report paired `d6_opt` vs `uncon_opt` deltas separately from pooled record comparisons!
    * `24B_pair_warm_{s0,1e5,1e3,1e2}_{d6,uncon}` (`8` runs), `24B_pair_cold_{005,008}_{d6,uncon}` (`4` runs).
  - **Sub-Arm 24B-SymBreak (`4` runs):** `24B_symbrk_warm_{1e5,1e3,1e2}`, `24B_symbrk_cold_005_1e3`.
- **Planned Stage-2 Upgrade Sets `U_24B_d6` & `U_24B_uncon` (defined BEFORE certification, `V4-B2`):**
  1. **`U_24B_d6`:** **ALL 7** `$D_6$`-optimizer candidates unconditionally (`armB1_n1483_d6_winner` from 24A-Cert + ALL 6 Arm 24B `d6_opt` runs — zero screening loss possible!).
  2. **`U_24B_uncon`:** Every Arm 24B `uncon_opt` / `symbrk` run satisfying the widened screen `c40_hi ≥ max_lo(S_uncon_40) - 1e-5 - 2e-7` (with `ε = 1e-5`, `δ = 1e-7`, ensuring zero missed `Q = 10^{85}` unconstrained winner or runner-up!).

### 3.4 Arm 24C (`n = 697` Positive Control + Cliffs `{1165, 1395, 1573}` = `32` Required Run IDs, `V4-B4`)
Exact 8 required `run_id`s per `n ∈ {697, 1165, 1395, 1573}` (`r0 = 0.08`, `max_iter = 150`, L-BFGS-B `150` evals). Normative lattice constants: $e_1 = (1, 0)$, $e_2 = (\frac{1}{2}, \frac{\sqrt{3}}{2})$, $R_0 = \sqrt{\frac{\sqrt{3}}{2\pi} n}$, $R_{\text{core}} = R_0 - \sqrt{3}$, soft-core objective $\Psi_{\text{soft}}(P) := \sum_{d_{ij} < 1.01} (1.01 - d_{ij})^2 + 10^{-3} \sum_i \|x_i\|^2$ (25 L-BFGS iterations), deterministic sort key `(round(r^2, 12), round(x, 12), round(y, 12))`, and `center_uv30` coordinate shift `c_shift = (u / 30) * e_1 + (v / 30) * e_2` from `baselines.grid228_verified[str(n)]`:
1. `24C_{n}_s0_a2disk_concentric_rings`: centered $A_2$ points with $\|x\| \le R_{\text{core}} - 0.52$ (capped at $n - 12$), remaining $m = n - |C_{\text{core}}|$ allocated by largest-remainder rounding proportional to $(r_1, r_2) = (R_{\text{core}} + 0.40,\, R_{\text{core}} + 1.28)$ (tie-break outer ring), angles $2\pi j / m_1$ ($\theta_0 = 0$) and $(2j + 1)\pi / m_2$, 25-step $\Psi_{\text{soft}}$ + `normal(0, 1e-3)` + normalize.
2. `24C_{n}_s1_hex_lenticular_arcs`: exact $A_2$ hexagon $H_M = \{a e_1 + b e_2 : \max(|a|, |b|, |a+b|) \le M\}$ with largest integer $M$ satisfying $1 + 3M(M+1) \le n - 6$ and $M \le \lfloor R_0 - 1 \rfloor$; outer-ring loop `k = 0..50` at $r_k = \frac{\sqrt{3}}{2}M + 0.90 + 0.866 k$, exact chord angle $\Delta\theta_k = 2 \arcsin(\min(0.99, 0.92 / (2 r_k)))$, $m_k = \max(1, \lfloor 2\pi / \Delta\theta_k \rfloor)$ evenly spaced angles ($\theta_0 = 0$), accept iff $\min_{y \in P} \|x - y\| \ge 0.92$ over ALL accepted points until $|P| = n$; 25-step $\Psi_{\text{soft}}$ + `normal(0, 1e-3)` + normalize.
3. `24C_{n}_s2_grid228_w0`, `24C_{n}_s3_grid228_w1`, `24C_{n}_s4_grid228_w2`: **center-based** nearest-`n` $A_2$ points shifted by `-c_shift` + `normal(0, 0.02)` + normalize.
4. `24C_{n}_s5_armchair_w0`, `24C_{n}_s6_armchair_w1`: center-based nearest-`n` $A_2$ points shifted by `-(0.5, 0.0)` + `normal(0, 0.015)` + normalize.
5. `24C_{n}_s7_radial_bow_w0`: center-based `grid228` cut recentered at centroid, radially compressed `r ← r * (1 - 0.006 * (r / R_max)^2)` + `normal(0, 0.015)` + normalize.
- Pre-dispatch assertions: `len == n`, finite, `d_min > 0`, `norm_mult ≤ 1.25`.
- Exact eligibility on final `Q = 2^40` `(X_i, s, b)`: `exact_valid == True`, `stop_reason ∈ {"r_conv_tol", "pred_tol"}`, exact integer final active-cable count `|{i < j : d2_int(i, j) * 10**14 ≥ b * (10**7 - 1)**2}| ≥ 2`. Winner: highest `c40_lo`, tie-break smallest `run_id`. Persist all 4 per-target winners.

### 3.5 Arm 24D (Exploratory Non-Gate Diagnostics)
Identical to `v3` §3.5: `24D-1` exact integer multi-scale `η`-spectrum including all convex-hull frontier vertices (`[V]` frontier/degree checks; `[E]` empirical `IsMinimiser` diagnostics), and `24D-2` fixed-hull interior re-packing in fixed baseline integer scale `s_0` (NO `√s_new` rescaling; exact integer `s_new ≥ s_0`, `b_new == b_0`, `det2 ≥ 0`; exact sorted squared-distance multisets in `s_0` scale `[V]` + Step-1 Stiemke-core signatures `[E]`).

---

## 4. Mutually Exclusive, Exhaustive Single-Witness Pre-Registered Decision Gates (`First Match Wins`, `V4-B2`)

All gates check complete required `run_id` coverage, check **every** planned upgrade ID for BOTH `step6_status == "certified"` AND valid Step-7 status (`step7_status == "ok"` when `|R_stress| ≥ 1`, `step7_status == "skipped_empty_R"` **iff** `|R_stress| == 0`) **BEFORE** forming maxima, evaluate joint performance + structure strictly on the **SAME `Q = 10^{85}` witness**, and route any `"UNRESOLVED_INTERVAL"` comparison directly to `UNRESOLVED`.

### Gate 24A (Arm 24A — `Q = 10^{85}` Labelled Near-Cores vs Unilateral Buckling, Single-Witness Bound)
Evaluated strictly over `T_24A = {506_freshwin, 697_c22win, 1261_uncon_win, 1483_d6_c22win}` using each target's Arm 24A-Cert `Q = 10^{85}` interval `[c_base_lo(t), c_base_hi(t)]` and matched `ctrl_nokick` `Q = 10^{85}` interval `[c_ctrl_lo(t), c_ctrl_hi(t)]`:
1. **`UNRESOLVED_Arm24A_MissingCertMobilityOrInterval [E]`:** Any required Arm 24A-Cert or Arm 24A-Buckle `run_id` is missing (not intentionally skipped), OR any dispatched run fails `exact_valid`, OR ANY run in `T_24A ∪ U_24A` fails `step6_status == "certified"` OR fails `step7_status ∈ {"ok", "skipped_empty_R"}`, OR any directed comparison below returns `"UNRESOLVED_INTERVAL"`.
2. **`SUPPORT_H24_4_BucklingImproves_FullLabelledNearCore [V/E-hp]`:** (1) fails, AND for some `t ∈ T_24A`, a kicked run in `U_24A` satisfies `c85_lo ≥ c_base_hi(t) + 1e-5` AND `c85_lo ≥ c_ctrl_hi(t) + 1e-5` AND `|R_stress| == 0` (`E^+(M_unit(P_norm)) = ∅ [V]`, `≤ 10^{-70}` residual `[V]`; algebraic rigidity conjectural `[E-hp]`, NOT zero mobility!).
3. **`PARTIAL_H24_4_BucklingImprovesDefect_VerifiedPorous [V/E]`:** (1)–(2) fail, AND for some `t ∈ T_24A`, a kicked run in `U_24A` satisfies `c85_lo ≥ c_base_hi(t) + 1e-5` AND `c85_lo ≥ c_ctrl_hi(t) + 1e-5` AND retains `|R_stress| ≥ 1` with `n_certified_mobile ≥ 1`.
4. **`SUPPORT_H24_1_and_H24_5_CertifiedPorousLabelledNearCores [V/E-hp]`:** (1)–(3) fail, AND:
   - On **all 4** `t ∈ T_24A`, Arm 24A-Cert satisfies exact rank `2|V_stress| - 3`, `delta_cert > 0` (`E^+(M_unit(P_norm)) = ∅ [V]`, `≤ 10^{-70}` residual `[V]`, algebraic rigidity `[E-hp]`), `|R_stress| ≥ 5`, and `max_{p ∈ R_stress} rho_lo(p) ≥ 1e-6` (`[V]` continuous mobility); AND
   - At least one `t ∈ T_24A` has `n_unilateral_open ≥ 1`, AND every kicked run in `U_24A` satisfies `c85_hi < c_base_lo(t) + 1e-5` AND retains `|R_stress| ≥ 5` with `n_certified_mobile ≥ 1`.
5. **`INCONCLUSIVE_Arm24A_MixedOrControlMatched [E]`:** Exact complement of (1)–(4) (logged with explicit per-target sub-reasons).

### Gate 24B (`n = 1483` Single-Witness `Q = 10^{85}` Record Comparison & `H24-3` Audit, `V4-B2`)
Evaluated strictly over the planned upgrade sets `U_24B_d6` (all 7 `$D_6$` candidates) and `U_24B_uncon` (`ε = Fraction(1, 10**5)`):
1. **`UNRESOLVED_Arm24B_MissingCertMobilityOrInterval [E]`:** Any of the 16 required Arm 24B `run_id`s is missing or fails `exact_valid`, OR `"d6_fit_failed"`, OR `U_24B_uncon` is empty, OR ANY planned run in `U_24B_d6 ∪ U_24B_uncon` fails `step6_status == "certified"` OR fails `step7_status ∈ {"ok", "skipped_empty_R"}`; OR (after forming `[d6_max_lo, d6_max_hi] = max_iv(U_24B_d6)` and `[unc_max_lo, unc_max_hi] = max_iv(U_24B_uncon)`) ANY `r ∈ U_24B_d6` straddles the near-best band (`c85_hi(r) ≥ d6_max_lo - ε` AND `c85_lo(r) < d6_max_hi - ε`), OR ANY `r ∈ U_24B_d6` straddles `unc_max - ε` (`c85_hi(r) ≥ unc_max_lo - ε` AND `c85_lo(r) < unc_max_hi - ε`), OR `unc_max` straddles `d6_max + ε` (`unc_max_hi ≥ d6_max_lo + ε` AND `unc_max_lo < d6_max_hi + ε`).
   *(When Branch 1 fails, `S_d6_near := {r ∈ U_24B_d6 : c85_lo(r) ≥ d6_max_hi - ε}` is an exact, non-straddling partition!)*
2. **`D6_SingleWitness_FullLabelledNearCore_Lead [V/E-hp]`:** (1) fails, AND there exists a **single witness** `r ∈ S_d6_near` satisfying `c85_lo(r) ≥ unc_max_hi - ε` AND `|R_stress(r)| == 0` (`E^+(M_unit(P_norm)) = ∅ [V]`, `≤ 10^{-70}` residual `[V]`; `$D_6$`-optimizer origin `[E]`, algebraic rigidity conjectural `[E-hp]`, NOT zero mobility!).
3. **`FALSIFY_D6_RecordSuperiority_Caveat6Closed [V]`:** (1)–(2) fail, AND `unc_max_lo ≥ d6_max_hi + ε` (`[V]` exact `Q = 10^{85}` unconstrained lower bound beats C22's `0.315810` `$D_6$`-optimizer record!).
4. **`POROUS_D6_RecordLeadOrTie_H24_3_Undermined [V/E]`:** (1)–(3) fail, AND `unc_max_hi < d6_max_lo + ε`, AND **explicitly** every `r ∈ S_d6_near` satisfies `|R_stress(r)| ≥ 1` AND `n_certified_mobile(r) ≥ 1` (`[V]` continuous mobility on every near-best `$D_6$`-optimizer witness; `[E]` inference against `H24-3` uniqueness).
5. **`INCONCLUSIVE_Arm24B_MixedCoverageOrUnverifiedMobility [E]`:** Exact complement of (1)–(4) (e.g., some `r ∈ S_d6_near` has `|R_stress| == 0` while failing `c85_lo(r) ≥ unc_max_hi - ε`, or has `|R_stress| ≥ 1` with `n_certified_mobile == 0`).

### Gate 24C (Arm 24C — `n = 697`-Calibrated Finite-Budget Cliff Test at `n = 1573`)
Evaluated strictly over eligible runs (`exact_valid == True`, `stop_reason ∈ {"r_conv_tol", "pred_tol"}`, exact integer final active-cable count `≥ 2`, all 32 required `run_id`s present; ineligible fallback maxima logged descriptively ONLY):
1. **`UNRESOLVED_Arm24C_MissingControlTestOrInterval [E]`:** Any required Arm 24C `run_id` is missing, OR zero eligible runs at `n = 697`, OR zero eligible runs at `n = 1573`, OR `max_iv(elig_697)` straddles `Fraction(295, 1000)`, OR `max_iv(elig_1573)` straddles `Fraction(230, 1000)` or `Fraction(250, 1000)`.
2. **`INCONCLUSIVE_Control697Failed [E]`:** (1) fails, AND `c697_hi < Fraction(295, 1000)`.
3. **`ATTAINED_1573_Above_025_Supports_H24_4 [V/E]`:** (1)–(2) fail (`c697_lo ≥ Fraction(295, 1000)`), AND `c1573_lo ≥ Fraction(250, 1000)` (`[V]` exact `Q = 2^40` lower bound `≥ 0.250`; `[E]` attribution to cold-cap trapping).
4. **`PERSISTENT_1573_Below_023_ConsistentWith_H24_6 [E]`:** (1)–(3) fail (`c697_lo ≥ Fraction(295, 1000)`), AND `c1573_hi < Fraction(230, 1000)` (`[E]` finite-budget search only — NO upper bound on true $c_{1573}$!).
5. **`INTERMEDIATE_1573_023_to_025 [V/E]`:** Exact complement of (1)–(4) (`c697_lo ≥ Fraction(295, 1000)`, `c1573_lo ≥ Fraction(230, 1000)`, `c1573_hi < Fraction(250, 1000)`).
