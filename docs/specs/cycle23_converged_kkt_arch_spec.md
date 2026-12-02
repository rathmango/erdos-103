# Cycle 23 Track 2 Pre-Registered Specification (`cycle23-converged-kkt-arch-v2`)

- **Spec ID:** `cycle23-converged-kkt-arch-v2`
- **Status:** Spec v2 addressing 100% of Opus `xhigh` Phase 1 audit blockers (`B-B1`–`B-B3`), pins (`B-P1`–`B-P9`), and optional nits (`B-N1`–`B-N6`); to be co-sealed in git with `experiments/audit_c23_converged_kkt_arch.py` prior to any sealed execution (`assay I4.a`).
- **Primary Script:** `experiments/audit_c23_converged_kkt_arch.py`
- **Result Outputs (post-seal only):**
  - `experiments/results/cycle23_converged_kkt_arch.json`
  - `experiments/results/cycle23_converged_kkt_arch_coords.json.gz`

---

## 0. Hard Pre-Seal, Allowlist, & Determinism Rules (`assay I4.a`, `I5.c`, `I9.d`)

1. **Strict Pre-Seal Execution Ban:** Prior to the git co-seal commit containing both this finalized spec (`v2`) and `experiments/audit_c23_converged_kkt_arch.py`, **ZERO** runs may execute on any target integer in `{217, 506, 697, 1165, 1261, 1395, 1483, 1573}`. Pre-seal validation is strictly restricted to `--smoke-test`, which runs ONLY on exposed `C15 n = 127 a2_disk_0` and synthetic non-target `n = 151` (plus optional synthetic non-target timing probe `n = 1501` if `--timing-probe` is passed; writing **zero** files).
2. **Strict File & Key Allowlist (`open_tracked`):**
   - Self-contained script: **NO imports** from any `audit_c19_*.py` file; every file open routes through `open_tracked(path)` asserting `"cycle19" not in resolved.name.lower()` and membership in the active allowlist.
   - **Sealed allowlist:**
     1. `experiments/results/cycle20_u8_highprec_coords.json.gz`: allowed top-level keys `{"C15_n217_a2_reul3_1", "C16_n697_a2_disk_02"}`.
     2. `experiments/results/cycle22_vacancy_d6_cliff_coords.json.gz`: allowed nested key paths `certificates["armB2_calib_n506_winner"]` and `certificates["armB2_calib_n697_winner"]`.
     3. `experiments/results/cycle22_vacancy_d6_cliff.json`: read-only reference for `c_grid228` reproduction assertions and `n = 506` `seed_idx = 1` reproduction verification (`arm_b1.target_summaries`, `arm_b2.calibration_summaries`, `arm_b2.calibration_runs`, `arm_b2.cliff_summaries`).
   - **`n = 506` `seed_idx = 1` Regeneration & Match Rule (`B-B1`, `N-a`):** Because `cycle22_vacancy_d6_cliff_coords.json.gz` persists only per-target winners, Arm 2A run `arm2a_n506_s1` regenerates Cycle 22's `n = 506, seed_idx = 1` configuration deterministically from scratch using verbatim Cycle 22 `grid228_best(506) + rng.normal(0.0, 0.02, (506, 2))` with `rng = np.random.default_rng(22701)`, followed by verbatim Cycle 22 `run_sltp_unconstrained` (`r0 = 0.08`, `band = 0.08`, `35` iterations) + `60`-eval L-BFGS-B.
     - **Reproduction check:** Compute `n_rat_1e7_repro_c22` using Cycle 22's verbatim `run_stage1_v4` (and log the Cycle 23 exact integer count alongside); assert/record `s1_repro_match := (abs(c_repro - 0.315362564253094753117083493542) <= 1e-9 and n_rat_1e7_repro_c22 == 10)`.
     - **Defined mismatch handling:** If `s1_repro_match == False` (e.g., degenerate LP pivot drift across builds), do NOT abort; continue Arm 2A optimization from the reproduced point using `c_seed = c_repro`, log `s1_repro_match = False` with exact `c_repro` and `n_rat_1e7_repro_c22`, and tag `arm2a_n506_s1` as `"C22-seed-1-like [E]"` instead of `"exact C22 seed-1 reproduction"`.
   - **Smoke-test allowlist:** `{"cycle15_sltp_pilot.json"}` (key `127:a2_disk_0` only).
   - **Holdout ban:** `N_CONFIRM = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` is asserted forbidden at every target/key entry point; `confirm_peeks = 1` is preserved and logged in `meta`.
3. **Determinism:** Pin `OMP_NUM_THREADS=1`, `OPENBLAS_NUM_THREADS=1`, `MKL_NUM_THREADS=1`, `VECLIB_MAXIMUM_THREADS=1`, `NUMEXPR_NUM_THREADS=1` before importing `numpy`/`scipy`; pin HiGHS `threads = 1`, `simplex_iteration_limit = 50000`, `ipm_iteration_limit = 500` (zero wall-clock `time_limit` truncation on gate-feeding LPs).

---

## 1. Scientific Questions & Competing Hypotheses

1. **Arm 2A (`H1` Porous-Arch Rattlers vs `H5` 35-Iter Unconverged SLTP Artifact):**
   Do Cycle 22's unconverged calibration record winners at `n = 506` (`c = 0.316918432796628761...`, 21 rattlers) and `n = 697` (`c = 0.302871454675194008...`, 13 rattlers) collapse to `0` rattlers once driven to full KKT convergence + 100-digit Gauss-Newton polish (`H5`), or do they certify exact first-order rigid cores `S_1` (`E+(S_1) = ∅`) while retaining `≥ 5` positive-clearance continuous-pocket cavity rattlers where rattler-hosting accounts for the bulk of `c_n` (`c_bare_core < 0.12`, `H1`)?
2. **Arm 2B (`H1` vs `H4`/`H6` — Seed-Topology & Jam-Preserving `cage_collapse_clamp` Anti-Rattler Steelman on `{217, 506, 697}`):**
   When matched fresh seeds (`armchair_shifted_a2`, `grid228_best`, `radial_bow_0995_1e-5`) are converged (`250` damped SLTP + `150` L-BFGS-B) and then subjected to deterministic **jam-preserving `cage_collapse_clamp`**, can any `zero_rattler_robust` configuration match `c_best_all(n)` within `1e-4` (`H4`/`H6`), or does forcing `zero_rattler_robust` incur a measured diameter-defect penalty `≥ 0.02` at every target (`H1`) — with an explicit non-vacuous `INCONCLUSIVE_Arm2B_ClampIneffective` outcome if clamping fails to jam any target? Also co-logs interior-vs-extreme rattler fractions across seed topologies (`H6`).
3. **Arm 2C (Cycle 22 Caveats `C2` & `C3` Closure on `{1165, 1261, 1395, 1483, 1573}`):**
   - **Sub-arm 2C-B1 (`C2`):** Once BOTH `$D_6$`-equivariant AND unconstrained modes start from the **identical** quadratic radial bowing family (`0.5%` and `0.8%` quadratic bowing on the exact `$D_6$` origin shell, plus isotropic symmetry-breaking kicks `σ ∈ {1e-5, 1e-3}` for unconstrained vs `0` for `$D_6$`) for `120` damped SLTP + `150` L-BFGS-B on peaks `1261, 1483` (and cliff control `1165`), does matched-seed unconstrained symmetry breaking tie/beat `$D_6$` on both peaks, or does a `zero_rattler_robust` `$D_6$` peak superiority survive?
   - **Sub-arm 2C-B2 (`C3`):** Under `120` damped SLTP + `150` L-BFGS-B on the deep all-shift cliffs `n = 1395` and `n = 1573`, do both reach KKT convergence (`stop_reason ∈ {"r_conv_tol", "pred_tol"}` with `n_active_cables_1e7 >= 2`) and lift `min(c_best(1395), c_best(1573))` above `0.23`? (Note: Cycle 22's `1573` best `0.20214` came from `armchair_shifted_a2`, whereas `1395`'s Cycle 22 best `0.25316` came from unperturbed `grid228_best`, which Cycle 23 does not rerun; Cycle 23 logs exact `[V]` lower-bound records separately regardless of stop reason.)

---

## 2. Exact Oracles & Anatomy Diagnostics

### 2.1 Universal All-Pairs Dyadic-Integer Oracle (`Q = 2^40`)
- Identical overflow-free 3-limb base-`2^20` `uint64` split from Cycle 22 (zero `int64` squared distances; runtime `max(|dx|, |dy|) < 2^52` assertion; exact Python big-int final `min_d2_int, max_d2_int` + mandatory `200`-pair exact `Fraction` cross-check; 60-digit `mpmath` `D_ratio` and `c_exact_str`).
- Every run (`39/39`) certifies `(P_int, Q = 2^40, min_d2_int, max_d2_int)`. Certificates are persisted in `cycle23_converged_kkt_arch_coords.json.gz` for all Arm 2A runs (both `Q = 2^40` and `Q = 10^85` when converged), all Arm 2B clamped & best-per-target runs, and all Arm 2C winners (`D_6` and unconstrained).

### 2.2 High-Precision Gauss-Newton & Exact `Q = 10^85` Stage-2 Certificate (Arm 2A, `B-P3`)
- Gates in Arm 2A evaluate on the `Q = 2^40` exact certificate of the final converged float64 configuration; the `Q = 10^85` certificate is reported alongside as an exact `[V]` refinement.
- On each Arm 2A converged float64 candidate (`S_1` extracted via exact integer Stage-1 at `1e-7`):
  1. **Active-set stability check:** Compare core active edge sets (`core_struts`, `core_cables`) at `1e-8`, `1e-7`, and `1e-6`. Set `active_set_stable := (E_core(1e-8) == E_core(1e-7) == E_core(1e-6))`. If `active_set_stable == False`, log `active_set_unstable = True` and proceed on `E_core(1e-7)` (tagging the HP polish `[E]` rather than canonical `[V]` active set).
  2. **100-digit Gauss-Newton on unknowns `(P_core, D)` (`dps = 100`, `≤ 25` outer steps):**
     Using float64 SVD minimum-norm pseudo-inverse `J_pinv` of the `(2|S_1| + 1)`-unknown residual map `f(P_core, D) = [‖p_i - p_j‖^2 - 1 (core struts); ‖p_i - p_j‖^2 - D^2 (core cables)]` (exact gauge handled by min-norm step), iteratively polish `(P_core, D)` in 100-digit `mpmath` until `max_act_res < 1e-50`.
  3. **Rattler re-placement before all-pairs check:** Keep rattlers fixed initially; if any rattler `p ∈ R` violates `min_d < 1` or `max_d > D` solely due to the `~1e-8` core shift from GN polish, shift `p` by `min(1e-6, 0.5 * rho_indiv_f64(p))` along its exact escape direction `W_p` (and log `n_rattlers_nudged`).
  4. **Exact `Q = 10^85` all-pairs ratio & Weyl/Farkas certification:**
     If `max_act_res < 1e-50` and zero inactive pair violates `d < 1 - 1e-45` or `d > D + 1e-45` (`hp_converged = True`), quantize to `Q = 10^85` integers `(xs_1e85, ys_1e85)`, run full exact Python big-int all-pairs computation of `(min_d2_int, max_d2_int)` certifying the **exact ratio** `D_ratio_1e85 = sqrt(max_d2_int / min_d2_int)` (without requiring `min_d2_int >= Q^2`), and run Cycle 21's exact limb-split `mpmath.iv` Weyl/Gershgorin singular-value lower bound `sigma_low` (reused verbatim from `audit_c21_u8_697_exact_stage2.py`) + 120-digit Farkas/Stiemke self-stress `omega` on `S_1`. Certify `E+(S_1) = ∅ [V]` whenever `rank == 2|S_1| - 3`, `min_omega > 0`, and `delta_cert = min_omega - R_hi / sigma_low > 0`.
  5. **Transparent fallback:** If `hp_converged == False` or `delta_cert <= 0`, run float64 Stage-2 on `S_1` (SVD spectral gap at rank `2|S_1| - 3` + HiGHS `highs-ds` & `highs-ipm` `E+` LP at `box = 1.0`) and log the exact failure/fallback reason.

### 2.3 Exact Integer Half-Plane Stage-1 Peeling (`B-P2`, `Caveat C5` Closure)
- Replaces both float LP peeling and `atan2` tie-breaks with **pure exact integer half-plane geometry** on `P_int` (`Q = 2^40`, and `Q = 10^85` when converged):
  - At tolerance `tol`, active struts (`d_norm ≤ 1 + tol`) emit integer blocking rays `b = P_int[p] - P_int[q] ∈ ℤ² \ {(0,0)}` and active cables (`d_norm ≥ D_ratio - tol`) emit integer blocking rays `b = P_int[q] - P_int[p] ∈ ℤ² \ {(0,0)}`.
  - **Closed-half-plane peel criterion (`gap ≥ π`, `N-d`):** First sort vertex `p`'s nonzero integer blocking rays cyclically using exact integer half-plane partitioning (`(y > 0) ∨ (y == 0 ∧ x > 0)` first, then exact integer cross-product comparator `det2(b_i, b_j) = b_i.x * b_j.y - b_i.y * b_j.x > 0`) and deduplicate positive-collinear rays (`det2 == 0 ∧ dot > 0`). Vertex `p` is **peeled** iff:
    1. After deduplication, it has `0` or `1` blocking rays, OR
    2. At least one consecutive cyclic pair `(b_j, b_{j+1})` among the deduplicated rays satisfies **`det2(b_j, b_{j+1}) < 0 ∨ (det2(b_j, b_{j+1}) == 0 ∧ dot(b_j, b_{j+1}) < 0)`** (exact `gap ≥ π`, correctly treating exact antipodal `k = 2` struts/cables as second-order rattlers!).
  - **Iterative cascade to fixpoint:** Peeling iterates in rounds removing all peeled vertices and recomputing blocking rays against the remaining active core `S` until no vertex in `S` peels (`S_1` fixpoint).
  - **Conservative `near_pi_ambiguous` accounting (`B-P2`, `R3`):** On the fixpoint core `S_1`, compute float64 `max_gap` for every surviving vertex; flag any vertex with `|max_gap - π| < 1e-6` as `near_pi_ambiguous` (count `n_near_pi_ambig`).
    - In **every zero-rattler claim** (`zero_rattler_robust`, `SUPPORT_H5`, `FALSIFY_H1`, `SUPPORT_D6`), `near_pi_ambiguous` vertices are counted **conservatively as rattlers**:
      `n_rat_upper(tol) := n_peeled(tol) + n_near_pi_ambig(tol)`, and `zero_rattler_robust := (n_rat_upper(1e-8) == 0 and n_rat_upper(1e-7) == 0 and n_rat_upper(1e-6) == 0)`.
    - In **rattler-presence claims** (`n_rat_strict_1e7 >= 5` in `SUPPORT_H1`, `R3`), compute `n_rat_strict(tol)` via a **second strict cascade** that NEVER peels a near-`π` vertex: it peels a vertex iff it has `0` or `1` deduplicated blocking rays OR satisfies exact `gap ≥ π` with float64 `|max_gap - π| ≥ 1e-6`. This prevents downstream vertices peeled solely because a near-`π` vertex was removed from inflating `n_rat_strict`.
  - Evaluated at all three tolerances `MULTI_TOLS = (1e-8, 1e-7, 1e-6)` on every `Q = 2^40` run (and also at `1e-50` on `Q = 10^85` converged Arm 2A runs).

### 2.4 Exact Continuous-Segment Rattler Pocket Certificate `rho_indiv` & Porous-Arch Anatomy (`B-B2`)
- **Bare Core Defect:** `c_bare_core := sqrt((2*sqrt(3)/pi) * |S_1|) - D_ratio` (60-digit `mpmath`), and `rattler_defect_share := (c_exact - c_bare_core) / c_exact` (note: when `|R|` is large, `c_bare_core` can be negative so `rattler_defect_share > 1.0`, meaning the bare core alone has smaller Thue bound than `D_ratio`).
- **Exact Continuous-Segment Individual Pocket Certificate `rho_indiv(p)` (`[V]`, `B-B2`):**
  For each peeled Stage-1 rattler `p ∈ R = A \ S_1` on `P_int` (`Q = 2^40`), using its blocking rays against `A \ {p}` at `1e-7`:
  1. **Exact integer escape direction `W ∈ ℤ² \ {(0, 0)}` (`R1`, `N-d`):**
     Deduplicate positive-collinear blocking rays first:
     - If `0` deduplicated blocking rays: `W = (1, 0)`.
     - If `1` deduplicated blocking ray `b`: `W = b`.
     - If `≥ 2` deduplicated blocking rays: compute the sorted ray angles `θ_0 < ... < θ_{m-1}` in `(-π, π]` and their unwrapped cyclic gaps `gap_j = θ_{j+1} - θ_j` (with `gap_{m-1} = (θ_0 + 2π) - θ_{m-1}`). Let `j* = argmax_j gap_j`, `θ_a = θ_{j*}`, and unwrapped `θ_b := θ_a + gap_{j*}`. Set **`θ_esc = θ_a + gap_{j*} / 2 + π`** (midpoint of the complementary arc of width `2π - gap_{j*}` containing all rays; note that for a cascade rattler whose rays against `A \ {p}` have `gap_{j*} < π`, this safely produces `T_cert = 0`, `rho_indiv = 0.0`). Quantize `W = (round(10^6 * cos(θ_esc)), round(10^6 * sin(θ_esc)))` (fallback `(1, 0)` if `W == (0, 0)`). When `gap_{j*} ≥ π`, assert the exact integer condition `min_b ⟨W, b⟩ ≥ 0` (if violated due to rounding near `gap = π`, log the violation and fall back to `W = (1, 0)`).
  2. **Closed-form maximum continuous segment `T_raw` along `p(t) = P_int[p] + t * W` (`t ≥ 0`):**
     For every `q ≠ p`, let `u = P_int[p] - P_int[q]`, `A_W = W·W > 0`, `B_q = u·W`, `C_q = u·u`:
     - Strut bound `A_W t^2 + 2 B_q t + (C_q - min_d2_int) ≥ 0`: if `B_q ≥ 0` or `Δ_q = B_q^2 - A_W (C_q - min_d2_int) ≤ 0`, then `t_strut(q) = +∞`; else `t_strut(q) = (-B_q - √Δ_q) / A_W ≥ 0`.
     - Cable bound `A_W t^2 + 2 B_q t + (C_q - max_d2_int) ≤ 0`: `t_cable(q) = (-B_q + √(B_q^2 + A_W (max_d2_int - C_q))) / A_W ≥ 0`.
     - Set `T_raw = min(0.5 * Q / ‖W‖, min_{q ≠ p} t_strut(q), min_{q ≠ p} t_cable(q))`, and take conservative rational `T_cert = Fraction(max(0, floor(0.999999 * T_raw * 10^9)), 10^9)`.
  3. **Exact `Fraction` full-segment verification over ALL `t ∈ [0, T_cert]` (NO bisection):**
     If `T_cert > 0`, verify in exact Python `Fraction` arithmetic for **every** `q ≠ p`:
     - Cable endpoints: `C_q ≤ max_d2_int` AND `A_W * T_cert^2 + 2 * B_q * T_cert + C_q ≤ max_d2_int` (by convexity, certifies `∀ t ∈ [0, T_cert]`);
     - Strut segment minimum: `t* = min(max(Fraction(0), Fraction(-B_q, A_W)), T_cert)` satisfies `A_W * t*^2 + 2 * B_q * t* + C_q ≥ min_d2_int` (certifies `∀ t ∈ [0, T_cert]`).
     Only when all `n - 1` pairs pass exact `Fraction` certification is `segment_certified = True` and `rho_indiv(p) = float(T_cert) * math.hypot(W[0], W[1]) / Q` reported as `[V]` (if the first check fails due to rounding at `T_raw`, retry `T_cert /= 2` up to `8` times before reporting `0.0`, `N-d`).
- **Exact Integer Hull Partition & Micro-Gap-Immune `|A \ A_{6, η}|`:**
  - Exact Python big-int Andrew monotone chain partitioning rattlers into `(strict_extreme, frontier_non_extreme, strict_interior)`.
  - $K_3$-domain decomposition (edge-sharing components of unit triangles at `1e-7`) + micro-gap-immune `|A \ nearDegSix(A, η)|` at `η = 1e-5` (linking directly to Cycle 23 Lean Track 1C).

---

## 3. Exact Run Matrix (`39` Deterministic Runs Total)

### 3.1 Optimization Engine (`cKDTree` + Provably Safe Outer-Shell SLTP + Monotonic L-BFGS-B Polish, `B-P1`)
- Inside each SLTP iteration (current radius `r ≤ 0.08`, centroid `μ = P.mean(axis=0)`, `R_max = max_j ‖P_j - μ‖`):
  - **Strut candidate superset:** `scipy.spatial.cKDTree(P).query_pairs(1.0 + max(0.08, 4.0 * r))` — exact superset of all pairs within `1 + max(0.08, 4r)`.
  - **Provably safe cable candidate superset (`B-P1`):** filter outer indices `{i : ‖P_i - μ‖ ≥ D - R_max - max(0.25, 4.0 * r)}` (one `O(n)` pass; by the triangle inequality `‖P_i - P_j‖ ≤ ‖P_i - μ‖ + R_max`, EVERY pair with `‖P_i - P_j‖ ≥ D - max(0.25, 4r)` has BOTH endpoints in this set — exact superset with zero misses even for non-centered Reuleaux shapes!).
  - Exact all-pairs `D_ratio` evaluated via chunked vectorized computation on every step acceptance.
- Damped trust-region SLTP (`R2`): initial `r0 = 0.06`, `r_min = 1e-11`, `pred_tol = 1e-14`, `r_conv_tol = 1e-10`; HiGHS deterministic `threads = 1`, `simplex_iteration_limit = 50000`, `ipm_iteration_limit = 500`.
  - **Pinned `stop_reason` vocabulary (`R2`):**
    * `"r_conv_tol"` iff `r < 1e-10` at the loop head AND the last radius reduction came from a rejected or unproductive step (NOT an LP failure);
    * `"pred_tol"` iff the LP predicted decrease is `≤ 1e-14` at `r ≤ 1e-9`;
    * `"lp_fail_collapse"` iff `r < 1e-10` was reached via LP failure (`r *= 0.5` after HiGHS failure) — explicitly **NOT** a converged state;
    * `"max_iter"` otherwise.
    * Verbatim Cycle 22 strings (`"r_below_r_min"`, `"pred_zero_converged"`) appear strictly inside the Cycle 22 `seed_idx = 1` reproduction helper and never in the Cycle 23 engine.

### 3.2 Exact Seed Generators & Reproduction Assertions (`B-P6`)
- **`armchair_shifted_a2(n, rng)`:** Verbatim copy of Cycle 22 `make_shifted_a2_control(n, 0, rng)` (`A_2` sites `a + 0.5*b - 0.5`, `(√3/2)*b`, `r_lim = int(R_n + 6)`, `np.lexsort((y, x, r2))[:n]`, additive `rng.normal(0.0, 1e-3, (n, 2))`, followed by `normalize_unit_sep`), using the Cycle 23 RNG seed specified per arm (replacing Cycle 22's RNG).
- **`grid228_best(n)` (`N-b`):** Verbatim copy of Cycle 22 `grid228_best` (`grid228_centers_uv()` 228-point rational shift grid with exact tie-breaking). Before any sealed run executes, assert exact reproduction (`|c - c_c22| <= 1e-12`, using the identical Cycle 22 float `D_ratio` computation path that produced the persisted JSON values) against persisted Cycle 22 `c_grid228` values:
  - `506: 0.10490405193672434`, `697: 0.10032445153529242`, `1165: 0.16214014117636258`, `1261: 0.24823965945925047`, `1395: 0.09199494045904472`, `1483: 0.28839963995022416`, `1573: 0.06585142514387014`.
- **`radial_bow(P_base, coeff, sigma, rng)`:** Given `P_base`, compute centroid `μ = P_base.mean(axis=0)` and `r_max = max_i ‖P_base[i] - μ‖`; apply quadratic bowing `P_i <- μ + (P_base[i] - μ) * (1.0 - coeff * (‖P_base[i] - μ‖ / max(r_max, 1e-9))^2)`, call `normalize_unit_sep`, and if `sigma > 0`, add `rng.normal(0.0, sigma, P.shape)` and call `normalize_unit_sep`.
- **`d6_radial_bow(n, coeff)`:** Exact `$D_6$` origin shell `build_d6_lift_parameterization(orbits)` (verbatim from Cycle 22), applying quadratic bowing `scale = 1.0 - coeff * (rad / max(r_max, 1e-9))^2` to every `axis0`, `axis30`, and `(gen_x, gen_y)` orbit parameter (`coeff = 0.005` for `d6_rad_0995`, `coeff = 0.008` for `d6_rad_0992`). The matched unconstrained Arm 2C-B1 seeds start from the EXACT lifted coordinates `L @ theta` of `d6_rad_0995` and `d6_rad_0992` plus `rng.normal(0.0, sigma, (n, 2))` followed by `normalize_unit_sep`!

### 3.3 Arm 2A (`3` Runs: Full KKT + 100-Digit Polish on `506` & `697`)
1. `arm2a_n506_c22win` (`n = 506`): initialized from `certificates["armB2_calib_n506_winner"]` (`c_ref(506) = 0.316918432796628761690255748486`, 21 rattlers).
2. `arm2a_n506_s1` (`n = 506`): initialized from deterministic reproduction of Cycle 22 `n = 506, seed_idx = 1` (RNG `22701`, 35 SLTP + 60 L-BFGS-B, with §0.2 match assertion & fallback tag).
3. `arm2a_n697_c22win` (`n = 697`): initialized from `certificates["armB2_calib_n697_winner"]` (`c_ref(697) = 0.302871454675194008632785093515`, 13 rattlers).
- **Budget per run:** `350` damped SLTP + `300`-eval L-BFGS-B polish + `100`-digit Gauss-Newton (`≤ 25` outer steps) + exact `Q = 10^85` & `Q = 2^40` all-pairs + Weyl/Farkas Stage-2 + exact integer Stage-1 + exact `Fraction` `rho_indiv`.

### 3.4 Arm 2B (`14` Runs: Seed-Topology & Jam-Preserving `cage_collapse_clamp` on `{217, 506, 697}`)
- **9 Matched Fresh Converged Runs (`3` targets × `3` seeds, each `250` damped SLTP + `150`-eval L-BFGS-B):**
  - `s0_armchair`: `armchair_shifted_a2(n, rng)` with RNG `23200 + n`.
  - `s1_grid228`: `grid228_best(n) + rng.normal(0.0, 1e-4, (n, 2))` (then `normalize_unit_sep`), RNG `23300 + n`.
  - `s2_radial_bow`: `radial_bow(grid228_best(n), coeff=0.005, sigma=1e-5, rng)` with RNG `23400 + n`.
- **5 Deterministic Jam-Preserving `cage_collapse_clamp` Runs (`B-B3`):**
  Applied to the 3 Arm 2B fresh winners of `{217, 506, 697}` PLUS archived `C15_n217_a2_reul3_1` (`217 c0`) and `C16_n697_a2_disk_02` (`697 c2`):
  - Identify Stage-1 rattlers `R_0` at `1e-7`, including any `near_pi_ambiguous` survivors (`N-e`) so the clamp acts on them rather than leaving them ambiguous. If `n_rat_upper(1e-7) == 0`, return unchanged with `clamp_effective = True`.
  - **Phase 1 (`100` jam-pulling trust-region LP steps, initial `r_clamp = 0.03`, `r_min = 1e-9`):**
    Partition `R_0` on the exact integer hull of `P_0`:
    * `strict_extreme` rattler `p`: `N_pull(p)` = 2 nearest vertices in `S_1` (tie-break by vertex index), `N_anti(p)` = `{argmax_{q ∈ S_1} dist(p, q)}` (tie-break by vertex index).
    * `frontier_non_extreme` or `strict_interior` rattler `p`: `N_pull(p)` = 3 nearest vertices in `S_1` (tie-break by vertex index), `N_anti(p) = ∅`.
    * **LP in squared-distance units (`ΔP`, `ΔD2`):**
      Subject to `‖ΔP_i‖_∞ ≤ r_clamp`, `d_ij^2 + 2(P_i - P_j)·(ΔP_i - ΔP_j) ≥ 1` (strut superset), and `d_ij^2 + 2(P_i - P_j)·(ΔP_i - ΔP_j) ≤ D^2 + ΔD2` (cable superset), minimize:
      `ΔD2 + λ_clamp * ∑_{p ∈ R_0} ( ∑_{q ∈ N_pull(p)} 2(P_p - P_q)·(ΔP_p - ΔP_q) - ∑_{q ∈ N_anti(p)} 2(P_p - P_q)·(ΔP_p - ΔP_q) )`,
      where `λ_clamp = 5.0 * D / max(1, |R_0|)`.
    * **Exact step acceptance:** Normalize candidate `P_try = normalize_unit_sep(P + ΔP)` using exact all-pairs min-sep, and accept iff the exact composite potential
      `J(P) = D_ratio(P)^2 + λ_clamp * ∑_{p ∈ R_0} ( ∑_{q ∈ N_pull(p)} max(0, d(p,q)^2 - 1) + ∑_{q ∈ N_anti(p)} max(0, D_ratio(P)^2 - d(p,q)^2) )`
      strictly decreases (`J(P_try) < J(P) - 1e-12`); grow `r_clamp = min(0.06, 1.2 * r_clamp)` on accept, shrink `r_clamp *= 0.5` on reject.
    * Certify Phase-1 output `P_p1` through the exact `Q = 2^40` oracle + exact integer Stage-1 peeling; log `n_rat_1e7_phase1`, `zero_rattler_robust_phase1`, `c_phase1`, and `clamp_effective := zero_rattler_robust_phase1`.
  - **Phase 2 (`150` jam-preserving damped SLTP + `150`-eval jam-preserving L-BFGS-B polish, `N-c`):**
    Lock every active strut/cable incident to `R_0` at `tol = 1e-6` in `P_p1` (`E_lock_struts`, `E_lock_cables`) as equality-pinned linearized constraints (`d_lin^2 == 1` / `d_lin^2 == D^2 + ΔD2`, relaxed to `±1e-9` slack for LP feasibility) during Phase 2 SLTP (an infeasible locked LP counts as an LP-failure rejection `r <- r / 2`, terminating as `"lp_fail_collapse"` per `R2` so final selection cleanly retains `P_p1`), and add quadratic preservation penalty `1e4 * ∑_{lock} res^2` during L-BFGS-B. Certify `P_p2` via the exact `Q = 2^40` oracle + exact integer Stage-1 peeling.
  - **Final clamped selection (never undo a jam):** If `zero_rattler_robust(P_p2)` and `zero_rattler_robust(P_p1)`, select the higher `c_exact`; if only one has `zero_rattler_robust == True`, select it; if neither has `zero_rattler_robust == True`, select the one with smaller `n_rat_upper(1e-7)` (tie-break higher `c_exact`). Log both Phase-1 and Phase-2 diagnostics transparently.

### 3.5 Arm 2C (`22` Runs: Matched-Seed Converged Resolution of Caveats `C2` & `C3`, `B-P6`)
- **Sub-arm 2C-B1 (`18` runs; ordered targets `[1165, 1261, 1483]` with `idx = 0, 1, 2`, each `120` damped SLTP + `150`-eval L-BFGS-B):**
  - **`2` Strict `$D_6$`-Equivariant Seeds per target (`6` runs):** `d6_rad_0995` (`coeff = 0.005`) and `d6_rad_0992` (`coeff = 0.008`).
  - **`4` Matched Unconstrained Seeds per target (`12` runs):** exact lifted starting coordinates of `d6_rad_0995` and `d6_rad_0992` plus isotropic kick `σ ∈ {1e-5, 1e-3}`, indexed by `(coeff, sigma) -> k`:
    * `k = 0`: `(0.005, 1e-5)`, `k = 1`: `(0.005, 1e-3)`, `k = 2`: `(0.008, 1e-5)`, `k = 3`: `(0.008, 1e-3)`, with RNG `23500 + 10 * idx + k`.
- **Sub-arm 2C-B2 (`4` runs across deep all-shift cliffs `n ∈ {1395, 1573}`, each `120` damped SLTP + `150`-eval L-BFGS-B):**
  - `2` unconstrained seeds per cliff:
    * `s0_armchair`: `armchair_shifted_a2(n, rng)` with RNG `23600 + n`.
    * `s1_rad_0995`: `radial_bow(grid228_best(n), coeff=0.005, sigma=1e-5, rng)` with RNG `23700 + n`.

---

## 4. Exhaustive Ordered Pre-Registered Decision Gates (`assay I4.a`, `I4.e`; first match wins)

### Gate 2A (`H1` vs `H5` — Arm 2A, `3` runs on `506, 697`, `B-P4`)
Reference values: `c_ref(506) = 0.316918432796628761690255748486`, `c_ref(697) = 0.302871454675194008632785093515` (exact `Q = 2^40` values evaluated on the final float64 configs).
1. **`SUPPORT_H5_ZeroRattlerConverged [E]`:** At least one of the 3 Arm 2A runs achieves `zero_rattler_robust == True` (conservatively counting `near_pi_ambiguous` as rattlers) AND `c_exact >= c_ref(n) - 1e-7`.
2. **`SUPPORT_H1_PorousArchRigidCore [E]`:** (1) fails, AND for BOTH `n = 506` (best `c_exact` of the two `506` runs) and `n = 697`:
   - convergence & non-regression: `stop_reason in {"r_conv_tol", "pred_tol"}` AND `c_exact >= c_ref(n) - 1e-9`,
   - `n_rat_strict_1e7 >= 5` (excluding `near_pi_ambiguous`),
   - `max_{p in R} rho_indiv(p) >= 1e-6` (exact `Fraction` continuous-segment `[V]` free cavity!),
   - `c_bare_core < 0.12` (documented alongside `rattler_defect_share`, noting `c_bare_core` may be negative for large `|R|`),
   - core `S_1` certifies `E+(S_1) == empty` (via `Q = 10^85` 120-digit Weyl/Farkas if `hp_converged == True` and `delta_cert > 0`, else float64 HiGHS `ds+ipm` `E+ == empty` AND SVD `spectral_gap >= 1e6` at rank `2|S_1| - 3`).
3. **`INCONCLUSIVE_Arm2A_MixedOrFlex [E]`:** Exact complement of (1) and (2), tagged with explicit sub-reason(s).

### Gate 2B (`H1` vs `H4`/`H6` — Arm 2B, `14` runs on `{217, 506, 697}`, `B-B3`, `B-P5`)
For each `n ∈ {217, 506, 697}`, define `c_best_all(n)` as the maximum exact `Q = 2^40` `c_exact` across ALL Cycle 23 Arm 2A runs at `n` (`350` SLTP budget — asymmetry vs Arm 2B `250` noted), ALL Cycle 23 Arm 2B fresh and clamped runs at `n`, and archived certified baselines (`217`: `C15_n217_a2_reul3_1`; `506`: Cycle 22 `armB2_calib_n506_winner`; `697`: `C16_n697_a2_disk_02` and Cycle 22 `armB2_calib_n697_winner`). Cross-target aggregation: `FALSIFY` if ANY `n`, `SUPPORT` only if ALL `n`, `INCONCLUSIVE` otherwise.
1. **`FALSIFY_H1_ZeroRattlerCompetitive [E]`:** For **at least one** `n ∈ {217, 506, 697}`, some Arm 2B run (fresh or clamped) achieves `zero_rattler_robust == True` with `c_exact >= c_best_all(n) - 1e-4`.
2. **`SUPPORT_H1_ClampingPenalty [E]`:** (1) fails, AND for **every** `n ∈ {217, 506, 697}`, at least one Arm 2B run achieves `zero_rattler_robust == True`, AND every Arm 2B run achieving `zero_rattler_robust == True` at `n` satisfies `c_best_all(n) - c_exact >= 0.02`.
3. **`INCONCLUSIVE_Arm2B_SmallPenalty [E]`:** (1) and (2) fail, AND for at least one `n ∈ {217, 506, 697}`, some Arm 2B run achieves `zero_rattler_robust == True` with `1e-4 < c_best_all(n) - c_exact < 0.02`.
4. **`INCONCLUSIVE_Arm2B_ClampIneffective [E]`:** Exact complement of (1)–(3) (non-vacuous catch: at least one target produced zero `zero_rattler_robust` Arm 2B runs, while any target that did had penalty `≥ 0.02`).

### Gate 2C (`Caveats C2 & C3` Closure — Arm 2C, `22` runs, `B-P7`, `B-P8`, `B-N3`)
- **Sub-Gate 2C-B1 (`1261, 1483` peaks; `1165` cliff logged descriptively + compared to C22 unconstrained `0.262340171790641863`):**
  Scope `c_best_d6(n)` and `c_best_uncon(n)` strictly to Cycle 23 Arm 2C-B1 runs at `n`. First match wins:
  1. **`SUPPORT_D6_SuperiorAndJammed [E]`:** On BOTH peaks `1261, 1483`, `c_best_d6(n) - c_best_uncon(n) >= 1e-4` AND the `$D_6$` winner at each peak satisfies `zero_rattler_robust == True`.
  2. **`FALSIFY_D6_Advantage_SeedArtifact [E]`:** (1) fails, AND on BOTH peaks `1261, 1483`, `c_best_uncon(n) >= c_best_d6(n) - 1e-4`.
  3. **`INCONCLUSIVE_D6_PorousTieOrSplit [E]`:** Exact complement of (1) and (2) (e.g., `$D_6$` leads by `>= 1e-4` on a peak while still carrying rattlers, or peaks split).
- **Sub-Gate 2C-B2 (`1395, 1573` deep cliffs):**
  First match wins (exact `[V]` lower-bound records for `1395, 1573` are always reported independently of stop reason):
  1. **`CLIFF_LIFT_ABOVE_023 [V/E]`:** Both `1395` and `1573` winners achieve `n_active_cables_1e7 >= 2` AND `stop_reason in {"r_conv_tol", "pred_tol"}` AND `min(c_best(1395), c_best(1573)) >= 0.23`.
  2. **`PERSISTENT_DEEP_CLIFF_BELOW_023 [E]`:** Both `1395` and `1573` winners achieve `n_active_cables_1e7 >= 2` AND `stop_reason in {"r_conv_tol", "pred_tol"}` AND `min(c_best(1395), c_best(1573)) < 0.23`.
  3. **`UNCONVERGED_AT_120_SLTP [E]`:** Exact complement of (1) and (2) (at least one winner stopped at `max_iter` or has `< 2` active cables at `1e-7`).

---

## 5. Runtime Budget & Provenance (`B-P9`)

- **Non-binding expected runtime:** `~12–20 minutes` wall-clock on 8 single-threaded workers (`--smoke-test < 30 s`, writes 0 files). Every run logs its individual `elapsed_sec`.
- **Provenance metadata (`meta`):** `spec_id = "cycle23-converged-kkt-arch-v2"`, `git_head_sha`, `spec_sha256`, `script_sha256`, `opened_inputs`, `confirm_peeks = 1`, `start_utc`, `end_utc`, `elapsed_sec`, `highs_limits`, `smoke_test = false`.
