# Cycle 23 Track 2 Pre-Registered Specification (`cycle23-converged-kkt-arch-v1`)

- **Spec ID:** `cycle23-converged-kkt-arch-v1`
- **Status:** Spec v1 for Opus `xhigh` Phase 1 pre-seal audit (to be co-sealed in git with `experiments/audit_c23_converged_kkt_arch.py` prior to any sealed execution per `assay I4.a`)
- **Primary Script:** `experiments/audit_c23_converged_kkt_arch.py`
- **Result Outputs (post-seal only):**
  - `experiments/results/cycle23_converged_kkt_arch.json`
  - `experiments/results/cycle23_converged_kkt_arch_coords.json.gz`

---

## 0. Hard Pre-Seal, Allowlist, & Determinism Rules (`assay I4.a`, `I5.c`, `I9.d`)

1. **Strict Pre-Seal Execution Ban:** Prior to the git co-seal commit containing both this finalized spec and `experiments/audit_c23_converged_kkt_arch.py`, **ZERO** runs may execute on any target integer in `{217, 506, 697, 1165, 1261, 1395, 1483, 1573}`. Pre-seal validation is strictly restricted to `--smoke-test`, which runs ONLY on exposed `C15 n = 127 a2_disk_0` and synthetic `n = 151` (writing **zero** files, `< 25 s`).
2. **Strict File & Key Allowlist (`open_tracked`):**
   - Self-contained script: **NO imports** from any `audit_c19_*.py` file, and every file open goes through `open_tracked(path)` asserting `"cycle19" not in resolved.name.lower()`.
   - **Sealed allowlist:** `{"cycle20_u8_highprec_coords.json.gz", "cycle22_vacancy_d6_cliff.json", "cycle22_vacancy_d6_cliff_coords.json.gz"}`.
     * Allowed keys in `cycle20_u8_highprec_coords.json.gz`: `{"C15_n217_a2_reul3_1", "C16_n697_a2_disk_02"}`.
     * Allowed keys in `cycle22_vacancy_d6_cliff_coords.json.gz`: `{"armB2_calib_n506_winner", "armB2_calib_n697_winner"}` (plus exact `Q = 2^40` re-read of `n = 506` seed 1 ONLY if persisted; wait — check! Only winners were persisted in `cycle22_vacancy_d6_cliff_coords.json.gz`, NOT `n = 506` seed 1! Therefore Arm 2A runs on the **2 persisted Cycle 22 winners `armB2_calib_n506_winner` (`0.316918`, 21 rattlers) and `armB2_calib_n697_winner` (`0.302871`, 13 rattlers)** plus **1 fresh deterministic reproduction of `n = 506` `uncon_symbreak_kick_0.02` (`seed_idx = 1`)** generated from scratch with its exact Cycle 22 RNG seed `22701`!).
   - **Smoke-test allowlist:** `{"cycle15_sltp_pilot.json"}` (key `127:a2_disk_0` only).
   - **Holdout ban:** `N_CONFIRM = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` is asserted forbidden at every target/key entry point; `confirm_peeks = 1` is preserved and logged in `meta`.
3. **Determinism:** Pin `OMP_NUM_THREADS=1`, `OPENBLAS_NUM_THREADS=1`, `MKL_NUM_THREADS=1`, `VECLIB_MAXIMUM_THREADS=1`, `NUMEXPR_NUM_THREADS=1` before importing `numpy`/`scipy`; pin HiGHS `threads = 1`, `simplex_iteration_limit = 50000`, `ipm_iteration_limit = 500` (zero wall-clock `time_limit` truncation on gate-feeding LPs).

---

## 1. Scientific Questions & Competing Hypotheses

1. **Arm 2A (`H1` Porous-Arch Rattlers vs `H5` 35-Iter Unconverged SLTP Artifact):**
   Do Cycle 22's unconverged calibration record winners at `n = 506` (`c = 0.316918`, 21 rattlers) and `n = 697` (`c = 0.302871`, 13 rattlers) collapse to `0` rattlers once driven to full KKT convergence + 100-digit Gauss-Newton polish (`H5`), or do they certify exact first-order rigid cores `S_1` (`E+(S_1) = ∅`) while retaining `≥ 5` positive-clearance cavity rattlers supplying `> 60%` of `c_n` (`c_bare_core < 0.12`, `H1`)?
2. **Arm 2B (`H1` vs `H4`/`H6` — Seed-Topology & `cage_collapse_clamp` Anti-Rattler Steelman on `{217, 506, 697}`):**
   When matched fresh seeds (`armchair_shifted_a2`, `grid228_best`, `radial_compress_0995_1e-5`) are converged (`250` damped SLTP + `150` L-BFGS-B) and then subjected to deterministic **`cage_collapse_clamp`** (pulling the 3 nearest core cage neighbors onto each rattler's pocket center via spring-LP before re-relaxing), can any 0-rattler configuration match the unconstrained best within `1e-4` (`H4`/`H6`), or do rattlers re-emerge / incur a `≥ 0.02` diameter-defect penalty (`H1`)? Also logs interior-vs-extreme rattler fractions across seed topologies (`H6`).
3. **Arm 2C (Cycle 22 Caveats `C2` & `C3` Closure on `{1165, 1261, 1395, 1483, 1573}`):**
   - **Sub-arm 2C-B1 (`C2`):** Once BOTH `$D_6$`-equivariant AND unconstrained modes receive the **identical** quadratic bowing `radial_compress` family (`0.995, 0.992` + tiny symmetry-breaking kicks `σ ∈ {1e-5, 1e-3}` for unconstrained vs `0` for `$D_6$`) for `120` damped SLTP + `150` L-BFGS-B on `1261, 1483` (peaks) and `1165` (cliff), does unconstrained symmetry breaking tie/beat `$D_6$` on the peaks too, or does a 0-rattler `$D_6$` peak survive?
   - **Sub-arm 2C-B2 (`C3`):** Under `120` damped SLTP + `150` L-BFGS-B on the deep all-shift cliffs `n = 1395` and `n = 1573`, do both converge to `≥ 2` active cables and lift `min(c_best)` above `0.23`?

---

## 2. Exact Oracles & Anatomy Diagnostics

### 2.1 Universal All-Pairs Dyadic-Integer Oracle (`Q = 2^40`)
- Identical overflow-free 3-limb base-`2^20` `uint64` split from Cycle 22 (NO `int64` squared distances; runtime `max(|dx|, |dy|) < 2^52` assertion; exact Python big-int final `min_d2_int, max_d2_int` + mandatory `200`-pair exact `Fraction` cross-check; 60-digit `mpmath` `D_ratio` and `c_exact_str`).
- Every run (`39/39`) certifies `(P_int, Q = 2^40, min_d2_int, max_d2_int)` and persists certificates for all Arm 2A runs, all Arm 2B clamped & best-per-target runs, and all Arm 2C winners (`D_6` and unconstrained) in `cycle23_converged_kkt_arch_coords.json.gz`.

### 2.2 High-Precision Gauss-Newton & Exact `Q = 10^85` Stage-2 Certificate (Arm 2A)
- On each Arm 2A converged float64 candidate (`S_1` extracted via exact Gordan Stage-1):
  1. Run float64-preconditioned 100-digit `mpmath` (`dps = 100`) damped Gauss-Newton on the active core constraints (`core_struts` at `d^2 = 1`, `core_cables` at `d^2 = D^2`), up to `25` outer iterations, monitoring `max_act_res` (max `|d_ij - 1|` on core struts and `|d_ij - D|` on core cables) and checking that NO inactive pair violates `d < 1` or `d > D`.
  2. If `max_act_res < 1e-50` and zero inactive violations occur (`hp_converged = True`), quantize to `Q = 10^85` integers `(xs_1e85, ys_1e85)`, re-verify exact all-pairs `min_d2_int, max_d2_int` via Python big-int band-verified check + full `n(n-1)/2` exact verification (at `n ≤ 700`, `n(n-1)/2 ≤ 244,650` takes `< 0.25 s` in Python big ints!), and compute:
     - Exact bilateral core rigidity singular-value lower bound `sigma_low` via Cycle 21's float64 SVD + `mpmath.iv` limb-split Weyl/Gershgorin bound (if `rank == 2|S_1| - 3`),
     - 120-digit Farkas/Stiemke strictly positive self-stress `omega` on `S_1` (`min omega > 0` and residual `R_hi`), certifying `E+(S_1) = ∅` whenever `delta_cert = min_omega - R_hi / sigma_low > 0` (`[E-hp]` / `[V]`!).
  3. If `hp_converged = False` (e.g. core has a genuine bilateral flex or active-set change), fall back transparently to float64 Stage-2 (SVD spectral gap `≥ 1e6` + HiGHS `highs-ds` & `highs-ipm` `E+` LP at `box = 1.0`, logging `hp_converged = False` and the exact reason!).

### 2.3 Exact Gordan Angular-Gap Stage-1 Peeling (`Caveat C5` Closure)
- Replaces float LP peeling with **exact geometric Gordan angular-gap peeling** (matching Opus Phase 2B's independent verifier!):
  - At tolerance `tol`, active struts (`d ≤ min_d + tol`) contribute blocking rays `p - q` and active cables (`d ≥ max_d - tol`) contribute blocking rays `q - p`.
  - Vertex `p` peels iff it has `0` blocking rays OR its cyclically sorted blocking ray angles `θ_0 ≤ ... ≤ θ_{k-1}` have a maximum cyclic gap `> π`.
  - **Exact 50-digit tie-break:** Whenever `|max_gap - π| < 1e-6` in float64, recompute the blocking ray vectors `(x_p - x_q, y_p - y_q)` directly from exact integer coordinates `P_int` in 50-digit `mpmath` (`atan2`), eliminating float LP tolerance ambiguity (`Caveat C5`)!
  - Evaluated across all three tolerances `MULTI_TOLS = (1e-8, 1e-7, 1e-6)` on every `Q = 2^40` run (and also at `1e-50` on `Q = 10^85` converged Arm 2A runs).
  - `zero_rattler_robust := (n_rat_1e8 == 0 and n_rat_1e7 == 0 and n_rat_1e6 == 0)`.

### 2.4 Certified Individual Rattler Pocket Clearance & Porous-Arch Anatomy
- **Bare Core Defect:** `c_bare_core := sqrt((2*sqrt(3)/pi) * |S_1|) - D_ratio` (evaluated at 60-digit `mpmath`), and `rattler_defect_share := (c_exact - c_bare_core) / c_exact` (when `c_exact > 0`).
- **Certified Individual Rattler Pocket Clearance `rho_indiv(p)` (`[V]` lower bound):**
  For each Stage-1 rattler `p ∈ R = A \ S_1`, let `w_p` be the unit bisector of `p`'s largest open angular gap `> π` (computed on `P_norm`). Perform a deterministic 40-step binary search on step size `ρ ∈ [0, 0.5]` testing exact `Q = 2^40` integer feasibility of `p' = round((p + ρ * w_p) * Q)` against **all `n - 1` other points of `A`** (`min_{q ≠ p} d^2(p', q) ≥ min_d2_int` AND `max_{q ≠ p} d^2(p', q) ≤ max_d2_int`, with `p' ≠ p`!). The largest certified feasible `ρ` is `rho_indiv(p) ≥ 0` — an exact `[V]` finite witness that vertex `p` has a strictly free continuous displacement pocket!
- **Exact Integer Hull Partition & Micro-Gap-Immune `|A \ A_{6, η}|`:**
  - Exact Python big-int Andrew monotone chain partitioning rattlers into `(strict_extreme, frontier_non_extreme, strict_interior)`.
  - $K_3$-domain decomposition (edge-sharing components of unit triangles at `tol = 1e-7`) + micro-gap-immune `|A \ nearDegSix(A, η)|` at `η = 1e-5` (linking directly to Cycle 23 Lean Track 1C!).

---

## 3. Exact Run Matrix (`39` Deterministic Runs Total)

### 3.1 Optimization Engine (`cKDTree` Accelerated Damped SLTP + Monotonic L-BFGS-B Polish)
- Inside each SLTP iteration (`r ≤ 0.08`): use `scipy.spatial.cKDTree(P)` with strut query radius `1.0 + max(0.08, 4*r)` (exact superset of all pairs within `1 + band`!) and cable candidate set restricted to the outer radial shell `{i : ‖P_i - μ‖ ≥ D/2 - max(0.25, 4*r) - 0.5}` (verified exact against all-pairs in `--smoke-test` AND exact all-pairs `D_ratio` checked via chunked vectorized evaluation on step acceptance!).
- Damped trust-region SLTP: initial `r0 = 0.06`, `r_min = 1e-11`, `pred_tol = 1e-14`, `r_conv_tol = 1e-10`; HiGHS deterministic `threads = 1`, `simplex_iteration_limit = 50000`, `ipm_iteration_limit = 500`.

### 3.2 Arm 2A (`3` Runs: Full KKT + 100-Digit Polish on `506` & `697`)
1. `arm2a_n506_c22win` (`n = 506`): initialized from persisted `armB2_calib_n506_winner` (`c_seed = 0.316918432796628761`, 21 rattlers).
2. `arm2a_n506_s1` (`n = 506`): initialized from deterministic reproduction of Cycle 22 `n = 506` `seed_idx = 1` (`uncon_symbreak_kick_0.02` on `grid228` best, RNG `22701`, 35 SLTP + 60 L-BFGS-B matching Cycle 22's `c ≈ 0.315363`, 10 rattlers — `c_seed` logged dynamically from its exact pre-Arm-2A oracle!).
3. `arm2a_n697_c22win` (`n = 697`): initialized from persisted `armB2_calib_n697_winner` (`c_seed = 0.302871454675194008`, 13 rattlers).
- **Budget per run:** `350` damped SLTP + `300`-eval L-BFGS-B polish + `100`-digit Gauss-Newton (`≤ 25` outer steps) + exact `Q = 10^85` all-pairs + Weyl/Farkas Stage-2 + exact Gordan Stage-1 + certified `rho_indiv`.

### 3.3 Arm 2B (`14` Runs: Seed-Topology & `cage_collapse_clamp` Steelman on `{217, 506, 697}`)
- **9 Matched Fresh Converged Runs (`3` targets × `3` seeds, each `250` damped SLTP + `150`-eval L-BFGS-B):**
  - `s0_armchair`: shifted armchair $A_2$ cut (`shift = (0.5, 0.0)`, jitter `1e-3`, fixed RNG `23200 + n`).
  - `s1_grid228`: exact `grid228` best shifted $A_2$ cut (`+ 1e-4` jitter, RNG `23300 + n`).
  - `s2_radial_bow`: quadratic radial compression `r -> r * (1 - 0.005 * (r / r_max)^2)` on exact `grid228` best + `1e-5` symmetry-breaking kick (RNG `23400 + n`).
- **5 Deterministic `cage_collapse_clamp` Runs (applied to the 3 fresh winners of `{217, 506, 697}` PLUS archived `217 c0` and `697 c2`):**
  - **Exact `cage_collapse_clamp` Algorithm:**
    Identify Stage-1 rattlers `R` at `1e-7`. If `|R| == 0`, return unchanged. Otherwise:
    - Phase 1 (`100` spring-LP steps, `r_clamp = 0.03`): For each rattler `p ∈ R`, identify its 3 nearest non-rattler core neighbors `q_1, q_2, q_3 ∈ S_1` (or for extreme hull rattlers, 2 nearest core neighbors + antipodal core point `q_anti` maximizing `dist(p, q)`), and minimize the composite linear objective `tau + λ_clamp * ∑_{p ∈ R} (∑_{k} d^2_lin(p, q_k) - d^2_lin(p, q_anti))` (`λ_clamp = 0.01 / max(1, |R|)`) subject to exact trust-region strut separation `d_lin >= 1` and cable cap `d_lin <= D^2 + tau`, pulling every rattler into active 3-contact / 2-strut-1-cable jamming!
    - Phase 2 (`150` pure damped SLTP iterations + `150`-eval L-BFGS-B polish): release the clamping penalty completely and re-optimize pure diameter ratio `D_ratio` to KKT convergence!

### 3.4 Arm 2C (`22` Runs: Matched-Seed Converged Resolution of Caveats `C2` & `C3`)
- **Sub-arm 2C-B1 (`18` runs across `n ∈ {1261, 1483}` [B1 peaks] and `n = 1165` [B1 cliff], each `120` damped SLTP + `150`-eval L-BFGS-B):**
  - **`2` Strict `$D_6$`-Equivariant Seeds per target (`6` runs):** `d6_rad_0995` (`0.5%` quadratic radial compression) and `d6_rad_0992` (`0.8%` quadratic radial compression) on the exact `$D_6$` origin shell.
  - **`4` Matched Unconstrained Seeds per target (`12` runs):** EXACT same `rad_0995` and `rad_0992` `$D_6$` origin-shell starting points plus tiny isotropic symmetry-breaking kicks `σ ∈ {1e-5, 1e-3}` (4 combinations: `0995_1e-5`, `0995_1e-3`, `0992_1e-5`, `0992_1e-3`, fixed RNG `23500 + 10*idx + k`).
- **Sub-arm 2C-B2 (`4` runs across deep all-shift cliffs `n ∈ {1395, 1573}`, each `120` damped SLTP + `150`-eval L-BFGS-B):**
  - `2` unconstrained seeds per cliff: `armchair_shifted_a2` (`shift = (0.5, 0.0)`, jitter `1e-3`) and `rad_0995_1e-5` (quadratic radial bowing on exact `grid228` best + `1e-5` kick).

---

## 4. Exhaustive Ordered Pre-Registered Decision Gates (`assay I4.a`, `I4.e`)

### Gate 2A (`H1` vs `H5` — Arm 2A, `3` runs on `506, 697`)
1. **`SUPPORT_H5_ZeroRattlerConverged [E]`:** At least one of the 3 Arm 2A runs achieves `zero_rattler_robust == True` AND `c_exact >= c_seed - 1e-7`.
2. **`SUPPORT_H1_PorousArchRigidCore [E]`:** Zero Arm 2A runs satisfy (1), AND for BOTH `n = 506` (best `c_exact` of the two `506` runs) and `n = 697`:
   - `c_exact > c_seed + 1e-6`,
   - `n_rat_1e7 >= 5`,
   - `max_{p in R} rho_indiv(p) >= 1e-6` (exact all-pairs certified free cavity!),
   - `c_bare_core < 0.12`,
   - core `S_1` certifies `E+(S_1) == empty` (via `Q = 10^85` 120-digit Weyl/Farkas if `hp_converged == True`, else float64 HiGHS `ds+ipm` `E+ == empty` AND SVD `spectral_gap >= 1e6` at rank `2|S_1| - 3`).
3. **`INCONCLUSIVE_Arm2A_MixedOrFlex [E]`:** Exact complement of (1) and (2), tagged with explicit sub-reason(s).

### Gate 2B (`H1` vs `H4`/`H6` — Arm 2B, `14` runs on `{217, 506, 697}`)
For each `n ∈ {217, 506, 697}`, define `c_best_uncon(n)` as the maximum certified `c_exact` across all Cycle 23 Arm 2A/2B runs and archived baselines (`217 c0`, `697 c2`) at that `n`.
1. **`FALSIFY_H1_ZeroRattlerCompetitive [E]`:** Some Arm 2B run (fresh or clamped) achieves `zero_rattler_robust == True` with `c_exact >= c_best_uncon(n) - 1e-4`.
2. **`SUPPORT_H1_ClampingPenalty [E]`:** Gate (1) fails, AND on EVERY `n ∈ {217, 506, 697}`, every Arm 2B run achieving `zero_rattler_robust == True` (if any exist) has `c_best_uncon(n) - c_exact >= 0.02` (vacuously satisfied if every clamped & fresh run at `n` retains `n_rat_1e7 >= 1` or fails `zero_rattler_robust`).
3. **`INCONCLUSIVE_Arm2B_SmallPenalty [E]`:** Exact complement (`1e-4 < min_penalty < 0.02` on some `zero_rattler_robust` run).

### Gate 2C (`Caveats C2 & C3` Closure — Arm 2C, `22` runs)
- **Sub-Gate 2C-B1 (`1261, 1483` peaks & `1165` cliff):**
  1. **`SUPPORT_D6_SuperiorAndJammed [E]`:** On BOTH peaks `1261, 1483`, `c_best_d6 - c_best_uncon >= 1e-4` AND the `$D_6$` winner satisfies `zero_rattler_robust == True`.
  2. **`FALSIFY_D6_Advantage_SeedArtifact [E]`:** On BOTH peaks `1261, 1483`, `c_best_uncon >= c_best_d6 - 1e-4`, AND on cliff `1165`, `c_best_uncon - c_best_d6 >= 0.10`.
  3. **`INCONCLUSIVE_D6_PorousTieOrSplit [E]`:** Exact complement of (1) and (2).
- **Sub-Gate 2C-B2 (`1395, 1573` deep cliffs):**
  1. **`CONVERGED_CliffLift_Above_023 [V/E]`:** Both `1395` and `1573` winners have `n_active_cables_1e7 >= 2` AND `min(c_best(1395), c_best(1573)) >= 0.23`.
  2. **`PERSISTENT_DeepCliff_Below_023 [E]`:** Both have `n_active_cables_1e7 >= 2` AND `min(c_best(1395), c_best(1573)) < 0.23`.
  3. **`UNCONVERGED_At_120_SLTP [E]`:** At least one of `1395, 1573` still has `n_active_cables_1e7 < 2`.

---

## 5. Runtime Budget & Provenance

- **Non-binding expected runtime:** `~7.5–10 minutes` wall-clock on 8 single-threaded workers (`--smoke-test < 25 s`, writes 0 files).
- **Provenance metadata (`meta`):** `spec_id = "cycle23-converged-kkt-arch-v1"`, `git_head_sha`, `spec_sha256`, `script_sha256`, `opened_inputs`, `confirm_peeks = 1`, `start_utc`, `end_utc`, `elapsed_sec`, `highs_limits`, `smoke_test = false`.
