# Cycle 22 Track 2 Pre-Registered Specification (`cycle22-vacancy-d6-cliff-v2`)

- **Spec ID:** `cycle22-vacancy-d6-cliff-v2` (resolves all 7 blockers `T2-B1`–`T2-B7` and 14 pins `T2-N1`–`T2-N14` from `docs/verifications/cycle22_phase1_opus_audit.md`)
- **Status:** Spec v2 for Opus `xhigh` pre-seal re-audit (to be co-sealed in git with `experiments/audit_c22_vacancy_d6_cliff.py` prior to any sealed execution per `assay I4.a`)
- **Primary Script:** `experiments/audit_c22_vacancy_d6_cliff.py`
- **Result Outputs (post-seal only):**
  - `experiments/results/cycle22_vacancy_d6_cliff.json`
  - `experiments/results/cycle22_vacancy_d6_cliff_coords.json.gz`

---

## 0. Hard Pre-Seal & Holdout Isolation Rules (`T2-N1`, `T2-N11`, `assay I4.a`, `I5.c`)

1. **Strict Pre-Seal Execution Ban (`T2-N1`):** Before the git co-seal commit containing both this spec (`v2`) and `experiments/audit_c22_vacancy_d6_cliff.py`, **ZERO** runs may execute on `217 c0`, `697 c2`, or any integer in `[1100, 1600]` (including target enumeration of `[1100, 1600]`, which runs strictly inside the sealed execution!). Pre-seal verification is restricted exclusively to `--smoke-test` (which runs on exposed `C15 n = 127 a2_disk_0` and synthetic `n = 151` and writes **zero** files).
2. **Strict File & Key Allowlist (`T2-N11`, `R1`):** Every file open inside `audit_c22_vacancy_d6_cliff.py` MUST go through `open_tracked(path)`, which enforces a strict resolved-basename allowlist:
   - Sealed mode allowlist: **strictly the single file** `{"cycle20_u8_highprec_coords.json.gz"}`, read strictly for keys `{"C15_n217_a2_reul3_1", "C16_n697_a2_disk_02"}` (calibration references `c_ref(506) = 0.24847077629849` from Cycle 18 `kick_2` exact brute force and `c_ref(697) = 0.28967495341391931` from Cycle 20 `c2` are hard-coded constants in spec & script per `R1`, asserting `n ∉ N_CONFIRM` on every target!).
   - Smoke-test allowlist: `{"cycle15_sltp_pilot.json"}` (key `127` / `a2_disk_0` only).
   - `N_CONFIRM = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` is banned by runtime assertion on every input key and every target integer (`confirm_peeks = 1` preserved; logged as an explicit static guard constant alongside start UTC timestamp relative to the seal commit per `T2-N14`).
   - Every opened input logs `{path, basename, bytes, sha256, keys_accessed}` dynamically into `meta.opened_inputs`.
3. **Determinism (`T2-N6`, `R-N5`):** Pin `OMP_NUM_THREADS=1`, `OPENBLAS_NUM_THREADS=1`, `MKL_NUM_THREADS=1`, and HiGHS `threads=1` inside each worker process. Gate-feeding LP calls use fixed deterministic iteration limits (`simplex_iteration_limit = 50000`, `ipm_iteration_limit = 500`, logged in `meta`, no wall-clock `time_limit` truncation on gate-feeding runs; any non-optimal LP status is logged explicitly).

---

## 1. Scientific Questions & Competing Hypotheses

1. **Arm A (`H_C22-7` Artifact vs `H_C22-1` / `H_C22-3` Intrinsic Rattlers):**
   On Cycle 20's `217 c0` (`|S_1| = 208`, `9` rattlers) and Cycle 20–21's `697 c2` (`|S_1| = 684`, `13` rattlers), does deterministic discrete rattler-relocation surgery eliminate all rattlers (`n_stage1_rattlers == 0`) while strictly improving `c_n` by `≥ 1e-5` (`H_C22-7`), or do rattlers persist / resist relocation (`H_C22-1` / `H_C22-3`)?
2. **Arm B1 (`H_C22-8` Sparse $D_6$ Closed-Shell Uniqueness vs Spontaneous Symmetry Breaking):**
   Restricted strictly to integers `n ∈ [1100, 1600]` that admit an **exact `D_6`-invariant origin $A_2$ shell cut** (`T2-B4`), can a 0-rattler rigid $D_6$-symmetric packing survive matched-budget (`6` vs `6`) unconstrained optimization on the top-2 $D_6$ peaks or bottom-2 $D_6$ cliffs?
3. **Arm B2 (`H_C22-4` Post-Gauss Decay vs `H_C22-5` Sustained Cliff Floor — Calibration-Anchored):**
   On the 4 deepest discretized all-shift $A_2$ cliffs in `[1100, 1600]`, does the best certified lower bound `c_exact` (`[V]`) sustain a high cliff floor (`mean ≥ 0.250` and `min ≥ 0.220`), or remain `< 0.220` (`[E]` best-found observation, calibrated against an identical-budget control on exposed non-`N_confirm` references per `T2-B6`)?

---

## 2. Exact Oracles, Rattler Semantics, & Diagnostic Specifications (`T2-B1`, `T2-B3`, `T2-N3`, `T2-N4`, `T2-N10`)

### 2.1 Overflow-Free Exact Dyadic-Integer All-Pairs Oracle (`Q = 2^40`, `T2-B1`, `T2-N10`)
- **`int64` is STRICTLY BANNED** for squared distances (since `n = 1600, D ≈ 42 ⇒ Δx² + Δy² ≈ 2^91.8 > 2^63`).
- Quantize every candidate `P` to exact Python big integers `P_int = [(round(x * 2^40), round(y * 2^40)) for x, y in P]`.
- Compute **exact** `min_d2_int = min_{i < j} ((x_i - x_j)^2 + (y_i - y_j)^2)` and `max_d2_int = max_{i < j} ((x_i - x_j)^2 + (y_i - y_j)^2)` using **3-limb base-`2^20` exact split with explicit runtime bound assertion `max(|Δx|, |Δy|) < 2^52` and exact Python big-int final evaluation** (or direct chunked Python big-int arithmetic verified to match exact `Fraction`!).
  - **Mandatory `Fraction` Cross-Check (`T2-B1`):** For every certified configuration, independently re-verify exact `(x_i - x_j)^2 + (y_i - y_j)^2` via Python `Fraction` on a deterministic sample of `200` pairs (including the argmin pair, the argmax pair, and `198` deterministic stride pairs), asserting exact equality `0` discrepancy!
- The certified finite-witness object (`[V]`) is `(P_int, Q = 2^40, min_d2_int, max_d2_int)` with `min_d2_int > 0` (`T2-N10`). Evaluate exact ratio diameter `D_ratio = sqrt(max_d2_int / min_d2_int)` and `c_exact = sqrt(2*sqrt(3)/pi * n) - D_ratio` using `mpmath` at `dps = 50`. Persist `(P_int, Q, min_d2_int, max_d2_int)` for all baselines, Arm A winners/best-per-family, Arm B1 winners (`D_6` and unconstrained), Arm B2 winners, and calibration controls in `cycle22_vacancy_d6_cliff_coords.json.gz`.

### 2.2 Stage-1 Rattler Semantics Aligned With Cycle 19/20 (`T2-B3`)
- **Pinned Stage-1 Rule (Matching Sealed Cycle 19 `run_stage1_v4`):**
  On scale-normalized coordinates `P_norm = P_int / sqrt(min_d2_int)` with diameter `D = D_ratio`, active struts are `{(i, j) : d_ij ≤ 1 + tol}` and active cables are `{(i, j) : d_ij ≥ D - tol}`. Iteratively peel any vertex `p` that admits a **strict open half-plane unilateral escape** (`max_{‖v‖_∞ ≤ 1} δ` subject to `⟨p - q, v⟩ ≥ δ` on active struts and `⟨q - p, v⟩ ≥ δ` on active cables yields `δ* > 1e-9` via HiGHS LP) until fixed-point core `S_1` stabilizes! (We do NOT additionally peel `deg_active < 3` if two opposed contacts block strict escape, maintaining 100% comparability with Cycle 19/20!)
- **Primary Tolerance & Multi-Tolerance Robustness (`T2-B3`):**
  - Primary tolerance for new SLTP float64 outputs: `tol_primary = 1e-7`.
  - Sensitivity cross-check: re-run Stage-1 peeling at **all three tolerances** `tol ∈ {1e-8, 1e-7, 1e-6}` on every improving run, every Arm B1 `D_6` winner, and every 0-rattler candidate, reporting `(n_rat_1e8, n_rat_1e7, n_rat_1e6)` and exact minimum inactive core strut/cable gaps!
  - **Strict PASS Robustness Requirement (`T2-B3`):** A run qualifies as `0-rattler` for `PASS_H_C22_7_ZeroRattlerImprovement` or `SUPPORT_H_C22_8_D6PeakSurvives` **ONLY IF `n_stage1_rattlers == 0` simultaneously at ALL THREE tolerances `1e-8`, `1e-7`, and `1e-6`** (and HiGHS LP status is `optimal` on every peeling check!).
- **Baseline Anatomy & Regression Assertions (`T2-B3`, `T2-N12`, `T2-N13`):**
  - On `217 c0` and `697 c2`, DO NOT infer the active set with float tolerance `1e-7` (which would erroneously include `697 c2`'s four genuine `4.438e-8` micro-gaps!). Instead, load the **persisted exact `core_active_struts`, `core_active_cables`, and `s1_verts`** directly from `cycle20_u8_highprec_coords.json.gz`, run `run_stage1_v4` directly on those exact active sets, and assert exact regression match:
    * `217 c0`: `|S_1| == 208`, `n_rattlers == 9`, exact rattler indices match complement of persisted `s1_verts`, and exact integer hull on `Q = 10^85` integers yields `6` strict extreme-hull rattlers (`{186, 188, 190, 195, 196, 197}`), `0` frontier non-extreme, `3` strict interior (`{126, 130, 131}`).
    * `697 c2`: `|S_1| == 684`, `n_rattlers == 13`, exact rattler indices match complement of persisted `s1_verts`, and exact integer hull on `Q = 10^85` integers includes vertex `680` among strict extreme-hull rattlers (`T2-N13`).
- **Exact Integer Convex-Hull Rattler Partition (`T2-N12`):**
  Compute strict extreme vertices `ext(A)` via exact Python big-int 2D Andrew monotone chain (zero floating-point cross products), testing strict collinearity on hull edges via exact integer cross-product `== 0` and bounding-box inclusion to partition every Stage-1 rattler into `(extreme_hull, frontier_non_extreme, strict_interior)`.

### 2.3 Stage-2 Rigidity & Symmetry Diagnostics (`[E]`, `T2-N3`, `T2-N4`)
- **Stage-2 Rigidity Diagnostic (`[E]`):** Evaluated on every Arm A improving/0-rattler run and every Arm B1 winner (`D_6` and unconstrained) at `tol_primary = 1e-7` (and `1e-8` cross-check):
  - Bilateral core rigidity matrix `M_core` SVD rank computed via Cycle 20's spectral-gap rule (`gap = σ_{2|S_1|-3} / σ_{2|S_1|-2} ≥ 10^6`, logging exact `σ_{2|S_1|-3}`, `σ_{2|S_1|-2}`, and gap).
  - Unilateral `E+` check via HiGHS LP at `box = 1.0` (`highs-ds` + `highs-ipm` cross-check). Any `solver_unknown` or LP failure explicitly marks `stage2_status = "solver_unknown"` and **causes `SUPPORT_H_C22_8_D6PeakSurvives` to FAIL** (`T2-N4`).
- **Approximate `O(2)` Symmetry Order (`[E]`, `T2-N3`):**
  Centroid-radius signature + candidate rigid-map verification (`|G_tol(A)|` at tolerance `1e-5` on normalized coordinates): compute centroid `μ`, sort vertices by `‖p - μ‖`, take the smallest non-degenerate radius shell `R_0` (`‖p - μ‖ > 1e-4`), test every candidate rotation and reflection mapping `p_0 ∈ R_0` onto `q ∈ R_0` by nearest-neighbor bijection check within `1e-5`, and count passing isometries. Tagged strictly `[E]`.

---

## 3. Arm A — Vacancy-Relocation Surgery on `217 c0` and `697 c2` (`T2-B2`, `T2-B5`, `T2-B7`, `T2-N7`)

### 3.1 Targets & Fixed Baselines
- `217 c0` (`C15_n217_a2_reul3_1`): `c_base(217) = 0.36919551451036866` (`|S_1| = 208`, `9` rattlers).
- `697 c2` (`C16_n697_a2_disk_02`): `c_base(697) = 0.28967495341391931` (`|S_1| = 684`, `13` rattlers).

### 3.2 Exact 1-to-1 Seed Mapping (`16` Surgical Seeds + `2` Separate Non-Surgical Controls per Target, `T2-B7`)
Delete all `r` persisted Stage-1 rattlers (`r = 9` on `217`, `r = 13` on `697`) to isolate `S_1`. Generate candidate insertion sites from Voronoi/Delaunay vertices of `S_1` inside `diamHull(S_1)` and dense exterior boundary pockets along `∂conv(S_1)` (midpoints + outward sagitta sites of hull edges of length `> 1.05`) ranked by clearance `min_{q ∈ S_1} dist(z, q)` subject to `max_{q ∈ S_1} dist(z, q) ≤ D_base * 1.02`.

- **Gate-Eligible Surgical Seeds (`16` per target, fixed RNG seeds `0..15`):**
  - `0..3` (**Pure Boundary-Pocket Re-insertion**): Re-insert all `r` points sequentially into top max-clearance exterior boundary pockets with deterministic angular diversity penalties `λ ∈ {0.0, 0.3, 0.6, 1.0}`.
  - `4..7` (**Hybrid Interior-Delaunay + Boundary Re-insertion**): Place `floor(r/2)` points into highest-clearance interior Delaunay voids and `ceil(r/2)` into exterior boundary pockets, with deterministic Gaussian jitter `σ ∈ {0.0, 0.02, 0.05, 0.08}`.
  - `8..11` (**Core-Relaxed Radial/Shear Annealing**): Apply radial inward compression `(0.995, 0.990, 0.985, 0.980)` + deterministic tangential shear kick `σ ∈ {0.02, 0.04, 0.06, 0.08}` to `S_1`, greedily re-insert `r` max-clearance points, then optimize.
  - `12..15` (**Sequential Delete-1 / Insert-1 + Intermediate Relax**): Relocate the `r` rattlers sequentially one-by-one into top max-clearance pockets (4 deterministic ordering permutations: hull-first, interior-first, max-clearance-first, reverse-index), with `5` SLTP steps between insertions.
- **Separate Non-Surgical Controls (`2` per target, EXCLUDED from `H_C22-7` gates and logged in `arm_a_controls`, `T2-B7`):**
  - `ctrl_0`, `ctrl_1`: Fresh shifted-`A_2` armchair / belt-hole seeds at `n = 217` and `n = 697` with zero inheritance from `S_1`.
- **Pinned Per-Run Iteration Budget (`T2-B5`):**
  - `n = 217`: `60` SLTP trust-region LP iterations + `100`-eval L-BFGS-B active-set polish.
  - `n = 697`: `40` SLTP trust-region LP iterations + `80`-eval L-BFGS-B active-set polish.

### 3.3 Exhaustive Ordered Pre-Registered Decision Gates (Arm A, Surgical Seeds `0..15` Only — `T2-B2`, `T2-N7`, `R-N6`)
The **headline Arm A verdict** is the **pooled verdict** across all `32` surgical seeds (`16` at `217` + `16` at `697`, excluding `ctrl_0`, `ctrl_1`), with individual per-target verdicts (`217` and `697`) reported alongside as secondary fields (`R-N6`). Set `Δ_imp = 1e-5`, `Δ_guard = 1e-7`, and `zero_rattler_robust := (n_rat_1e8 == 0 ∧ n_rat_1e7 == 0 ∧ n_rat_1e6 == 0)` (note: a non-robust 0-rattler run is conservatively treated as rattler-bearing under Gate 2, matching Gate 1's strict robustness criterion):
1. **`PASS_H_C22_7_ZeroRattlerImprovement [E]`:** Some surgical run achieves `c_exact ≥ c_base(n) + 1e-5` **AND** `zero_rattler_robust == True`.
2. **`KILL_H_C22_7_RattlersPersistOnImprovement [E]`:** At least one surgical run achieves `c_exact ≥ c_base(n) + 1e-5`, **AND every** surgical run with `c_exact > c_base(n) + 1e-7` has `n_rat_1e7 ≥ 1` (or fails `zero_rattler_robust`).
3. **`KILL_H_C22_7_NoImprovementFound [E]`:** Zero surgical runs achieve `c_exact ≥ c_base(n) + 1e-5` (phrased strictly as "no improvement found across 32 surgical runs `[E]`", NOT a proof of local optimality per `T2-N7`).
4. **`INCONCLUSIVE_H_C22_7_SubthresholdZeroRattler [E]`:** Otherwise (e.g., an improving `≥ +1e-5` run keeps rattlers while a separate `zero_rattler_robust` run improves only in `(1e-7, 1e-5)`).

---

## 4. Arm B — Exact $D_6$ Closed-Shell Symmetry Breaking (`H_C22-8`) & Calibrated All-Shift Cliff Scaling (`H_C22-4` vs `H_C22-5`) on `[1100, 1600]` (`T2-B4`, `T2-B5`, `T2-B6`, `T2-N2`, `T2-N5`)

### 4.1 Exact Reachable $D_6$ Origin-Shell Enumeration (`T2-B4`, `T2-N2`, `R-N1`, `R-N2`)
- Enumerate all `A_2` lattice sites `(a, b) ∈ ℤ²` ordered by **exact integer norm-squared** `q(a, b) = a² + a b + b²`.
- Partition each shell `S(q) = {(a, b) : q(a, b) = q}` into exact **`D_6` orbits** directly by applying all 12 exact integer `D_6` group maps generated by `rot60(a, b) = (-b, a + b)` and `refl(a, b) = (a + b, -b)` and measuring exact orbit cardinality (`1` at `(0,0)`, `6` on the six symmetry axes, `12` generically; `R-N1`)!
- **Exact `D_6`-Reachable Pool Definition (`T2-B4`):**
  An integer `n ∈ [1100, 1600]` is **`D_6`-minimal-shell reachable** iff, taking the unique minimal `q_max` whose cumulative disk `N(q_max) = ∑_{q ≤ q_max} |S(q)| ≥ n` (`rem := n - N(q_max - 1) ∈ [1, |S(q_max)|]`), `rem` can be formed as a sum of **complete `D_6` orbits** inside the outer shell `S(q_max)` (i.e., `rem ≡ 0 mod 6`, and if `rem ≡ 6 mod 12` then `S(q_max)` contains a size-`6` orbit!).
  - When multiple subsets of `D_6` orbits inside `S(q_max)` sum to `rem`, choose deterministically using pure exact integer tuple ordering `(orbit_size_asc, min_lex_rep)` (taking the size-`6` orbit first when `rem ≡ 6 mod 12`, then size-`12` orbits ordered by their canonical integer representative `(a, b)` with `0 < b < a` — ZERO float `atan2` tie-breaks per `T2-N2`!).
  - Because every `D_6`-invariant set is centrally symmetric (`-x ∈ A`), the exact diameter of any `D_6`-reachable minimal-shell cut equals `2 * sqrt(q_max)`, so `c_n^{D6_origin} = sqrt(2*sqrt(3)/pi * n) - 2*sqrt(q_max)` is **uniquely and unambiguously defined**!
- **Deterministic B1 Target Selection Order (`4` integers from the `D_6`-reachable pool in `[1100, 1600]`, `R-N2`):**
  1. First greedily select the **top 2** highest-`c_n^{D6_origin}` integers (`B1_peaks`, tie-break smaller `n`) enforcing pairwise spacing `|n_i - n_j| ≥ 50`.
  2. Then greedily select the **bottom 2** lowest-`c_n^{D6_origin}` integers (`B1_cliffs`, tie-break smaller `n`) enforcing pairwise spacing `|n_i - n_j| ≥ 50` against **all** previously selected B1 integers (both `B1_peaks` and earlier `B1_cliffs`).

### 4.2 Exact Discretized All-Shift $A_2$ Baseline & B2 Selection (`T2-N2`, `T2-N9`, `R-N3`, `R-N4`)
- For every integer `n ∈ [1100, 1600]`, evaluate a deterministic **`15 × 15` rational shift grid** `{(i/15, j/15) : 0 ≤ i, j < 15}` in the $A_2$ fundamental cell `(e₁, e₂)` union the remaining Wyckoff centers `{(1/2, 0), (0, 1/2), (1/2, 1/2)}` (note `(0, 0)` and `(1/3, 1/3)` are already on the `15 × 15` grid, giving `228` exact rational centers; disclosed as a finite discretization of the continuum shift optimum per `T2-N9`!).
- For each rational center `(u, v) = (U/30, V/30)` (with exact integers `U, V ∈ ℤ`), rank `A_2` sites by the **exact integer scaled squared distance** `X_int² + 3 * Y_int²` where `X_int = 60*a + 30*b - 2*U - V ∈ ℤ` and `Y_int = 30*b - V ∈ ℤ` (equaling `3600 * dist²`, so **every term is an exact integer** at all 228 centers per `R-N3`!) with deterministic lexicographic integer tie-break `(a, b)` (**zero float `atan2` keys**, `T2-N2`!). Take the `n`-point disk cut and apply **Cycle 16's exact diameter-peel refinement** using exact integer convex hulls on `(2a + b, b)` (`O(h²)` diameter evaluation on hull vertices via exact `q(Δa, Δb)`, NOT `O(n²)` brute force per `R-N4`!), up to `10` steps. Define `c_n^{A2_grid228}` as the best exact defect over all `228` centers. (`--smoke-test` includes a toy timing probe on `n ∈ [120, 151]` to verify fast runtime before sealing per `R-N4`!)
- Select **4 `B2` cliff integers** deterministically: the **4** lowest-`c_n^{A2_grid228}` integers in `[1100, 1600]` subject to pairwise spacing `|n_i - n_j| ≥ 50` (ties broken by smaller `n`).

### 4.3 Matched-Budget Optimization (`1:1` Seed Parity in B1 + Calibration Controls in B2 — `T2-B5`, `T2-B6`, `T2-N5`, `R1`, `R-N5`)
- **Sub-arm B1 (`4` `D_6`-reachable integers × (`6` strict `D_6` + `6` unconstrained) = `48` runs, exact `1:1` matched budget per `T2-N5`):**
  - **`6` Strict `D_6`-Equivariant Seeds per Integer:** Exact `D_6` fundamental-wedge parameterization (`(0,0)` fixed, `k_axis` 1-DOF points on the `0°`/`30°` rays, `k_gen` 2-DOF points in the open `30°` wedge, lifted via the exact 12-element dihedral group `D_6`), starting from: (0) exact origin `D_6` shell, (1) radially compressed shell `0.995`, (2) wedge-armchair boundary shift, (3–5) 3 deterministic wedge perturbations `σ ∈ {0.015, 0.03, 0.05}`. Each runs **`35` `D_6`-equivariant SLTP iterations** + **`60`-eval L-BFGS-B active-set polish** (`R-N5`).
  - **`6` Unconstrained Symmetry-Breaking Seeds per Integer:** Starting from: (0) best `grid228` shifted $A_2$ cut, (1–2) symmetry-breaking kicks on the `D_6` shell `σ ∈ {0.02, 0.05}`, (3–4) belt-hole / armchair-shifted $A_2$ disks (`T2`), (5) Reuleaux-3 / shear-band cut (`T3`). Each runs **`35` unconstrained SLTP iterations** + **`60`-eval L-BFGS-B active-set polish** (`R-N5`).
- **Sub-arm B2 (`4` deepest `grid228` cliff integers × `6` unconstrained seeds = `24` runs) + Mandatory Calibration Control (`2` exposed non-`N_confirm` references × `6` seeds = `12` runs, `T2-B6`, `R1`):**
  - Identical `6` unconstrained seed families × `35` SLTP iterations + `60`-eval active-set polish on the 4 B2 cliff integers AND on **2 exposed non-`N_confirm` calibration references** (`n = 506` and `n = 697`), comparing our `6`-seed × `35`-iter budget directly against the hard-coded audited reference constants **`c_ref(506) = 0.24847077629849`** (Cycle 18 `kick_2` exact brute force) and **`c_ref(697) = 0.28967495341391931`** (Cycle 20 `c2` exact) to quantify any finite-budget shortfall (`R1`)!

### 4.4 Ordered Pre-Registered Decision Gates (Arm B — `T2-B6`, `T2-N4`)
- **Sub-arm B1 (`H_C22-8`):**
  1. **`FALSIFY_H_C22_8_SymmetryBrokenAll4 [E]`:** On all `4 / 4` B1 integers, `c_best_unconstrained - c_best_D6 ≥ +1e-4`, AND each unconstrained winner has approximate symmetry order `|G_tol| ≤ 2` (`[E]`) or `n_rat_1e7 ≥ 1`.
  2. **`SUPPORT_H_C22_8_D6PeakSurvives [E]`:** On at least `1` of the 2 `B1_peaks`, `c_best_unconstrained - c_best_D6 < 1e-4`, **AND** the `D_6` winner satisfies `zero_rattler_robust == True` (`1e-8`, `1e-7`, `1e-6`), **AND** Stage-2 float diagnostic returns `stage2_status == "ok"` with `E+ = ∅` and SVD rank `2n - 3` (spectral gap `≥ 10^6`). *(Any `solver_unknown` causes SUPPORT to fail per `T2-N4`!)*
  3. **`INCONCLUSIVE_D6_RattlerOrTie [E]`:** Otherwise.
- **Sub-arm B2 (`H_C22-4` vs `H_C22-5`, Calibration-Anchored per `T2-B6`):**
  Let `c_bar_cliff = mean(c_best(n_j))`, `c_min_cliff = min(c_best(n_j))`, and `Δ_above_A2 = mean(c_best(n_j) - c^{A2_grid228}(n_j))`.
  1. **`CERTIFIED_HIGH_CLIFF_FLOOR_H_C22_5 [V/E]`:** `c_bar_cliff ≥ 0.250` **AND** `c_min_cliff ≥ 0.220` (genuine certified `[V]` lower bounds supporting `H_C22-5`).
  2. **`BEST_FOUND_BELOW_0220_E [E]`:** `c_bar_cliff < 0.220` (explicitly reported as a budget-calibrated `[E]` best-found observation alongside the `n = 506 / 697` calibration shortfall and `Δ_above_A2`, NOT a deductive proof that `c_n < 0.220`!).
  3. **`INCONCLUSIVE_IntermediateBand [E]`:** Otherwise (`c_bar_cliff ∈ [0.220, 0.250)` or `c_min_cliff < 0.220` with `c_bar_cliff ≥ 0.250`).

---

## 5. Runtime Budget & Provenance

- **Non-binding expected runtime (`T2-B5`):** ~3–7 minutes wall-clock across local CPU workers (total: `36` Arm A runs + `48` Arm B1 runs + `36` Arm B2+calibration runs = `120` deterministic runs; `--smoke-test` `< 5s`).
- **Provenance metadata (`meta`):** `spec_id = "cycle22-vacancy-d6-cliff-v2"`, `git_head_sha`, `spec_sha256`, `script_sha256`, `opened_inputs`, `confirm_peeks = 1`, `start_utc`, `end_utc`, `elapsed_sec`, `smoke_test = false`.
