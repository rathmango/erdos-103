# Cycle 22 Track 2 Pre-Registered Specification (`cycle22-vacancy-d6-cliff-v1`)

- **Spec ID:** `cycle22-vacancy-d6-cliff-v1`
- **Status:** Draft v1 for Phase 1 Independent Pre-Seal Audit (to be co-sealed in git with `experiments/audit_c22_vacancy_d6_cliff.py` prior to any sealed execution per `assay I4.a`)
- **Primary Script:** `experiments/audit_c22_vacancy_d6_cliff.py`
- **Result Outputs (post-seal only):**
  - `experiments/results/cycle22_vacancy_d6_cliff.json`
  - `experiments/results/cycle22_vacancy_d6_cliff_coords.json.gz`
- **Holdout Isolation (`assay I5.c`, `I9.d`):**
  - `N_confirm = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` is strictly off-limits (`confirm_peeks = 1` preserved).
  - Every file read in `audit_c22_vacancy_d6_cliff.py` MUST go through a single tracked helper `open_tracked(path)` that asserts `"cycle19"` is absent from `os.path.abspath(path)`, asserts every target integer satisfies `n not in N_CONFIRM`, and logs `{path, bytes, sha256}` dynamically into `meta.opened_inputs`.
  - Permitted inputs only:
    - Sealed mode: `experiments/results/cycle20_u8_highprec_coords.json.gz` (Arm A targets `217 c0` and `697 c2` only).
    - Pre-seal `--smoke-test` mode: `experiments/results/cycle15_sltp_pilot.json` (exposed `n = 127, a2_disk_0`) + synthetic `n = 151` (`1 + 6·25`), writing **zero** files.

---

## 1. Scientific Questions & Competing Hypotheses

This pre-registered empirical audit cleanly separates three open empirical questions identified in Cycle 22's Two-Stage Abduction Debate (`docs/debates/cycle22_abduction_debate.md`):

1. **Arm A (`H_C22-7` Artifact vs `H_C22-1` / `H_C22-3` Intrinsic Rattlers):**
   Are the 9 rattlers on Cycle 20's `217 c0` (6 extreme-hull + 3 interior) and the 13 rattlers on Cycle 20–21's `697 c2` merely an SLTP continuous-solver basin-trapping artifact (`H_C22-7`), or do rattlers persist / resist discrete vacancy-relocation surgery (`H_C22-1` / `H_C22-3`)?
2. **Arm B1 (`H_C22-8` Sparse $D_6$ Closed-Shell Uniqueness vs Spontaneous Symmetry Breaking):**
   At steelman $D_6$-compatible integers $n = 1 + 6m \in [1100, 1600]$ (the top-2 origin-$D_6$ peaks and bottom-2 origin-$D_6$ cliffs in `[1100, 1600]`), can a 0-rattler rigid $D_6$-symmetric shell survive unconstrained symmetry-breaking optimization (`H_C22-8`), or do asymmetric ($C_1/C_2$) or rattler-bearing configurations strictly beat every $D_6$-equivariant optimum?
3. **Arm B2 (`H_C22-4` Post-Gauss Decay vs `H_C22-5` Sustained $\ge 0.22$ Cliff Floor):**
   On the 4 deepest **true all-shift $A_2$ cliffs** in `[1100, 1600]` (eliminating Cycle 19 Caveat `K1`'s single-origin baseline artifact), does the best certified second-order defect $c_n$ decay below `0.220` (`H_C22-4`, tracking $O(n^{-1/6})$ Gauss-circle shrinkage) or remain $\ge 0.250$ mean / $\ge 0.220$ min (`H_C22-5`)?

---

## 2. Exact Certification Oracles (`assay I5.d`)

Every final reported configuration `P` in Arm A and Arm B MUST be certified by an **independent exact dyadic-integer all-pairs oracle** (`Q = 2^40`):
1. Quantize `P_int = round(P * 2^40)` as exact Python integers; compute exact all-pairs `min_d2_int = min_{i < j} ((x_i - x_j)^2 + (y_i - y_j)^2)` and `max_d2_int = max_{i < j} ((x_i - x_j)^2 + (y_i - y_j)^2)` (exact integer brute force over all $\binom{n}{2}$ pairs — fast via chunked int64/object-array or exact 2-word split verified to match `Fraction`!).
2. Require `min_d2_int > 0`; define exact scale-invariant ratio diameter $D_{\text{ratio}} := \sqrt{\text{max\_d2\_int} / \text{min\_d2\_int}}$ (evaluated via exact `Decimal`/`mpmath` at 50 digits) and exact defect $c_{\text{exact}} := \sqrt{\frac{2\sqrt{3}}{\pi} n} - D_{\text{ratio}}$. Also verify strict unit separation on rescaled `P_norm = P_int / sqrt(min_d2_int)` (and store `P_int`, `Q = 2^40`, `min_d2_int`, `max_d2_int` for audited best/improving configurations in `_coords.json.gz`).
3. **Rattler & Rigidity Classification (`[E]`):**
   - Active contact tolerance on normalized coordinates `P_norm`: struts `d <= 1 + 1e-7`, cables `d >= D_ratio - 1e-7` (sensitivity cross-check also logged at `1e-8` and `1e-6`, with exact minimum inactive core gaps reported!).
   - **Stage-1 Rattler Peeling:** Iteratively remove any vertex `p` whose active unit-strut + diametral-cable contact vectors fail positive 2D spanning (`deg_active < 3` or strict open half-plane escape via HiGHS LP) until fixed-point core `S_1` stabilizes. Record `n_stage1_rattlers = n - |S_1|`.
   - **Exact Convex-Hull Rattler Partition:** Compute exact strict extreme vertices `ext(A)` on integer `P_int` (2D Andrew monotone chain with exact integer cross product — zero floating-point degeneracy!) and classify every Stage-1 rattler into:
     * `n_rattlers_extreme_hull` (`p ∈ ext(A)`),
     * `n_rattlers_frontier_non_extreme` (`p ∈ ∂conv(A) \ ext(A)`, exact collinear boundary test),
     * `n_rattlers_strict_interior` (`p ∈ A \ ∂conv(A)`).
   - **Stage-2 Core Rigidity Diagnostic (on improving / 0-rattler / $D_6$ winners):** Bilateral rigidity rank `rank(M_core)` vs `2|S_1| - 3`, HiGHS `E+` unilateral flex check (`box = 1.0`, matching Cycle 19 B3), and exact `O(2)` symmetry-group order `|G(A)|` (within distance tolerance `1e-5` on pairwise-distance / centroid-radius signatures).

---

## 3. Arm A — Vacancy-Relocation Surgery on `217 c0` and `697 c2`

### 3.1 Inputs & Exact Baseline Anatomy
- Load exact integer coordinates `(P_int, Q = 10^85)` from `experiments/results/cycle20_u8_highprec_coords.json.gz` for:
  - `217 c0` (`C15_n217_a2_reul3_1`): baseline `c_217_base = 0.36919551451036866` (`|S_1| = 208`, `9` rattlers).
  - `697 c2` (`C16_n697_a2_disk_02`): baseline `c_697_base = 0.28967495341391931` (`|S_1| = 684`, `13` rattlers).
- First compute and log the **exact integer convex-hull rattler partition** (`extreme_hull`, `frontier_non_extreme`, `strict_interior`) for both `217 c0` and `697 c2` (expecting `6 extreme_hull + 0 frontier + 3 strict_interior` on `217 c0`, matching Opus's independent Paper 2 check!).

### 3.2 Deterministic Surgery Protocol (`16` Seeds per Target, Fixed RNG Seeds `0..15`)
Starting from the isolated rigid core `S_1` (`|S_1| = n - r`, deleting all `r` Stage-1 rattlers):
1. **Candidate Pocket Generation:**
   - Compute exact Voronoi/Delaunay vertices of `S_1` inside `diamHull(S_1)` plus dense angular boundary pockets along `∂conv(S_1)` (midpoints & outward sagitta sites of hull edges of length `> 1.05`) ranked by clearance `min_{q ∈ S_1} dist(z, q)` subject to `max_{q ∈ S_1} dist(z, q) ≤ D_base * 1.02`.
2. **16 Deterministic Surgical Families per Target (`n = 217` and `n = 697`):**
   - **Seeds 0–3 (Pure Boundary-Pocket Re-insertion):** Re-insert all `r` deleted rattlers sequentially into top maximum-clearance exterior boundary indentations around `∂conv(S_1)` (with deterministic angular diversity penalties `0.0, 0.3, 0.6, 1.0`).
   - **Seeds 4–7 (Hybrid Interior-Delaunay + Boundary Re-insertion):** Place `floor(r/2)` points into highest-clearance interior Delaunay voids and `ceil(r/2)` into exterior boundary pockets, with deterministic jitter `σ ∈ {0.0, 0.02, 0.05, 0.08}`.
   - **Seeds 8–11 (Core-Relaxed Global Annealing):** Delete all `r` rattlers, apply radial inward compression + tangential shear kick (`0.03–0.08`) to `S_1`, re-insert `r` points in greedy max-clearance sites of the relaxed core, then run multi-stage SLTP.
   - **Seeds 12–15 (Sequential Delete-1 / Insert-1 + Armchair-Shift Surgery):** Iteratively relocate rattlers one by one (with intermediate 15-step SLTP relaxations) plus two fresh non-`c0`/`c2` armchair-shifted `A_2` controls (no inheritance from `S_1`).
3. **Optimization & Polish per Seed:**
   - Deterministic SLTP loop (smooth log-sum-exp warm-start + trust-region linear-programming diameter minimization with HiGHS `highs-ds` / IPM fallback, `time_limit = 5s` per LP call, up to `120` SLTP iterations for `n = 217` and `80` for `n = 697`) + final active-set L-BFGS-B polish + exact `Q = 2^40` oracle certification + Stage-1/Stage-2 audit.

### 3.3 Ordered Pre-Registered Decision Gates (Arm A)
Let `c_base(217) = 0.36919551451036866`, `c_base(697) = 0.28967495341391931`, improvement threshold `Δ_imp = 1e-5`, strict-tie guard `Δ_guard = 1e-7`. Evaluate in strict order:
1. **`PASS_H_C22_7_ZeroRattlerImprovement`:** For at least one target `n ∈ {217, 697}`, some surgical run achieves `c_exact ≥ c_base(n) + 1e-5` **AND** `n_stage1_rattlers == 0` (`|S_1| = n`).
2. **`KILL_H_C22_7_RattlersPersistOnImprovement`:** At least one surgical run achieves `c_exact ≥ c_base(n) + 1e-5`, **AND every** improving run (`c_exact > c_base(n) + 1e-7`) across both targets retains `n_stage1_rattlers ≥ 1`.
3. **`KILL_H_C22_7_CoreUnbeaten`:** Zero surgical runs achieve `c_exact ≥ c_base(n) + 1e-5` on either `217` or `697`.

---

## 4. Arm B — $D_6$ Closed-Shell Symmetry Breaking (`H_C22-8`) & All-Shift $A_2$ Deep-Cliff Scaling (`H_C22-4` vs `H_C22-5`) on `[1100, 1600]`

### 4.1 Deterministic Target Selection Inside `[1100, 1600]` (Zero Cherry-Picking)
1. **Origin-$D_6$ Shell Spectrum (`n ∈ [1100, 1600], n ≡ 1 mod 6`):**
   - Enumerate all `A_2` lattice points ordered by exact integer norm-squared `q(a, b) = a² + a b + b²`, grouping into complete `D_6`-orbits (sizes `1`, `6`, `12` — splitting `12`-orbits into two exact `C_6`-orbits by `b mod` parity only when needed to hit `n ≡ 1 mod 6`, prioritizing complete `D_6`-symmetric shells where possible!). Compute exact `c_n^{D6_origin}` for every `n ≡ 1 mod 6` in `[1100, 1600]`.
   - Select **4 `B1` integers** deterministically (greedy selection with pairwise spacing `|n_i - n_j| ≥ 50`):
     * Top **2** highest-`c_n^{D6_origin}` integers (`B1_peaks` — steelman $D_6$ closed shells),
     * Bottom **2** lowest-`c_n^{D6_origin}` integers (`B1_cliffs` — $D_6$ cliffs).
2. **True All-Shift $A_2$ Fundamental-Domain Baseline (`n ∈ [1100, 1600]`):**
   - For every integer `n ∈ [1100, 1600]`, evaluate `c_n^{A2_allshift}` over a `15 × 15` shift grid in the $A_2$ fundamental cell (plus the 3 Wyckoff centers: vertex `(0,0)`, edge midpoint `(1/2,0)`, triangle centroid `(1/2, 1/(2√3))`), taking the minimum-diameter `n`-point disk cut + exact diameter-peel refinement (eliminating Cycle 19 Caveat `K1`!).
   - Select **4 `B2` integers** deterministically: the **4** lowest-`c_n^{A2_allshift}` integers in `[1100, 1600]` subject to pairwise spacing `|n_i - n_j| ≥ 50`.

### 4.2 Matched-Budget Optimization Protocol (Arm B)
- **Sub-arm B1 (`4` integers × `12` seeds = `48` runs):**
  - **`4` Strict $D_6$-Equivariant Seeds per Integer:** Parameterize the packing strictly on the fixed origin `(0, 0)` plus `k_axis` points on the `0°`/`30°` symmetry rays (`1` DOF each) and `k_gen` general points in the open `30°` fundamental wedge (`2` DOFs each), lifted to all `n` points by the exact 12-element dihedral group `D_6` (`rot60` + reflection across x-axis). Optimize strictly inside the `D_6`-invariant subspace (reduced dimension `≈ n/6`, giving fast high-accuracy convergence!) from 4 deterministic seeds (pure origin $A_2$ shell, radially compressed shell, armchair-perturbed wedge, and multi-row wedge jitter), then certify full `n` points via exact `Q = 2^40` oracle + Stage-1/Stage-2 audit!
  - **`8` Unconstrained Symmetry-Breaking Seeds per Integer:** Same wall-clock / iteration cap per run, starting from: 2 optimal all-shift $A_2$ cuts (non-origin), 2 perturbed $D_6$ shells (tiny symmetry-breaking kick `σ = 0.02, 0.05`), 2 belt-hole / armchair-shifted $A_2$ disks (`T2`), and 2 shear-band / Reuleaux-3 cuts (`T3`), optimized via unconstrained SLTP + exact `Q = 2^40` oracle + exact `O(2)` symmetry order & Stage-1 rattler audit.
- **Sub-arm B2 (`4` true all-shift cliff integers × `8` unconstrained seeds = `32` runs):**
  - Same 8 unconstrained seed families (`T1` all-shift $A_2$, `T2` belt-hole / armchair, `T3` shear-band / Reuleaux-3, perturbed $A_2$ disks) + SLTP + exact `Q = 2^40` oracle + Stage-1 rattler audit.

### 4.3 Ordered Pre-Registered Decision Gates (Arm B)
- **Sub-arm B1 (`H_C22-8`):**
  1. **`FALSIFY_H_C22_8_SymmetryBrokenAll4`:** On all `4 / 4` B1 integers (including both $D_6$ steelman peaks), `c_best_unconstrained - c_best_D6 ≥ +1e-4`, AND each unconstrained winner has symmetry order `|G| ≤ 2` or `n_stage1_rattlers ≥ 1`.
  2. **`SUPPORT_H_C22_8_D6PeakSurvives`:** On at least `1` of the 2 $D_6$ steelman peaks, the best $D_6$-equivariant packing is unbeaten within `1e-4` by all unconstrained runs (`c_best_unconstrained - c_best_D6 < 1e-4`), **AND** has `n_stage1_rattlers == 0` **AND** exact Stage-2 rigidity (`E+ = ∅`, bilateral core rank `2n - 3`).
  3. **`INCONCLUSIVE_D6_RattlerOrTie`:** Otherwise (e.g., $D_6$ ties within `1e-4` while carrying rattlers or `E+ ≠ ∅`, or mixed peak/cliff outcomes).
- **Sub-arm B2 (`H_C22-4` vs `H_C22-5`):**
  Let `c_bar_cliff = mean(c_best(n_j) for j in 1..4)` and `c_min_cliff = min(c_best(n_j) for j in 1..4)`.
  1. **`PASS_H_C22_4_CliffDecay`:** `c_bar_cliff < 0.220` (confirming clear decay below Cycle 19's `0.2779` cliff mean at `[264, 928]`).
  2. **`PASS_H_C22_5_CliffFloorSustained`:** `c_bar_cliff ≥ 0.250` **AND** `c_min_cliff ≥ 0.220`.
  3. **`INCONCLUSIVE_IntermediateDrift`:** Otherwise (`c_bar_cliff ∈ [0.220, 0.250)` or `c_min_cliff < 0.220` with `c_bar_cliff ≥ 0.250`).

---

## 5. Runtime, Epistemic Tagging, & Provenance Rules

- **Compute budget:** Parallelized across local CPU workers; target wall-clock `≤ 180s` total (`--smoke-test` `≤ 5s`).
- **Epistemic tagging (`assay I1.a`):** Every exact dyadic-integer separation/diameter certificate `c_exact` on a concrete finite configuration is tagged `[V]`; optimizer superiority, jamming/rigidity LP classifications, and gate verdicts are tagged `[E]` (never claimed as global optimality proofs for `n ≥ 9`).
- **Seal provenance (`assay I4.a`):** `audit_c22_vacancy_d6_cliff.py` records `git_head_sha`, `spec_sha256`, `script_sha256`, `opened_inputs` (with SHA-256), `confirm_peeks = 1`, `smoke_test = false`, and wall-clock timestamps inside `meta`.
