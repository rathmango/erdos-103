# Spec 005: Cycle 30 `H2` (`n = 11`) Diagnostic Kill-Test & `n = 10..12` Oscillation Check

- Version: v1 (supersedes: none)
- Date (UTC): 2026-12-06T14:52Z
- Regime: `empirical` / computational feasibility kill-test (`domains-math.md`, `I4.a`, `I5.c`)
- Question: Can the subcore-projected global branch-and-bound + Lemma 3.1 rigidity-cylinder mechanism (`H2` / `M1` from Debate 003) plausibly certify `D(11)` and `h(11) = ∞` within standard-axiom Lean 4 (`<= 10^5` leaves) or compiled external B&B (`<= 10^7` leaves), and do the certified `n = 10, 12` representatives possess positive Lemma 3.1 local rigidity radii confirming candidate-level rigid–rattler–rigid oscillation?
- Hypothesis family: `H2` (subcore-projected B&B for `D(11)` / `h(11) = ∞`) vs `H1` / `M4` (curse of dimensionality across the `1/D_11 < √2/4` grid cliff + dual algebraic/rigidity barrier), converged in `research/debates/003-cycle30-reassessment-abduction.md` and authorized as Option 1 in `research/decisions/006-cycle30-reassessment-decision.md`.
- Inputs:
  - Sealed tracked input (`research/seals/005-cycle30-h2-killtest.seal.json`): `Erdos103/Eleven.lean` (`minDiam 11 <= 1147/400`, `5 <= |extremePts A| <= 8`, step-1/2 hull chord filters, crossing-chords & thrackle theorems).
  - External audited read-only input (gitignored `papers_local/huang_2026/zenodo_v1/ppl083_results.json`, pinned SHA-256 `d4a1cf9ad9c1ffdcd9c5a215802b2261908f8799994d76d7afb9e03bc780eb8f`, verified `[V]` in `C029` / `Audit 005`): certified `n = 9, 10, 11, 12` algebraic/Newton-box configurations.
- Oracle / metric: Exact/high-precision algebraic elimination (`mpmath` `>= 250` digits + `sympy` exact resultant/LLL), exact rational Lemma 3.1 LP rigidity radii `R_10_cert^(f)`, certified Euclidean open-ball clearance `ε_max` in `F_1(B_10*, D_11*)`, exact canonical root counts `N_roots(11)` under zero-loss closed-cell domain decompositions, and calibrated Knuth (1975) unbiased tree-size estimator `N_leaves_est(11)` with bootstrap 95% confidence interval.
- Splits & Holdout Firewall (`I5.c`):
  - `explore = N_DEV` (`n ∈ {9, 10, 11, 12}`, strictly disjoint from `N_CONFIRM`; `explore_trials` incremented to `30` upon execution).
  - `confirm = N_CONFIRM = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` (`confirm_peeks = 1/1`, **SEALED / FORBIDDEN**; `evaluated_confirm_sizes = []`; `experiments/results/cycle19_witnesses_and_coords.json.gz` MUST NEVER be read, opened, or stat'd).
- Compute Budget Cap: Strictly `< 45 minutes` total wall-clock time.

## Pre-Registered Experimental Protocol

### Gate 1A — Exact Local Algebra, 10-Point Subcore Lemma 3.1 Rigidity (`R_10`), Rattler Open Ball (`ε`), & `n = 10, 12` Rigidity

1. **1A.1 (`B_10*` Exact Algebraic Elimination & `P_11(z)`):**
   - Load the `C029` certified `n = 11` Newton-box representative (`10`-point core `B_10*` with `12` unit edges, `6` diameter edges, `1` unit triangle, `d_f = 0`, Newton dim `5`, zero-contact rattler `vertex 2`).
   - Refine `B_10*` and `z_11* = D_11*^2` to `>= 250` decimal digits via arbitrary-precision Newton iteration on the exact active 18-edge system (`12` unit + `6` diameter edges).
   - Attempt exact minimal polynomial `P_11(z) ∈ Z[z]` derivation (via exact resultant/Groebner elimination of the 5-dimensional reduced contact system and/or PSLQ/LLL cross-checked algebraically) up to degree `<= 40`. Verify irreducibility (mod primes / over `Q`), unique Sturm root isolation in the `C029` Krawczyk box, and exact/high-precision satisfaction of all 18 active edges and strict `(1, z_11*)` separation of all inactive core pairs. Record exact algebraic degree (or `degree > 40 / [U]` if elimination does not close).
2. **1A.2 (`B_10*` Lemma 3.1 Positive-Spanning Local Rigidity Radii Across ALL `6` Diameter Frames):**
   - For each of the `6` diameter edges `e_f` (`f = 0..5`) of `B_10*`, normalize `B_10*` with `e_f` mapped to `(0, 0)` and `(1, 0)` (`8` moving core points = `16` coordinates, `17` remaining active constraints: `12` unit + `5` non-anchor diameter edges).
   - Solve all `32` exact positive-spanning LPs (`min Σ w_e` subject to `Σ w_e ∇h_e(B_10*) = ±e_k`, `w_e >= 0`) and construct **exact rational certified weights** `w_e ∈ Q_{\ge 0}` certifying `E_f + 8 R_10_cert^(f) Σ w_e < 1` against `B_10*` (reporting both normalized anchor-unit scale `R_10_cert^(f)` and equivalent `U = 2^25` grid-unit scale, alongside exact LP suprema `R_10_sup^(f)`).
   - Confirm `d_f(B_10*) == 0` and strictly proper Stiemke self-stress (`min ω / max ω > 0`).
3. **1A.3 (Rattler `p_11*` Open-Ball Free Space `B_ε(p_11*) ⊂ F_1(B_10*, D_11*)`):**
   - Compute exact clearances of the `C029` rattler `p_11*` (vertex 2) and optimize the Chebyshev center `p_11^opt ∈ F_1(B_10*, D_11*)` maximizing `ε(p) := min(min_{q ∈ B_10*} (‖p - q‖ - 1), min_{q ∈ B_10*} (D_11* - ‖p - q‖))`.
   - Certify an explicit rational center `p_11^cert` and exact positive disk radius `ε_cert > 0` such that every `p ∈ B_{ε_cert}(p_11^cert)` satisfies `1 < ‖p - q‖ < D_11*` for all `10` vertices `q ∈ B_10*` (rigorously certifying `D(11) = D_11* ⇒ h(11) = ∞` by uncountably many pairwise non-congruent distance profiles). Also check the area/diameter of the connected component of `F_1(B_10*, D_11*)` containing `p_11*`.
4. **1A.4 (`n = 10, 12` Local Rigidity Oscillation Check):**
   - Run the same Lemma 3.1 positive-spanning LP on the `C029` certified representatives for `n = 10` (`13` unit + `5` diam edges, `d_f = 0`, `|Sym| = 1`, `5` frames) and `n = 12` (`21` unit + `6` diam edges, `d_f = 0`, `|Sym| = 2`, `6` frames, `D² = 5 + 2√3`), certifying whether `R_10pt^(f) > 0` and `R_12pt^(f) > 0` on all diameter frames (local isolated minimizers, `0` rattlers).

### Gate 1B — Exact Domain Decomposition & Calibrated Knuth B&B Tree-Size Estimate at `n = 11`

1. **1B.1 (Exact Zero-Loss Cell-Grid Decomposition Enumeration at `n = 11`):**
   - At `n = 11`, `1 / D_11*^2 ≈ 0.1216205 < 1/8 = 0.125`, so Huang's `4 × 8` closed grid (`diag² = 1/8`) violates the 1-point-per-cell invariant.
   - Enumerate **EXACT** canonical root counts (after anchor normalization `(0,0),(1,0)`, Reuleaux lens `B(0,1) ∩ B((1,0),1)`, anchor/pair compatibility `near <= 1` and `far >= L_11 / U^2`, `y`-reflection `>= 5` of `9` moving points in upper half-plane, and `x`-mirror lex-min) under:
     - **Grid A (`5 × 10` closed square grid):** cell side `1/5`, `diag² = 2/25 = 0.08 < 0.12162` (at most 1 point per cell).
     - **Grid B (Minimum-cell adaptive closed-box covering of the Reuleaux lens with cell `diag² < 1 / D_11*^2`):** Specifically test the **tightest axis-aligned non-uniform closed-box partition** of `[0, 1] × [-√3/2, √3/2]` with box diagonal `< 1/D_11*` (e.g., `dx = 1/4, dy = √3/8 ≈ 0.2165` giving `diag² = 1/16 + 3/64 = 7/64 = 0.109375 < 0.12162` — a `4 × 8` rectangular grid!! — AND also compare against `5 × 10` and `4 × 8` square grid with `<= 2` points/cell!).
     - **CRITICAL INSIGHT CHECK (pre-registered fairness):** Note that the Reuleaux lens has height `[-√3/2, √3/2]` (total height `√3 ≈ 1.732`), NOT `[-1, 1]`! A `4 × 8` rectangular grid on `[0, 1] × [-√3/2, √3/2]` (or rational `[0, 1] × [-7/8, 7/8]` with `dy = 7/32 = 0.21875`, `diag² = 1/16 + 49/1024 = 113/1024 = 0.11035 < 0.12162`!) STILL has **only `4 × 8` cells** while preserving the **1-point-per-cell** invariant!! Testing BOTH `5 × 10` square AND `4 × 8` rational rectangular (`dx = 1/4, dy = 7/32`) guarantees we do NOT falsely kill `H2` due to a suboptimal grid choice!
   - Also compute the **exact cell count** and **exact canonical root count `N_roots(11)`** for BOTH Grid A (`5 × 10`) and Grid B (`4 × 8` rectangular `dx = 1/4, dy = 7/32`), plus test whether `Eleven.lean` hull-cardinality bounds (`5 <= |ext| <= 8`) prune any non-trivial fraction of roots at root level!
2. **1B.2 (`n = 9` Calibration of the Knuth Unbiased Tree-Size Estimator):**
   - Implement the exact Huang-style B&B engine (exact 5-sweep interval contractor + LP Farkas cut + widest-coordinate midpoint split + rigidity leaf detection) and run Knuth's (1975) unbiased random-walk tree-size estimator (`N_hat = N_roots * mean(2^{depth_i})`, choosing left/right child uniformly with prob `1/2` at each split) on **Huang's `n = 9` problem** (`N_roots = 15,873`, exact true leaves = `27,132`) with `N_cal = 2,000` seeded walks (seed `3009`).
   - Calibration check: `N_hat(9)` must agree with `27,132` within `±20%` (and its 95% CI must cover or closely bracket `27,132`) before trusting the `n = 11` estimate!
3. **1B.3 (`n = 11` Knuth Unbiased B&B Tree-Size Estimation on Tightest Grid):**
   - On the **tightest valid grid** (minimum exact `N_roots(11)` among Grid A and Grid B), run `N_knuth = 2,000` seeded uniform-root Knuth random walks (seed `3011`) with the exact same Huang-style 5-sweep interval contractor + LP Farkas cut + widest-coordinate midpoint split + `B_10*` rigidity-cylinder check (hard depth cap `D_max = 60` per walk; any walk hitting `D_max` is explicitly tallied in `n_depth_capped` / `n_unknown` and contributes `2^{D_max}` as a strict lower bound!).
   - Also run a focused **10-point subcore + `Eleven.lean` hull-filter diagnostic** (`5 <= |ext| <= 8` feasibility check on boxes) on a 200-root stratified subsample to quantify whether hull constraints materially reduce depth.
   - Report:
     - Exact deterministic `N_roots(11)` (and root-level interval closure fraction `p_root_close`, active root count `N_active = (1 - p_root_close) * N_roots`),
     - Depth distribution (`median`, `p75`, `p90`, `p95`, `max`, `n_depth_capped`),
     - Unbiased Knuth leaf estimate `N_leaves_est(11)` with bootstrap 95% CI and **strict lower-bound quantiles** (e.g., `N_roots * median(2^d)` / trimmed estimator immune to heavy-tail variance).

## Pre-Registered PASS / KILL Gates

- **Gate 1A (`B_10*` Rigidity & Rattler Open Ball):**
  - **PASS** iff `B_10*` has `d_f == 0`, strictly proper Stiemke self-stress, **certified Lemma 3.1 radius `R_10_cert^(f) >= 1e-4` (normalized anchor units) across ALL `6` diameter frames**, AND the rattler free space contains a certified open disk `B_{ε_cert}(p_11^cert) ⊂ F_1(B_10*, D_11*)` with **`ε_cert >= 1e-3`** (unit-separation scale).
  - **KILL `H2`** immediately otherwise.
- **Gate 1B (Combinatorial / B&B Tree-Size Feasibility on Tightest Valid Grid):**
  - **Calibration prerequisite:** `n = 9` Knuth calibration must fall within `±20%` of `27,132` (`[21,706, 32,558]`) with `n_depth_capped == 0`.
  - **PASS (Lean 4 track):** Gate 1A PASS AND tightest-grid `N_leaves_est(11) <= 10^5` AND `n_depth_capped == 0`.
  - **PASS (External compiled C/Rust B&B track only, Lean track KILLED):** Gate 1A PASS AND `10^5 < N_leaves_est(11) <= 10^7` AND `n_depth_capped / N_knuth < 0.01`.
  - **HARD KILL (`H2` KILLED ENTIRELY — both Lean 4 and compiled external B&B):**
    - Deterministic `N_roots(11) > 10^7` on the tightest valid grid, **OR**
    - Knuth estimate `N_leaves_est(11) > 10^7` with lower-bound confirmation (either bootstrap 95% lower bound `> 10^7`, OR `>= 1%` of walks hitting `D_max = 60`, OR median walk depth `>= 25` among active roots yielding `N_active * 2^{median_depth} > 10^7`).

## Parity, Unknowns & Verification Rule

- **Persisted outputs:** Write full structured results JSON to `experiments/results/cycle30_h2_killtest.json` (plus any exact algebraic/LP certificates for `B_10*`, `n = 10, 12`, and `p_11^cert`). Keep all scripts deterministic with fixed seeds (`3009`, `3011`).
- **Unknown handling (`I6`):** Explicitly report `n_unknown` (including any `n_depth_capped` Knuth walks, any LP failure, or unresolved `P_11(z)` if degree `> 40`).
- **Independent `L3` Verification (`I2`):** After execution, dispatch the unexposed `L3` Verifier (`Claude Code Opus xhigh`) to independently re-verify Gate 1A (exact `B_10*` algebra, Lemma 3.1 radii on all 6 frames, rattler disk `ε_cert`, `n = 10, 12` rigidity) and Gate 1B (exact `N_roots(11)` counts for Grid A & Grid B, `n = 9` calibration, and `n = 11` Knuth tree-size lower bound / kill verdict) before promoting any claim to `[V]` in `research/ledger.md`.
