# Pre-Registered Spec — Cycle 17 Multi-Body Unilateral & Second-Order Collective Jamming Census (`H4a`)

**Spec ID:** `cycle17-h4a-jamming-v3` *(final pre-seal revision resolving Opus Phase 1 findings `F6.1`–`F6.10` and `v2` re-audit blockers `B1`–`B3` + minor notes `m1`–`m4`)*  
**Branch:** `research/cycle17`  
**Regime (`assay` `I5.a`):** Read-only empirical diagnostic census on committed repository point-set archives (`experiments/results/*.json`), paired with scale-free exact dyadic `Fraction` finite-move and non-congruence certification (`[V]` for every certified collective release witness).  
**Sealing Rule (`assay` `I4.a`):** This final `v3` spec and the complete runnable audit script `experiments/audit_c17_multibody_jamming.py` will be git-committed BEFORE generating `experiments/results/cycle17_h4a_jamming_census.json`.  
**Pre-Seal Exposure Disclosure (`assay` `I4.a` / `I5.c`, Opus `m4`):** During Phase 1 numerical feasibility testing of the `v1` and `v2` drafts, Stage-1 peeling counts and Stage-2 `|E⁺|` diagnostics were observed on the 5 Cycle 16 Tier-A winners (`n ∈ {331, 506, 697, 902, 1057}`) and 4 Cycle 15 Tier-A winners (`n ∈ {127, 129, 217, 331}`). Because this census has no PASS/KILL decision gate and operates as an exploratory/certification audit over already-committed archives, these pre-seal feasibility checks are explicitly recorded here rather than hidden.

---

## 1. Research Question

Single-vertex escape LPs and bilateral contact-matrix ranks (`rk(R) = 2|S|`) are both blind to coupled `k`-body unilateral shearing modes (`k ≥ 2`). Precisely mirroring `Tensegrity.collective_linear_release_h_eq_top` (`F6.8`), a non-constant velocity field `v` forces `h(n) = ⊤` on an `n`-minimiser when every unit strut satisfies `⟨p - q, v(p) - v(q)⟩ ≥ 0` AND every diametral cable satisfies `⟨p - q, v(p) - v(q)⟩ < 0 ∨ v(p) = v(q)` (a zero-slack cable with `v(p) ≠ v(q)` lengthens at `O(t²)`).

This census audits our archived point sets across a **canonical, gauge-invariant 3-stage rigidity hierarchy** to answer:
1. **Q1 (Multi-Body Unilateral Slack Prevalence):** After removing all strictly individually escapable rattlers (`Stage 1`), how often do KKT-certified post-crossover packings (`Tier A`, `n ∈ {127, 129, 217, 331, 506, 697, 902, 1057}`) possess a nonempty gauge-invariant positive-slack edge set `E⁺` (`Stage 2`, iterated `σ`-capped LP completion) admitting an exact-`Fraction` certified collective finite release move?
2. **Q2 (Completely Unilaterally Jammed Post-Crossover Packings):** Among all 71 eligible runs in `Tier A`, does **any** packing achieve `n_stage1_rattlers == 0`, `|E⁺| == 0`, and trivial bilateral tight-framework kernel (`nullity_bilateral == 0`)?
3. **Q3 (Bilateral Tight-Kernel & `v`-Dependent Second-Order Diagnostic):** On the canonical tight framework `G_tight := (S_1, E(S_1) \ E⁺)`, what is the relative-threshold bilateral kernel dimension `nullity_bilateral := 2|S_1| - rank(R_norm) - 3`, and when `nullity_bilateral > 0`, what is the `v`-dependent second-order blocking-stress margin across the SVD basis plus a deterministic seeded sample of `1000` unit flex directions in `ker(R_norm) ∩ 𝔰𝔢(2)⊥`?

---

## 2. Stratified Archive Universe & Exact Schema (`F6.7`, `assay` `I5.e`)

All coordinates are loaded read-only from committed repository JSONs (no new optimization):

- **Tier A (Primary — KKT-Certified High-Precision SLTP Archive, `tol_primary = 1e-9`):**
  - Exact eligibility filter: `run["kkt"]["kkt_certified"] == True` AND `run["exact_oracle"]["strictly_unit_separated"] == True`, reading coordinates from `run["pts"]`.
  - Exact universe (`71` runs total):
    - `experiments/results/cycle15_sltp_pilot.json`: all `28` eligible runs (`n ∈ {127, 129, 217, 331}`).
    - `experiments/results/cycle16_h5_scaling.json`: all `43` eligible runs (`n ∈ {331, 506, 697, 902, 1057}`; the `4` runs with `kkt_certified == True` and `strictly_unit_separated == False` are excluded per filter and explicitly recorded in metadata).
  - **Cross-file & Winner Definitions (`F6.7`):**
    - Every one of the `71` runs is audited individually (`assay` `I4.e`).
    - Per-file Tier-A winner is the maximum `exact_oracle.c_n_ratio_exact` among eligible Tier-A runs for each `(file, n)` (`9` per-file Tier-A winners: `127, 129, 217, 331` in C15; `331, 506, 697, 902 [a2_disk_06], 1057` in C16).
    - Cross-file `n = 331` overall winner is `max` across both files (`C15 a2_disk_1`, `c_331 = 0.34706`).
    - Non-Tier-A reference witness `C16 n = 902 a2_reul3_09` (`c_902 = 0.21783`, `strictly_unit_separated == True`, `stress_ok == False` with `stress_inf_res = 1.91e-10`, `motzkin_ok == True`, `valid_converged == False`, stop reason `r_below_r_min`) is audited and reported in a dedicated **supplemental non-KKT row**, never pooled into Tier A denominators.
- **Tier B (Secondary — Exploratory Small/Medium-`n` Archive, reported separately, `tol_B = 1e-7`):**
  - `cycle02_refined_n9_20.json` (`n = 9..20`, `12` packings, key `best_coords`),
  - `cycle05_probe_n21_40.json` (`14` present `n` values; `24, 30, 31, 32, 37, 38` absent and explicitly reported as `n_absent_c05 = 6`, key `best_coords`),
  - `cycle06_probe_n43_50.json` (`n = 43..50`, `8` packings, key `best_coords`),
  - `cycle08_probe_n51_62.json` (`n = 51..62`, `12` packings, key `best_coords`),
  - `cycle14_gate1a_postcrossover.json` (`census_125_134`: `n = 125..134`, `10` packings, key `pts`, explicitly flagged `slsqp_ok == False` on all 10 entries and noting overlap at `n = 127, 129` with Tier A).
  - Tier B is strictly labeled `[E]`/`exploratory_slsqp_tol` and never pooled with Tier A denominators.

---

## 3. Canonical 3-Stage Rigidity & Exact-`Fraction` Certification Algorithm (`F6.1`–`F6.10`, `B1`–`B3`, `m1`–`m3`)

For every packing `P = {p_0, ..., p_{n-1}}`:

1. **Unit-Normalized Active Graph & Tolerance Ladder (`F6.9`, `m3`):**
   - Compute exact float `min_d = min_{i<j} ‖p_i - p_j‖`, `max_d = max_{i<j} ‖p_i - p_j‖`.
   - Active struts `E_s = {(i, j) : i < j, d_ij ≤ min_d + tol}`, active cables `E_c = {(i, j) : i < j, d_ij ≥ max_d - tol}`, with `tol = 1e-9` (Tier A) or `1e-7` (Tier B).
   - **Unit-vector orientation (`m3`):** For any ordered pair `(i, j)`, define the unit vector pointing from `j` to `i`:
     $$u_{ij} := \frac{p_i - p_j}{\|p_i - p_j\|}, \qquad u_{ji} = -u_{ij}, \qquad \|u_{ij}\| = 1.$$
     For an edge `e = (i, j)` (`i < j`), the unilateral first-order slack operator `G` acting on a velocity field `v ∈ ℝ^{2|S|}` is:
     $$(G v)_e := \begin{cases} \langle u_{ij}, v_i - v_j \rangle & e = (i, j) \in E_s, \\ -\langle u_{ij}, v_i - v_j \rangle & e = (i, j) \in E_c. \end{cases}$$
   - Sensitivity ladder audited on all `9` per-file Tier-A winners: `tol ∈ {1e-11, 1e-10, 1e-9, 1e-8, 1e-7}`.

2. **Solver Fallback Chain & `n_unknown` Policy (`F6.10`, `B1`):**
   - Every LP uses `scipy.optimize.linprog` with **HiGHS default feasibility tolerances** (NOT `1e-10`) and `time_limit = 10.0` through the 3-step deterministic fallback chain:
     1. `method="highs-ds"` (default presolve & tolerances),
     2. `method="highs-ipm"` (default tolerances),
     3. `method="highs-ds"` with `options={"presolve": False}`.
   - Record `solver_method_used` and `fallback_used` (`True` whenever step 2 or 3 is needed) per run/stage.
   - If all three steps fail, record status `"solver_unknown"` and increment `n_unknown` (never dropped from denominators or treated as zero, `assay` `I6.c`).

3. **Stage 1 — Order-Invariant Strict Max-Min-Slack Single-Vertex Peeling (`F6.1`, `m3`):**
   - At round `r` on active set `S_r`, test every vertex `i ∈ S_r` simultaneously:
     - If `i` has `0` active contacts in `S_r`, mark `i` as a Stage-1 rattler.
     - Otherwise, orient every incident contact edge with `i` first (`u_{ij} = (p_i - p_j) / ‖p_i - p_j‖`) and solve the 3-variable LP in `(v_x, v_y, δ) ∈ [-1, 1]² × [0, 1]`:
       $$\max\, \delta \quad \text{s.t.}\quad \langle u_{ij}, v \rangle \ge \delta \;\;(\forall \text{ incident strut } \{i,j\} \in E_s(S_r)), \qquad -\langle u_{ij}, v \rangle \ge \delta \;\;(\forall \text{ incident cable } \{i,j\} \in E_c(S_r)).$$
     - Mark `i` as a strict single-vertex rattler iff `δ* > 1e-9` (unit-normalized).
   - Peel all marked vertices in round `r` simultaneously; repeat until a round peels `0` vertices, yielding the unique, monotone, order-invariant fixed point `S_1` (`n_stage1_rattlers = n - |S_1|`, recording per-round counts `[r_1, r_2, ...]`).
   - *Note (`F6.4`):* Zero-slack tangential escapes (e.g., antipodal 2-contact vertices with `δ* = 0` escaping at `O(t²)`) are NOT peeled in Stage 1 and are captured in Stage 3 (`nullity_bilateral`).

4. **Stage 2 — Iterated `σ`-Capped Bounded-Slack LP Completion & Canonical Witness Extraction (`F6.2`, `F6.3`, `F6.6`, `B1`, `B2`, `m1`, `m2`):**
   - **Primary gauge-invariant positive-slack edge set `E⁺` (`B1`):**
     - Initialize `E⁺ := ∅` on `(S_1, E(S_1) = E_s(S_1) ∪ E_c(S_1))`.
     - Repeat completion rounds until convergence:
       - Let `U := E(S_1) \ E⁺` be the remaining undecided edges. If `U = ∅`, stop.
       - Solve the `σ`-capped LP over `v ∈ [-B, B]^{2|S_1|}` (primary box `B = 10.0`) and `σ_e ∈ [0, 1]` (`e ∈ U`):
         $$\max_{v, \sigma} \sum_{e \in U} \sigma_e \quad \text{s.t.}\quad (G v)_e \ge 0 \;\;(\forall e \in E(S_1)), \qquad (G v)_e \ge \sigma_e \;\;(\forall e \in U), \qquad 0 \le \sigma_e \le 1.$$
       - Let `E_new := {e ∈ U : σ_e* > τ_σ}` with primary threshold `τ_σ = 1e-6` (strictly above HiGHS's `1e-7` feasibility tolerance).
       - Record `n_fractional_sigma := #{e ∈ U : 1e-6 < σ_e* < 1 - 1e-6}` (accumulated across rounds).
       - If `E_new = ∅`, stop; otherwise set `E⁺ ← E⁺ ∪ E_new` and continue.
     - **Primary gauge-invariant Stage-2 outputs:** `|E⁺|`, `|V(E⁺)|` (number of vertices in `S_1` incident to `E⁺`), `n_completion_rounds`, and `n_fractional_sigma`.
     - **Sensitivity stability check (`[E]`, `B1`):** On all `9` per-file Tier-A winners (at `tol = 1e-9`), additionally report `|E⁺|` across the `(B, τ_σ)` grid `B ∈ {1.0, 10.0}` × `τ_σ ∈ {1e-7, 1e-6, 1e-5}`.
   - **Single Canonical Witness Extraction Rule (`B2`):**
     - If `|E⁺| == 0`, set `|M_canon| = 0` and skip witness extraction and finite-move certification.
     - If `E_c(S_1) ⊆ E⁺` (every active cable can simultaneously strictly shrink), set `kkt_anomaly = True`, skip anchor pinning and finite-move certification, and flag this run explicitly.
     - Otherwise (`|E⁺| > 0` and `E_c(S_1) \ E⁺ ≠ ∅`):
       - Choose the **canonical anchor pair `(a, b)`** as the longest cable in `E_c(S_1) \ E⁺`, breaking ties by lexicographically smallest index pair `(a, b)` (`a < b`). Pinning the two endpoints of a tight cable fixes the 3-DOF planar rigid-motion gauge (do NOT pin a third vertex).
       - Compute the canonical minimum-`L1` witness `v_canon` by solving the LP:
         $$v_{\text{canon}} := \arg\min_{v \in \mathbb{R}^{2|S_1|},\, t \ge 0} \sum_{i \in S_1} (t_{i,x} + t_{i,y})$$
         subject to `-t_{i,x} ≤ v_{i,x} ≤ t_{i,x}`, `-t_{i,y} ≤ v_{i,y} ≤ t_{i,y}`, `(G v)_e ≥ 0` for all `e ∈ E(S_1)`, `(G v)_e ≥ 1` for all `e ∈ E⁺`, and `v_a = v_b = (0, 0)`.
       - Define the secondary convention-dependent descriptor `M_canon := {i ∈ S_1 : ‖v_canon[i]‖_2 > 1e-6 * max_j ‖v_canon[j]‖_2}` and record `|M_canon|` (explicitly labeled as a convention-dependent descriptor of the canonical anchor + `L1` tie-break, distinct from the gauge-invariant primaries `|E⁺|` and `|V(E⁺)|`).
   - **Scale-Free Exact-`Fraction` Finite-Move & Non-Congruence Certification (`F6.6`, `m1`, `m2`):**
     - Whenever `v_canon` is obtained:
       - Convert every original coordinate `p_i` (`i ∈ {0, ..., n-1}`) to exact binary float `Fraction(p_{i,x}), Fraction(p_{i,y})`.
       - Construct the exact rational direction `v_rat` on all `n` points: set `v_rat[i] := (0, 0)` for all Stage-1 rattlers `i ∉ S_1` and all `i ∈ S_1 \ M_canon`, and `v_rat[i] := (Fraction(v_canon[i,x]), Fraction(v_canon[i,y]))` normalized by `max_j ‖v_canon[j]‖_2` for `i ∈ M_canon`. **All `n` points (including Stage-1 rattlers) remain in the exact all-pairs check.**
       - Over the exact rational ladder `ε ∈ {Fraction(1, 10**k) : k ∈ {2, 3, 4, 5, 6, 7, 8}}` (`m1`), evaluate exact `Fraction` all-pair `min_d2(ε)`, `max_d2(ε)`, and `sqSum(ε) := ∑_{i<j} ‖p_i(ε) - p_j(ε)‖²` on `P(ε) := P + ε v_rat`, and test:
         1. Scale-free diameter-ratio non-increase: `ρ²(ε) ≤ ρ²(0)`, i.e., `max_d2(ε) * min_d2(0) ≤ max_d2(0) * min_d2(ε)` (with `min_d2(ε) > 0`).
         2. Strict decrease flag: `ρ²(ε) < ρ²(0)` strictly (`strict_diameter_decrease = True`, flagged as a KKT/optimality anomaly rather than a neutral release).
         3. Scale-free non-congruence: `sqSum(ε) * min_d2(0) ≠ sqSum(0) * min_d2(ε)`.
       - **`[V]` Certificate Definition (`m2`):** A run receives `certified_collective_release = True` (`[V]`) iff there exists a **single** `ε` in the exact ladder that simultaneously satisfies `ρ²(ε) ≤ ρ²(0)` AND `non_congruent_certified(ε) == True` (recording `eps_cert_max`, the largest such `ε`, together with `strict_diameter_decrease` at `eps_cert_max`).

5. **Stage 3 — Relative-Threshold Bilateral Kernel & `v`-Dependent Second-Order Blocking-Stress Audit (`F6.4`, `F6.5`, `B3`):**
   - Form the unit-normalized bilateral rigidity matrix `R_norm` of `G_tight := (S_1, E(S_1) \ E⁺)` on `S_1` (`m_tight = |E(S_1) \ E⁺|` rows of length `2|S_1|`, row `e = (i, j)` having `+u_{ij}` at `i` and `-u_{ij}` at `j`).
   - Compute full SVD `R_norm = U Σ V^T` (using full right singular matrix `V^T` of shape `2|S_1| × 2|S_1|`, handling wide matrices `m_tight < 2|S_1|` exact-dimensionally per `B3.1`).
   - Let `σ_max := Σ[0]` (if `m_tight == 0`, set `rank := 0`). Define:
     $$\mathrm{rank} := \#\{\sigma_k \ge 10^{-8} \sigma_{\max}\}, \qquad \mathrm{nullity\_bilateral} := \max(0,\, 2|S_1| - \mathrm{rank} - 3),$$
     also recording the smallest nonzero-space ratio `σ_{2|S_1|-3} / σ_max` when `m_tight ≥ 2|S_1| - 3`.
   - If `nullity_bilateral == 0`: record `stage3_status = "infinitesimally_rigid_NA"`.
   - If `nullity_bilateral > 0`:
     - Extract the exact orthonormal basis `B_flex = {w_1, ..., w_d}` (`d = nullity_bilateral`) of `ker(R_norm) ∩ 𝔰𝔢(2)⊥` by projecting the last `2|S_1| - rank` right singular vectors onto the orthogonal complement of the 3-dimensional rigid-motion subspace `𝔰𝔢(2)` on `S_1` and orthonormalizing via QR/SVD.
     - Build the deterministic test direction set `W_test`: all `d` basis vectors `{w_1, ..., w_d}` PLUS (when `d ≥ 2`) `1000` unit directions in `span(B_flex)` drawn from `numpy.random.default_rng(20261201).standard_normal((1000, d))` normalized to unit Euclidean norm (`B3.2`).
     - For each direction `w ∈ W_test`, run the **2-stage `w`-dependent second-order blocking-stress LP (`B3.3`)** restricted explicitly to stresses supported on the **tight Stage-3 framework edges** `s_e ≥ 0` (`e ∈ E_s(S_1) \ E⁺`) and `c_e ≥ 0` (`e ∈ E_c(S_1) \ E⁺`):
       - **Equilibrium constraints:**
         $$\left\|\sum_{e=(i,j) \in E_s^{\text{tight}}} s_e (p_i - p_j) - \sum_{e=(i,j) \in E_c^{\text{tight}}} c_e (p_i - p_j)\right\|_\infty \le 10^{-9} \quad (\forall i \in S_1), \qquad \sum_{e \in E_c^{\text{tight}}} c_e = 2.$$
       - **Objective (maximize blocking margin):**
         $$\mu^*(w) := \max_{s, c \ge 0} \left(\sum_{e=(i,j) \in E_c^{\text{tight}}} c_e \|w_i - w_j\|^2 - \sum_{e=(i,j) \in E_s^{\text{tight}}} s_e \|w_i - w_j\|^2\right).$$
         *(Directly mirrors `Tensegrity2.exists_second_order_blocking_stress_of_isMinimiser`, which states `∑ s_e ‖w_i - w_j‖² ≤ ∑ c_e ‖w_i - w_j‖²`, i.e., `μ*(w) ≥ 0`.)*
       - If the equilibrium polytope itself is infeasible at `1e-9`, record `eq_infeasible = True` (using minimum `L_∞` equilibrium residual `eq_res_min` as a diagnostic).
       - Otherwise report `mu_basis_min`, `mu_basis_max`, `mu_sample_min`, `mu_sample_max`, and the count of directions with `μ*(w) < -1e-9`.
       - **Strict epistemic label (`B3.2`):** Because blocking stresses are `w`-dependent and finite sampling cannot exhaust the unit sphere `S^{d-1}`, Stage-3 results are strictly labeled `[E]` (`incomplete_directional_audit`): `μ*(w) ≥ 0` on all tested directions MUST NOT be reported as proving all flexes are blocked.

---

## 4. Reporting Rules (`assay` `I4.e`, `I6.c`)

- Report every one of the `71` Tier-A runs (`9` per-file winners + `n = 902 a2_reul3_09` supplemental row), every Tier-B packing (explicitly noting missing `n` in `cycle05` and `slsqp_ok == False` in `cycle14`), every `fallback_used`, and `n_unknown` (never dropped from denominators).
- Strictly separate:
  - **`[V]`** exact-`Fraction` certified collective release witnesses (recording `|E⁺|`, `|V(E⁺)|`, `|M_canon|`, `eps_cert_max`, `strict_diameter_decrease`, and scale-free `sqSum` non-congruence at the same `ε`), from
  - **`[E]`** LP/SVD diagnostics, `(tol, B, τ_σ)` sensitivity ladders across the `9` per-file Tier-A winners, and incomplete directional Stage-3 `μ*(w)` audits.


---

## 5. Pre-Execution Implementation Addendum (`cycle17-h4a-jamming-v3.1`, Disclosed Before Generating Results)

During the initial run of `cf11a38` (canceled prior to generating any census JSON), two purely implementation-level defects in Stage 3 were discovered and fixed before re-sealing and executing, together with two interpretive reporting refinements flagged by Opus in Phase 2 Part A (`N6.1`, `N6.2`):

1. **Stage-3 HiGHS Tolerance & Formulation Bugfix:** HiGHS's default `primal_feasibility_tolerance = 1e-7` is `100×` looser than Stage 3's specified `1e-9` equilibrium band, causing HiGHS presolve to collapse `[-1e-9, +1e-9]` to `[0, 0]` and falsely return `status = 2` (infeasible) on packings whose actual equilibrium residual is `~1e-13` (and causing Step (i) `min η` to report `η = 0` via default tolerance). Stage 3's equilibrium LP (Steps (i) and (ii) ONLY; Stages 1 and 2 remain strictly at HiGHS default tolerances per `B1`) therefore uses the algebraically equivalent bounded-slack equality form `F x - r = 0, r ∈ [-1e-9, +1e-9]^{2|S_1|}, ∑ c_e = 2, x ≥ 0` with `primal_feasibility_tolerance = 1e-10, dual_feasibility_tolerance = 1e-10` (and verifies actual `max |F x|` in Step (i)), with the same 3-step fallback chain `highs-ds → highs-ipm → highs-ds (presolve=False)` applied on any non-optimal status.
2. **Stage-3 Admissibility Split (`Opus N6.1`):** Because `W_test` is drawn from `ker(R_norm(G_tight)) ∩ 𝔰𝔢(2)⊥` on all of `S_1`, when `|E⁺| > 0` a direction `w ∈ W_test` may violate `(G w)_e ≥ 0` on some `e ∈ E⁺` (for both `+w` and `-w`) and hence fail to be an admissible unilateral flex under `Tensegrity2`. Every Stage-3 direction `w` is therefore classified as `admissible_unilateral := (min_{e ∈ E⁺} (G w)_e ≥ -1e-9) ∨ (min_{e ∈ E⁺} (G (-w))_e ≥ -1e-9)` (using `μ*(w) = μ*(-w)`), and `n_dirs_negative_mu` plus `mu_min` are reported separately for admissible vs. inadmissible directions.
3. **Normalization Note (`Opus N6.2`):** Stage 3 enforces `∑_{e ∈ E_c^tight} c_e = 2` over *unordered* tight cables, whereas `Tensegrity2` uses `∑_{p, q ∈ A} c p q = 2` over *ordered* pairs (`∑_{unordered} c_e = 1`). This scales `μ*(w)` by a positive constant `2` without changing its sign; recorded explicitly in output metadata.
4. **Deterministic Parallel Execution:** Independent packings and sensitivity runs are evaluated across a worker pool (`OPENBLAS_NUM_THREADS=1` per worker) with each packing instantiating its own local `default_rng(20261201)`, preserving 100% bit-exact determinism.
