# Pre-Registered Spec — Cycle 18 Rattler-Lifted `H4a v4` / `SLTP2` Exact Quadratic Descent (`H5`) & `[63, 136]` Jamming-Crossover Scan (`H4`)

**Spec ID:** `cycle18-h5-h4-v2.1` *(final seal-ready spec incorporating Opus `xhigh` Phase 1 Audit-6 AND `v2` Re-Audit — `NB1(a)`, `NB2`, `C1`–`C5`, and all `B1`–`B3`, `M1`–`M8`, `m1`–`m2` resolved before sealing)*  
**Branch:** `research/cycle18`  
**Sealing Rule (`assay` `I4.a`):** This finalized spec AND the complete self-contained runnable script `experiments/audit_c18_rattler_lifted_and_crossover.py` (containing pinned SLTP & seed-generator code inside the sealed file per `M7.f`) are git-committed BEFORE generating `experiments/results/cycle18_h5_h4_audit.json`.

---

## 0. Complete Pre-Seal Exposure Disclosure (`assay` `I4.a` / `I5.c`, `B2`, `NB1`)

1. **Part 3A (`H5`, Tier-A Archive Remediation & Opus `[U]` #8 Closure):** Operates on already-committed Tier-A archives (`cycle15_sltp_pilot.json`, `cycle16_h5_scaling.json`). During Cycle 18 Stage 1 scratch probes, Carbon High tested untruncated full-`n` rattler-lifted certification on Tier-A winners (`217`, `506`, `1057`), tested lifted quadratic arcs on `217` and `697`, and ran `SLTP2` nullspace-kick polishing across Tier-A winners (observing `c_506 → 0.24656`). Part 3A has **no discovery PASS/KILL gate**; every exact certificate outcome is reported strictly as `"certificate_found" / "certificate_not_found"` (`m2`) and independently verifiable in exact integer arithmetic (`[V]`).
2. **Part 3B (`H4`, `[63, 136]` Jamming-Crossover Scan — Strictly Stratified by Exposure per `B2` & `NB1(a)`):**
   - **Exposed prior-archive values (NEVER pooled into unexposed primary gate denominators):**
     - `n = 91`: previously studied in Cycle 9 (`cycle09_n91_*.json`);
     - `n = 109` *(moved from `N_gate` to `N_exp` per Opus `NB1(a)`)*: `docs/verifications/cycle09_opus_audit.md` line 71 recorded a 48-trial optimization run finding `D² = 111.41076 < 112` (`c_109 ≈ 0.408`); no rattler, `E⁺`, or jamming data were observed, but it constitutes a prior read of optimizer outcomes;
     - `n = 125, 126`: previously studied in Cycle 14 (`census_125_134`, `slsqp_ok = False`) AND Cycle 17 `H4a` Tier B (`cycle17_h4a_jamming_census.json`: `n = 125` had `125` rattlers, `n = 126` had `9` rattlers and `nullity = 0`);
     - `n = 128, 130, 132`: previously studied in Cycle 14, Cycle 17 Tier B, AND Cycle 18 Stage 1 scratch probes (`c_132 = 0.43585`, `12` rattlers).
   - **Strictly Unexposed Primary Gate Grid (`4` integers in `[97, 121]`, verified 100% unexposed across ALL Cycles 1–18):**
     $$N_{\text{gate}} = \{97, 103, 115, 121\}.$$
   - **Lower-Crossover Descriptive Grid (`6` integers in `[63, 85]`, descriptive only — no hypothesis gate):**
     $$N_{\text{desc}} = \{63, 64, 67, 73, 79, 85\},$$
     where `{63, 64, 67, 73, 79}` are 100% unexposed across Cycles 1–18, while **`n = 85` has disclosed prior seed-baseline exposure** (`docs/debates/cycle09_abduction_debate.md` line 18 recorded the 85-point `A_2` disk `c_85 = 0.5161` at `R² = 21`, and `experiments/probe_n91_adversarial.py` constructs the 85-point `A_2` disk; no SLTP optimization or jamming census was previously run at `n = 85`).
   - **Disclosed-Exposure Comparison Stratum (`7` integers: `{91, 109, 125, 126, 128, 130, 132}`) + Unexposed Upper Bridge (`1` integer: `{136}`):** Reported in dedicated separate tables, NEVER pooled into `N_gate` denominators.

---

## 1. Part 3A (`H5`) — Tier-A Full-`n` Rattler-Lifted `H4a v4` & Exact Quadratic-Arc Audit

### 1.1 Universe, Schema & Regression Oracle (`M7.g`, `C3`)
- **Universe:** All **71** eligible Tier-A runs (`run["kkt"]["kkt_certified"] == True` AND `run["exact_oracle"]["strictly_unit_separated"] == True`): `28` from `cycle15_sltp_pilot.json` + `43` from `cycle16_h5_scaling.json`, audited at `tol = 1e-9` (unit-normalized active graph `E_s`, `E_c`).
- **Supplemental row:** `C16 n = 902 a2_reul3_09` audited identically and reported separately (never pooled into Tier A).
- **Per-file Tier-A winners (`9` runs):** Max `exact_oracle.c_n_ratio_exact` per `(source_file, n)`.
- **Pre-Registered Regression Oracle (`assay` `I5.d`, `M7.g`, `C3`):** Compare `v4` Stage-1 `n_stage1_rattlers` and Stage-2 `n_E_plus` against Cycle 17 `v3.1` across all 71 Tier-A runs. A discrepancy counts as **explained** ONLY IF `v4`'s own per-run log records a `status == 2` solver-retry event on that exact run and stage (including the two documented Stage-1 `status = 2` fallback fixes `C16 1057 a2_disk_00` and `a2_disk_12`). Any unexplained discrepancy MUST set `oracle_regression_certified = False` and downgrade Part 3A numerical claims to `[E]` per `assay I5.d`.

### 1.2 Solver Fallback Chain, Honest Accounting & Exact Integer Oracle (`M1`, `M6`, `M8`, `C4`, `m1`)
1. **3-Step Solver Fallback (`allow_status2_fallback = True` on ALL stages, `M1`, `C4`):**
   - Chain: `highs-ds → highs-ipm → highs-ds (presolve=False)`.
   - Per-LP `time_limit = 10.0` seconds (matching Cycle 17); timeouts count as non-optimal and fall through to the next solver or become `"solver_unknown"` (counted in `n_unknown`).
   - Retry the next solver on ANY non-optimal status (including `status == 2` infeasible, fixing Cycle 17's spec deviation!).
   - Outcome distinction (`M1`): if all 3 solvers return `status == 2` (infeasible), record `"infeasible_all_solvers"`; if solvers disagree or return numerical/timeout/unknown without an optimal solution, record `"solver_unknown"`.
   - Tolerances: HiGHS defaults on Stages 1, 2, and witness LP; `primal_feasibility_tolerance = dual_feasibility_tolerance = 1e-10` on Stage-3 `1e-9` equilibrium LPs and the §1.3 primal second-order descent LP.
   - Canonical `sha256` vector serialization (`M1` nit): `hashlib.sha256(np.asarray(v, dtype='<f8').tobytes()).hexdigest()`.
2. **Honest Summary Accounting (`Opus C17 Caveat 1`):**
   - `n_stage1_zero_rattlers` counts ONLY runs with `stage1.status == "ok" and n_stage1_rattlers == 0`.
   - `n_stage2_E_plus_positive` counts ONLY runs with `stage2.status == "ok" and n_E_plus > 0`.
   - Separate `n_unknown_run_level` (`Stage 1`, `Stage 2`, `witness LP`), `n_witness_infeasible_all_solvers`, and `n_stage3_eq_infeasible`.
3. **Stage 1 (`M6`):** Strict max-min-slack peeling. In round `r` on active set `S_r`, every vertex `i ∈ S_r` is tested **against all other active vertices in `S_r`** (including same-round rattlers, matching Cycle 17 and `Audit-5 N5.2`). Store each peeled vertex's round index `r` and unit-normalized escape direction `w_i` (`δ*_i > 1e-9`).
4. **Stage 2 & Exact-`Fraction` Canonical Anchor (`Opus C17 Finding 2.2`):**
   - Iterated `σ`-capped completion loop (`B = 10.0, τ_σ = 1e-6`, HiGHS defaults) on `(S_1, E(S_1))` yielding `E⁺`.
   - Log KKT-stress complementary-slackness diagnostic `max_kkt_stress_on_E_plus` (solving minimum-residual equilibrium stress on the full active graph `E(A)` and reporting max stress on edges in `E⁺`).
   - Canonical anchor `(a, b) ∈ E_c(S_1) \ E⁺`: maximize **exact `Fraction` `d²(p_a, p_b)`**, breaking ties by lexicographically smallest `(a, b)` (`a < b`).
5. **Full-`n` Untruncated Rattler-Lifted Witness LP (`M1`):**
   - Whenever `|E⁺| > 0` and `E_c(S_1) \ E⁺ ≠ ∅`: solve over ALL `n` vertices `v ∈ ℝ^{2n}`, `t ∈ ℝ_{\ge 0}^{2n}`:
     $$\min_{v, t} \sum_{i=0}^{n-1} (t_{i,x} + t_{i,y}) \quad \text{s.t.}\quad -t_i \le v_i \le t_i,\;\; (G_{\text{full}} v)_e \ge 0 \;\;(\forall e \in E(A)),\;\; (G_{\text{full}} v)_e \ge 1 \;\;(\forall e \in E^+),\;\; v_a = v_b = (0, 0).$$
   - Record solver method, L1 objective, `max_norm := max_i ‖v_i‖_2`, `max_constraint_violation`, and canonical `sha256` of `v` (`M1`).
   - Normalize `v_rat[i] := (Fraction(float(v[i,x] / max_norm)), Fraction(float(v[i,y] / max_norm)))` across ALL `n` vertices with **zero truncation** (`m1`: IEEE-754 float division produces exact dyadic rationals!).
6. **Common-Denominator Exact-Integer All-Pairs Oracle (`M8`, `m1`):**
   - Because every `p_i` and `v_rat[i]` is an exact dyadic rational (`m · 2^{-e}`) and `ε = Fraction(1, 10**k)` (`k ∈ {2, 3, 4, 5, 6, 7, 8}`), scale `P(ε) = P + ε v_rat` by a single exact common integer denominator `Q = 2^{e_max} · 10^k` into exact Python `int` coordinates `(X_i, Y_i)`!
   - Compute exact `sqSum_int` via `O(n)` exact `int` identity `n ∑ (X_i² + Y_i²) - ((∑ X_i)² + (∑ Y_i)²)`.
   - Compute `min_d2_int` and `max_d2_int` over ALL `n(n-1)/2` pairs via exact integer arithmetic: for `n > 220` during the ladder scan, use vectorized `numpy` float64 pre-screening with a rigorous `1e-3` margin on `d²` (rigorous since float64 rounding error on `d²` for `‖coords‖ ≲ 40` is `≲ 1e-11 ≪ 1e-3`), PLUS **full brute-force all-`n(n-1)/2`-pair exact-integer verification** at `eps_cert_max` on ALL `9` per-file Tier-A winners and ALL certified `n ≤ 697` runs, asserting exact agreement!
   - Certify `certified_full_n_release = True` (`[V]`) iff a single `ε` satisfies `max_d2(ε) * min_d2(0) ≤ max_d2(0) * min_d2(ε)` (`min_d2(ε) > 0`) AND `sqSum(ε) * min_d2(0) ≠ sqSum(0) * min_d2(ε)`.
   - Compute exact-integer **contact-monotonicity robustness** across ALL active struts & cables: `contact_monotone_robust := (min_{e ∈ E_s} Δd²_e(ε_cert) ≥ 0) ∧ (max_{e ∈ E_c} Δd²_e(ε_cert) ≤ 0)`.

### 1.3 Full-`n` Lifted Quadratic-Arc Exact Verification & `SLTP2` Polish (All 9 Per-File Tier-A Winners — `B1`, `B3`, `M2`–`M5`, `C1`, `C2`, `m2`)
For each of the **9** per-file Tier-A winners:
1. Compute Stage-3 SVD of `R_norm` on `G_tight = (S_1, E(S_1) \ E⁺)` to get `nullity_bilateral` and orthonormal basis `B_flex` (`d = nullity_bilateral`).
2. When `d > 0`:
   - Build candidate direction list `W_cand`: all `d` columns of `B_flex` PLUS (when `d ≥ 2`) draw **exact count `100`** unit directions from `default_rng(20261202).standard_normal((100, d))` (`M4`). Filter to unilaterally admissible directions (`min_{e ∈ E⁺} (G w)_e ≥ -1e-9` or `max_{e ∈ E⁺} (G w)_e ≤ 1e-9`, flipping `w ← -w` in the second case so `(G w)_{E⁺} ≥ -1e-9`!), recording `n_cand_drawn` and `n_cand_admissible`.
   - For each admissible `w`, form the **`w`-tight active edge sets on `S_1`** (`M3`, `C2`):
     $$E_s^{w\text{-tight}} := (E_s(S_1) \setminus E^+) \cup \{e \in E_s(S_1) \cap E^+ : |(G w)_e| \le 10^{-8}\},$$
     $$E_c^{w\text{-tight}} := (E_c(S_1) \setminus E^+) \cup \{e \in E_c(S_1) \cap E^+ : |(G w)_e| \le 10^{-8}\}$$
     *(retaining every bilateral edge in `E(S_1) \ E⁺` even near the SVD rank cutoff `1e-8 · σ_max`, plus every `E⁺` edge with `|(G w)_e| ≤ 10⁻⁸`, matching `Tensegrity2` and `Theorem 2C.2`!).*
   - Solve the **primal second-order descent LP** (`B1` fixed — **NO 4-equation `a_a = a_b = 0` pin!**) over `a ∈ [-100, 100]^{2|S_1|}` and `κ ∈ [0, 10]` with the exact **3-DOF gauge** `a_a = (0, 0)` and `⟨a_b, J(p_b - p_a)⟩ = 0` (where `J(x, y) = (-y, x)` is `90°` rotation; no length constraint on `(a, b)`; if `E_c(S_1) \ E⁺ = ∅`, use the two lexicographically smallest distinct vertices `(a, b)` in `S_1`, or omit the gauge if `|S_1| < 2`):
     $$\max_{a, \kappa}\, \kappa \quad \text{s.t.}\quad \begin{cases} \langle p_i - p_j, a_i - a_j \rangle + \|w_i - w_j\|^2 \ge \kappa & \forall e=(i,j) \in E_s^{w\text{-tight}}, \\ \langle p_i - p_j, a_i - a_j \rangle + \|w_i - w_j\|^2 \le -\kappa & \forall e=(i,j) \in E_c^{w\text{-tight}}, \\ a_a = (0, 0),\quad \langle a_b, J(p_b - p_a) \rangle = 0. \end{cases}$$
     *(Using `primal_feasibility_tolerance = dual_feasibility_tolerance = 1e-10`, `time_limit = 10.0`, and the 3-step fallback chain.)*
   - Select `w_best` maximizing `κ*`. Whenever `κ* > 1e-7`:
     - **Single fixed rattler-lifting rule (`B3` — LP lift ONLY, NO uniform-`M` fork):** Fix `v_lift[i] = w_best[i]` for `i ∈ S_1`, and solve the exact L1-minimal **rattler-lift LP** over `v_lift[i] ∈ ℝ²`, `t_i ∈ ℝ_{\ge 0}²` (`i ∉ S_1`, HiGHS defaults, `time_limit = 10.0`, 3-step fallback chain, recording `"ok" / "infeasible_all_solvers" / "solver_unknown"`) minimizing `∑_{i ∉ S_1} (t_{i,x} + t_{i,y})` subject to `-t_i ≤ v_lift[i] ≤ t_i` and `(G_full v_lift)_e ≥ 1.0` for EVERY active edge `e ∈ E(A)` incident to at least one rattler `i ∉ S_1`! Set `a_lift[i] = a_best[i]` for `i ∈ S_1` and `a_lift[i] = (0, 0)` for `i ∉ S_1`. Record solver, L1 objective, `max_v_lift_norm`, `max_constraint_violation`, and canonical `sha256` of `v_lift` (`M1`, `M5`).
     - Convert `P, v_lift, a_lift` to exact dyadic rationals (`Fraction(float)`) and evaluate **FULL BRUTE-FORCE ALL-PAIRS EXACT INTEGER ARITHMETIC** on `P(t) = P + t v_lift + (1/2) t² a_lift` across `t_k = Fraction(1, 10**k)` for `k ∈ {2, 3, 4, 5, 6, 7}` (`t_2 > t_3 > … > t_7`), recording `Δρ²(t)/ρ²(0)`, `q(t) := -Δρ²(t)/(ρ²(0) t²)`, and exact contact monotonicity at every `t` (noting `M5` that large `‖v_lift‖` may cause `t = 10⁻²` to fail while smaller `t` succeed).
     - **Scale-Aware Genuine Second-Order Descent Certificate (`M2`, `C1`, `m2`):** Let condition (1) at `t` be exact strict decrease `ρ²(t) < ρ²(0)` with `min_d2(t) > 0` and exact contact monotonicity on ALL active edges (`E_s`, `E_c`). Let a **qualifying consecutive pair** `(t_k, t_{k+1})` (`t_k > t_{k+1}`) satisfy condition (1) at both `t_k` and `t_{k+1}` AND `max(q(t_k), q(t_{k+1})) / min(q(t_k), q(t_{k+1})) ≤ 2.0`. Define `thr_kkt := 10 · max(1e-9, stress_inf_res)`. Assign exhaustive, mutually exclusive outcomes:
       - **`"certificate_found"` (`[V]`):** iff at least one qualifying consecutive pair `(t_k, t_{k+1})` satisfies `|Δρ²(t_k)/ρ²(0)| ≥ thr_kkt`. Report the qualifying pair with the largest `t_k`.
       - **`"sub_kkt_quadratic_scaling_detected"`:** iff `"certificate_found"` does NOT hold, AND at least one qualifying consecutive pair `(t_k, t_{k+1})` satisfies `1e-12 ≤ |Δρ²(t_k)/ρ²(0)| < thr_kkt`. Report the qualifying pair with the largest `t_k`.
       - **`"certificate_not_found"`:** otherwise (including when qualifying pairs exist only with `|Δρ²(t_k)/ρ²(0)| < 1e-12`, or when `κ* ≤ 1e-7`, or when no qualifying consecutive pair exists).
3. **`SLTP2` Nullspace-Kick Polish Diagnostic (`[E]` + exact-`Fraction` `c_n` oracle `[V]`):** On all `9` winners, run `3` deterministic kicks along `B_flex` (`‖δp‖_∞ = 10⁻³`, `default_rng(20261202)` when `d > 0`, plus `0`-kick control), re-polish with pinned SLTP (`max_iter = 200`), and record best exact-`Fraction` `c_n_polished` vs `c_n_baseline` (strictly requiring `min_d2_exact ≥ 1`).

---

## 2. Part 3B (`H4`) — Pre-Registered `[63, 136]` Jamming-Crossover Scan (`B2`, `NB1`, `NB2`, `M7`)

### 2.1 Stratified `n` Grid (`18` Integers Total)
1. **Strictly Unexposed Primary Gate Grid (`4` integers, 100% unexposed across Cycles 1–18 per `NB1(a)`):** `N_gate = [97, 103, 115, 121]`.
2. **Lower-Crossover Descriptive Grid (`6` integers, descriptive only — no hypothesis gate; `n = 85` seed-baseline exposure disclosed in §0):** `N_desc = [63, 64, 67, 73, 79, 85]`.
3. **Disclosed-Exposure Comparison Stratum (`7` integers, reported separately — NEVER pooled into `N_gate`):** `N_exp = [91, 109, 125, 126, 128, 130, 132]`.
4. **Unexposed Upper Bridge (`1` integer, reported separately):** `N_bridge_unexp = [136]`.

### 2.2 Fixed 6-Seed Structural Portfolio & Pinned SLTP (`M7.e`, `M7.f`, `M7.h`, `C4`)
At each of the `18` values of `n`, run the same **6 deterministic structural seeds** (`108` runs total, pinned inside `experiments/audit_c18_rattler_lifted_and_crossover.py`):
1. `a2_disk_origin` (`is_control = False`)
2. `a2_disk_wyckoff` (`is_control = False`)
3. `a2_reul3_origin` (`is_control = False`)
4. `a2_reul3_wyckoff` (`is_control = False`)
5. `rand_relax_0` (`default_rng(20261202 + n)`, `is_control = False`)
6. `curved_hex_ctrl` (`is_control = True` — strictly excluded from primary winner selection; audited identically as a control run, included in the `> 10⁻⁴` beat check against the primary winner, and reported separately)

Each run executes pinned SLTP (`max_iter = 300`, exact rescaling `min_d2_exact ≥ 1`), KKT check (`tol = 1e-9`, `stress_inf_res ≤ 1e-9`, `motzkin_ok`), exact-`Fraction` `c_n` oracle, and full-`n` rattler-lifted `H4a v4` Stages 1, 2, exact-`Fraction` certification, and Stage-3 SVD (`rank`, `nullity_bilateral` — NO 1000-direction Stage-3 LP sweep in Part 3B; per-LP `time_limit = 10.0` s). **Planning target (`C4`):** `< 10 min` wall-clock on `14` parallel workers (`OPENBLAS_NUM_THREADS=1`); this is a planning estimate ONLY and **NOT a stopping or truncation rule** — every run completes to its pinned iteration/LP limits. Retain run-level `n_unknown` accounting across all `108` runs (`M7.h`).

### 2.3 Pre-Registered Primary Gates on `N_gate = {97, 103, 115, 121}` (`B2`, `NB1(a)`, `NB2`, `M7.a`–`M7.d`)
- **Primary Winner at `n` (`M7.b`, `M7.c`):** Among the `5` non-control (`is_control = False`) seeds at `n` that are KKT-certified AND strictly unit-separated, pick the highest `exact_oracle.c_n_ratio_exact`. Check whether it is beaten in `c_n` by `> 10⁻⁴` by ANY of the `6` strictly unit-separated runs at `n` (including non-KKT runs and `curved_hex_ctrl`). A winner is **evaluable** iff Stages 1–2 and Stage-3 SVD succeed (`status == "ok"`).
- **Completely Unilaterally Jammed (`M7.a`):** Reuse Cycle 17's exact boolean `completely_unilaterally_jammed := (stage1.status == "ok") ∧ (n_stage1_rattlers == 0) ∧ (stage2.status == "ok") ∧ (n_E_plus == 0) ∧ (nullity_bilateral == 0)`.
- **Three Mutually Exclusive AND Exhaustive Outcomes on `N_gate` (`4` strictly unexposed integers, `NB1(a)`, `NB2`):**
  1. **`Gate H4-Null` (Recurring Rigid Jamming Above `n = 95`):** Fires iff `≥ 1` evaluable winner in `N_gate` has `completely_unilaterally_jammed == True` AND is NOT beaten by `> 10⁻⁴` by any other strictly unit-separated run among the 6 runs at that `n`.
  2. **`Gate H4-Death` (Universal Non-Jammed Regime Across `N_gate`):** Fires iff `0` evaluable winners in `N_gate` are `completely_unilaterally_jammed == True` AND `k ≥ 3` of the `4` values in `N_gate` produce evaluable winners (reporting `"0 jammed among k evaluable winners, n_unknown = 4 - k"`).
  3. **`Inconclusive`:** Fires **otherwise** (i.e., whenever neither `Gate H4-Null` nor `Gate H4-Death` fires — covering both `k < 3` with `0` jammed winners AND any case where every jammed winner is beaten by `> 10⁻⁴`, reporting `n_jammed_but_beaten` as an explicit descriptive count).
- Every finding on `N_gate` is strictly labeled `[E]` regarding global optimality (optimizer-completeness caveat).
