# Cycle 20 Track 2 — Pre-Registered Specification (`v2.1`): Surgical 100-Digit High-Precision Active-Set Closure of `[U]` #8 (`C15 n=217 a2_reul3_1` & `C16 n=697 a2_disk_02`)

- **Spec ID:** `cycle20-u8-highprec-v2.1` (resolves all 7 Phase 1 blockers `T2-B1`–`T2-B7` from `docs/verifications/cycle20_phase1_opus_audit.md` and applies all 3 residual pins `R1`–`R3` plus all 6 clarity pins `R4.1`–`R4.6` verbatim from `docs/verifications/cycle20_phase1_opus_spec_v2_reaudit.md`)
- **Branch:** `research/cycle20`
- **Co-Sealed Authoritative Script:** `experiments/audit_c20_u8_highprec.py` — committed in the **same pre-execution git seal commit (`assay I4.a`)** alongside this `v2.1` spec prior to running on `217` or `697` or writing `experiments/results/cycle20_u8_highprec*`. The co-sealed script is authoritative for internal solver plumbing (preconditioning refresh cadence, damping schedule, rattler centering LP details), while **every decision threshold, candidate index, and classification rule is pinned in this spec**.
- **Companion Lean 4 Tracks (all compiled `sorry`-free, zero warnings, standard axioms only):**
  - Track 1A: `Erdos103/CircularityAndWidthStability.lean`
  - Track 1B: `Erdos103/GlobalRigidityAndHullSharp.lean`
  - Track 1C: `Erdos103/CurvedHexComplete.lean`

---

## 0. Strict Exposure Isolation, Pre-Seal Ban & Post-Hoc Disclosures (`assay I4.a/b`, `I5.c`)

1. **Zero `N_confirm` Exposure:** Zero reads or runs on any integer in Cycle 19's `N_confirm = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` (`confirm_peeks` remains `1`).
2. **Pre-Seal Execution Ban on Targets (`217` & `697`):** Zero pilot, tuning, or smoke-test runs of `audit_c20_u8_highprec.py` are permitted on `217` or `697` prior to the pre-execution git seal commit (`assay I4.a`). All script development and smoke-testing use strictly a non-target archived configuration (`cycle10_n127_crossover.json`, `hop_b0_5`, `n = 127`).
3. **Disclosed Pre-Flight Facts (`T2-B1`, `R4.6`, `assay I4.a`):**
   - Both target cores are hyperstatic (`499` active edges vs `2n - 3 = 431` on `217`; `1751`/`1755` active edges vs `1391` on `697`, where `697`'s four `4.44e-8` struts — explicitly `(340, 392)`, `(361, 411)`, `(395, 439)`, `(432, 470)` — are core–core struts in $S_1$ that are first-order linearly dependent on the `1726` tight struts).
   - Opus Phase 1 independently proved that **all three** near-active `(6.3e-7..9.99e-7)` pairs on `217_t0.005` (`(130,143)`, `(131,159)`, `(144,186)`) are **rattler–core pairs** involving rattlers `130, 131, 186` (`|S_1| = 208`, rattlers `{126, 130, 131, 186, 188, 190, 195, 196, 197}`). Consequently, Cycle 19's `217_t0.005` failure was a rattler-placement artifact, and **`H7-U8-Float64Horizon` is tested on `697`'s four named `4.44e-8` core–core struts (`217` is marked `H7: not_applicable_rattler_artifact`)**.
4. **Explicit Post-Hoc Re-Spec Disclosure (`assay I4.b`):**
   - Outcome 5 (`genuine_second_order_saddle_persists`) intentionally removes Cycle 19 Step B2.2's float64-motivated `|Δρ²/ρ²| ≥ 1e-8` floor (which blocked `217` in Cycle 19 Step B2.1 at `-2.5337e-9`), because at `dps = 100` exact rational evaluation resolves curvature cleanly down to `t = 10^-15` (`|Δρ²/ρ²| ~ 10^-33`). This is explicitly disclosed as a post-hoc precision upgrade relative to Cycle 19; Cycle 19's sealed verdicts remain unchanged on their own record.

---

## 1. Enumerated Candidate Starts (`T2-B4`) & 100-Digit Active-Set Solver (`T2-B1`, `T2-B5`, `R4.4`, `R4.5`)

Working precision: `mpmath.mp.dps = 100` (all archived float64 coordinates promoted bit-exactly via `Fraction(float(x))` dyadic conversion).

### 1.1 Exact Enumerated Candidate Tables (`T2-B4`)
- **Target 1 (`C15 n=217 a2_reul3_1`):**
  - `c0`: `cycle19_witnesses_and_coords.json.gz` key `part_b_step_b2.b2_2_217_coords.t_0.005.pts_final`, initial active tolerance `tol_init = 1e-9`
  - `c1`: same starting coordinates (`t_0.005`), `tol_init = 1e-6`
  - `c2`: `part_b_step_b2.b2_2_217_coords.t_0.001.pts_final`, `tol_init = 1e-9`
- **Target 2 (`C16 n=697 a2_disk_02`):**
  - `c0`: archived `cycle16_h5_scaling.json` (`n=697, a2_disk_02`), `tol_init = 1e-9`
  - `c1`: archived `cycle16_h5_scaling.json` (`n=697, a2_disk_02`), `tol_init = 1e-6`
  - `c2`: `part_b_step_b2.b2_2_697_coords.t_1e-05.pts_final`, `tol_init = 1e-9`
  - `c3`: `part_b_step_b2.b2_2_697_coords.t_1e-05.pts_final`, `tol_init = 1e-6`

### 1.2 Deterministic Primal-Dual Active-Set SQP / Preconditioned Gauss–Newton (`T2-B1`, `T2-B5`)
For each candidate `(P0, tol_init)`:
1. **Stage-1 LP Core & Rigid Gauge Transformation (`T2-B1`):**
   - Identify Stage-1 LP core $S_1$ and rattler set $R = \{0, \dots, n-1\} \setminus S_1$ on `P0` at `tol_init` using Cycle 19's `run_stage1_v4`.
   - Select canonical anchored cable $(a, b) \in E_c(S_1)$ (largest exact squared distance, ties by lexicographically smallest `(a, b)`) and apply the exact 100-digit rigid planar isometry mapping $p_a \mapsto (0, 0)$ and $p_b \mapsto (D, 0)$ to **ALL `n` vertices (both core $S_1$ AND rattlers $R$)**!
2. **Outer Active-Set Primal-Dual Loop (`outer = 0, ..., 24`, zero uncovered residual bands, `T2-B5`):**
   - Maintain core active sets `A_s` (struts in $S_1 \times S_1$) and `A_c` (cables in $S_1 \times S_1$), initialized from `tol_init`.
   - **Inner 100-digit Preconditioned Gauss–Newton Projection (`max_inner = 40`):**
     Minimize $\|F(x, D)\|_2^2$ on core variables $(x_{S_1}, D)$ (`3` gauge coordinates fixed: $p_a = (0,0)$, $p_{b,y} = 0$, $p_{b,x} = D$) where $F_e = \|p_i - p_j\|^2 - 1$ for $e \in A_s$ and $F_e = \|p_i - p_j\|^2 - D^2$ for $e \in A_c$, using float64 truncated-SVD pseudoinverse $J_0^+$ (`sv >= 1e-11 * sv_max`) as preconditioner on 100-digit residuals with exact Armijo backtracking on $\|F\|_2^2$ (refreshing $J_0^+$ whenever reduction factor $> 0.1$). Stop inner loop when $\|F\|_\infty < 10^{-75}$ or after `40` iterations / stagnation.
   - **Active-Set Update Rules (exhaustive):**
     - **Step A (Add violated core–core pairs):** Check ALL $\binom{|S_1|}{2}$ core–core pairs in 100-digit arithmetic. If any inactive pair violates feasibility by $> 10^{-60}$ (`d_ij - 1 < -1e-60` or `D - d_ij < -1e-60`), add the most-violated pair(s) (up to 4 per outer step) to `A_s` / `A_c` and continue.
     - **Step B (Drop inconsistent / negative-multiplier edges, `R4.4`):**
       - If $\|F\|_\infty \ge 10^{-60}$ after inner convergence (inconsistent hyperstatic active set): solve a float64 LP `min D_step` subject to linearized unit-sep and cable constraints on all current core active edges; **primary rule (`R4.4`):** drop the single active strut in `A_s` with strictly largest positive LP slack (`> 1e-12`, ties by lexicographically smallest `(i, j)`); **fallback rule (`R4.4`):** if no active strut has positive LP slack `> 1e-12` (or LP fails), drop the single active strut with strictly largest positive residual $F_e > 10^{-60}$ in `A_s` (ties by lexicographically smallest `(i, j)`), and continue.
       - If $\|F\|_\infty < 10^{-60}$ (consistent active set): solve the float64 KKT equilibrium LP directly on the explicit active sets `(A_s, A_c)` (`certify_kkt_c19` sign convention: struts push apart `-dx`, cables pull together `+dx`, `sum_{cables} omega_c = 1`, `omega >= 0`). If `stress_inf_res > 1e-10` (i.e. a first-order descent direction exists on $S_1$!), solve the float64 primal LP maximizing `-dD` (`box = 1e-3`) along the tangent cone, take a damped 100-digit line-search step decreasing `D` until either a new core–core contact hits (add it) or `1e-2` trust cap is reached, drop any active edge that opened by $> 10^{-30}$, and continue.
     - **Step C (Terminate at 100-digit KKT):** If $\|F\|_\infty < 10^{-60}$, zero core–core feasibility violations $> 10^{-60}$, AND float64 KKT on explicit `(A_s, A_c)` succeeds (`stress_inf_res <= 1e-10`, `motzkin_delta <= 1e-10`), refine the nonnegative equilibrium stress $\omega$ on its positive support $E_{\text{supp}} = \{e : \omega_e > 10^{-11}\}$ in 100-digit arithmetic (preconditioned Gauss–Newton solving $M_{\text{supp}} \omega = 0$, $\sum_{c \in E_{\text{supp}}} \omega_c = 1$ with `min(omega) > 0`), and break!
     - **Iteration Cap Rule (`R4.5`):** If a candidate exhausts all 25 outer iterations without reaching Step C, it is **evaluated as-is** against all 6 qualification criteria in §2.1 (automatically failing qualification if unclosed or non-KKT).
3. **Deterministic Rattler Re-Centering (`T2-B1`):**
   - Holding the converged 100-digit core $S_1$ completely fixed, for each rattler $v \in R$ in ascending vertex order: check its 100-digit minimum clearance $\mu_v := \min(\min_{u \ne v}(d_{vu} - 1), \min_{u \ne v}(D - d_{vu}))$ against all other vertices (using already-updated rattlers). If $\mu_v < 10^{-5}$, solve a single 3-variable LP `(dx, dy, delta)` maximizing `delta` subject to linearized clearances from all core vertices and previously placed rattlers within band `0.1`, apply the 100-digit shift `(dx, dy)` (with halving backtracking if needed) to strictly increase $\mu_v$, and verify **strict feasibility** ($\mu_v > 10^{-45}$) for EVERY rattler pair!

---

## 2. Qualification Gate, Resolution Gap Band & Stage-2/3 Rules (`T2-B2`, `T2-B3`, `T2-B6`, `R1`–`R4`)

### 2.1 Candidate Qualification Criteria (`T2-B2`, `T2-B3`, `R2`, `R4.3` — ALL six must hold simultaneously)
Using the 100-digit configuration $P^*$ and exact `certify_kkt_c19` equilibrium sign convention (`-dx` on active struts, `+dx` on active cables):
1. **Active Closure (`R4.3` harmonized with Gate 2):** Every active core edge in $A_s \cup A_c$ satisfies $|d_{ij} - 1| < 10^{-60}$ (struts) or $|D - d_{ij}| < 10^{-60}$ (cables).
2. **Resolution-Based Core–Core Gap Gate (`T2-B2`):** Across ALL $\binom{|S_1|}{2}$ core–core pairs:
   - active $\iff$ `gap < 1e-60`;
   - inactive $\iff$ `gap > 1e-30`;
   - **zero** core–core pairs in the ambiguous band `(1e-60, 1e-30)`, and zero feasibility violations (`d_ij < 1 - 1e-60` or `d_ij > D + 1e-60`).
   *(Full gap spectra for both core–core and rattler pairs are recorded in the JSON.)*
3. **Strict Rattler Feasibility (`T2-B1`):** Every pair involving a rattler $v \in R$ satisfies $d_{vu} > 1 + 10^{-45}$ and $d_{vu} < D - 10^{-45}$ (strictly interior to $(1, D)$ in 100-digit arithmetic).
4. **100-Digit Strictly Non-Negative Equilibrium Self-Stress (`T2-B3`):** $\omega_e \ge 0$ on all active core edges, $\sum_{e \in A_c} \omega_e = 1$, `min_omega_supp > 0` strictly on support $E_{\text{supp}}$ (`|E_supp| >= 1`), and `stress_inf_res_hp := max_i |(M ω)_i| < 1e-50`.
5. **Motzkin Check on Explicit HP Graph (`T2-B3`, `R2`):** Solve the `certify_kkt_c19` Motzkin LP directly on the **explicit hp-determined `1e-60`-active strut/cable lists** `(A_s, A_c)` (never letting a float64 helper silently rebuild a mismatched active set!). It must return `"ok"` with `motzkin_delta <= 1e-10`. Additionally, check whether float64 `build_active_graph(pts_f64, tol=1e-9)` restricted to $S_1$ matches `(A_s, A_c)` identically, recording `float64_graph_matches_hp`; **every** deciding routine in §2.2 uses the explicit hp active lists `(A_s, A_c)` directly (and any helper that re-derives a graph from float64 asserts identity with `(A_s, A_c)`, routing any mismatch to outcome 6 `active_set_precision_mismatch`).
6. **Exact Rational Unit-Separation Normalization:** Promoting the 100-digit decimal strings of $P^*$ (truncated/rounded to `10^-85` exact `Fraction` rational coordinates and scaled by `1 + 10^-75` if needed) satisfies exact `Fraction` `min_d2 >= 1` across all $\binom{n}{2}$ pairs (keeping `max_active_err < 1e-60`!).

### 2.2 Stage-2 & Stage-3 Rules (`T2-B6`, `R1`, `R2`, `R3`, `R4.2`)
Every float64 routine below receives the **explicit hp-determined `1e-60`-active core strut/cable lists `(A_s, A_c)` and core set $S_1^{\text{post}}$** (`R2`):
- **Stage 1:** Stage-1 LP core $S_1^{\text{post}}$ computed directly on the explicit hp active graph `(A_s, A_c)` using Cycle 19's `run_stage1_v4` (never rebuilding the graph from float64).
- **Stage 2 (`R1` — `box = 1.0`, `tau_sigma = 1e-8` decides; `box = 10.0` descriptive only):** Compute raw $E^+$ on $S_1^{\text{post}}$ and explicit `(A_s, A_c)` at **`box = 1.0`, `tau_sigma = 1e-8`** (`100 ×` the LP `primal_feasibility_tolerance = 1e-10`, eliminating solver-noise false positives in `(1e-12, 1e-10)` while still `≪ O(0.1–1)` genuine slacks); also report `box = 10.0` and `E+_robust` (`box = 1.0`, `s_max >= 1e-3`) descriptively.
- **Stage 3 SVD (`R4.2` — spectral gap enforced in ALL cases including `nullity = 0`):** Compute `np.linalg.svd` on the full (unreduced) `E(S_1^post) \ E+` rigidity matrix (float64 values of $P^*$, columns `2 |S_1^post|`). Count retained singular values `sigma > 1e-10 * sigma_max` (`rank`), so `nullity_bilateral = max(0, 2 |S_1^post| - 3 - rank)`. Enforce spectral gap `sigma_rank / sigma_{rank+1} >= 1e6` in **ALL cases including `nullity_bilateral == 0`** (measuring smallest retained singular value `S[rank - 1]` over largest discarded singular value `S[rank]`, accounting for the `3` trivial `SE(2)` zero modes; `∞` if `S[rank] == 0` or `rank == len(S)`). When `nullity_bilateral > 0`, verify every basis vector $v \in B_{\text{flex}}$ in 100-digit arithmetic (`‖R_hp v‖_∞ < 1e-55` after 1-step 100-digit nullspace projection).
- **Second-Order $\kappa^*$ (`R3` — decoupled from box-10 `run_f3_second_order_audit`):** Reuse ONLY Cycle 19 `run_f3_second_order_audit`'s **second-order LP formulation** (all-$S_1^{\text{post}}$-edges bounded-$a$ `[-2, 2]`, 3-DOF gauge on the canonical anchor, `d_eff` basis vectors + `100` draws from `default_rng(20261202)`, and the `q / (κ* (1 + 1/D²))` test), fed **directly** with §2.2's explicit hp active graph `(A_s, A_c)`, $S_1^{\text{post}}$, the deciding `box = 1.0` raw $E^+$, and $B_{\text{flex}}$ from the §2.2 SVD (**do NOT call `run_f3_second_order_audit` end-to-end**). Evaluate any candidate quadratic arc `(v_lift, a_lift)` across $t \in \{10^{-2}, \dots, 10^{-15}\}$ in **exact `Fraction` arithmetic** on the rationalized 100-digit coordinates!

---

## 3. Pre-Registered Mutually Exclusive & Exhaustive 6-Way Classification (`T2-B7`, `R1`, `R4.1`, `R4.6`)

For each target independently (**Target 1: `C15 n=217 a2_reul3_1`** and **Target 2: `C16 n=697 a2_disk_02`**), select the qualifying candidate maximizing 100-digit $c_n$, breaking ties by lowest candidate index (`c0 < c1 < c2 < c3`). Evaluate in exact order:

1. **`hp_polish_failed_target ([U]):`** No candidate for that target satisfies all 6 qualification criteria in §2.1.
2. **`converted_to_first_order_flex ([V]):`** Qualifying candidate has Stage-2 `ok`, `|E+| > 0` (`box = 1.0`, `tau_sigma = 1e-8`), AND an **exact rational (`Fraction`) full-$n$ non-congruent release certificate** (`max_e * min0 <= max0 * min_e`, `sq_e * min0 != sq0 * min_e`, all $\binom{n}{2}$ pairs verified) on the rationalized 100-digit configuration!
3. **`true_local_min_first_order_rigid_core ([E-hp]):`** Qualifying candidate has Stage-2 `ok`, `|E+| == 0`, AND `nullity_bilateral(S_1^post) == 0` with spectral gap `sigma_rank / sigma_{rank+1} >= 1e6` (`R4.2`).
4. **`true_local_min_second_order_rigid_core ([E-hp]):`** Qualifying candidate has Stage-2 `ok` (`R4.1`), `|E+| == 0`, `nullity_bilateral(S_1^post) > 0` with spectral gap `>= 1e6` and verified hp nullspace, AND §2.2 second-order bounded-$a$ LP yields $\kappa^* \le 10^{-12}$.
5. **`genuine_second_order_saddle_persists ([V] ladder / [E-hp] κ*):`** Qualifying candidate has Stage-2 `ok` (`R4.1`), `|E+| == 0`, `nullity_bilateral(S_1^post) > 0` with spectral gap `>= 1e6` and verified hp nullspace, $\kappa^* > 10^{-12}$, AND an **exact rational (`Fraction`) all-pairs verified** consecutive pair $(t_k, t_{k+1})$ ($k \in \{2, \dots, 14\}$) with strict $\rho^2$ decrease and $q(t_k), q(t_{k+1}) \in [0.5, 2.0]\,\kappa^*(1 + 1/D^2)$.
6. **`inconclusive_sub_threshold_or_higher_order ([U]):`** Otherwise (e.g., $\kappa^* > 10^{-12}$ without a qualifying consecutive exact-rational pair, `|E+| > 0` without an exact rational release certificate, spectral gap `< 1e6`, `active_set_precision_mismatch` on any float64-graph-rebuilding step, or Stage-2 solver failure).

### Pre-Registered Mapping to `H7-U8-Float64Horizon` (`T2-B2`, `R4.6`)
- **Target 1 (`217`):** `H7_status = "not_applicable_rattler_artifact"` (all three `6e-7` gaps were rattler–core pairs per Phase 1 audit).
- **Target 2 (`697`):** Inspect the **four Phase-1-verified `4.44e-8` core–core struts `(340, 392)`, `(361, 411)`, `(395, 439)`, `(432, 470)`** (`R4.6`). Record per-candidate H7 gap indicators descriptively for all candidates `c0..c3`; the **`c`-maximal selected qualifying candidate alone** determines `H7_status`:
  - All 4 close to `< 1e-60` $\implies$ `H7_status = "supported_float64_horizon_confirmed"`
  - At least 1 remains genuinely inactive in `(1e-30, 1e-6)` $\implies$ `H7_status = "refuted_genuine_small_core_gap"`
  - Otherwise (e.g. `hp_polish_failed_target` or all 4 open `> 1e-6`) $\implies$ `H7_status = "inconclusive_or_opened"`.

---

## 4. Self-Contained Persistence (`assay I2.b`)
Save summary JSON to `experiments/results/cycle20_u8_highprec.json` and 100-digit decimal coordinate strings (`pts_hp_str`), exact rationalized numerators/denominators, active edge lists, 100-digit stress vectors (`omega_hp_str`), and release/quadratic witness payloads to `experiments/results/cycle20_u8_highprec_coords.json.gz` (recording its SHA-256 in the main JSON).
