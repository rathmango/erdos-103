# Cycle 19 — Pre-Registered Specification (`v2.1`): Paired Peak-vs-Cliff Topology Audit (`H2` vs `H3`), Jammed-Ceiling Stress Test (`H1` vs `H4`), and `F1`/`F3`/`[U]` #8 Closure

- **Spec ID:** `cycle19-peak-cliff-jamming-u8-v2.1` (resolves all Phase 1 audit blockers `B1–B3`, clarifications `C1–C9`, and `v2` re-audit residual `R1` from `docs/verifications/cycle19_phase1_opus_spec_v2_reaudit.md`)
- **Branch:** `research/cycle19`
- **Co-Sealed Authoritative Script (`R1`):** `experiments/audit_c19_peak_cliff_jamming_u8.py` — committed in the **same pre-execution git seal commit (`assay I4.a`)** alongside this spec prior to writing any `experiments/results/cycle19_*` file; `experiments/audit_c19_peak_cliff_jamming_u8.py` is authoritative for all deterministic seed-generator, trim/pad, vacancy-selection, wedge clash-resolution, Reuleaux-3 radial normalization, and B2.2 tie-breaking details below.
- **Status:** Ready to seal (`docs/verifications/cycle19_phase1_opus_spec_v2_reaudit.md` — no further audit round needed).
- **Companion Lean 4 Tracks (both passed Phase 1):**
  - `Erdos103/SharpOffLatticeAndStability.lean` (unconditional uniform `(3/2) δ √n` off-lattice defect + `SharpOler` $O(D)$ linear area stability & $\max \ell_i \le 5 D^{2/3}$ sublinear hull-edge theorem)
  - `Erdos103/SixSectorBounds.lean` (5-band uphill-shifted 6-sector armchair packing + discrete $(\Z/N\Z)^2$ $C_6$-bijection at $R_0 = 200{,}000$, proving $\forall^\infty n,\ 1/250 \le \operatorname{secondOrderDefect}(n)$ and upgrading Track 1A to `(3/500) √n`)

---

## 0. Mandatory Pre-Seal Exposure & Post-Hoc Re-Spec Disclosure (`B1`, `assay I4.a/b/c`)

1. **Part B is a Replication / Diagnostic with Prior Observed Outcomes:**
   During Cycle 19 Stage 1 unanchored read-only auditing, Carbon High already observed the retrospective Part B outcomes on the committed Cycles 15–18 archives:
   - `F1` Round-0 rattler certification: `17/17` non-91 Part-3B winners and `9/9` Tier-A winners (including polished `506 kick_2`) certify exact-integer full-$n$ releases.
   - `F3` second-order LP (`all S₁ active edges`, `|a| ≤ 2`): on archived `C15 n=217 a2_reul3_1`, exact brute-force decrease reaches `-2.5337e-9` at `t = 1e-3`; on archived `C16 n=697 a2_disk_02`, inactive collision occurs at `t ≥ 1e-5`.
   Accordingly, **Steps B1 and B2.1 are explicitly designated as pre-documented replications/diagnostics** (NEVER claimed as blinded confirmatory tests). Within Part B, **only Step B2.2** (the **post-collision true local-minimum** audit on `n = 217` and `n = 697` after closing the `4e-3` and `4.44e-8` gaps) and **Step B3** (`n = 1057` status-4 resolution) are previously unobserved outcomes.
2. **Explicit Post-Hoc Re-Specs Relative to Cycle 18:**
   - **Slack-floored $E^+_{\text{robust}}$ (`max_slack ≥ 1e-3`):** Post-hoc re-spec motivated by Opus's Cycle 18 Phase 2 Part B §3a verifier diagnostic showing spurious near-threshold $E^+$ edges (`slack ~ 2–40e-6` vs `τ_σ = 1e-6`).
   - **All-$S_1$-edges bounded-$a$ (`[-2, 2]`) second-order LP (`F3`):** Post-hoc re-spec relative to Cycle 18's `w`-tight rows + `|a| ≤ 100`, motivated by Stage 1 `F3`.
   - **Cycle 18's sealed verdicts remain unchanged and stand on their own record.** Both raw Cycle-18-compatible metrics (`E+_raw`, `jammed_raw`) and new robust metrics (`E+_robust`, `jammed_robust`) are reported side-by-side (`C7`).
3. **`N_confirm` Read-Once Confirmatory Rule (`C5`, `assay I5.c`):**
   - Independently verified by Opus Phase 1 (`exposure_scan.py`): **zero** prior optimization or archive exposure across all 10 integers in `N_confirm = {247, 264, 384, 364, 499, 517, 690, 704, 913, 928}` (pure mathematical $A_2$ shell norms were used at design time and are disclosed; `cycle16_a2_baselines.json` contains none of these 10 integers).
   - **Read-once rule:** Zero pilot or tuning runs are permitted on `N_confirm`. `confirm_peeks` budget $= 1$. Any re-run on `N_confirm` after viewing results immediately demotes `N_confirm` to exploratory `[E]` data.

---

## 1. Strict Exposure Stratification & Equal-Budget Isolation (`B3`, `C8`)

1. **Primary Unexposed Confirmatory Holdout `N_confirm` (5 Matched Peak/Cliff Pairs = 10 Integers, Identical 16-Run Budget Each):**
   - Pair 1: `(peak=247, cliff=264)` — $c_{247}(A_2) = 0.4097$, $c_{264}(A_2) = 0.0617$ ($\Delta_{A_2} = +0.3480$)
   - Pair 2: `(peak=384, cliff=364)` — $c_{384}(A_2) = 0.3534$, $c_{364}(A_2) = 0.0592$ ($\Delta_{A_2} = +0.2942$) *(Orientation note `C8`: Pair 2 has `cliff < peak` whereas Pairs 1, 3, 4, 5 have `cliff > peak`; size-drift impact is negligible relative to the `0.06`/`0.04` thresholds and is noted in the report.)*
   - Pair 3: `(peak=499, cliff=517)` — $c_{499}(A_2) = 0.3918$, $c_{517}(A_2) = 0.0645$ ($\Delta_{A_2} = +0.3273$)
   - Pair 4: `(peak=690, cliff=704)` — $c_{690}(A_2) = 0.3619$, $c_{704}(A_2) = 0.0228$ ($\Delta_{A_2} = +0.3391$)
   - Pair 5: `(peak=913, cliff=928)` — $c_{913}(A_2) = 0.2965$, $c_{928}(A_2) = -0.0115$ ($\Delta_{A_2} = +0.3080$)
2. **Equal-Budget Rule (`B3`, `assay I5.e`):**
   Every integer $n \in N_{\text{confirm}}$ receives **identically 16 runs** (Seeds `0..15` enumerated in §3.1 — note `t1_a2_origin` and `t1_a2_reul3_origin` are already Seeds `0` and `3` for every $n \in N_{\text{confirm}}$!). **Zero** extra runs are added to `n = 247` or any other integer in `N_confirm`.
3. **Disclosed Exposed Descriptive Strata (NEVER Pooled Into Gates A or C):**
   - Part B re-audits committed Cycles 15–18 archives (`71` Tier-A KKT runs + archived `506 kick_2` JSON + `18` Part-3B winners).
   - Part C additionally evaluates `a2_disk_origin` and `a2_reul3_origin` (`max_iter = 600`) on disclosed exposed `[103, 127, 169, 217]` ONLY, reported in a strictly separate descriptive table.

---

## 2. Shared Exact Oracles, KKT Criterion, Solver Policy & Self-Contained Persistence (`C2`, `C3`, `C7`, `C9`)

1. **Exact Dyadic-Integer Separation & $c_n$ Oracle (`[V]`):**
   - Common-denominator exact integer arithmetic via `Fraction(float(x))`.
   - Full all-pairs brute force for $n \le 400$ AND on **every** per-$n$ winner, **every** jammed run, and **every** certified witness regardless of $n$. Margin-rigorous screened exact oracle for non-winner $n > 400$ runs (disclosed explicitly).
2. **Exact `kkt_certified` Definition (`C2`):**
   A run is `kkt_certified = True` iff ALL four hold simultaneously:
   - `strictly_unit_separated_exact == True` (`min_d2 ≥ 1` in exact dyadic integers),
   - `stress_inf_res ≤ 1e-10` (minimum-residual nonnegative equilibrium self-stress on active graph at `tol_active = 1e-9`),
   - `motzkin_ok == True` (`motzkin_delta ≤ 1e-10` on active graph at `tol_active = 1e-9`),
   - active LP status is `ok` (not `solver_unknown`).
3. **3-Step LP Fallback Chain (`solve_lp_fallback`):**
   - Step 1: `highs-ds` (default tol, `time_limit = 10.0`); Step 2: `highs-ipm` (`time_limit = 10.0`); Step 3: `highs-ds` (`presolve = False`, `time_limit = 10.0`).
   - Log `status2_retry_event` on **both** Step 1 and Step 2.
   - Distinct statuses: `ok`, `infeasible_all_solvers` (reported alongside `n_unknown`, never counted as determinate rigidity), `solver_unknown`.
4. **Robust vs Raw Stage-2 $E^+$ & Jamming Definitions (`C7`):**
   - Raw Stage-2 candidate set $E^+_{\text{raw}}$: $\sigma$-capped LP on Stage-1 core $S_1$ (`box = 10.0`, completion loop, $\tau_\sigma = 10^{-6}$).
   - Robust set $E^+_{\text{robust}} := \{e \in E^+_{\text{raw}} : s_{\max}(e) \ge 10^{-3}\}$, where $s_{\max}(e)$ is the maximum achievable unilateral slack of strut $e$ on $S_1$ (`box = 10.0`, all struts $\ge 0$, all cables $\le 0$).
   - Report BOTH `jammed_raw` (`n_rattlers == 0 ∧ |E+_raw| == 0 ∧ nullity == 0 ∧ stage1/2/3 ok`) AND `jammed_robust` (`n_rattlers == 0 ∧ |E+_robust| == 0 ∧ nullity == 0 ∧ stage1/2/3 ok`). Primary Gate C uses `jammed_robust` and reports `jammed_raw` alongside it.
5. **Complete `F1` Full-$n$ Witness Extraction (`C6`):**
   - `certified_collective_release`: exact dyadic-integer all-pairs + `sqSum` certificate (`ε ∈ {10^-2..10^-8}`) from the full-$n$ rattler-lifted L1 witness LP on $E^+_{\text{robust}} \neq \emptyset$.
   - `certified_round0_rattler_release`: exact dyadic-integer all-pairs + `sqSum` certificate from strict Round-0 single-vertex rattlers (tested whenever `n_round0_rattlers ≥ 1`).
   - `certified_any_full_n_release := certified_collective_release ∨ certified_round0_rattler_release`. Both sub-flags are reported separately everywhere.
6. **Runtime Planning & Non-Truncation Policy (`C3`):**
   - Per-run SLTP cap: `max_iter = 600`, `r_init = 0.05`, `r_min = 1e-12`, per-LP `time_limit = 10.0` (3× Cycle 16's typical 140–214 termination step count).
   - Planning target: ~12–25 min on 14 CPU workers (`OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1`). This planning estimate is **NOT** a stopping or truncation rule: all 160 runs on `N_confirm` and all Part B / Part C runs execute to their deterministic per-run termination condition. Any run failing to reach `kkt_certified = True` is counted in `n_unknown_runs` (`I4.b`).
7. **Self-Contained Persistence (`C9`, `assay I2.b`):**
   - Persist `pts_init` (exact initial seed coordinates passed to SLTP), `pts_final` (final float64 coordinates), AND exact rational witness payloads (`anchor`, `v_rat` or `w_best`/`a_best`/`v_lift`, `eps_cert_max`, `sha256`) for every per-$n$ winner, every jammed run, every Part B run, and every `N_confirm` run (in `experiments/results/cycle19_peak_cliff_jamming_u8.json` + gzipped coordinates/witness archive `experiments/results/cycle19_witnesses_and_coords.json.gz` with SHA-256 recorded in the main JSON!).

---

## 3. Part A — Deciding `H2` vs `H3` on `N_confirm` (10 Unexposed Integers × 16 Deterministic Seeds = 160 Runs)

### 3.1 Complete Deterministic 16-Seed Enumeration (`B2`)
For every $n \in N_{\text{confirm}}$, define deterministic per-run RNG `rng = np.random.default_rng(190000 + 100 * n + seed_id)` and target radius $R_n := \frac{1}{2}\sqrt{\frac{2\sqrt{3}}{\pi} n}$. All ties in lattice sorting use exact deterministic tuple `(key, atan2(y, x), x, y)`:

| `seed_id` | `seed_label` | Topology | Exact Parameters & Deterministic Cardinality Rule |
|---:|---|---|---|
| `0` | `t1_a2_origin` | `T1` | Center `(0, 0)`, exact $n$ closest $A_2$ points by `r²`, jitter `0.0` |
| `1` | `t1_a2_deep_hole` | `T1` | Center `(1/2, √3/6)`, exact $n$ closest $A_2$ points by `r²`, jitter `1e-3` |
| `2` | `t1_a2_edge_mid` | `T1` | Center `(1/2, 0)`, exact $n$ closest $A_2$ points by `r²`, jitter `1e-3` |
| `3` | `t1_a2_reul3_origin` | `T1` | Center `(0, 0)`, exact $n$ smallest Reuleaux-3 score `r / r_reul3(θ)`, jitter `1e-3` |
| `4` | `t2_belt_origin_h48` | `T2` | Center `(0, 0)`, carve $h = 0.48$, greedy ring on $\partial B(0, R_n)$ + trim/pad |
| `5` | `t2_belt_origin_h52` | `T2` | Center `(0, 0)`, carve $h = 0.52$, greedy ring on $\partial B(0, R_n)$ + trim/pad |
| `6` | `t2_belt_hole_h48` | `T2` | Center `(1/2, √3/6)`, carve $h = 0.48$, greedy ring on $\partial B(0, R_n)$ + trim/pad |
| `7` | `t2_belt_hole_h52` | `T2` | Center `(1/2, √3/6)`, carve $h = 0.52$, greedy ring on $\partial B(0, R_n)$ + trim/pad |
| `8` | `t3_vac3_origin` | `T3` | Center `(0, 0)`, $n + 3$ closest $A_2$, remove `k_vac = 3` in `[0.35, 0.85] R_n`, L-BFGS (`200`) |
| `9` | `t3_vac6_origin` | `T3` | Center `(0, 0)`, $n + 6$ closest $A_2$, remove `k_vac = 6` in `[0.35, 0.85] R_n`, L-BFGS (`200`) |
| `10` | `t3_vac3_hole` | `T3` | Center `(1/2, √3/6)`, $n + 3$ closest $A_2$, remove `k_vac = 3` in `[0.35, 0.85] R_n`, L-BFGS (`200`) |
| `11` | `t3_vac6_hole` | `T3` | Center `(1/2, √3/6)`, $n + 6$ closest $A_2$, remove `k_vac = 6` in `[0.35, 0.85] R_n`, L-BFGS (`200`) |
| `12` | `t4_wedge3_10deg` | `T4` | `M = 3` radial wedges, alternating `±5°` (misorientation `10°`), clash-resolve + L-BFGS (`200`) |
| `13` | `t4_wedge3_20deg` | `T4` | `M = 3` radial wedges, alternating `±10°` (misorientation `20°`), clash-resolve + L-BFGS (`200`) |
| `14` | `t4_wedge6_15deg` | `T4` | `M = 6` radial wedges, alternating `±7.5°` (misorientation `15°`), clash-resolve + L-BFGS (`200`) |
| `15` | `t4_wedge6_30deg` | `T4` | `M = 6` radial wedges, alternating `±15°` (misorientation `30°`), clash-resolve + L-BFGS (`200`) |

- **Exact `T1` Seed 3 (`r_reul3(θ)`):** Three-fold Reuleaux-like radial weight `r_reul3(θ) := 1 + 0.04 cos(3θ)` centered at `(0, 0)` (identical to `cycle18`'s `a2_reul3_origin` radial weight `constant_width_cut_a2(n, (0, 0), 0.0, 3, 0.04)`).
- **Exact `T2` Trim/Pad Rule (`R1`):** Take core $C = (A_2 - c) \cap B(0, R_n - h)$. Scan $\theta \in [0, 2\pi)$ in steps $\Delta\theta = 2\arcsin(1/(2 R_n)) + 10^{-9}$ from $\theta_0 = 0$, adding $R_n(\cos\theta, \sin\theta)$ whenever `dist ≥ 1` from all points in $C$ and all previously added ring points. If $|C \cup \text{ring}| > n$, deterministically remove excess ring points with **largest scan index** until cardinality $= n$; if $|C \cup \text{ring}| < n$, add closest remaining $A_2 - c$ points sorted by `(r², atan2, x, y)` that satisfy `dist ≥ 1` from all already-selected points until cardinality $= n$. Finally add jitter `1e-3` and rescale by `1 / min_dist` if `min_dist < 1`.
- **Exact `T3` Vacancy Selection (`R1`):** Sort all $n + k_{\text{vac}}$ points by `(r², atan2, x, y)`; let $I_{\text{ann}}$ be the sorted list of indices with $0.35 R_n \le r \le 0.85 R_n$ (fallback to all indices if $|I_{\text{ann}}| < k_{\text{vac}}$); delete `k_vac` indices via `rng.choice(I_ann, size=k_vac, replace=False)`, add jitter `2e-2`, then run L-BFGS pre-relaxation.
- **Exact `T4` Wedge Clash-Resolution (`R1`):** Partition $\R^2$ around `(0, 0)` into $M$ equal angular sectors $[2\pi j/M, 2\pi(j+1)/M)$ ($j = 0, \dots, M-1$). Fill each sector $j$ with points of the origin-centered $A_2$ lattice rotated by $(-1)^j \alpha$ ($\alpha \in \{5^\circ, 10^\circ, 7.5^\circ, 15^\circ\}$) inside $B(0, 1.15 R_n)$. Sort all candidate points globally by `(r², atan2, x, y)` and greedily accept each point iff its distance to all previously accepted points is $\ge 0.95$, stopping at exact cardinality $n$ (if fewer than $n$ survive, expand radius by $+1.0$ and repeat); then run L-BFGS pre-relaxation.
- **Exact `T3` & `T4` Smooth Pre-Relaxation:** 200 iterations of SciPy `L-BFGS-B` minimizing $J(X) = \frac{1}{\beta}\log\sum_{i<j} e^{\beta \|x_i - x_j\|^2} + 50\sum_{i<j}\max(0, 1.02^2 - \|x_i - x_j\|^2)^2$ ($\beta = 20 / R_n^2$), rescaling by `1 / min_dist` if `min_dist < 1` before SLTP polish (`max_iter = 600`).

### 3.2 Pre-Registered Gate A Decision Rules & Sensitivity Decomposition (`C1`)
Let $c^{\max}(n)$ be the maximum exact $c_n$ among `kkt_certified = True` runs at $n \in N_{\text{confirm}}$ (require all 10 integers to have $\ge 1$ `kkt_certified` run; else `Gate A-Inconclusive`). Define:
- $\overline{c}_{\text{cliff,hi}} := \frac{1}{3}\bigl(c^{\max}(517) + c^{\max}(704) + c^{\max}(928)\bigr)$,
- $\overline{c}_{\text{hi}} := \frac{1}{4}\bigl(c^{\max}(690) + c^{\max}(704) + c^{\max}(913) + c^{\max}(928)\bigr)$,
- $\overline{\Delta c}_{\text{pair}} := \frac{1}{5}\sum_{j=1}^5 \bigl(c^{\max}(\text{peak}_j) - c^{\max}(\text{cliff}_j)\bigr)$.

Mutually exclusive & exhaustive outcomes (evaluated in order):
1. **`Gate A-H2-CliffBreak ([E]):`** $\overline{c}_{\text{cliff,hi}} \ge 0.28$ (multi-topology / unchoked optimization exceeds the C16 cliff winners' level at comparable $n$ — where C16 cliff winners averaged ~0.25 across $n \in \{506, 697, 902, 1057\}$ — directly supporting optimizer-artifact hypothesis `H2`).
2. **`Gate A-ShellPersist ([E]):`** NOT `Gate A-H2-CliffBreak`, AND $\overline{\Delta c}_{\text{pair}} \ge +0.06$ (Loeschian lattice-shell structure persists among best-found packings — confirming cliff-selection bias in C16's $c_n$ drop without by itself proving non-T1 optimizer escape; report mandatory descriptive sensitivity $\overline{\Delta c}_{\text{pair}}^{\text{no-T1}}$ and ratio $\overline{\Delta c}_{\text{pair}} / \overline{\Delta c}_{A_2}$ per `C1`).
3. **`Gate A-H3 ([E]):`** Neither of the above, AND $|\overline{\Delta c}_{\text{pair}}| < 0.04$ AND $\overline{c}_{\text{hi}} < 0.32$ (multi-topology search lifts cliffs to match peaks and the shared high-$n$ envelope remains strictly bounded inside a modest boundary-belt ceiling).
4. **`Gate A-Inconclusive ([E]):`** Otherwise (including any $n \in N_{\text{confirm}}$ with zero `kkt_certified` runs).

---

## 4. Part B — Replication (`F1`/`F3`) + Unobserved Post-Collision `[U]` #8 Closure & `1057` Status-4 (`B1`, `C4`)

1. **Step B1 (Pre-Documented Replication — Disclosed Exposed Archives):**
   Re-audit all `71` Tier-A KKT runs + `cycle18_c16_506_kick2_polished.json` + all `18` Part-3B winners with both `E+_raw`/`E+_robust` and separate `certified_collective_release` vs `certified_round0_rattler_release` flags.
2. **Step B2.1 (Pre-Documented Replication — Archived Rational Saddle Check):**
   Re-run the all-$S_1$-active-edges bounded-$a$ (`[-2, 2]`) second-order LP on archived `C15 n=217 a2_reul3_1` and `C16 n=697 a2_disk_02`, checking exact-integer brute-force ladders across $t \in \{10^{-2}, \dots, 10^{-7}\}$.
3. **Step B2.2 (Unobserved Confirmatory Local-Minimum Audit — Decides `[U]` #8, `C4`):**
   - **On `C15 n=217 a2_reul3_1`:** Starting from archived coords shifted along the Step B2.1 exact quadratic arc at each pinned step $t_{\text{init}} \in \{10^{-3}, 2\times 10^{-3}, 5\times 10^{-3}\}$ (rescaled to exact unit separation if needed), run high-precision SLTP polish (`r_init = 1e-3`, `r_min = 1e-14`, `max_iter = 600`). Select the qualifying strictly unit-separated post-collision configuration (`stress_inf_res < 1e-13` and zero inactive gaps in $(10^{-10}, 10^{-6})$) maximizing exact $c_n$, with ties broken by smallest $t_{\text{init}}$ (`R1`).
   - **On `C16 n=697 a2_disk_02`:** Starting from archived coords (`t_init = 0`) and shifted `t_init = 1e-5` along its Step B2.1 kernel mode, run the same high-precision SLTP polish (`r_init = 1e-4`, `r_min = 1e-14`, `max_iter = 600`) to close its four `4.44e-8` near-active struts, selecting the qualifying strictly unit-separated point (`stress_inf_res < 1e-13` and zero inactive gaps in $(10^{-10}, 10^{-6})$) maximizing exact $c_n$, with ties broken by smallest $t_{\text{init}}$ (`R1`).
   - **Pre-Registered Mutually Exclusive & Exhaustive Classification (evaluated on each post-collision point in exact order):**
     1. `polish_failed_target`: failed to achieve `stress_inf_res < 1e-13` or zero gaps in $(10^{-10}, 10^{-6})$;
     2. `converted_to_first_order_flex`: Stage-2 `|E+_robust| > 0` (with exact full-$n$ release certificate checked);
     3. `second_order_descent_persists`: `|E+_robust| == 0`, Stage-3 `nullity > 0`, AND all-$S_1$-edges bounded-$a$ (`[-2, 2]`) LP yields a qualifying consecutive pair $(t_k, t_{k+1})$ with exact-integer strict $\rho^2$ decrease, $|\Delta\rho^2/\rho^2| \ge 10^{-8}$, $\kappa^* > 10^{-7}$, and $q(t_k), q(t_{k+1}) \in [0.5, 2.0]\,\kappa^*(1 + 1/D^2)$;
     4. `second_order_rigid_or_jammed`: `|E+_robust| == 0` AND (`nullity == 0` OR $\kappa^* \le 10^{-7}$);
     5. `inconclusive_sub_threshold`: otherwise (e.g. $\kappa^* > 10^{-7}$ with $|\Delta\rho^2/\rho^2| < 10^{-8}$ or no qualifying consecutive pair).
4. **Step B3 (Unobserved Diagnostic — `n = 1057` Status-4 Resolution):**
   Test rescaled Stage-2 boxes (`box ∈ {1.0, 5.0, 10.0}`) with `highs-ds`, `highs-ipm`, and `presolve=False` on `C16 n=1057 a2_disk_06` and `a2_reul3_15`, recording exact dual/primal residuals and reporting cleanly as `[E]`/`[V]` if certified or `[U]` if all boxes return status 4.

---

## 5. Part C — Stress-Testing `H1` vs `H4` (Jammed-Packing Ceiling Above $n = 91$, `B3`, `C6`, `C7`)

- **Primary Confirmatory Stratum (`N_confirm`, 160 Equal-Budget Runs, Zero Extra Runs):**
  Evaluate both `jammed_robust` and `jammed_raw` across all `160` runs on `N_confirm`.
- **Separate Exposed Descriptive Stratum (NEVER Pooled Into Gate C):**
  Run `a2_disk_origin` and `a2_reul3_origin` (`max_iter = 600`) on disclosed exposed `[103, 127, 169, 217]` (8 runs total) and report in a separate descriptive table.
- **Pre-Registered Gate C Outcomes (on `N_confirm` using `jammed_robust`, mutually exclusive & exhaustive):**
  1. **`Gate C-H1-Alert (Competitive Jamming Above 91, [E]):`** At least one `kkt_certified` AND `jammed_robust` run on `N_confirm` achieves $c_{\text{jam}}(n) \ge c^{\max}(n) - 10^{-5}$.
  2. **`Gate C-H4-Penalty (Quantitative Jamming Penalty Confirmed, [E]):`** Zero `Gate C-H1-Alert` events, all 10 `N_confirm` winners have `certified_any_full_n_release == True` (with `n_collective_certified_winners` reported separately per `C6`), AND every `jammed_robust` run found on `N_confirm` trails $c^{\max}(n)$ by at least $+0.08$ (including the case of zero jammed runs).
  3. **`Gate C-Inconclusive ([E]):`** Otherwise (e.g., a jammed run trails by $(10^{-5}, 0.08)$, any winner fails exact release certification, or any `N_confirm` integer has zero `kkt_certified` runs).
