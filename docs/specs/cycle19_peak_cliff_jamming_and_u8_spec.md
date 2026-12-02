# Cycle 19 — Pre-Registered Specification: Paired Peak-vs-Cliff Topology Audit (`H2` vs `H3`), Jammed-Ceiling Stress Test (`H1` vs `H4`), and `F1`/`F3`/`[U]` #8 Closure

- **Spec ID:** `cycle19-peak-cliff-jamming-u8-v1`
- **Branch:** `research/cycle19`
- **Status:** Draft pending Opus `xhigh` Phase 1 pre-seal audit (NO execution prior to Phase 1 PASS and git seal commit `I4.a`).
- **Companion Lean 4 Tracks:**
  - `Erdos103/SharpOffLatticeAndStability.lean` (unconditional uniform $\Omega(\sqrt{n})$ off-lattice defect + `SharpOler` $O(D)$ linear area stability & $\max \ell_i \le 5 D^{2/3}$ sublinear hull-edge theorem)
  - `Erdos103/SixSectorBounds.lean` (6-sector uphill-shifted armchair packing + discrete $(\Z/N\Z)^2$ $C_6$-bijection giving $\forall^\infty n,\ 1/250 \le \operatorname{secondOrderDefect}(n)$)

---

## 1. Strict Exposure Stratification (`assay I5.c`, `I5.e`)

1. **Primary Unexposed Confirmatory Holdout `N_confirm` (`confirm_peeks = 0`):**
   Five matched `(Loeschian Peak, Loeschian Cliff)` pairs (10 integers total), selected strictly from pure mathematical $A_2$ Wyckoff-disk shell norms with **zero** prior optimization exposure in Cycles 1–18:
   - Pair 1: `(247, 264)` — $c_{247}(A_2) = 0.4097$, $c_{264}(A_2) = 0.0617$ ($\Delta_{A_2} = +0.3480$)
   - Pair 2: `(384, 364)` — $c_{384}(A_2) = 0.3534$, $c_{364}(A_2) = 0.0592$ ($\Delta_{A_2} = +0.2942$)
   - Pair 3: `(499, 517)` — $c_{499}(A_2) = 0.3918$, $c_{517}(A_2) = 0.0645$ ($\Delta_{A_2} = +0.3273$)
   - Pair 4: `(690, 704)` — $c_{690}(A_2) = 0.3619$, $c_{704}(A_2) = 0.0228$ ($\Delta_{A_2} = +0.3391$)
   - Pair 5: `(913, 928)` — $c_{913}(A_2) = 0.2965$, $c_{928}(A_2) = -0.0115$ ($\Delta_{A_2} = +0.3080$)
   *(Note: Pure $A_2$ shell norms are deterministic lattice counts; none of these 10 integers was ever optimized in Cycles 1–18. Prior to sealing, Opus Phase 1 will independently verify zero committed-archive exposure across `experiments/results/*.json`, `experiments/*.py`, and `docs/`.)*
2. **Disclosed Exposed Archive / Diagnostic Set `N_exposed` (NEVER pooled into Gate A):**
   - Part B re-audits the committed Cycle 15–18 archives (`71` Tier-A KKT runs + archived `506 kick_2` polished JSON + `18` Part-3B winners), specifically closing `F1`, `F3`, `[U]` #8 (`C15 n=217 a2_reul3_1`, `C16 n=697 a2_disk_02`), and the two `n = 1057` HiGHS status-4 `[U]` runs (`a2_disk_06`, `a2_reul3_15`).
   - Part C additionally evaluates symmetry-preserving origin seeds (`a2_disk_origin`, `a2_reul3_origin`) on disclosed exposed `[103, 127, 169, 217]` (reported in a separate descriptive table from `N_confirm`).

---

## 2. Shared Exact Oracles, Solver Policy & Self-Contained Witness Persistence (`assay I2.b`)

1. **Exact Dyadic-Integer Separation & $c_n$ Oracle (`[V]`):**
   - All final configurations are verified via common-denominator exact integer arithmetic (`Fraction(float(x))`). For $n \le 400$, full all-pairs brute force is mandatory; for $n > 400$, margin-rigorous screened exact arithmetic is used (and full all-pairs brute force is run on every certified witness and every per-$n$ winner!).
2. **3-Step LP Fallback Chain (`solve_lp_fallback`):**
   - Step 1: `highs-ds` (default tolerances, `time_limit = 10.0`), Step 2: `highs-ipm` (`time_limit = 10.0`), Step 3: `highs-ds` (`presolve = False`, `time_limit = 10.0`).
   - Log `status2_retry_event` on **both** Step 1 and Step 2 (fixing Cycle 18 Part A note `n6.1`).
   - Distinct terminal statuses: `ok`, `infeasible_all_solvers` (excluded from determinate rigidity counts and reported separately alongside `n_unknown`), `solver_unknown`.
3. **Robust Slack-Floored Stage-2 $E^+$ Rule (Fixing Cycle 18 Spurious-$E^+$ Artifact):**
   - On the Stage-1 core $S_1$, identify active struts (`tol_active = 1e-9`) and solve the $\sigma$-capped Stage-2 LP (`box = 10.0`, completion loop, $\tau_\sigma = 10^{-6}$) to obtain raw candidate set $E^+_{\text{raw}}$.
   - **Mandatory Per-Edge Slack Floor:** For each candidate edge $e \in E^+_{\text{raw}}$, compute its maximum achievable unilateral slack $s_{\max}(e)$ on $S_1$ (`box = 10.0`, all struts $\ge 0$, all cables $\le 0$). Retain $e \in E^+_{\text{robust}}$ iff $s_{\max}(e) \ge 10^{-3}$. Report both $|E^+_{\text{raw}}|$ and $|E^+_{\text{robust}}|$.
4. **`F1` Complete Full-$n$ Witness Extraction (Zero Blind-Spot on $E^+ = \emptyset$):**
   - If $E^+_{\text{robust}} \neq \emptyset$, extract the full-$n$ rattler-lifted linear witness via the canonical-anchor L1 witness LP on $E^+_{\text{robust}}$.
   - If $E^+_{\text{robust}} = \emptyset$ **and** Stage 1 found $\ge 1$ Round-0 strict single-vertex rattler, extract exact-integer certified single-vertex Round-0 release witnesses directly (testing up to all Round-0 rattlers against the full-$n$ exact dyadic-integer all-pairs + `sqSum` oracle at $\varepsilon \in \{10^{-2}, \dots, 10^{-8}\}$).
   - Report both `certified_collective_release` ($E^+_{\text{robust}} > 0$) and `certified_any_full_n_release` (collective OR Round-0 rattler) separately so counts remain 100% comparable to Cycle 18!
5. **Self-Contained Persistence (`assay I2.b`, `I7`):**
   - For every per-$n$ winner, every jammed run, every polished configuration, and every Part B `[U]` #8 run, persist full `pts` (`float64` list) AND exact witness payloads (`anchor`, `v_rat` or `w_best`/`a_best`/`v_lift`, `eps_cert_max`, `sha256`) directly in `experiments/results/cycle19_peak_cliff_jamming_u8.json` (or companion gzipped JSON) so any verifier can check every `[V]` claim without re-running optimizers.

---

## 3. Part A — Deciding `H2` vs `H3` on `N_confirm` (10 Unexposed Integers × 16 Runs = 160 Runs)

### 3.1 Equal-Budget Multi-Topology Portfolio (`I5.e`)
For every $n \in N_{\text{confirm}} = \{247, 264, 384, 364, 499, 517, 690, 704, 913, 928\}$, run exactly **16 deterministic runs** (4 seeds × 4 topologies, identical `max_iter = 1200`, `r_init = 0.05`, `r_min = 1e-12`, KKT polish to `stress_inf_res ≤ 1e-10`):
1. **`T1_single_grain_a2` (4 seeds):** Best-Wyckoff disk (`origin`, `deep_hole`, `edge_mid`) + Reuleaux-3 cut (`seed = 100 + k`), testing pure step-cap unchoking (`1200` vs C16's `~150` steps).
2. **`T2_armchair_belt_a2` (4 seeds):** Shifted $A_2$ core inside $B(0, R - h)$ ($h \in \{0.48, 0.52\}$) + deterministic unit-separated greedy circular outer ring on $\partial B(0, R)$, trimmed/padded to exact cardinality $n$, followed by SLTP polish.
3. **`T3_vacancy_core_anneal` (4 seeds):** $A_2$ disk of $n + k_{\text{vac}}$ ($k_{\text{vac}} \in \{3, 6\}$) with deterministic interior/sub-boundary vacancy removal + smooth log-sum-exp diameter L-BFGS pre-relaxation (`200` iters) + SLTP polish.
4. **`T4_multi_wedge_twin` (4 seeds):** 3-sector and 6-sector rotated-$A_2$ twin/polycrystal seeds (misorientation $\in \{10^\circ, 20^\circ, 30^\circ\}$) pre-relaxed via smooth-diameter L-BFGS (`200` iters) + SLTP polish.

For every run, record exact $c_n$ (`[V]`), KKT status (`stress_inf_res`, `motzkin_delta`), `a2_align_1deg`, `int_deg6_frac`, Stage-1/2/3 jamming audit, and exact full-$n$ release certificate.

### 3.2 Pre-Registered Gate A Decision Rules (Mutually Exclusive & Exhaustive)
Let $c^{\max}(n)$ be the maximum exact $c_n$ among strictly unit-separated, KKT-certified (`stress_inf_res ≤ 1e-10`) runs at $n \in N_{\text{confirm}}$ (require all 10 integers evaluable with $\ge 1$ KKT run; otherwise `Gate A-Inconclusive`). Define:
- $\overline{c}_{\text{cliff,hi}} := \frac{1}{3}\bigl(c^{\max}(517) + c^{\max}(704) + c^{\max}(928)\bigr)$,
- $\overline{c}_{\text{hi}} := \frac{1}{4}\bigl(c^{\max}(690) + c^{\max}(704) + c^{\max}(913) + c^{\max}(928)\bigr)$,
- $\overline{\Delta c}_{\text{pair}} := \frac{1}{5}\sum_{j=1}^5 \bigl(c^{\max}(\text{peak}_j) - c^{\max}(\text{cliff}_j)\bigr)$.

Outcomes (evaluated in exact order, mutually exclusive & exhaustive):
1. **`Gate A-H2 (Optimizer/Cliff Artifact Confirmed, [E]):`** $\overline{c}_{\text{cliff,hi}} \ge 0.28$ **OR** $\overline{\Delta c}_{\text{pair}} \ge +0.06$.
2. **`Gate A-H3 (Genuine Asymptotic Decay / Belt Ceiling, [E]):`** NOT `Gate A-H2`, AND $|\overline{\Delta c}_{\text{pair}}| < 0.04$ AND $\overline{c}_{\text{hi}} < 0.32$.
3. **`Gate A-Inconclusive ([E]):`** Otherwise (or if any $n \in N_{\text{confirm}}$ has zero KKT-certified runs).

---

## 4. Part B — Closing `F1`, `F3`, `[U]` #8, and `n = 1057` Status-4 Cleanly

1. **Retrospective `F1` + Robust-$E^+$ Re-Audit (Disclosed Exposed Archives):**
   - Re-audit all `71` Tier-A runs + `cycle18_c16_506_kick2_polished.json` + all `18` Part-3B winners with both `E+_robust` (`max_slack ≥ 1e-3`) and Round-0 rattler exact certification, reporting separate counts for collective vs Round-0 releases.
2. **`F3` All-$S_1$-Edges Bounded-$a$ Second-Order Audit & Post-Collision Local-Minimum Closure of `[U]` #8 (`C15 n=217 a2_reul3_1`, `C16 n=697 a2_disk_02`):**
   - **Step B2.1 (Archived Rational Saddle Check):** Re-run the second-order LP on `217` and `697` including **all** $S_1$ active struts (`tol = 1e-9`) with `|a| ≤ 2`, checking exact-integer brute-force strict $\rho^2$ decrease across $t \in \{10^{-2}, 10^{-3}, \dots, 10^{-7}\}$.
   - **Step B2.2 (Post-Collision True Local-Minimum Test — Decides `[U]` #8!):**
     - On `n = 217`: step along the exact-certified $t = 10^{-3}$ quadratic-arc direction (and `t = 2e-3, 5e-3`), then run high-precision SLTP polish (`r_min = 1e-14`, `max_iter = 600`) to close the `4e-3` inactive strut cleanly until `stress_inf_res < 1e-13` and zero near-active gaps lie in $(10^{-10}, 10^{-6})$.
     - On `n = 697`: polish from archived coords (and small step along its kernel direction) with `r_min = 1e-14` to close the four `4.44e-8` near-active struts until `stress_inf_res < 1e-13` and zero gaps lie in $(10^{-10}, 10^{-6})$.
     - Re-run Stage 1, Stage 2 (`E+_robust`), Stage 3 (SVD kernel), and the all-$S_1$-edges bounded-$a$ second-order LP on the **post-collision true local minima** to determine whether `[U]` #8's quadratic descent persists at the true local optimum, converts to a first-order flex, or terminates in a second-order-rigid / jammed minimum.
3. **`n = 1057` Status-4 Resolution (`C16 n=1057 a2_disk_06` & `a2_reul3_15`):**
   - Test rescaled box (`box = 1.0`, `box = 5.0`, `box = 10.0`) and `scipy.optimize.linprog` dual/IPM + exact-Fraction stress verification on both `[U]` runs; record cleanly as `[V]`/`[E]` if resolved or `[U]` if still numerically ill-conditioned.

---

## 5. Part C — Stress-Testing `H1` vs `H4` (Jammed-Packing Ceiling at $n > 91$)

- Audit jamming (`n_stage1_rattlers == 0`, `E+_robust == 0`, `nullity == 0`, KKT-certified) across:
  1. All `160` unexposed runs on `N_confirm` (`247..928`), AND
  2. Dedicated symmetry-preserving origin runs (`a2_disk_origin`, `a2_reul3_origin`, `max_iter = 1200`) on `[103, 127, 169, 217, 247]` (reported separately for exposed `[103, 127, 169, 217]` vs unexposed `247`).
- **Pre-Registered Gate C Outcomes (on `N_confirm`, mutually exclusive & exhaustive):**
  1. **`Gate C-H1-Alert (Competitive Jamming Above 91, [E]):`** At least one KKT-certified `completely_unilaterally_jammed` run on `N_confirm` achieves $c_{\text{jam}}(n) \ge c^{\max}(n) - 10^{-5}$ (tying or beating all flexible runs at the same $n$).
  2. **`Gate C-H4-Penalty (Quantitative Jamming Penalty Confirmed, [E]):`** Zero `Gate C-H1-Alert` events, all 10 `N_confirm` winners have exact-certified full-$n$ releases (`certified_any_full_n_release = True`), AND every jammed run found on `N_confirm` trails $c^{\max}(n)$ by at least $+0.08$ (including the case of zero jammed runs).
  3. **`Gate C-Inconclusive ([E]):`** Otherwise (e.g., jammed run trails by $(10^{-5}, 0.08)$, or a winner fails exact release certification / has `solver_unknown`).
