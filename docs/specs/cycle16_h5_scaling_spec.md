# Pre-Registered Spec — Cycle 16 Adversarial Scaling Audit (`H5`: $c_n \sim 0.92\, n^{-1/6} \to 0$ vs. $c_n \ge c_* > 0$)

**Spec ID:** `cycle16-h5-scaling-v2` *(revised per Opus Phase 1 audit `docs/verifications/cycle16_phase1_opus_audit.md` — all Part 3 fixes incorporated)*  
**Branch:** `research/cycle16`  
**Full Sealing Rule (`assay` `I4.a`):** This specification, the pure-$A_2$ baseline script `experiments/baseline_c16_a2_cliffs.py` + its verified output `experiments/results/cycle16_a2_baselines.json`, AND the complete runnable probe `experiments/probe_c16_h5_scaling.py` (master RNG seed `2026120116`, exchangeable seed generator, scaled counts & iteration schedule, exact oracle, KKT + finite-move ladder verifier, and gate logic) will ALL be **git-committed BEFORE executing a single SLTP optimization run**.

---

## 1. Research Question & Asymmetric Verdict Structure

Cycle 15's Arm-F winners tracked $c_n \cdot n^{1/6} \in [0.905, 0.943]$, while pure-$A_2$ cuts supplied $> 90\%$ of $c_{129}$ and $c_{217}$. This sealed experiment evaluates relaxed post-crossover packings across **five uniform-depth adversarial Loeschian cliffs** where heuristic pure-$A_2$ searches (196 shifted disks + greedy peeling + Reuleaux-3/5/7 cuts) are uniformly suppressed to $c_n(A_2) \in [0.0955, 0.1049]$:

- **Asymmetry Disclosure (Opus Phase 1 Note 1):** Every strictly unit-separated output rigorously certifies a **lower bound** $c_n \ge c_n^{\text{best}}$ `[V]`. Therefore a `bounded_away` result is rigorous lower-bound evidence against $0.92\, n^{-1/6}$ decay, whereas a `decay_consistent` result is **lower-bound-limited** (could reflect optimizer difficulty growing with $n$) and requires passing a built-in effort-sensitivity check before being reported.
- **Secondary Census (`H5_rattlers`):** Track finite-move verified rattler counts (over the full $\varepsilon$-ladder $10^{-2}\dots 10^{-8}$) on all KKT-certified record-holders up to $n = 1057$.

---

## 2. Verified Uniform-Depth Cliffs & Scaled Exchangeable Seed Design

1. **Five Uniform-Depth Adversarial Sample Sizes** (Opus Phase 1 independently verified against 196 shifted disks, greedy endpoint peeling, and Reuleaux-3/5/7 $A_2$ cuts, and re-verified by `experiments/baseline_c16_a2_cliffs.py`):

   | $n$ | Pure-$A_2$ $D_{A_2}^2$ | Pure-$A_2$ $D_{A_2}$ | $c_n(A_2)$ | $0.92\, n^{-1/6}$ | Exchangeable Seeds | SLTP `max_iter` |
   |---:|---:|---:|---:|---:|---:|---:|
   | **331** *(C15 anchor)* | `361` | `19.000000` | `+0.10444` | `0.34980` | `8` | `500` |
   | **506** | `553` | `23.515952` | `+0.10493` | `0.32589` | `8` | `700` |
   | **697** | `763` | `27.622455` | `+0.10034` | `0.30902` | `10` | `900` |
   | **902** | `988` | `31.432467` | `+0.10483` | `0.29596` | `12` | `1100` |
   | **1057** *(+8 effort-check)* | `1159` | `34.044089` | `+0.09547` | `0.28825` | `16` *(8+8)* | `1300` |

   *(Total: **54 exchangeable runs**, zero `r3` ancestry. At `n = 1057`, the 16 exchangeable seeds are drawn i.i.d. so the first 8 vs full 16 provides an immediate built-in effort-sensitivity check.)*

2. **Exchangeable Seed Distribution (Master RNG Seed `2026120116`):**
   - For each $n$, half of the seeds are shifted-$A_2$ disk cuts (`m_harm = 0, eps = 0`) and half are shifted-$A_2$ Reuleaux-3 constant-width cuts (`m_harm = 3, eps ~ U(0.02, 0.055)`), each with independent uniform shift `(u, v) ~ U([0, 1)²)`, rotation `rot ~ U([0, π/3))`, and outer-annulus Gaussian jitter (`σ = 0.04` for `r > 0.75 r_max`, `σ = 0.01` inside), normalized to `min_d = 1`.
   - **Zero order-dependent plateau rules.** Every single run (all 54/54, successes and failures, `assay` `I4.e`) is logged to `experiments/results/cycle16_h5_scaling.json`.

---

## 3. SLTP Algorithm, Exact Oracle, & 5-Part Certification

1. **Sparse $O(n)$ SLTP via HiGHS:** `ACTIVE_BAND = 0.08`, `r_0 = R_CAP = 0.025`, `R_MIN = 1e-13`, 3 exact rigid-body gauge equalities, exact full-pair `max_d / min_d` strict decrease acceptance, scaled `max_iter(n)` above.
2. **Exact Dyadic `Fraction` Oracle:** Exact all-pair integer/Fraction `min_d2`, `max_d2`, `strictly_unit_separated` (`min_d2 >= 1` enforced via scale-invariant nudge), `ratio_sq = max_d2 / min_d2`, 50-digit `Decimal` `D_ratio_exact`, `c_n_ratio_exact`, and cliff gain `c_n_ratio_exact - c_n(A_2)`.
3. **5-Part First-Order KKT & Finite-Move Ladder Certification (`tol = 1e-9`):**
   - (a) Normalized equilibrium self-stress LP (`∑ c = 1`, `‖R^T ω‖_∞ < 1e-10`).
   - (b) Motzkin dual first-order descent LP infeasible (`δ* ≥ -1e-11`).
   - (c) Contact-count ladder across `1e-12, 1e-10, 1e-9, 1e-8, 1e-7`.
   - (d) Max-support stress LP (`bounds = (0, 1e4)`, `presolve = False`), reporting **both** all-contacts-on-core rank AND stressed-edges-only core rank.
   - (e) Single-vertex escape LP **plus exact-`Fraction` finite-move ladder** `ε ∈ {1e-2, 1e-3, 1e-4, 1e-5, 1e-6, 1e-7, 1e-8}` along each claimed rattler's escape direction (or away from nearest neighbor for zero-contact vertices), recording `eps_max` per rattler, `n_finite_move_rattlers_ge_1e6`, and `n_finite_move_rattlers_ge_1e8` (explicitly separating genuine finite pockets from `1e-8` tolerance artifacts).

---

## 4. Pre-Registered Order-Invariant Decision Rules

Let $c_n^{\text{best}}$ be the maximum `c_n_ratio_exact` among runs at size $n$ passing **both** `kkt_certified = True` AND `final_r < 1e-10`.

1. **Convergence Validity Gate (Opus Note 3):** Require at least `75%` of seeds at each $n$ (`6/8`, `6/8`, `8/10`, `9/12`, `12/16`) to pass `kkt_certified = True` AND `final_r < 1e-10`. If this fails at `n = 902` or `n = 1057`, report `inconclusive_underconverged` (while still reporting exact certified lower-bound witnesses `c_n ≥ c_n^{best}`).
2. **Effort-Sensitivity Gate for Decay (Opus Note 1):** At `n = 1057`, let $\Delta_{16\text{ vs }8} := c_{1057}^{\text{best}}(16\text{ seeds}) - c_{1057}^{\text{best}}(\text{first } 8\text{ seeds})$. A decay verdict requires $\Delta_{16\text{ vs }8} \le 0.010$ (confirming doubling seed effort at the largest $n$ did not substantially raise $c_{1057}^{\text{best}}$).
3. **Scaling Verdict (`H5`):**
   - **`bounded_away_kills_092_decay`:** Validity gate passes AND $c_{902}^{\text{best}} \ge +0.320$ AND $c_{1057}^{\text{best}} \ge +0.320$ (exceeding $0.92\, n^{-1/6} \in \{0.2960, 0.2882\}$ by $> 0.024$ and beating pure-$A_2$ by $> +0.215$).
   - **`decay_consistent_lower_bound_limited`:** Validity gate passes AND effort-sensitivity gate passes ($\Delta_{16\text{ vs }8} \le 0.010$) AND $c_{902}^{\text{best}} \le +0.295$ AND $c_{1057}^{\text{best}} \le +0.285$ AND $c_{1057}^{\text{best}} \le c_{331}^{\text{best}} - 0.040$ AND OLS log-log slope $\hat{\beta} \le -0.10$.
   - **`inconclusive` (`[U]`):** Otherwise (reporting all 5 exact certified lower-bound witnesses `c_n ≥ c_n^{best}` `[V]`, cliff gains `c_n^{best} - c_n(A_2)`, top-1 vs top-2 gaps, and OLS log-slope $\hat{\beta}$).

---

## 5. Post-Seal Engineering Deviation Log

- **2026-12-01 (post-seal commits `44d4b5e` and follow-up):** During the first execution of `experiments/probe_c16_h5_scaling.py` (sealed at `5c500a4`), 52/54 runs completed in ~6.5 minutes, while the final two `n = 1057` workers (`a2_disk_06`, `a2_reul3_07`) spun at ~99% CPU for >34 minutes inside HiGHS primal simplex (`HEkkPrimal::solvePhase2`).
  - Commit `44d4b5e` first guarded the post-hoc diagnostic LP `res3` (`time_limit=20.0` + `highs-ipm` fallback). When the same two seeds still hung on re-run, direct per-LP tracing isolated the exact cycling site to `run_sltp` (`shape=(2939, 2115)`, `n_vars = 2n + 1`) under `primal/dual_feasibility_tolerance = 1e-10` with unbounded HiGHS wall time.
  - **Surgical fix:** Added `"time_limit": 10.0` to `run_sltp`'s HiGHS call, with a `method="highs-ipm"` (`time_limit=10.0`, identical `1e-10` tolerances) fallback strictly on `status == 1` (time-limit hit), leaving all non-cycling LP calls bit-for-bit unchanged.
  - **Zero scientific impact:** No target sizes, seeds, master RNG (`2026120116`), SLTP formulation/iterations/tolerances, exact oracle, KKT criteria, or pre-registered verdict thresholds were altered.
