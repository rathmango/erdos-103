# Pre-Registered Spec — Cycle 15 Secondary Empirical Kill-Gate (`H5 + H3` SLTP Pilot)

**Spec ID:** `cycle15-sltp-pilot-v1`  
**Branch:** `research/cycle15`  
**Pre-Registration Rule (`assay` `I4.a`):** Committed **prior** to running `experiments/probe_c15_sltp_pilot.py` and observing any pilot output.  
**Opus Phase 1 Spec Review:** `docs/verifications/cycle15_phase1_opus_audit.md` (§Part 3, all 8 notes incorporated).

---

## 1. Research Questions

1. **Seed-Heredity Artifact Test (`H5`):** Were the mobile rattlers observed at `n ∈ {126, 127, 128, 132}` in Cycle 14 Gate 1A merely a basin artifact of `r3`-descended seeds (`from_r3_t0`/`t1`), or do `r3`-independent KKT-converged optima at `n = 127, 129` ALSO exhibit mobile rattlers (vs. genuinely jammed rattler-free singletons)?
2. **Asymptotic `c_n` Discrimination (`H3`):** Using sparse `O(n)` Sequential Linear Tensegrity Programming (SLTP) to cure dense SLSQP active-set collapse, does `c_n = √(2√3/π · n) - D(n)` remain bounded away from `0` at `n = 217, 331`, or show a decay trend toward `0`?

---

## 2. Experimental Design (2×2 Control + Large-`n` Arms)

- **Targets:** `n ∈ {127, 129, 217, 331}`.
- **2×2 Control Arm (`n = 127, 129`):**
  - **Arm R (`r3`-descended control, 2 seeds/n):** initialized from Cycle 10 `r3` (`n = 127`, perturbed/extended to `n = 129`) under the **exact same SLTP budget** as Arm F.
  - **Arm F (`r3`-independent seeds, 6 seeds/n):** ZERO `r3` ancestry — pure $A_2$ shifted disks (`a2_disk_0`, `a2_disk_1`), $A_2$ Reuleaux-3 cuts (`a2_reul3_0`, `a2_reul3_1`), perturbed curved-hexagonal seed (`curved_hex_0`), and relaxed random disk seed (`rand_relax_0`).
- **Large-`n` Arms (`n = 217, 331`):** 6 `r3`-independent seeds each (`a2_disk_0..1`, `a2_reul3_0..1`, `curved_hex_0`, `rand_relax_0`), scaled SLTP iteration cap (`max_iter = 300` for `n = 127, 129`; `350` for `n = 217`; `400` for `n = 331`).
- **All runs reported (`assay` `I4.e`):** Every seed outcome (including failed/unconverged runs) is logged in `experiments/results/cycle15_sltp_pilot.json`.

---

## 3. SLTP Algorithm, Band/Trust-Region Consistency, & Exact Oracle

- **Active Band:** Pairs with `d_ij < 1.08` (struts) or `d_ij > D - 0.08` (cables).
- **Trust-Region Consistency (Opus Note 3):** Initial per-point $L_\infty$ trust-region radius `r_0 = 0.025` (`2√2 · 0.025 = 0.0707 < 0.08`), strictly capped at `r ≤ 0.025` at all steps; EVERY candidate step is re-evaluated on **all** `n(n-1)/2` pairs before acceptance (`max_d / min_d` strict decrease required, else halve `r`), shrinking down to `r_min = 1e-13`.
- **Exact Scale-Invariant Oracle (Opus Note 4):** On every final float64 point set `P`, compute exact `Fraction` `min_d2` and `max_d2`, exact `min_d2 - 1`, exact rational `ratio_sq = max_d2 / min_d2`, and display `D_ratio_exact = √(float(ratio_sq))` and `c_n_ratio_exact = √(2√3/π · n) - D_ratio_exact`.
- **Floor Check (Opus Note 5):** Compare every `D_ratio_exact` against `floor_D = min(D_A2_bench, prior_best_D)`:
  - `n = 127`: `D_A2 = √133 = 11.532563`, `prior_best = 11.436149` (`r3`).
  - `n = 129`: `D_A2 = √133 = 11.532563` (`c_129_A2 = 0.39400`).
  - `n = 217`: `D_A2 = √229 = 15.132746` (`c_217_A2 = 0.33583`), `prior_best = 15.128201`.
  - `n = 331`: `D_A2 = 19.000000` (`c_331_A2 = 0.10444`), `prior_best = 18.950766`.
  Any run with `D_ratio_exact > floor_D` is flagged explicitly as failing the floor.

---

## 4. Pre-Registered KKT Certification & Decision Gates

### A. KKT Local-Minimum Certification (Opus Note 2)
A configuration is tagged `kkt_certified = True` ONLY IF ALL FOUR hold at `tol = 1e-9`:
1. Normalized equilibrium self-stress (`∑ c = 1`, `s ≥ 0`, `c ≥ 0`, `‖R^T ω‖_∞ < 1e-10`).
2. First-order descent LP (Motzkin dual) is **infeasible** (`δ* ≥ -1e-11`, no strict descent direction).
3. Contact counts `(n_struts, n_cables)` are reported across the full tolerance ladder `1e-12, 1e-10, 1e-9, 1e-8, 1e-7` to verify contact-set stability.
4. Per-vertex rattler classification via max-support stress LP + single-vertex escape LP (`t* > 0` or zero contacts or `≥ 180°` gap). Any candidate claiming `rattlers = 0` ("jammed singleton") MUST additionally pass a high-precision polish check before being reported as jammed.

### B. Pre-Registered Decision Rules (Opus Note 6)
- **H5 (Seed Heredity):**
  - *Artifact falsified (pervasive rattlers):* At least 2 `r3`-independent KKT-certified optima at `n ∈ {127, 129}` beat `D_A2` AND have `rattlers ≥ 1`.
  - *Jammed singleton alert:* Any `r3`-independent KKT-certified + high-precision-verified optimum beating `floor_D` has `rattlers = 0` and core rank `2n - 3`.
  - Otherwise *inconclusive (`[U]`)*.
- **H3 (`c_n` Asymptotic Signal at `n = 331`):**
  - *Bounded-away signal:* KKT-certified best of the 6 `n = 331` seeds achieves `c_331_ratio_exact ≥ 0.30` with plateau (`< 0.005` gain over last 25% of seeds).
  - *Decay signal:* KKT-certified best achieves `c_331_ratio_exact < 0.20` after plateau.
  - Otherwise *inconclusive (`[U]`)*.

---

## 5. Post-Execution Deviation & Opus Phase 2 Audit Note (2026-12-01)

Recorded transparently per `assay` `I4.a`/`I4.e` and Opus Phase 2 independent audit (`docs/verifications/cycle15_phase2_opus_audit.md`):

1. **Implementation Sealing Gap & Post-Seal `res3` Diagnostic Fix:** Only this spec (`cycle15-sltp-pilot-v1`) was sealed at commit `ec2796c`; `experiments/probe_c15_sltp_pilot.py` (RNG seed `2026120115`, seed order, gate code) was committed after execution. After the initial run, an LP scaling bug in the post-hoc max-support stress diagnostic `res3` was fixed (`bounds=[(0.0, 1e4)]`, `options={"presolve": False}`). Opus verified via a sandboxed bit-exact re-run that all 28 `pts`, exact-oracle values, `res1`, `res2`, and single-vertex rattler counts are bit-for-bit identical; the `res3` fix also re-enabled the `jammed_singleton_alert` branch (still 0 alerts, since all rattler-free `curved_hex_0` runs fail the floor).
2. **`H3` Plateau Rule Order-Dependency:** For the 6 heterogeneous seed families at `n = 331`, the "last 25% of seeds" plateau rule holds in **480/720 (2/3)** of seed permutations (failing in 1/3). Consequently, `n = 331 a2_disk_1` is reported as a **rigorously certified lower-bound witness `c_331 ≥ 0.34706`** (beating Cycle 14's `0.15367`, $A_2$'s `0.10444`, and the `2n^{-1/3} = 0.286` heuristic), NOT as a convergence-backed asymptotic proof. Future pilots should seal the seed order (or use exchangeable random seeds) and scale seed count with `n`.
3. **`H5` Scope & Tolerance-Sensitive Rattlers:** The 4 `H5` hits confirm pervasive genuinely mobile rattlers in `r3`-independent first-order KKT optima (with `n = 129 a2_disk_1`, `D = 11.5069216027`, `c_129 = +0.41964`, 8 finite-move-verified rattlers beating both `D_A2` and `r3_ctrl_1` as the headline witness), while noting that Arm F did not reach `r3`'s `11.436149` floor at `n = 127` (best `11.467371`), all KKT checks are first-order local minima (not global minimisers), and two vertices (`127 a2_reul3_1` v106; `129 r3_ctrl_1` v45) are tolerance-sensitive at `1e-8` (whereas `127 a2_disk_1` 8/8, `129 a2_disk_1` 8/8, `129 a2_reul3_1` 6/6, `217 a2_reul3_1` 8/8, and `331 a2_disk_1` 10/10 all survive finite exact-arithmetic moves `ε = 1e-6..1e-2`).
4. **Core Rank Scope:** `core_rank` in JSON includes all active contacts among stressed vertices; restricting to strictly stressed edges yields small rank deficits of 1–3 on some runs (noted in Opus audit §B2g).
