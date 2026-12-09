# Deliverables 3, 5, 6, 7 & 8: Goal Evaluation, Like-for-Like CPU/GPU Benchmarks, PASS/KILL Decision Table, Colab Starter Architecture & Exact Proof Contracts

- **Worktree / Branch:** `research/103-gpu` (isolated worktree from verified `n = 11` Lean 4 commit `3c3a4b94cd99eba5737a862827f6433df85dcbf2`)
- **Date (UTC):** `2026-12-09` (Revision `v4` — remediates all remaining items from Audits `009`, `010`, and `011`)
- **Governing Debate & Decision:** `research/debates/008-gpu-certified-geometry-abduction.md`, `research/decisions/013-gpu-track-human-gate-charter.md`
- **Pre-Registration Spec (SSOT for Gates & Contracts):** `research/specs/007-gpu-certified-geometry-phase0.spec.md` (`v4`)
- **Evidence Tags (`assay I1.a`):** `[V]` verified first-hand; `[L]` lead/peer report; `[S]` secondary metadata; `[E]` quantitative estimate with explicit driver; `[U]` unknown prior to Phase 0.

---

## 1. Deliverable 3: Candidate Goal Evaluation (Novelty, Significance, Feasibility & GPU Necessity)

In strict adherence to zero premature commitment, **neither GPU usage nor a fixed target `n` is pre-locked before Phase 0 empirical triage**. Every candidate goal (`Goal A`–`Goal E`) was cross-examined against primary literature (`A1`–`A5`, `B1`–`B2`, `C1`–`C3`), prior verified Project 103 results (`C001`–`C054`), and the unanchored two-stage abduction (`H1`–`H5`, `P1`–`P4`):

| Criterion | **Goal A** (Exact `n = 10, 12 -> 13..15`) | **Goal B** (Certified Primal Records `n = 13..60`) | **Goal C** (Hybrid Certified Global Engine) | **Goal D** (Asymptotic Erdős #103) | **Goal E** (Erdős #99 Exact Unit Triangles) |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **Post-Abduction & Post-Audit 010 Status** | **SURVIVES — Priority #1** (`n = 12, 10` CPU-first; `n = 13` CPU or Hybrid via `P0-3B`; prune `n >= 16` full proofs) | **MODIFIED — Bounded Subordinate** (`<= 2.5` CU probe, `<= 30` CU max; replayable Layer-1 integer witnesses + Krawczyk/PSLQ) | **MODIFIED — Instrumental** (`CPU-C++18` mandatory; GPU `Kernel G1` qualified via `P0-3A` **iff** `>= 5.0x` equal-work verified speedup; GPU `Kernel G2` requires separate `Spec 008+`) | **DEFERRED (`0` CUs)** (reopen only if exact small-`n` / algebraic work reveals a concrete plateau or finite mechanism) | **MODIFIED / FUSED** (settled at `n = 10, 12, 13` via `Goal A`; Huang Table 4 already gives `#K_3 >= 1` for all `n = 10..20` `[V]`, so `D_triangle > U_n` opens ONLY on Krawczyk/algebraic `#K_3 = 0` at `n = 21..22` or strictly tighter $U_n^{\text{new}}$) |
| **Differentiation vs. `A1–A5`, `B1–B2`, `C1–C3` & Project 103** | `A3/A5/B1/B2` have zero global proofs for `n >= 9`; Huang (`C029`) proved `n = 9`; Project 103 proved `n <= 8, 11`. Closing `n = 10, 12` (+ `13`) completes `2 <= n <= 12` (`13`). | Must match `B1` (`<= T_B1` display-quality or `<= D_ref^2 + 10^-9` full-precision) and strictly beat `>= 1` archived replayable `A5` record (`< ref_lo - 10^-9`) AND export exact Layer-1 integer / algebraic proofs (`B1`/`B2` omit exact proofs). | `C1` (Zhang et al. 2025) times out at `d = 6` `[V]`; `C2` (Zhang/Shan/Cagan 2026) has zero coupled nonlinear pairwise constraints or $S_n \times E(2)$ geometry `[V]`; `B1` omits dual bounds `[V]`. Witness-emitting `20D+` coupled-distance prover targeting those exact gaps. | Must go strictly beyond `flagship-v1.0.0` (`C007` Lean 4 plateau + off-lattice defects) without relying on uncertified heuristics (`C012`, `C025`). | `flagship-v1.0.0` (`C007`) proved *approximate* crystallinity; Huang (`C029`) proved `0` exact `K_3` at `n = 9`; `C039` proved forced `K_3` at `n = 11`. Maps exact `K_3` boundary for `n >= 10`. |
| **Mathematical Novelty & Publishability `[E]`** | **Very High `[E]`.** Exact `D(10), D(12)` + double non-monotonicity `(h(7),...,h(12)) = (1, inf, 1, 1, inf, 1)` + `#99` through `n = 12` is a standalone math journal / ITP paper even at `0` GPU use. | **Low–Moderate standalone; High as companion `[E]`** + mandatory `U_n` tightness guard before deductive proofs (`n = 10..15`). | **Moderate standalone (CS/opt); High paired with `Goal A/E` `[E]`.** Pure GPU speedup without closing an open `n` theorem is rejected. | **Transformative if unconditional; Zero if heuristic (`C025`) `[E]`.** | **High–Major `[E]`** (directly attacks Erdős #99 `$100/$50` prize; any certified `n > 9` `D_triangle(n) > U_n` proof is an immediate standalone result). |
| **Exact Bottleneck Removed by GPU** | **`n = 10, 12`: Likely NONE `[E]`** (`61,726` and `75,114` true $V_4$-canonical Grid B roots `[V]` — fewer than `n = 11`'s `75,790` — fit 18-core M5 Pro cache). **`n = 13+` (`4x9` `54.63M` / `5x8` & `4x10` `129.02M` tuples):** `Kernel G1` (witness-emitting FBBT/clique prescreening) & separately qualified `Kernel G2` (`5x5` Gram-PSD / planar `CM_4` cuts). | Parallelizes `2,000–10,000` SRAM-resident (`11.2 KiB` FP64 for `N <= 700`) L-BFGS + contact-perturbation trajectories (speedup `[U]` until timed `Probe 0.4a` vs 18-core CPU!). | Removes multi-million `n = 13` root-filtering cliff (`G1`) and dense nonlinear planar Gram/CM cuts (`G2`, pending `Spec 008+`) that CPU LP simplex cannot produce natively. | None for deductive `Theta(sqrt(n))` boundary-scar barrier (`C007`); only fast falsification of candidate plateaus. | Removes multi-million trefoil-grid clique prescreening & Gram-cut cost for `D_triangle(n) > U_n` at `n = 16..20` (`2n - 6` DoF, `D_3` symmetry) if a `#K_3 = 0` threshold opens. |
| **Solvability WITHOUT GPU (18-Core M5 Pro C++ / SCIP) `[E]`** | **`n = 12, 10`: High (`[E] 70–85%`)** on 18-core M5 Pro C++ (`C032` rigidity radii verified: `n = 12` `5.04x` `n = 10` and `5.82x` `n = 11`). **`n = 13`: Uncertain (`[E] 25–40%`)**; **`n >= 15`: `< 5%`**. | **Moderate `[E]`.** `B1` proved CPU SCIP/Xpress beats AlphaEvolve up to `n = 29`; GPU value must be measured against timed 18-core CPU in `Probe 0.4a`. | Local 18-core C++20 engine is the mandatory baseline & Layer-1 verifier regardless of GPU adoption. | Pure analytic math problem; neither CPU nor GPU brute force resolves `n -> infinity`. | **`n = 10, 12`: High on CPU `[E]`** (via `Goal A`). **`D_triangle > U_n`: blocked at Huang `U_n` for `n = 10..20` (`#K_3 >= 1` `[V]`)**; conditional on `n = 21..22` or tighter $U_n^{\text{new}}$. |
| **Failure Probability `[E]`** | `n = 12`: `15%`; `n = 10`: `25%`; `n = 13`: `55%`; `n >= 15`: `> 90%`. | `45%` (late-2026 `A5`/`B1` table is already heavily optimized). | `40%` (for GPU beating optimized 18-core C++ `>= 5x` on equal work including CPU exact check). | `> 95%` via computational discovery alone. | `> 80%` for standalone `D_triangle > U_n` at `n = 10..20` (given Huang Table 4 `#K_3 >= 1` `[V]`); `[U]` at `n = 21..22`. |

---

## 2. Deliverable 5: Sealed Like-for-Like CPU vs. GPU Benchmark Design (`Spec 007 v4 §3`)

To eliminate unfair "GPU vs. slow Python" or mismatched-workload comparisons, **every GPU kernel MUST be benchmarked against strong 18-core C++ baselines on equal inference work and end-to-end verified outputs**:

### 2.1. Mandatory Baselines
1. **`CPU-Py` (Archived Reference Verifier):** `proofs/n11_exact/verify_n11_certificate.py` (`348.139s` archived receipt for `877,040` leaves = `2,519.2 leaves/s`, single-core Python, `C052` `[V]`).
2. **`CPU-C++18` (Primary Local Competitor):** Optimized C++20 (`clang++ -O3 -mcpu=native`), 18 logical threads on Apple M5 Pro (48 GiB RAM), exact `int64`/`int128` propagation, SIMD/bitboard clique filter, warm-started dual simplex + exact integer Farkas check.
3. **`CPU-Solver` & Timed CPU Primal Baseline:** Archived `B1` Table 1 upward-rounded 5-decimal values (`12.88924, 17.77499, 19.05398, 25.92460` at `n = 16, 21, 22, 29`, `C045` `[V]`) and archived replayable `A5` records (`C043` `[V]`) for **solution quality**, PLUS a **timed local 18-core CPU multi-start baseline** using the identical smooth-minimax formulation, seed schedule (`103400 + n`), `150 s`/size cap, stopping criteria, and Layer-1 exact witness checker for **hardware speed** comparison.

### 2.2. Structured Benchmark Suite (`Benchmark 0`, `1`, `2a`, `2b`)

| Benchmark | Sealed Target Problem, Equal-Work Protocol & Seeds | Primary Metrics Measured | Purpose & Decision Signal |
| :--- | :--- | :--- | :--- |
| **Benchmark 0** *(Colab Hardware Smoke Probe)* | Run `benchmark0_colab_probe.py --mode full --require-gpu --max-wall-sec 900 --verify-checkpoint-prefix --test-resume` (`ENFORCE_CU_CAP=True` requiring `OBSERVED_CU_PER_HOUR` -> `--cu-per-hour <r> --max-cu 0.5`; opt out only via explicit `ENFORCE_CU_CAP=False`) on pinned commit (`HEAD` + `PINNED_SEAL_SHA256` + 8-file seal inventory verified). Startup `budget_ledger.json` + POSIX `ITIMER_REAL` enforce cumulative wall/CU caps; TF32 off (`ieee_fp32_fp64`); chunked pairwise (`chunk = 64`, `N = 30, 100, 217`); pinned `4/16 MiB` H2D/D2H. *(Hardware smoke only; directed-rounding & `G1/G2` kernels belong to `Probe 0.4b` / `Spec 008+`.)* | GPU SKU, VRAM, peak VRAM (`MiB`), IEEE FP32 vs. FP64 GFLOP/s & ratio (`FP64_THROTTLED_SKU` iff `< 0.15`), `4/16 MiB` H2D/D2H `GB/s` & `ms`, Grid B $V_4$ exact parity (`39,988 / 61,726 / 75,790 / 75,114`), unaligned resume parity, standalone `--verify-checkpoint --require-completed` & `--verify-witnesses`. | Measures true hardware physics of the assigned Colab SKU fail-closed before writing CUDA kernels; flags FP64-throttled T4/L4 automatically. |
| **Benchmark 1** *(Two-Clock Calibration: `n = 9` & `n = 11` `[V]`)* | **Clock 1A (Immutable Replay):** Replay archived Huang `n = 9` (`27,132` leaves) & frozen `n = 11` (`877,040` leaves) verbatim in `CPU-C++18` vs `CPU-Py`. **Clock 1B (Production + Replay):** Generate fresh trees + verify in `CPU-C++18` (timed separately). **Top-500 Farkas Test:** Top `500` `n = 11` roots sorted by `(max_depth desc, leaf_count desc, root_idx asc)` (`n_exact_int_verified / n_lp_infeasible_attempts`). **Locked Stress & 10 Concrete Tamper Fixtures (`T1`–`T10` in `Spec 007 v4 §3`):** `6` `B_10*` frames + `12` Huang `S*` walks (`0` false excl) + `10` concrete mutations (`T1..T10`, `10/10` reject). | Clock 1A exact parity (`tol = 0`) & verifier leaves/s; Clock 1B production+replay leaves/s; `farkas_recovery_rate` (`>= 98%` gate); per-leaf-type microseconds `(t_iv, t_cone, t_farkas, t_local)`; peak RSS (`MiB`). | Establishes exact parity of `CPU-C++18` on `n = 9`/`11` receipts (soundness of rules rests on mathematical proof + L3 audit) and calibrates `T_CPU` for `Benchmark 2a`. |
| **Benchmark 2a** *(Open `n = 12` & `n = 10` Sealed Stratified Census — `0` CUs)* | On exact $V_4$-canonical Grid B (`n = 12: 75,114`, `min R_grid >= 322,256`; `n = 10: 61,726`, `min R_grid >= 64,001`): `100%` exact depth-0 partition + `B_cap = 500` census (`100%` of `S_split` if `<= 5,000`, else 10 contiguous deciles sorted by `(sum_i (w_{x,i}+w_{y,i}) asc, root_idx asc)` via `compute_shard_range`, `m_d = min(100, N_d)` without replacement, seeds `103020`/`103022`, Horvitz–Thompson `w_d = N_d/m_d`) + `5,000` round-robin/weighted Knuth walks (`d_max = 60`, seeds `103120`/`103122`, `Y_r = 2^{d_r}`). Exact weighted top-1% boundary (fractional weight on straddling root `i*`), locked `S_stall = {i <= i*}`, and `2,000` stratified root+walk bootstrap resamples (`[sorted[50], sorted[1950]]`). | `EXACT_LB`, `L_est` + 95% CI, top-`ceil(0.01*N_roots)` share `S_{1%}` + 95% CI, calibrated `T_CPU`, `max_depth`, `n_depth_capped`, `n_unresolved_unit_box`. | Drives `Gate P0-1` / `P0-1M` / `P0-1G` cleanly (noting finite samples cannot rule out unvisited rare stalls). |
| **Benchmark 2b** *(Equal-Work Colab GPU Shootout: Primal `0.4a` & `Kernel G1` `0.4b`)* | **(i) Primal `0.4a` (`<= 2.5` CUs):** Fixed `11` sizes (`{16,21,22,29,10,12..15,18,20}`), `150 s`/size cap, seeds `103400 + n`, stopping on `150 s` or `grad_inf < 1e-12` (50 steps), exporting `primal_witnesses.json`, vs archived `B1` (`D_ref^2+10^-9` if `>= 12`-digit certified else display `<= T_B1`) & replayable `A5` (`< ref_lo - 10^-9`) AND timed 18-core CPU multi-start (right-censored `time_to_first_verified_target`). **(ii) `Kernel G1` `0.4b` (`<= 2.0` CUs):** All **3 valid `n = 13` grids (`4x9`, `5x8`, `4x10`)**, `2,000,000` raw 11-tuples/grid via `r_t = (103013 + t * floor(C(m,11)/2e6)) mod C(m,11)` + `unrank_lex(r_t, m, 11)`, `R_rep = 5` timed runs (+ 1 warmup), identical locked Pass-0 clique + 2-sweep FBBT schedule on CPU & GPU + direct CPU bitboard clique-DFS control. | **(i)** Layer-1 exact `max_d2/min_d2`, right-censored `time_to_first_verified_target` (GPU vs 18-core CPU), Krawczyk/PSLQ count, CU spend. **(ii)** Per-grid median/min/max `R_gpu` (**including off-VM serialization+network transfer time in `T_GPU_e2e`!**), direct clique-DFS ratio, `r_rej = (n_invalid + n_missing)/n_claimed`, `false_exclusions`. | Drives `Gate P0-4` (`Goal B`) and decoupled `Gate P0-3A` (`Kernel G1` qualification ONLY). |

---

## 3. Deliverable 6: Exhaustive PASS / KILL Gates & Reconciled Budgets (SSOT: `Spec 007 v4 §§4, 6`)

Every gate is evaluated **strictly top-to-bottom (first match wins)**, beginning with **Global Rule 0 (`BLOCKED / [U]` on missing inputs/references, zero denominators, `null`/non-finite telemetry, or cap exceeded before completion)**, subject to the two explicit overrides in `Spec 007 v3 §4` (`P0-2` per-size `[U]` isolation; `P0-3B` Priority-1 `P0-3A == HARD KILL` short-circuit).

### 3.1. Summary of Mutually Exclusive Phase 0 Gates
- **`Gate P0-0` (Calibration — Probe 0.2):** Rule 0 -> `BLOCKED / [U]`; `parity_diff > 0` or `false_exclusions > 0` or `tamper_rejections < 10` -> `FAIL / HARD BLOCK`; `farkas_recovery_rate < 0.98` -> `CALIBRATION_WARNING / [U]`; `>= 0.98` -> **`PASS`** (unlocks `0.3`, `0.4b`).
- **`Gate P0-1` (`n = 12, 10` Route — Probe 0.3):** Rule 0 -> `BLOCKED / [U]`; integrity guard (`n_unresolved > 0` or `frac_depth_capped >= 0.01`) -> `BRANCH P0-1M`; `L_est <= 1.5e7 AND T_CPU <= 12h` -> **`PASS-CPU-DIRECT`** (`<= 12h` wall / `<= 216` CPU-h, `0` CUs); `(L_est <= 1.5e7 AND T_CPU <= 72h) OR (T_CPU <= 12h AND L_est <= 2.0e8)` -> **`PASS-CPU-EXTENDED`** (`<= 72h` wall / `<= 1,296` CPU-h, `0` CUs); `S_{1%} >= 0.70` -> `BRANCH P0-1M`; `L_est > 2.0e8` -> `HARD KILL`; else -> **`BRANCH P0-1G`**.
- **`Gate P0-1M` (Post-Cut CPU):** Rule 0 -> `BLOCKED / [U]`; any post-cut `n_unresolved > 0`, `frac_depth_capped >= 0.01`, `reduction < 2.0x`, `L_est_post > 2.0e8`, or `T_CPU_post > 72h` -> **`HARD KILL`** FIRST; else `L_est_post <= 1.5e7 AND T_CPU_post <= 12h` -> `PASS-CPU-DIRECT`; else `reduction >= 5.0x` (or extended CPU bounds) -> `PASS-CPU-EXTENDED`; else `[2.0x, 5.0x)` -> `NO-GO / [U]`.
- **`Gate P0-1G` (Broad-Volume Hybrid — Uses Decoupled `P0-3A`, Zero Deadlock):** Rule 0 (`P0-3A == BLOCKED / [U]` or `CU_proj`/`T_hyb` is `[U]`) -> `BLOCKED / [U]`; `P0-3A == HARD KILL` OR `CU_proj > 60` OR `T_hyb > 24h` -> **`KILL-GPU`** FIRST (run CPU iff `T_CPU <= 72h`, else `HARD KILL`); `P0-3A == PASS` -> **`PASS-HYBRID`** (`<= 60` CUs, `<= 24h` wall / `<= 432` CPU-h); `P0-3A == MARGINAL` -> `NO-GO / [U]` (`<= 2.0` CU contingency re-spec).
- **`Gate P0-2` (Erdős #99 — Probe 0.1):** Per size `n ∈ [10, 22]` against locked certified $U_n$: `SIZE-KILL` (certified `D <= U_n` & `#K_3 >= 1`), `SIZE-PASS` (Krawczyk/algebraic contact-certified `D <= U_n`, strict `min_inactive - 1 > max(100*r, 1e-6)`, `#K_3 == 0`, `delta_cert > 0`), or `SIZE-UNKNOWN ([U])` (**exact complement** of `SIZE-KILL` and `SIZE-PASS`, covering missing, `D > U_n`, rounded-only $\mathbb{Q}^2$, inconclusive, or boundary/insufficient gaps). Aggregate: `>= 1` `SIZE-PASS` -> **`PASS (`Track 2a`)`** (`0` CUs `n <= 15`, `<= 80` CUs `16..20` iff `P0-3A`, separate Gate `21..22`); `13/13` `SIZE-KILL` (`n_unknown == 0`) -> `HARD KILL`; else -> `HOLD / [U]`.
- **`Gate P0-3A` (`Kernel G1` Qualification ONLY — Probe 0.4b):** Rule 0 -> `BLOCKED / [U]`; `false_exclusions > 0` OR `r_rej > 0.05` OR `max_grid(R_gpu) < 3.0` -> **`HARD KILL`** FIRST; `max_grid(R_gpu) >= 5.0` -> **`PASS`** (qualifies `Kernel G1` ONLY; GPU `Kernel G2` needs separate `Spec 008+`); `[3.0, 5.0)` -> `MARGINAL / [U]` (`<= 2.0` CU contingency re-spec).
- **`Gate P0-3B` (`n = 13` Campaign Authorization):** `P0-3A == HARD KILL` OR post-cut `L_est(13) > 2.0e8` -> **`HARD KILL`** FIRST; `P0-3A != PASS` or missing/censored `n = 13` census -> `BLOCKED / [U]`; before `n = 12`/`10` closes -> `DEFERRED-PENDING-TRACK1`; after `n = 12` or `10` closes -> **`PASS` (`Track 2b`, `<= 150` CUs)**.
- **`Gate P0-4` (`Goal B` Primal Sweep — Probe 0.4a, `<= 2.5` CUs):** Rule 0 -> `BLOCKED / [U]`; within `<= 2.5` CUs meets all 4 `B1` precedence targets AND strictly improves `>= 1` archived replayable `A5` record (`< ref_lo - 10^-9`, Layer-1 integer verified) -> **`PASS` (`Track 3`, `<= 30` CUs)**; otherwise -> `HARD KILL`.

### 3.2. Reconciled Resource Budget Table (`0` CUs Before Human Gate)

*(Pre-Gate Local Smoke uses **1 core** `1 * wall-h`; all Phase 0+ local rows use **18 cores** `18 * wall-h = CPU-h`.)*

| Phase / Track | Local Wall-Clock Cap | Local CPU-Hour Cap | Colab GPU CU Cap | Gate Required |
| :--- | :--- | :--- | :--- | :--- |
| **Pre-Gate Local Smoke (Completed, 1-core)** | `< 1 min` (actual `< 4 s`) | `< 0.017` CPU-h | **`0` CUs** | Pre-Gate |
| **Phase 0 Local (`Probes 0.1–0.3`, 18-core)** | `<= 4.5h` (`0.5 + 2 + 2`) | `<= 81` CPU-h | **`0` CUs** | First Human Gate |
| **Phase 0 Colab Base (`Bench 0 + 0.4a + 0.4b`)** | `<= 1.25h` (`0.25 + 0.5 + 0.5`) | `<= 22.5` CPU-h | **`<= 5.0` CUs** (`0.5 + 2.5 + 2.0`) | First Human Gate |
| **Phase 0 Contingency (`P0-3A` marginal ONLY)** | `<= 0.5h` | `<= 9` CPU-h | **`<= 2.0` CUs** *(Grand max `7.0` CUs)* | `P0-3A == MARGINAL` |
| **Track 1 Direct CPU (per size)** | `<= 12h` | `<= 216` CPU-h | **`0` CUs** | `P0-1` Priority 3 |
| **Track 1 Extended CPU (per size)** | `<= 72h` | `<= 1,296` CPU-h | **`0` CUs** | `P0-1` Priority 4 / `P0-1M` |
| **Track 1 Hybrid (per size)** | `<= 24h` | `<= 432` CPU-h | **`<= 60` CUs** | `P0-1G` + `P0-3A` PASS |
| **Track 2a (Erdős #99 `D_triangle > U_n`)** | `<= 24h` | `<= 432` CPU-h | `0` (`n <= 15`) / `<= 80` (`16..20`, `P0-3A`) / Gate (`21..22`) | `Gate P0-2` PASS |
| **Track 2b (`n = 13` Hybrid Wavefront)** | `<= 72h` | `<= 1,296` CPU-h | **`<= 150` CUs** (hard cap) | `Gate P0-3B` PASS |
| **Track 3 (`Goal B` Primal Sweep)** | `<= 6h` | `<= 108` CPU-h | **`<= 30` CUs** (hard cap) | `Gate P0-4` PASS |
| **Track D (`Goal D` Asymptotic #103)** | `0` | `0` | **`0` CUs** | Deferred |

---

## 4. Deliverable 7: Hardened Colab Starter Package (`v4`)

Built fail-closed from Day 1 for Colab's variable SKU and 12h/24h disconnect reality (`C050` `[V]`):
- **`gpu_certified/README.md`**: Complete local `0`-CU smoke + Layer-1 witness/checkpoint replay guide and Colab execution instructions.
- **`gpu_certified/colab/benchmark0_colab_probe.py` (`schema v4`)**:
  1. **Fail-Closed Colab Execution & Cumulative Budget Ledger:** `--require-gpu` exits `1` if Torch CUDA benchmarking does not run; `--cu-per-hour`, `--max-wall-sec`, `--max-cu` strictly reject `NaN`/`inf`/negatives; `--max-cu` requires `--cu-per-hour`; startup `budget_ledger.json` loads prior cumulative wall/CU usage BEFORE telemetry or new work, persists usage across retries (even on already-complete shards) without double-counting `--test-resume`, and arms POSIX `ITIMER_REAL` for prompt preemption; JSON strictly uses `allow_nan=False`.
  2. **Pinned IEEE FP32/FP64 & Complete Unknown Enumeration:** Explicitly disables TF32 (`allow_tf32 = False`), measures `4 MiB` & `16 MiB` pinned H2D/D2H, runs chunked (`chunk = 64`) pairwise distance kernels keeping peak VRAM `< ~50 MiB`, and enumerates **every** `null` telemetry, hardware, package, and CU field in `unknown_fields` / `n_unknown`.
  3. **Exact Zero-Float Geometry & Non-Removable Checks (`-O` Safe):** Uses `_require(...)` instead of removable `assert`; verifies Grid B $V_4$ counts (`39,988 / 61,726 / 75,790 / 75,114`), Burnside sums, legacy even-$k$ regression (`72,658 / 85,888`), exact integer `L_12 = 133,020,603,725,856`, and read-only frozen `n = 11` `B_10*` modular identities; Python 3.9–3.14 stdlib-compatible (`_bit_count`).
  4. **Resumable Immutable-Input-Bound Checkpoints & Completed-Bundle Validation:** Never deletes existing checkpoints unless `--fresh`; binds checkpoints to `input_roots_sha256` + self-hash + strict literal-`int` counters + cumulative usage, rejects incomplete/zero-byte/forged checkpoints via `--verify-checkpoint [--require-completed]`, handles empty shards honestly (`parity_pass: null` in `unknown_fields`), inventories ONLY current-run artifacts (`probe_report.json`, `primal_witnesses.json`, `budget_ledger.json`, shard & resume-test checkpoints) in `run_manifest.json`, and emits `run_receipt.sha256`.
  5. **Replayable Exact Integer Primal Witnesses (`primal_witnesses.json`):** Exports full literal-`int` coordinates `[[X_i, Y_i], ...]`, verifies stored `n` matches `len(coords_int)` strictly, tracks `n_nonfinite_replicas` and `n_degenerate_replicas`, and provides standalone `--verify-witnesses` Layer-1 integer replay.
- **`gpu_certified/colab/phase0_colab_starter.ipynb` (`v4`)**: Fail-closed notebook requiring BOTH 40-char `PINNED_COMMIT` AND 64-char `PINNED_SEAL_SHA256`, verifying `HEAD == PINNED_COMMIT`, `seal_disk_bytes == git show <PINNED_COMMIT>:<seal>`, clean worktree on sealed paths, and exact 8-file sealed inventory before execution; failing closed in Cell 3 if `ENFORCE_CU_CAP=True` lacks a finite `> 0` `OBSERVED_CU_PER_HOUR`; using a stable resumable `RUN_DIR`; requiring every mandatory receipt entry (`budget_ledger.json`, main checkpoint, AND resume-test checkpoint when `TEST_RESUME=True`), replaying `--verify-checkpoint --require-completed` on BOTH checkpoints (asserting exact digest agreement with `probe_report.json`) + `--verify-witnesses`, and printing `OUT_OF_BAND_RECEIPT_SHA256` to record outside the bundle.

---

## 5. Deliverable 8: Rigorous Proof Trust Boundary & Independent `L3` Verification Plan

**Golden Rule:** **GPU floating-point computation NEVER enters the trusted proof base (`0%` proof trust).** Exact `G1`/`G2` witness schemas (`c == 0` strictly for `G2-PSD`, exact `rem_hi == 0` boundary + distinct in-range indices for `G1`, checked arithmetic on all ops), frontier sizing (`6 + ceil(d/8)` bytes), and `D(n)` vs. `h(n) = 1` vs. `h(n) = infinity` proof obligations (supporting rigid subcore lower bounds!) are locked in `Spec 007 v4 §2.3`:

```text
+-----------------------------------------------------------------------------+
| LAYER 0 — UNTRUSTED COMPUTE (Colab CUDA GPU: 0% Proof Trust)                |
|  - Primal multi-start FP64 L-BFGS  ---> primal_witnesses.json (Z^2 coords)  |
|  - Kernel G1 (FBBT/clique filter)  ---> g1_contraction_v1 verifier-bound    |
|  - Kernel G2 (spec 008+, c == 0!)  ---> rational LDL^T (tr<0) + CM_4!=0     |
|  - Host/Drive 15-min checkpoints   ---> var-len 6+ceil(d/8) B frontier      |
+--------------------------------------+--------------------------------------+
                                       |  (Finite checkable witnesses ONLY;
                                       |   invalid/missing -> exact CPU)
                                       v
+-----------------------------------------------------------------------------+
| LAYER 1 — TIER-1 EXACT PROOF BASE (Mandatory for ALL Claims; <= 2e8 leaves) |
|  1. Primary exact C++20 int128/GMP streaming verifier (0 floats, <50MiB RAM)|
|  2. Dual-blind clean-room stdlib Python / zero-dep Rust verifier (assay I2) |
|  3. Independent unexposed L3 Verifier (path-scoped, zero debate/decision)   |
|     - Distinct obligations: D(n)<=U_n vs D(n)=U_n vs h(n)=1 vs h(n)=inf     |
+--------------------------------------+--------------------------------------+
                                       |  (Conditional Bonus — NOT automatic;
                                       |   depends on word count & Comparator RAM)
                                       v
+-----------------------------------------------------------------------------+
| LAYER 2 — TIER-2 UNCONDITIONAL LEAN 4 KERNEL (Palomar-Grade Formalization)  |
|  - Per-n VM/soundness build (60b OP_LOCAL n<=13, 64b n=14, 2-word n>=15)    |
|  - Zero sorry, zero native_decide, standard 3 axioms only                   |
|  - Local 6/6 `lake comparator --paranoid` + `palomar-preflight` Stage A + B |
+-----------------------------------------------------------------------------+
```

### Independent Verification Discipline (`assay I2` + `Spec 007 v3 §7`)
1. **Strict Firewall & Fallback Rule (`assay I2.c`):** Primary `L3` Verifier is `claude:opus-xhigh`; fallback to `.assay.local.toml` `fallback_verifier_1` (`codex:gpt-6.2-sol-xhigh`, distinct model family, fresh ephemeral session, `xhigh` effort) is authorized **iff** primary hits confirmed quota exhaustion OR authentication/service outage (recorded transparently with primary evidence in the audit header). Both remain **100% unexposed** to `research/debates/*`, `research/decisions/*`, and `N_CONFIRM`, using strictly path-scoped Git/lint queries (maintainer separately verifies repository-wide `assay lint --strict-repo`).
2. **Distinction of Claims:** Strictly separate numerical hint (`[E]`, never published as a bound), Layer-1 exact integer/rational upper bound (`D(n) <= U_n` `[V]`), local rigidity/Krawczyk isolation (`[V]`, never `h(n) = 1`), Tier-1 exact global optimality & multiplicity (`D(n)`, `h(n)` `[V]`), and Tier-2 Lean 4 unconditional theorem (`[V]`).
3. **Human Gate for External Release:** Existing `n = 11` DCG / Palomar artifacts remain bit-frozen; any future external arXiv / Zenodo / Palomar / journal submission from `research/103-gpu` requires a separate Human Gate approval + full `palomar-preflight` audit (for Lean milestones).
