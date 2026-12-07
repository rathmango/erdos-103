# Gate 1 Real-Kernel Lean 4 (`v4.36.0`) Benchmark & Independent `L3` Audit Report ($n = 11$)

- **Date:** 2026-12-08
- **Branch:** `research/n11-lean4-gate1` (strictly isolated from frozen `research/cycle30` / `paper_n11/` / `proofs/n11_exact/` / Paper 1 `Challenge.lean` / `Solution.lean` / `Erdos103.lean`)
- **Toolchain:** Lean `v4.36.0` (`lean`, `leanexport`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin 0.4.17`, `con-leche --verified`, `con-ron --verified`, `lake comparator --paranoid`)
- **Benchmark Host:** macOS Apple Silicon, `48 GiB` RAM (Hosted CI reference: `16 GiB` RAM, ~2x slower x86_64)
- **Independent `L3` Auditor (`AGENTS.md` Rule 2, 100% unexposed to debates):** `Claude Code Opus xhigh` (`ctx_7b8059d70e0f`)

---

## 1. Executive Verdict

**Gate 1 Verdict (Verbatim Replay of Frozen `1,678,290`-Node $n = 11$ Certificate): `NO-GO` across every tested architecture (`A1`, `A2`, `A2-SqrtStream`, `A3`, `M3Roots` as built, and `lake comparator --paranoid` at `1,051` nodes/theorem).**

- **Soundness & Axioms (`L3` Verified):** **PASS** — zero mathematical soundness flaws in `Core.lean`, `TreeVerifier.lean`, `A2Exact.lean`, `M3RootsSample.lean`; independent full-tree Python replays over all `75,790` roots (`1,606,449` nontrivial nodes) confirmed `0` failures for `A3` (`38.95M` exact live steps) and `0` mismatches for `A2Exact`; `#print axioms` across 33 theorems strictly $\subseteq \{\texttt{propext}, \texttt{Quot.sound}, \texttt{Classical.choice}\}$ (zero `sorryAx`, zero `ofReduceBool`/`native_decide`).
- **Release Isolation (`L3` Verified):** **PASS** — `0` bytes changed in `paper_n11/`, `proofs/n11_exact/`, `Challenge.lean`, `Solution.lean`, `Erdos103.lean` (stray `proofs/n11_exact/__pycache__` removed post-audit).
- **Evidence Quality (`L3` Verdict):** **`CONDITIONAL` — the `NO-GO` verdict is robust (`>= 2.5x` margins surviving every bias correction)**, while seven specific measurement/tamper refinements flagged by `L3` Opus `xhigh` are documented transparently below (and three code-hygiene defects were remediated immediately post-audit).

---

## 2. Measured Results & `L3`-Corrected Full-Tree Projections (`1,678,290` Nodes)

Ground truth (`proofs/n11_exact/n11_verification_receipt.json`): `75,790` canonical Grid B roots (`3,949` nontrivial + `71,841` implicit), `801,250` splits, `877,040` leaves (`281,255` interval, `467,159` Farkas, `128,574` Cone, `52` Local rigidity across 6 frames), max depth `66`.

### 2.1 `P0b` Fixed Baselines (`Init` vs `Challenge.minDiam` Mathlib Closure)

| Baseline | `.ndjson` | `lean build` | `leanexport` | `leanchecker-paranoid` | `nanoda_bin` | `con-leche` | `con-ron` | `lean4lean` |
|---|---|---|---|---|---|---|---|---|
| `P0bInit` (`Init`-only) | `0.10 MiB` (`1,918` ln) | `0.93s / 676M` | `0.81s / 885M` | `0.01s / 9M` | `0.005s / 3M` | `0.03s / 12M` | `0.02s / 13M` | `0.02s / 17M` |
| `P0bMathlib` (`Challenge.minDiam 11`) | `75.49 MiB` (`1.484M` ln) | `2.14s / 1,159M` | `6.77s / 2,690M` | `5.65s / 159M` | `2.31s / 180M` | `7.34s / 136M` | `6.44s / 280M` | `5.43s / 152M` |

### 2.2 `M1` & `M2` Startup-Free Marginal Slopes (100%-Unique Real Inputs)

- **Core-10 Hygiene A/B (`M1_E1_500`, identical input before vs after removing `{ s with ... }` record updates, `HAdd`/`ite`/`Decidable`/`OfNat` wrappers):** `2.3x–3.6x` speedup and `39%–46%` RSS drop (`nanoda_bin`: `5.83s / 2,413 MiB -> 1.64s / 1,312 MiB`; `lean4lean`: `7.87s / 1,165 MiB -> 2.43s / 708 MiB`).
- **Farkas Encodings (`N1=200 -> N2=1000`, `nat_lit`, sec per 1,000 leaves):**
  - `E1`: `1,159 B/lf` `.lean` | `paranoid 3.98s`, `nanoda 2.84s`, `con-leche 7.13s`, `con-ron 4.82s`, `lean4lean 3.84s`
  - `E2-60`: `856 B/lf` `.lean` | `paranoid 4.47s`, `nanoda 3.70s`, `con-leche 8.47s`, `con-ron 6.04s`, `lean4lean 4.83s`
  - `E2-256`: `459 B/lf` `.lean` | `paranoid 6.17s`, `nanoda 3.88s`, `con-leche 10.95s`, `con-ron 5.60s`, `lean4lean 5.45s`
  - `E2-1024`: `388 B/lf` `.lean` | `paranoid 10.56s`, `nanoda 6.06s`, `con-leche 20.63s`, `con-ron 7.14s`, `lean4lean 10.69s` (`2.3x` BigNat `div`/`mod` penalty)
- **Per-Theorem WHNF RSS Flushing (`M1_E2_1024_Chunked2500`, `25 × 100` leaves vs Monolithic `1,000` leaves):** `6.7x–7.6x` lower single-threaded peak RSS (`leanchecker`: `1,872 -> 263 MiB`, `nanoda`: `3,787 -> 530 MiB`, `lean4lean`: `1,565 -> 235 MiB`), plus `3.28x–4.48x` parallel speedup at `--jobs=8`.
- **Propagation & Cone Slopes (`100%`-unique real inputs):**
  - `A1` (`Int` + stdlib `Nat.sqrt`): **1-call `maxRecDepth` crash** in kernel `rfl` (never benchmarked; `NO-GO` inferred).
  - `A2_active`: `887 / 388 / 1,816 / 1,103 / 865 us` (`paranoid / nanoda / con-leche / con-ron / lean4lean`).
  - `A2_skip`: `120 / 66 / 238 / 165 / 119 us`.
  - `A2_sqrt`: `245 / 129 / 463 / 335 / 265 us`.
  - `A3_step`: `97.7 / 45.9 / 190 / 131 / 96.6 us`.
  - `Cone1` vs `Cone55`: `2.09 / 0.61 / 3.73 / 2.01 / 2.06 ms` vs `12.05 / 4.69 / 17.44 / 9.88 / 10.46 ms` (**`4.7x–7.7x` faster**).
- **`L3` Model Validation Warning:** The `M1+M2` component sum (`112 min` `paranoid` for `A3`) under-predicted end-to-end `M3` tree cost by **`3.05x`** (`342 min` measured) due to `State11.get/set`, `applyRelBlobs`, `splitState`, and `E2-256` in-tree decoding overhead.

### 2.3 End-to-End `M3`, `M3Roots`, Official `lake comparator --paranoid`, and Two-Tier Verdict

| Target / Variant | `.lean` (Cap `500 MiB`) | `.ndjson` (GO `<=350M`, NO-GO `>750M`) | `lean build` | `leanchecker-paranoid` (`<=25m` GO / `>120m` NO-GO) | `nanoda_bin` (`j=1` / `j=4`) | `con-leche` (`j=1` / `j=4`) | `con-ron` (`j=1` / `j=4`) | `lean4lean` (`<=90m` GO / `>240m` NO-GO) | Peak RSS (Observed) | Verdict |
|---|---|---|---|---|---|---|---|---|---|---|
| **`A1`** (`Int`+`Nat.sqrt`) | — | — | 1-call `maxRecDepth` fail | — | — | — | — | — | — | **NO-GO** *(inferred)* |
| **`A2`** (`M3_A2_005pct`, `872` nodes = `0.052%`) | **`147.1 MiB`** *(exact L3)* (`GO`) | **`215–297 MiB`** *(L3 overhead-corr.)* (`GO`) | `3,204 min` (`53.4h`) | **`2,178 min`** (`36.3h`) | `1,652 min` / — | `4,401 min` / — | `2,518 min` / — | `1,937 min` (`32.3h`) | `7.9–17.3 GiB` *(436n/thm)* | **NO-GO** *(time & RSS)* |
| **`A2-SqrtStream`** (`M2` floor) | `~400 MiB` (`NO-GO` edge) | — | — | `>=912 min` *(floor)* | `>=497 min` | `>=1,783 min` | `>=1,242 min` | `>=913 min` | — | **NO-GO** |
| **`A3`** (`M3_A3_Chunked16`, `16,813` nodes = `1.002%`) | **`600.2 MiB`** *(exact L3)* (**NO-GO >500**) | **`~1.41–1.51 GiB`** (`26–29M` ln, **NO-GO**) | `427 min` (`7.1h`) | **`342 min`** (`5.7h`, **NO-GO**) | `250m` / `79m` | `552m` / `198m` | `401m` / `291m` | **`305 min`** (`5.1h`, **NO-GO**) | `3.6–7.8 GiB` (`j=1`) / `14.8–22.7 GiB` (`j=4`) | **NO-GO** *(all axes)* |
| **`M3RootsSample`** (`6,593` roots = `8.70%`) | `<0.1 MiB` | `<1 MiB` | `~6 min` *(L3 3.2–3.8x DFS)* | `~5–6 min` *(L3)* (`18.2m` naive) | `~3m` / `~2m` | `~7–8m` / `~5m` | `~5–6m` / `~4m` | `~4–5 min` | **`11.7–20.5 GiB`** *(full run failed: `1,238s / 33.5 GiB`)* | **NO-GO as built** *(RSS; time GO)* |
| **Official `lake comparator --paranoid`** (`chunk_4..7`, `4,204` nodes = `0.250%`, all 4 leaf types incl. 3 `localRig`) | — | `~3.9 MiB` | — | **PASS (`rc=0`, all 6 kernels `Your solution is okay!` in `239.96s`)** | — | — | — | — | **`23.17 GiB`** *(at 0.25%! 16 chunks swap-thrashed `>48 GiB`)* | **NO-GO on RSS** *(at `1,051`n/thm)* |

---

## 3. Complete `L3` Audit Refinements & Post-Audit Hygiene Fixes

Every discrepancy flagged by `Claude Code Opus xhigh` (`ctx_7b8059d70e0f`) is explicitly recorded here:

1. **Tamper Suite Mutation Audit (`T1–T7`):**
   - Independently verified **discriminating** (mutant accepts tampered input): `T1a`, `T2b`, `T3a`, `T3b`, `T3c`, `T3e`, `T4a`, `T4b`, `T5a`, `T5d`.
   - Independently identified **non-discriminating** (overlapping secondary guards also rejected when primary guard removed): `T1b/c/d`, `T2a/c`, `T3d`, `T4c/d`, `T5b/c`.
   - **`T6` & `T7` flaws (remediated post-audit):** Original `T6` (`sampleCanonicalRoots != 6592`) was tautological; added genuine `checkRootCoverage` omission rejection (`t6_coverage_full_accepts` / `t6_coverage_omitted_rejects`) to `N11Gate1/M4Tamper1b.lean`. Original `bench_6checkers.py` `.ndjson` substring scan (`b"Lean.ofReduceBool"`) could not match hierarchical `lean4export 3.1.0` JSON names or `v4.36` `native_decide` `ax_1_1` axioms (`T7` held strictly via `nanoda_bin`'s `permitted_axioms` hard-error gate and `#print axioms`); `scan_ndjson` in `scratch/bench_6checkers.py` was upgraded post-audit to parse full hierarchical JSON name & `"axiom"` records and re-verified (`all_ok=True`).
2. **Legacy `verifyNodeA2Aux` Removed Post-Audit:** `L3` confirmed legacy `verifyNodeA2Aux` in `TreeVerifier.lean` diverged from Python on 52% of nodes (causing the initial `M3_A2_02pct` failure), while `A2Exact.verifyNodeA2Exact` had `0 / 1,606,449` mismatches. Legacy `verifyNodeA2Aux`/`verifyRootA2` were deleted from `N11Gate1/TreeVerifier.lean` and `TreeVerifier`, `A2Exact`, `M4Tamper1b` rebuilt cleanly.
3. **Extrapolation & Sampling Corrections Incorporated Above:** Exact full-tree `A2` `.ndjson` is `215–297 MiB` (not `1.6 GiB` naive); exact `A3` `.lean` is `600.2 MiB` with `38.95M` live steps; `M3Roots` DFS work ratio is `3.22x–3.84x` (time `~3–8 min`, not `18 min`), while full `M3Roots` timed out at `1,238s / 33.5 GiB` RSS; `1%` sample excluded the 126 giant roots (`>1,200` nodes) holding `89.5%` of nontrivial nodes (`F1` Lorenz curve confirms top 100 roots hold `87.2%` of nodes and `92.2%` of Farkas leaves); chunk RSS grew `24–67%` from 4 to 16 theorems (`j=1`).
4. **Open Full-Proof Gaps (`G1–G4`, Not Gate 1 Code Bugs):** Any future full formalization still requires: (`G1`) binding root proofs to Grid B enumeration coverage, (`G2`) proving checker soundness in Lean + Mathlib (`verify = true -> geometric impossibility`), (`G3`) porting `verify_core_and_rattler` & `verify_frames_exact` (currently trusted constants), and (`G4`) verifying the 55 split glue nodes omitted when sharding root `24344` in `M3_A3_Chunked16`.

---

## 4. Next Decision Gate (Awaiting User Approval)

Following the converged Stage 2 Carbon High synthesis (`docs/debates/cycle30_n11_gate1_post_analysis_abduction_debate.md`) and `L3` Opus `xhigh` audit:
- **Option A — Hard Stop (`H0`):** Accept Gate 1 `NO-GO` for end-to-end 6-kernel `rfl` formalization of $n = 11$ and pivot project resources immediately (e.g., standalone Palomar Analytic Reduction Core, or $n = 10$ / $n = 12$ mathematical research).
- **Option B — Strictly Timeboxed 1-Day Gate 1.5 Kill-Switch (`G1.5-A..D`):** Exploit the newly discovered `F1` Whitney-collar concentration (`87.2%` of nodes / `92.2%` of Farkas in Top `100` roots; `76.1%` of Farkas at `d >= 21`) with zero-calculus algebra (`<= 100` LOC `ring` midpoint vertex-Farkas + widened matrix Lemma 3.1 `R_f`) + `28`-cell prefix-tree root exclusion + bottom-up unsat-core slicing + `50`-node micro-chunked `Word60`/`Word240` Stack-VM — with an ironclad 1-day hard kill-switch back to `H0` if `Farkas > 120k`, `A3 steps > 12M`, or projected `leanchecker-paranoid > 40 min`.
