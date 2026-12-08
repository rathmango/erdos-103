# Gate 1.5 Real-Kernel Lean 4 (`v4.36.0`) Kill-Switch & Independent `L3` Audit Report ($n = 11$)

- **Date:** 2026-12-08
- **Branch:** `research/n11-lean4-gate1` (strictly isolated from frozen `research/cycle30` / `paper_n11/` / `proofs/n11_exact/` / Paper 1 `Challenge.lean` / `Solution.lean` / `Erdos103.lean` / `comparator.json`)
- **Toolchain:** Lean `v4.36.0` (`lean`, `leanexport`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin 0.4.17`, `con-leche --verified`, `con-ron --verified`, `lake comparator --paranoid`)
- **Benchmark Host:** macOS Apple Silicon (`hw.ncpu = 18`, 14 comparator worker threads, `48 GiB` RAM; hosted CI reference: `4` cores, `16 GiB` RAM)
- **Independent `L3` Auditor (`AGENTS.md` Rule 2, 100% unexposed to debates):** `Claude Code Opus xhigh` (`ctx_958813a222b1`, follow-up of `ctx_7b8059d70e0f`)

---

## 1. Executive Verdict

- **Evidence Quality (`L3` Verdict):** **`CONDITIONAL PASS`** — every soundness-relevant result reproduced independently with zero mathematical or `Nat`-underflow defects in `N11Gate15/VM.lean`, unmodified frozen verifier `PASS` on the `18.3x`-compressed certificate (`0.92 MB` gz), `0 / 3,949` full-tree VM replay failures from raw Grid B root boxes, and `0` lost canonical orbits in `V8`. Two reporting corrections (`L3` + Stage 1 independent catch: `.ndjson` baseline `1.09 MiB` rather than `0.15 MiB`; exact `2,583,488` tree words rather than `2,583,507`) and one code remediation (`N11Gate15/Tamper.lean` upgraded from weak `T1–T6` to 9 kernel-proved discriminating tests `D1–D9`) are documented below.
- **Engineering Verdict (`L3` Verdict):** **`PIVOT (conditional)` — NOT `NO-GO`, and NOT a clean `GO` under pre-registered Gate 1.5 thresholds as written.**
  - **`G1.5-B` & `G1.5-C` (`SLAM-DUNK PASS`):** Zero-TCB dual-sensitivity strong branching collapsed the entire 100% global $n = 11$ certificate `18.27x` (`1,606,449 -> 87,933` nontrivial nodes; `467,159 -> 24,634` Farkas leaves; `52 -> 19` Local leaves; `32.5 -> 0.92 MB` gz) and unsat-core `A3` slicing cut `A3` steps `17.36x` (`38.95M -> 2,244,130`), bringing `Word960-bal` full-tree `.lean` to `39–47 MiB` (`<= 120 MiB`) and corrected `.ndjson` to `132–142 MiB` (`1.85–1.92M` lines, `<= 200 MiB` & `<= 8M` lines).
  - **Pre-Registered Failures / Gaps Requiring Pivot:**
    1. `G1.5-A`: `20,097` DFS calls (`12,477` non-leaf) exceeded the `<= 10,000` prefix-node limit (`2.0x`), and `V8`'s `3,198` survivors include `1,331` x-mirror images + `52` order-dependent certificate-trivial roots without VM streams yet.
    2. `G1.5-D` Peak RSS: Official `lake comparator --paranoid` on the 14-core host hit `4.27 GiB` (`L3` rerun; `4.06–4.35 GiB` Lead) already on the `1.24%` sample (failing `<= 4.0 GiB` as measured on 14 cores), whereas `L3`'s 80-run sweep proved RSS is a **per-theorem linear law (`111–248 KiB/word`, `R² = 0.95–1.00`)** with saturating residual (`-0.26..+0.81 MiB/thm` at `k = 40`), making `4`-core CI (`j4`) feasible (`1.5–4.0 GiB`, wide margin under `16 GiB`) **if and only if** sound chunk/root binding caps every micro-theorem (`<= 1,000–3,000` words).
    3. Unbuilt End-to-End Components: sound chunk/root binding, `G1.5-A` Lean encoding, continuous-`ℝ` `VM.lean` soundness theorem (including Mathlib overhead), Cone perturbation lemma, `Lemma 3.1` over `ℝ` (`6` frames, `19` leaves), `core_algebra`, Grid B / Klein-4 reductions, quiet-machine / sandboxed (`bwrap`) timing re-measurement, and line-length hygiene (replacing `49,935`-char lines).

---

## 2. Release Isolation Audit (`L3` Verified: `PASS`)

- `git diff --stat -- paper_n11/ proofs/n11_exact/ Challenge.lean Solution.lean Erdos103.lean comparator.json`: **`0` bytes changed**.
- Frozen SHA-256 prefixes unchanged (`verify_n11_certificate.py`: `d856fec6…729d`, `n11_certificate.json.gz`: `7daa2ece…0273`, `n11_verification_receipt.json`: `8b0d04b9…4df`); zero `__pycache__` created (`python3 -B` enforced).
- All `14` files under `N11Gate15/` carry `module` headers, `<= 959` lines (`VM.lean`), zero `sorry` (outside the intentional `*Challenge.lean` stubs), zero `native_decide`/`decide`/`unsafe`/`partial`/`opaque`/`axiom`/`set_option`.

---

## 3. Experiment-by-Experiment Verified Results

### 3.1 `G1.5-A`: 28-Cell Prefix-Exclusion Tree (`V8_prop_fwd_jump_upperfirst`)

| Metric | Frozen Baseline | `V8` (`L3` Indep. Repro) | Pre-Reg Threshold | Result |
|---|---:|---:|---:|---|
| Canonical 9-cliques (`303,160` raw) | `75,790` | `75,790` (`0` lost orbits) | `0` lost orbits | **PASS (Sound)** |
| DFS calls (non-leaf / depth-9) | `548,602` | **`20,097`** (`12,477` / `7,620`) | `<= 10,000` | **FAIL (`2.0x`)** |
| Prefix prop / upper / mirror / fwd-cnt prunes | `0` | `7,916` / `919` / `75` / `63` | — | Verified |
| Surviving nontrivial roots | `3,949` | **`3,198`** (`53,405` prop + `19,187` fwd kills) | — | Verified |
| Uncut prefix A3 steps | `2,080,006` | `460,093` | — | Unbuilt in Lean |

- **`L3` Hand-off Gaps Discovered:** Among `V8`'s `3,198` survivors, **`1,331` (`41.6%`)** are x-mirror images of `G1.5-B` canonical roots (requiring a Lean x-reflection lemma or mirrored streams), and **`52`** are certificate-trivial roots refuted by 5-sweep propagation in the original order (all refuted by `propagate(50)`, but lacking VM streams in `G1.5-C`). Meanwhile `803` nontrivial `G1.5-B` roots are eliminated before depth 9 by `V8`.

### 3.2 `G1.5-B`: Zero-TCB Global Tree Compression (`SLAM-DUNK PASS`)

- **Phase 1 Diagnostics (Why algebra upgrades failed):**
  - Algebraic identity (`L3` SymPy + `20,000/20,000` random cases): existing `verify_farkas` already equals midpoint-tangent/secant vertex-aggregated Farkas (with a `4x` weight factor on upper edges) -> `0` extra gain.
  - Top-10 ancestor ray hoisting: **`0` hits (`1.00x`)**.
  - Widened `Lemma 3.1` (`B1` `72k–81k`, `B3_L2` spectral `LDL^T` SOS `274k–335k`, `B3_wL2` up to `993k`): collapsed only **`552 / 467,159`** Farkas leaves (`1.00x`) because `96.2%` of Farkas leaves sit at macroscopic distance `1M–5M` (`3%–15%` of $U$).
- **Phase 2 Root Cause & Full Rebuild (`128.2s`, `10` cores, `0` LOC new algebra TCB):**
  - `#1` root (`23791`) spent `21,660 / 147,369` (`14.70%`) of splits splitting the unconstrained rattler (`slot 9`); on `330` sampled internal nodes, `ideal_zero_quad_lin` (zeroing unit-edge secant quadratic slack) was already LP-infeasible on `327 / 330` (`99.09%`).
  - Dual-sensitivity split ranking (`0.5*|grad|*r + sum w_e (0.75*r_i^2 + r_i*r_j)`, zero weight on rattler) + 1-step `propagate(5)+Farkas` strong branching rebuilt all `3,949` nontrivial roots cleanly into `n11_cert_g15b_compressed.json.gz`.
  - **Unmodified `proofs/n11_exact/verify_n11_certificate.py` returned `PASS`** (`38.99s` Lead, **`37.2s` independent `L3` rerun**); `core_algebra` and all 6 `local_frames` are bit-identical to the frozen certificate.

| Metric | Frozen Cert | Rebuilt `G1.5-B` Cert (`L3` Repro) | Compression | Threshold | Result |
|---|---:|---:|---:|---:|---|
| Compressed `.json.gz` (raw JSON) | `32.5 MB` (`163.3 MB`) | **`0.92 MB`** (`3.15 MB`) | **`35.3x`** (`51.8x`) | — | **PASS** |
| Nontrivial nodes | `1,606,449` | **`87,933`** | **`18.27x`** | `<= 300,000` | **PASS** |
| Farkas leaves (`terms`) | `467,159` | **`24,634`** (`251,425` terms) | **`18.96x`** | `<= 80,000` | **PASS** |
| Cone leaves | `128,574` | **`6,343`** (`100% |h| <= 10^6`) | **`20.27x`** | — | **PASS** |
| Nontrivial interval leaves | `209,414` | **`14,945`** | **`14.01x`** | — | **PASS** |
| Local rigidity leaves (`old_L` only) | `52` | **`19`** (`5/3/2/2/3/4` across frames `0..5`) | **`2.74x`** | — | **PASS** |
| Splits (max depth) | `801,250` (`66`) | **`41,992`** (`98`; `98.82%` exact `1/2, 1/3, 2/3`) | **`19.08x`** | — | **PASS** |
| New algebra TCB | `0` | **`0` LOC** | — | `<= 300` LOC | **PASS** |

### 3.3 `G1.5-C`: Unsat-Core `A3` Slicing & Full-Tree `VM.lean` Emulation (`SLAM-DUNK PASS`)

- Bottom-up unsat-core `A3` slicing across all `3,949` nontrivial roots (`87,933` nodes) cut raw `A3` steps from `3,011,866 -> 2,244,130` (`1.34x`, **`17.36x`** vs frozen `38.95M`; threshold `<= 5.0M`).
- **`L3` Independent From-Scratch `VM.lean` Emulator:** Replayed the entire sliced tree from raw Grid B root boxes (zero `propagate()` calls) -> **`0 / 3,949` failures**; exact total 60-bit instruction words = **`2,583,488`** (`19.4 MB` / `18.5 MiB` raw 60-bit stream, `11.55 MB` bit-packed compact; Lead script overcounted by `+19` by counting `LOCAL` as 2 words instead of 1).

### 3.4 `G1.5-D`: Real-Kernel Lean 4 (`v4.36.0`) 6-Checker & Comparator Benchmarks

- **`N11Gate15/VM.lean` (`959` lines, Core-10 `(3×4×4)` tree `State11T`/`Coef11T`, strict direct `O(log_4 N)` evaluators):** `L3` line-by-line audit of all 8 opcodes and every `Nat.sub` site confirmed **ZERO soundness bugs and ZERO unsafe `Nat` underflow truncation**.
- **Sample (`BenchW960.lean`, `20` real closed micro-chunks):** `1,092` sliced nodes (`1.24%` of tree), `29,131` 60-bit words (`24,127` A3, `368` Farkas / `3,912` terms, `80` Cone-1, `104` Interval, `4` real Local leaves, `536` Splits). Also `BenchW960_25.lean` (`40 × ~27` nodes, `28,796` words).
- **Encoding Shootout (`Word960-bal`, 2-level `960b -> 4×240b -> 16×60b`, won decisively):** Only `+5–7%` slower than `Word60-blk16` while shrinking `.olean` `4.6x` (`443 KiB`), `.ndjson` lines `3.0x` (`25,291`), and marginal `.ndjson` bytes `3.4x` (`0.648 MiB`).
- **Official `lake comparator --paranoid --inadvisably-no-sandbox`:** **`rc = 0` (`"Your solution is okay!"`)** across all 6 kernels (`lean`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`) on `W60`, `W240`, `W960`, and `W960_25`; `#print axioms` = **`[propext]` ONLY** (zero `sorryAx`, zero `ofReduceBool`/`native_decide`).
  - *Note:* macOS lacks `bwrap`, so `--inadvisably-no-sandbox` was required (release-grade verification must run sandboxed on Linux CI). Stale `rc = 1` entries in `scratch/g15d_benchmark_results.json` from an earlier CLI-flag mismatch are superseded by `scratch/g15d_comparator_results.json` and `L3`'s independent comparator run (`rc = 0`, `87.0s` incl. build, `4.27 GiB` peak RSS).
- **Tamper Suite Audit & Remediation:** `L3` mutation testing showed `5/6` original full-chunk tests (`T1, T3, T4, T5, T6`) were non-discriminating. Post-audit, `N11Gate15/Tamper.lean` was replaced with `L3`'s **9 genuinely discriminating kernel-proved tests (`D1–D9`)**, rebuilt (`lake build N11Gate15.Tamper`, `rc = 0`), and verified via `#print axioms` (`[propext]` only on all 9). `OP_SPLIT_FRAC` (op 2) remains unexercised because the certificate never emits it.

#### Corrected Full-Tree Projections (`Word960-bal`, `L3`-Validated Word Scaling)

- **Multiplier Validation:** `L3`'s 20-chunk per-category time regression gave `81.6–87.0x` vs `88.69x` word ratio (tree-only linear word scaling is slightly conservative by `2–8%`). Adding a plausible `~360k–480k` prefix-word allowance (replacing the unmeasured `220k` guess) shifts the total multiplier from `96.24x` to **`101–105x`** (`+5–9%`).
- **`.ndjson` Correction:** `L3` linear regression across 20 single-chunk exports gave `ndjson MiB = 1.094 + 2.134e-5 * words` (`R² = 1.000`). The fixed `Init + VM` export is **`1.09 MiB`**, not `0.15 MiB`, lowering full-tree `.ndjson` (incl. `75.49 MiB` Mathlib) from `228.31 MiB` to **`132–142 MiB`** (`1.85–1.92M` DAG lines), excluding the unbuilt Mathlib VM-soundness development.

| Metric / Checker | Pre-Reg Threshold | Measured Sample (`W960`, `29,131` w) | Corrected Full-Tree Projection (`96.2x` / `101–105x`) | Result |
|---|---:|---:|---:|---|
| `.lean` total size | `<= 120 MiB` (`500` cap) | `451.3 KiB` | **`39–47 MiB`** (`15.9 B/w`) | **PASS** *(caveat: 50k-char lines need wrapping)* |
| `.ndjson` total (incl. Mathlib) | `<= 200 MiB`, `<= 8M` ln | `1.738 MiB` (`0.648` marg.) | **`132–142 MiB`** (`1.85–1.92M` ln) | **PASS** *(after `L3` baseline fix; excl. VM-soundness)* |
| `leanchecker-paranoid` (`j1`) | `<= 25 min` (kill `> 40`) | `11.03s` (`L3` busy: `16.27s`) | **`17.7–19.3 min`** *(±50% host noise)* | **PASS (fragile)** |
| `lean4lean` (`j1`) | `<= 60 min` | `11.21s` | **`18.0–19.6 min`** | **PASS** |
| `nanoda_bin` (`j1` / `j4`) | `<= 10 min` | `6.34s` / `2.22s` | `10.2–11.1m` (`j1`) / **`3.6–3.9m` (`j4`)** | `j1` FAIL / **`j4` PASS** |
| `con-leche` (`j1` / `j4`) | `<= 25 min` | `21.80s` / `7.65s` | `35.0–38.2m` (`j1`) / **`12.3–13.4m` (`j4`)** | `j1` FAIL / **`j4` PASS** |
| `con-ron` (`j1` / `j4`) | `<= 25 min` | `14.93s` / `6.28s` | `23.9–26.1m` (`j1`) / **`10.1–11.0m` (`j4`)** | `j1` borderline / **`j4` PASS** |
| `lean` build (`1c` / `4c` par.) | `<= 10 min` | `12.96s` | `20.8m` (`1c`) / **`~5–6m` (`4c`)** | `1c` FAIL / **`4c` PASS** |
| Peak RSS (`14c` Mac / `4c` CI / `j1`) | `<= 4.0 GiB` | `4.27–4.35 GiB` (`14c`) / `1.24–1.70` (`j4`) | **`4.5–6.6 GiB` (`14c`) / `1.5–4.0 GiB` (`4c`) / `0.7–3.1` (`j1`)** | **FAIL on `14c`** / `4c` CI likely PASS |

#### Decisive `L3` RSS Scaling Discovery (80 Single-Chunk & Prefix Probes)

- Single-theorem RSS is governed by a **sharp linear law in that theorem's 60-bit word count (`R² = 0.95–1.00`)**: `leanchecker 133 KiB/w`, `lean4lean 111 KiB/w`, `nanoda 232 KiB/w`, `con-leche 162 KiB/w`, `con-ron 248 KiB/w` (bases `16.3–58.7 MiB`).
- Chunk `#11` alone (`3,210` words) accounted for **`98%`** of `k = 20` single-thread peak RSS (`796.5` vs `805.7 MiB` in `con-ron`).
- Cross-theorem residual accumulation dropped from `<= 1.7 MiB/thm` at `k = 20` to **`-0.26..+0.81 MiB/thm` at `k = 40`** (favoring saturation; worst-case linear upper bound across `~1,900` theorems is `+1.5 GiB`, to be settled by a `k = 500` probe).
- **Architectural Implication:** `115` roots exceed `3,210` words (holding `51.9%` of all words); `#1` root (`23791`, `117,895` words) verified as a single theorem would require **`12.5–27.9 GiB`** (`NO-GO`). Therefore, sound **chunk/root binding** capping every micro-theorem strictly (e.g., `<= 1,000–1,500` words) is mandatory for full-tree feasibility.

---

## 4. Primary Artifacts

- Full independent `L3` audit report: `scratch/GATE15_L3_AUDIT_REPORT.md` (run `run_6b3f303c5db9`, dispatch `ctx_958813a222b1`)
- Lean 4 Gate 1.5 modules: `N11Gate15/VM.lean`, `N11Gate15/Tamper.lean` (`D1–D9`), `N11Gate15/BenchW{60,240,960,960_25}.lean`, `N11Gate15/CompW{60,240,960,960_25}{Challenge,Solution}.lean`
- Rebuilt zero-TCB certificate (scratch): `scratch/n11_cert_g15b_compressed.json.gz` (`0.92 MB`) & `scratch/n11_receipt_g15b.json`
- Abduction debate log: `docs/debates/cycle30_n11_gate15_abduction_debate.md`
