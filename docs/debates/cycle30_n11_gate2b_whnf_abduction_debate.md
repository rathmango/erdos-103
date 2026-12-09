# Gate 2B Abduction Debate: Lean 4 Kernel WHNF Throughput (`~486 µs/word`) & `.ndjson` Proof-Term Bloat (`+4.060 MiB`)

- **Date:** 2026-12-08 / 2026-12-09 (KST)
- **Branch:** `research/n11-lean4-gate1`
- **Protocol:** `AGENTS.md` Rule 1 — Strict Two-Stage Abduction (Zero-Anchoring Stage 1 + Empirical Diagnostics + Stage 2 Cross-Challenge)
- **Stage 1 Partner (Uncontaminated Fresh Carbon High):** `antigravity/gemini-4-carbon-high` (`dispatchId=ctx_a7e022552e5f`, `taskId=task_5c03e980427a`)
- **Stage 2 Partner:** Carbon High follow-up (`ctx_bfb1f6d141f8`) hit Antigravity 102h individual usage quota (`usageLimitReached`); stopped cleanly and completed Stage 2 Cross-Challenge on a fresh dedicated debate-only `codex/gpt-6.2-sol` (`high`) session (`dispatchId=ctx_1e30ba9a40f6`, `taskId=task_7c6552329f00`, strictly isolated from the Claude Opus `xhigh` L3 Verifier `ctx_3cd7b2ab3442`).

## 1. Raw Verified Observations Sent in Stage 1 (Zero Hypotheses / Zero Hints)
- Full `100%` Gate 2B scope (`N11Gate2.erdos103_minDiam_11` + `N11Gate2.erdos103_h_11`, `227` cell files, `2,759,420` words, `57.443 MiB` total `.lean <= 60.0 MiB`, standard axioms ONLY).
- Baseline (pre-opt): `.ndjson = 179.693 MiB`, `leanchecker-paranoid (j=1)` `29.85m` wall / `25.92m` CPU (`564 µs/w`), `nanoda (j=4)` `9.87m` wall / `22.31m` total CPU (`0.803 GiB` RSS), `con-ron (j=16)` `7.01m` wall (`2.337 GiB` RSS).
- After `VM.lean` v1 (`fOpen : Bool`, frequency-ordered `vmStep`, unboxed `execA3Fast`/`execFarkasTermFast`, inlined `State11T`/`Coef11T`/`natGap`/`natReach`, `vmSeq` at `Word2880` boundaries, zero cell regeneration):
  - Cold `100%` parallel `lake build` (`241` modules): `7.71m` wall (`<= 10.0m`), `1.39 GiB` RSS (load `8.92 -> 66.89`).
  - `.ndjson = 183.753 MiB` (`+4.060 MiB`, `BASE = 116.584 MiB`; `execFarkasTermFast_sound = 2.488 MiB`, `execA3Fast_sound = 1.782 MiB`).
  - `leanchecker-paranoid (j=1)`: `27.63m` wall / `22.33m` CPU (`486 µs/w`, `-13.8%` CPU), `0.388 GiB` RSS (load `34.65 -> 20.09`, external Python processes using `~1,650%` CPU across `18` cores).
  - `BASE` only: `16.61s` CPU (`1.24%`); Cell 8 full (`158,419w`): `72.90s` CPU (`460 µs/w`); `G2C8L0` (`24,590w`): `11.80s` CPU (`480 µs/w`); all 8 Cell 8 leaves (`154,265w`): `81.39s` CPU (`528 µs/w`).

## 2. Stage 1 Partner-Originated Competing Hypotheses (`ctx_a7e022552e5f`)
- **Execution (`~486–564 µs/w`, `-13.8%` in v1):**
  - `H1`: Host contention, Apple M5 Pro P-core vs S-core placement (`1.30–1.40x`), and OS preemption.
  - `H2`: Eager de Bruijn `instantiate_rev` + `letE` zeta AST cloning in monolithic 110-line `vmStep` and 135-line `execA3Fast` + equation-compiler `foo.match_k` wrapper tax (`~26–30` dispatches/word).
  - `H3`: Call-by-name WHNF lazy thunk chains in `cur`/`Box2`/`fAcc` + per-declaration `m_whnf_cache` growth.
  - `H4`: Triple `State11T` tree traversal (`ble 11 i` + `get i` + `set i`).
  - `H5`: `Word2880` multi-limb bignum slicing + 5-stage `Nat.div`/`Nat.mod` decode tax.
  - `H6`: Unfused consecutive bilateral `{i, j, ax, k}` `OP_A3` pairs observed directly in `G2C8L0.lean`.
- **`.ndjson` growth (`+4.060 MiB`):**
  - `HN1`: 6x `let vm'` zeta-expansion mutating sequential `Eq.ndrec`/`cases` motives and breaking DAG sharing.
  - `HN2`: Direct over-`ℝ` 8-branch duplication instead of discrete `execA3Fast -> execA3` bridge.
  - `HN3`: Inline `linarith`/`nlinarith`/`ring` witness expansion over unfolded `evalCoef11`.
- **Candidate Paths:** `S1` (proof compression + quiet host), `S2` (zero-regeneration `VM.lean` v2 `H2` surgery + proof compression), `S3` (`S2` + bit-40 bilateral `OP_A3` re-emission), `S4` (container/radix re-encoding).

## 3. Empirical Falsification Results (`D1–D6`, `DN3` — Zero Repo Files Modified)
1. **`D1` (`G2C8L0`, `24,590` words, `scale = 112.22x`, load `7.6 -> 11.9`):**
   - `leanchecker_j1` (S-core): `11.15s` CPU (`453.4 µs/w`, `proj100 = 20.9m`); `leanchecker_bg` (`taskpolicy -b` P-core): `14.44s` CPU (`587.2 µs/w`, `proj100 = 27.0m`, `1.30x` CPU / `1.41x` wall → **confirms `H1`**).
   - `lean4lean_j1` (`--import`): `9.13s` CPU (`371.3 µs/w`, `proj100 = 17.1m <= 45.0m` — faster than C++ `leanchecker`!).
   - `nanoda_j1`: `6.64s` CPU (`270.0 µs/w`, `proj100_cpu = 12.4m`, `-44.3%` vs pre-opt `485 µs/w`).
   - `con_ron_j1`: `16.04s` CPU (`652.3 µs/w`, `proj100_cpu = 30.0m`); `con_leche_j1`: `21.24s` CPU (`863.8 µs/w`, `proj100_cpu = 39.7m`).
2. **`D2 / D4 / D5` (`lake env lean` on `13` real zero-dep `G2C8L0` chunks = `6,334` words, load `8.2 -> 8.9`, subtracting `V0_empty = 0.62s`):**
   - `V1_base`: `7.23s` net CPU (`1,141.5 µs/w`).
   - `D5_decode`: `0.63s` net CPU (`99.5 µs/w` = **`8.7%`** → **falsifies `H5`** as primary bottleneck).
   - `D2_H2rec` (outlined `vmStepCold` + `ak`-first dispatch into tiny `a3k0..a3k7` + direct `@Bool.rec`/`@VMState.rec`/`@Box2.rec`/`@State11T.rec`): `4.22s` net CPU (`666.2 µs/w` = **`-41.6%` net CPU on top of `V1`** → **decisively confirms `H2`**).
   - `D24_fusedMod` (CPS-style `H4` fusion): `4.28s` net CPU (`675.7 µs/w` → **falsifies CPS-style `H4` fusion**).
3. **`D6` (227-file bytecode scan, `2,733,688` non-zero words):** `OP_A3 = 87.63%`, `OP_FARKAS_TERM = 8.91%`, `OP_SPLIT_CUT = 1.52%`, `OP_FARKAS_FINISH = 0.85%`; adjacent bilateral pairs = `388,475` (`14.21%` of words).
4. **`DN3` (`.ndjson` attribution):** `execA3Fast_sound` (`VMState.ok` x433, `VMState.{active,cur,stack,deps,fAcc}` x146 each, `And` x608) & `execFarkasTermFast_sound` (`Coef11T.addSignedAt` x227, `VMState.ok` x109, `And` x312) → **decisively confirms `HN1`**.

## 4. Stage 2 Convergence & Binding Decision (`ctx_1e30ba9a40f6`)
- **Selected Strategy: Path `S2` (Zero-Regeneration `VM.lean` v2 `H2` Surgery + Discrete-Bridge / Whole-State Proof Compression)**, with `S1` as fallback and `S3`/`S4` cleanly deferred/rejected.
- **Key Stage 2 Implementation Guards Incorporated:**
  1. **Preserve computability of shared APIs (`State11T.get`, `State11T.set`, `natGap`, `natReach`)** so all five `G2C{0,2,4,6,8}Prefix.lean` (`stateCell*G2`) remain 100% byte-identical and compile without regeneration; introduce dedicated `noncomputable` direct-recursor hot helpers (`gapFast`, `reachFast`, `getFast`, `setFast`, `CoefPair.addSignedFast`, `Coef11T.addSignedFast`, `a3k0..a3k7`, `execA3Fast`, `farkasLowerStep`, `farkasUpperStep`, `execFarkasTermFast`, `vmStepCold`, `vmStep`, `runWord180..2880`, `vmSeq`).
  2. **Proof Compression (`HN1` + `HN2` + `HN3`):**
     - Prove `execA3Fast` via pure discrete simulation (`execA3Fast_eq_execA3`, zero `ℝ` / zero `Admissible11`) invoking existing `execA3_sound` once.
     - Prove `execFarkasTermFast` via a whole-state disjunction (`= vmFailCur cur ∨ ∃ fAcc', ...`) with abstract scalar `ℝ` upper/lower lemmas before a single `VMInv` assembly (zero `let vm'` projection motives, zero `linarith` over unfolded `evalCoef11`).
  3. **Gate Verification:** Re-measure genuine cold `100%` build, exact two-target `.ndjson <= 185.0 MiB` (target `~179.6 MiB`), `N=3` quiet-host `leanchecker-paranoid (j=1)` (`max <= 25.0m`) and `nanoda (j=4)` (`max <= 3.80 GiB`), `lean4lean (j=1)`, `con-leche (j=4)`, `con-ron (j=4, j=16)`, and explicit Gate 2B 6-kernel `lake comparator --paranoid`, followed by independent `L3` Opus `xhigh` audit and local `palomar-preflight`.
