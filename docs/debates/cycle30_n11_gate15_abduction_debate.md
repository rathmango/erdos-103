# Cycle 30 — Gate 1.5 Abduction Debate & Convergence Log ($n = 11$ Lean 4 Kill-Switch)

- **Date:** 2026-12-08
- **Branch:** `research/n11-lean4-gate1`
- **Protocol:** `AGENTS.md` Rule 1 (Strict Two-Stage Zero-Anchoring Abduction) + Rule 2 (Independent `L3` Opus `xhigh` Verification)
- **Abduction Partner (`L2`, fresh uncontaminated):** `antigravity/gemini-4-carbon-high`
  - Stage 1 Dispatch ID: `ctx_7998a8a705aa` (`task_7bebc78a7b7a`)
  - Stage 2 Follow-up Dispatch ID: `ctx_4eb5856708ad` (`task_1479335022ac`)
- **Independent Verifier (`L3`, 100% isolated from debate):** `claude/opus/xhigh` (`ctx_958813a222b1`, follow-up of `ctx_7b8059d70e0f`)

---

## 1. Stage 1 — Raw-Facts-Only Brief Sent to Carbon High (`ctx_7998a8a705aa`)

Per `AGENTS.md` Rule 1, Stage 1 presented **strictly raw verified measurements** from `G1.5-A..D` (`scratch/g15a_results.json`, `g15b_phase1_results.json`, `g15b_phase2_results.json`, `g15b_full_tree_stats.json`, `g15c_results.json`, `g15d_benchmark_results.json`, `g15d_comparator_results.json`, `g15d_rss_scaling.json`) alongside the pre-registered Gate 1.5 thresholds, with **zero** Lead-proposed options, rankings, hypotheses, or architecture suggestions.

Key raw facts sent:
- `G1.5-A` (`V8_prop_fwd_jump_upperfirst`): `20,097` DFS calls (`12,477` non-leaf, `7,620` depth-9), `3,198` surviving nontrivial roots (`460,093` unsliced prefix A3 steps) vs `<= 10,000` prefix-node target.
- `G1.5-B`: Algebraic Farkas Upgrade A = `0` gain (already equivalent), ancestor ray hoisting = `0` hits, widened `Lemma 3.1` = `552 / 467,159` collapses (`96.2%` of Farkas leaves at macroscopic distance `1M–5M`). Dual-sensitivity strong branching (zero weight on rattler slot 9) rebuilt the entire certificate with `0` LOC new algebra TCB -> unmodified `verify_n11_certificate.py` returned `PASS` (`0.92 MB` gz; `87,933` nontrivial nodes = `18.27x`; `24,634` Farkas = `18.96x`; `19` Local).
- `G1.5-C`: Unsat-core `A3` slicing cut `3,011,866 -> 2,244,130` A3 steps (`17.36x` vs frozen `38.95M`), `0 / 3,949` VM replay failures from raw root boxes, `11.55 MB` compact stream.
- `G1.5-D`: `Word960-bal` sample (`20` micro-chunks = `1,092` nodes, `29,131` words) passed all 6 standalone checkers and official `lake comparator --paranoid --inadvisably-no-sandbox` (`rc = 0`, `[propext]` only, `47.83s / 4.345 GiB` on 14 cores; `40 × 27` = `4.058 GiB`), with raw unadjusted Lead projections `.lean 42.41 MiB`, `.ndjson 228.31 MiB`, `leanchecker 17.7 min`, `con-leche j1 35.0 min / j4 12.3 min`, and `k = 1, 5, 10, 20` RSS table.

---

## 2. Carbon High Stage 1 Unanchored Hypotheses (`H1`–`H6`)

Carbon High independently generated six competing explanatory hypotheses and structural critiques from scratch (`stage1_abduction_report.md`):
- **`H1` (Cross-Theorem `k`-Accumulation Failure — Skeptical/Kill):** Hypothesized that the `k = 1 → 20` RSS growth (`268 → 806 MiB` in `con-ron`) reflected linear per-theorem accumulation (`~18–29 MiB/thm`), which over `~1,800` theorems would blow full-tree RSS to `22–55 GiB` (`NO-GO`).
- **`H2` (Per-Theorem Working Set + Fixed Overhead — Competing Alternative):** Hypothesized instead that RSS was dominated by the single heaviest chunk included at each prefix `k` (e.g., Chunk `#11`), predicting bounded full-tree RSS once theorem sizes are capped.
- **`H3` (Measurement Artifact in `.ndjson` Projection):** Independently caught that subtracting only `0.15 MiB` from `1.738 MiB` double-counted `VM.lean`'s fixed `.ndjson` closure (`~0.9–1.1 MiB`), overstating full-tree `.ndjson` (`228.31 MiB`) by `~90 MiB`.
- **`H4` (Unbuilt Mathematical & Binding Iceberg — Primary Existential Risk):** Flagged that `G1.5-D` measured only the computational bytecode shell while leaving the continuous-`ℝ` `VM.lean` soundness theorem, `Lemma 3.1` over `ℝ` (`6` irrational algebraic frames), `core_algebra`, sound chunk/root binding, and `G1.5-A` Lean encoding unbuilt and unmeasured.
- **`H5` (`G1.5-A` Unification & Unmeasured `220k` Prefix Guess):** Flagged that `220k` prefix words was an unmeasured guess against `460k` raw A3 steps and that `G1.5-A` (`20,097` calls) needed a clean Lean encoding rather than an in-kernel DFS.
- **`H6` (`j1` vs `j4` Concurrency & Palomar Hygiene):** Flagged `j1` threshold breaches (`con-leche 35m`, `lean 21m`), busy-host timing noise, `--inadvisably-no-sandbox`, and `49,935`-char lines.

---

## 3. Independent `L3` Opus `xhigh` Empirical Resolution (`ctx_958813a222b1`)

Before Stage 2, the isolated `L3` audit (`docs/verifications/gate15_n11_lean4_killswitch.md`) empirically resolved `H1`–`H6`:
1. **`H1` FALSIFIED / `H2` CONFIRMED (80 Single-Chunk & Prefix Probes):** Single-theorem RSS follows a sharp linear law in 60-bit word count (**`111–248 KiB/word`, `R² = 0.95–1.00`**). Chunk `#11` alone (`3,210` words) accounted for `98%` of `k = 20` RSS (`796.5` vs `805.7 MiB` in `con-ron`). Residual cross-theorem accumulation fell from `<= 1.7 MiB/thm` at `k = 20` to **`-0.26..+0.81 MiB/thm` at `k = 40`** (favoring saturation; worst-case `+1.5 GiB` linear bound). However, `115` roots exceed `3,210` words (`#1` root `23791` = `117,895` words -> `12.5–27.9 GiB` if unchunked = hard NO-GO), making sound chunk/root binding mandatory.
2. **`H3` CONFIRMED:** `ndjson MiB = 1.094 + 2.134e-5 * words` (`R² = 1.000`) -> corrected full-tree `.ndjson` (incl. `75.49 MiB` Mathlib) = **`132–142 MiB`** (`1.85–1.92M` lines), well under `<= 200 MiB`.
3. **`G1.5-A` Coverage Gaps Found:** `0` lost canonical orbits, but `1,331` of `3,198` `V8` survivors are x-mirror images of `G1.5-B` roots and `52` are order-dependent certificate-trivial roots without VM streams; prefix multiplier shifts `96.24x -> 101–105x`.
4. **Soundness & Tamper Remediation:** `0` soundness / `Nat`-underflow bugs in `VM.lean`; `0 / 3,949` full-tree VM emulation failures; `5/6` original tamper tests (`T1, T3–T6`) were non-discriminating -> replaced in `N11Gate15/Tamper.lean` with 9 kernel-proved discriminating tests (`D1–D9`, `[propext]` only).
5. **`L3` Verdict:** Evidence = `CONDITIONAL PASS`; Engineering = **`PIVOT`** (do not declare Gate 1.5 GO under pre-registered thresholds as written; `L3` suggested an Infrastructure-First 5-step sequence).

---

## 4. Stage 2 Cross-Challenge & Convergence (`ctx_4eb5856708ad`)

### Competing Options Evaluated on Equal Footing
- **Option A (`PIVOT-2A`, Math-First + Capped-Chunk De-Risking, 4–5 days):** Run a Day-1 `k = 500` (+ Mathlib) capped-chunk scaling probe, then prove `VM.lean` `ℝ`-soundness + `core_algebra` + Frame-0 `Lemma 3.1` over `ℝ` + unified `G1.5-A` before any full-tree emission, with Option C wired as an automatic hard-kill fallback.
- **Option B (`L3` Infrastructure-First):** Build `<= 3k`-word chunk/root binding, prefix VM opcodes, mirror/52-root bridge, and quiet-host timing first; defer `VM.lean` `ℝ`-soundness & `Lemma 3.1`.
- **Option C (Clean Stop / Scope Reduction):** Stop unconditional `Challenge.minDiam 11` Lean formalization here; archive the `18.3x` `0.92 MB` certificate + `N11Gate15` VM prototype and formalize only algebraic/conditional pieces or pivot to other targets.

### Partner-Originated Cross-Challenge & Design Breakthroughs (Carbon High Stage 2)
1. **Rejected Option B's Ordering AND Caught a Quantitative Flaw in `<= 3k`-Word Cap:**
   - Option B leaves the highest existential uncertainty (`H4`) untouched until maximal sunk cost.
   - Moreover, `<= 3,000` words/theorem is **still `2.5x` too large for 14-core `comparator`**: in the 20-chunk sample only Chunk `#11` hit `3,210` words while the other 19 averaged `1,364` words (`4.27–4.35 GiB`); in a full tree where all 14 threads simultaneously process `2.4k–3.0k`-word chunks (`248 KiB/w`), 14-core RSS would spike to **`7.5–10.5 GiB`**.
   - **Fix:** Enforce **`W_max <= 1,200` 60-bit words/theorem** (`<= 291 MiB`/thread peak in `con-ron` -> `~1.7–2.4 GiB` on 4-core CI `j4`, `~3.1–4.6 GiB` on 14-core Mac) and switch from `Word960` (242-char literals) to **`Word240` or `Word360`** (`<= 120` chars/line, `<= 10,000` lines/file across `~28–32` files, `.ndjson <= 172 MiB`).
2. **Winning Chunk-Binding Architecture (`OP_DELEGATE` + `1,144`-Bit Packed-`Nat` `BoxRefuted` + Multi-Root Batching):**
   - Rejected mid-DFS state chaining (serializing depth-98 open stacks requires up to `112,000` bits).
   - Adopted **bottom-up greedy post-order subtree peeling** (`[425, 1,200]` words per complete peeled subtree, zero open stack crossing boundaries) via `OP_DELEGATE` checking `stateEq st (unpackState childBoxNat) == true` against `BoxRefuted (packedBox : Nat)`. Crucially, `VM.lean` only defines `unpackState` (never `packState`), so **zero `unpack_pack` inverse proof is needed**.
   - Small roots (`< 100` words) are batched (`25–50` roots per micro-theorem up to `1,000` words) -> `K ~ 2,700–3,000` total micro-theorems, `< 3 MiB` signature `.ndjson` overhead, `O(K)` binary-tree aggregation.
3. **Zero-Mismatch `G1.5-A` Unification Inside Existing 11-Slot `State11T` VM:**
   - Rebuild `G1.5-B/C` (`~3 min` Python) **directly on the prefix tree's exact surviving leaf boxes** -> eliminates `100%` of the `52` missing streams, `803` dead roots, and root-box mismatches.
   - Populate **`12` signed `OP_LOCAL` frames** (`6` base + `6` x-reflected, proved in 10 lines via Euclidean reflection `(x, y) ↦ (-x, y)` at the theorem boundary) -> **zero VM-level x-reflection lemma needed**.
   - Run prefix propagation in the existing 11-slot `State11T` (unassigned slots at default lens bounds), replace `63` forward-filter prunes with `63` explicit `OP_EMPTY` words, and replace `75` mid-prefix `sorted-mirror` prunes with a 15-line depth-9 leaf `D_2` `Finset.min'` totality lemma.
4. **Strict Tier Separation (`Challenge.minDiam 11` vs `h(11) = \infty` vs Rigid Core Uniqueness):**
   - **Tier 1 (`Challenge.minDiam 11` — Gate 2):** Lower bound (`diam(P) < D_11* -> False`, scaling `s = D_11*/d > 1` pins anchors at `(±D_11*/2, 0)` freezing `SO(2)`) + 1 explicit upper-bound witness.
   - **Tier 2 (`h(11) = \infty` — Fast Phase 2C Follow-on):** Once Tier 1 is proved, **`h(11) = \infty` does NOT require 6-frame core uniqueness** — a single continuous 1-parameter rattler curve inside Frame 0's positive-clearance cavity already proves `h(11) = \infty` in `~250` LOC!
   - **Tier 3 (Full 10-Point Rigid Core Uniqueness — Optional Phase 2D):** Strictly deferred past Gate 2.
5. **Mathematical Snags Highlighted:**
   - Exact algebraic cancellation over irrational frame coordinates in `Lemma 3.1` (`OP_LOCAL`), plus trig-free polynomial (`det`/dot) soundness for `OP_CONE1`.

### Lead Researcher Technical Refinement (Recorded Separately)
- Agree fully with `PIVOT-2A` (`M1–M4`), `W_max <= 1,200`, `Word240/360`, `OP_DELEGATE`, zero-mismatch `G1.5-A`, and Tier 1/2/3 separation.
- **Technical refinement on `M3` (`Lemma 3.1` over `ℝ`):** Carbon High noted exact first-order dual cancellation `J_f(p_f^*)^T λ_f = 0` as if `p_f^*` were an interior smooth critical point. In fact, the 10-point rigid core is a **strictly first-order rigid vertex** (`16` independent active constraints on `16` DoF), so in `paper_n11` each of the `32` sign orthants is refuted by a *uniformly positive first-order slope* `c_f ||δ||_∞ > 0` dominating `O(||δ||_∞^2)`. What **must** cancel to exact `0` over `ℝ` via `p_f^*`'s algebraic defining equations is the **zeroth-order constant term** (`||p_i^* - p_j^*||^2 = 1` on active unit edges and `D_{11}^{*2}` on active diameter edges); once that constant term cancels identically, the positive first-order orthant margins tolerate tight rational interval enclosures cleanly, making `M3 <= 1,500` LOC even more achievable.

---

## 5. Final Converged Decision (`PIVOT-2A`) & Pre-Registered Gate 2A Thresholds

**Decision:** Declare Gate 1.5 **`PIVOT-2A`** (Evidence = `CONDITIONAL PASS`; NOT `NO-GO`, NOT clean `GO` under Gate 1.5 thresholds as written). Request user approval to execute a strictly time-boxed **4–5 day Gate 2A (`M1–M4`)** with automatic fallback to **Option C** if any Hard Kill triggers.

### Pre-Registered Gate 2A Go / Hard-Kill Criteria
- **Formatting & Size:** `W_max <= 1,200` 60-bit words/theorem; `Word240`/`Word360` with **100% of lines `<= 120` chars**, `<= 10,000` lines/file; full-tree `.lean <= 60 MiB`, `.ndjson <= 185 MiB`.
- **Stratified RSS (`k = 500` capped chunks WITH real `Challenge.minDiam 11` Mathlib closure):**
  - `j = 1` (`leanchecker`, `lean4lean`): `k = 500 <= 1.5 GiB`, projected full-tree `<= 3.0 GiB` (Hard Kill `> 4.5 GiB` or slope `> 1.0 MiB/thm` over `k ∈ [200, 500]`).
  - `j = 4` (CI standard `nanoda`/`con-leche`/`con-ron`): `k = 500 <= 2.5 GiB`, projected full-tree `<= 3.8 GiB` (Hard Kill `> 6.0 GiB`).
  - `j = 14` (local Mac all-cores `comparator`): Peak RSS `<= 5.5 GiB` (Hard Kill `> 8.0 GiB`).
- **Quiet-Host Timing (plus Linux `bwrap` check):** `leanchecker-paranoid (j1) <= 25m` (Hard Kill `> 35m`), `lean4lean (j1) <= 45m` (`> 60m`), `con-leche`/`con-ron (j4) <= 20m` (`> 35m`), `nanoda (j4) <= 8m`, parallel `lake build <= 10m`.
- **Math & Soundness (`{propext, Quot.sound, Classical.choice}` only, `0` `sorryAx`):**
  - `VM.lean` `ℝ`-soundness + `OP_DELEGATE` (`<= 1,500` LOC).
  - `core_algebra` (`D_11*` + upper witness) + **Frame-0 `Lemma 3.1`** (`<= 1,500` LOC; Hard Kill -> Option C if `> 3,000` LOC or blocked by Day 4).

### Ordered Gate 2A Milestones (`M1–M4`)
1. **`M1` (Day 1, `~3–4h`):** `OP_DELEGATE` (`1,144`-bit `Nat`) + multi-root batching (`W_max <= 1,200`, `<= 120` chars/line) + Mathlib closure + **`k = 100, 250, 500` quiet-host RSS & timing kill-switch**.
2. **`M2` (Days 1–2, `~1.5d`):** `sorry`-free `VM.lean` `ℝ^{22}` soundness (including trig-free algebraic `OP_CONE1`) + multi-file stitched `lake comparator --paranoid`.
3. **`M3` (Days 2–4, `~2d`):** `core_algebra` (`D_11*` IVT + monotone derivative + explicit upper witness) + **Frame-0 `Lemma 3.1`** over `ℝ` (exact zeroth-order algebraic cancellation + positive first-order orthant margins).
4. **`M4` (Days 4–5, `~1d`):** Zero-mismatch `G1.5-A` unification inside the same 11-slot `State11T` VM (rebuild `G1.5-B/C` directly on `V8` surviving leaf boxes, `12` signed `OP_LOCAL` frames via 10-line reflection, `63` `OP_EMPTY` words, 15-line leaf `D_2` totality) -> Gate 2A sign-off before full emission (`Gate 2B`).
