# Cycle 30 — Gate 2A (`M1`–`M4`) Post-Audit Two-Stage Zero-Anchoring Abduction Debate

- **Date:** 2026-12-08
- **Branch:** `research/n11-lean4-gate1`
- **Abduction Partner (`L2`, fresh uncontaminated):** `antigravity` (`gemini-4-carbon-high`, kept-open)
  - Stage 1 Dispatch: `ctx_11a84154db38` (`task_1dfed4dfb6d5`)
  - Stage 2 Follow-up Dispatch: `ctx_0b6259a2444b` (`task_e5b6d0242de7`)
- **Independent Verifier (`L3`, 100% isolated from debate):** Claude Code (`opus`, `xhigh`), dispatch `ctx_1c236a1f61cd` (follow-up of `ctx_958813a222b1`) — full report in [gate2a_n11_lean4_derisking.md](../verifications/gate2a_n11_lean4_derisking.md)

---

## 1. Raw Verified Facts Sent to Stage 1 (Zero Anchoring)

In strict compliance with `AGENTS.md` Rule 1, Stage 1 (`ctx_11a84154db38`) received **only**:
1. The pre-registered Gate 2A Go / Hard-Kill criteria from `docs/debates/cycle30_n11_gate15_abduction_debate.md`.
2. Raw empirical measurements from `M1` (`g2a_m1_results.json`), `M2` (`CompM2`), `M3` (`CompM3`), and `M4` (`g2a_m4_unified_meta.json`, `g2a_m4_results.json`, `g2a_m4_diagnostics.json`), including the module-stack `.ndjson` breakdown (`75.504 / 80.225 / 36.023 / 63.580 / 51.981 / 169.161 / 7.323 / 174.883 MiB`), stratified checker RSS/wall-clock tables, quiet-host `CompM1K500` (`217.33s`, `316.05 MiB`), `CompM4` 6-kernel comparator (`rc = 0`, `378.77s`, `6.252 GiB`), `#print axioms`, line hygiene, and frozen-path status.
3. Workspace file paths (`N11Gate2/*.lean`) for read-only inspection.

**Zero** Lead hypotheses, **zero** import/lemma hints, **zero** candidate options, and **zero** recommendations were included in Stage 1.

---

## 2. Carbon High Stage 1 Unanchored Output (`ctx_11a84154db38`)

### 2.1 Independently Identified Anomalies (`A1`–`A6`)
- **`A1` (`GlobalBridge` discontinuity):** Pinpointed `GlobalBridge.lean:5` (`Mathlib.Analysis.Normed.Module.FiniteDimension`, used only at line 189 for `ProperSpace (Fin 11 → Plane)`) as driving the `.ndjson` explosion to `169.161 MiB` (`27,586` decls).
- **`A2` (Prefix-vs-leaf sample skew in Cell 8):** Cell 8 holds `6.50%` of leaf words but only `1.15%` of prefix words (`2.79%` prefix share vs `13.94%` in the full tree). `M4Cell8.lean` emitted `94` peeled theorems averaging `47` words/thm (`~152 B/prefix-word` `.ndjson`, `43.66 B/prefix-word` `.lean`), plus `206` unbatched leaf chunks.
- **`A3` (Top-level cell skew):** `v0 = 2` has `161,756` prefix words (`36.6x` Cell 8); an unsharded `M4Cell2.lean` would hit `~173k` lines (`> 10,000` cap) and serialize `lake build` past `10 min`.
- **`A4` (`leanchecker-paranoid` headroom & load sensitivity):** Quiet-host projection `19.1–22.7 min <= 25 min`, sensitive to host load (`1.64x` inflation at load 32).
- **`A5` (`Challenge` TCB leakage & frozen-path monolith cliff):** `CompM4Challenge` imported `N11Gate2.GlobalBridge`; final `Challenge` must import only Mathlib. Merging `n = 11` into the 56-file `Erdos103.lean` monolith would re-import `> 160–250 MiB` of Mathlib `.ndjson`.
- **`A6` (`CompM2` wall-clock outlier):** Explained by `CompM1K250` right-nested `And` projections and host load.

### 2.2 Stage 1 Competing Explanatory Hypotheses (`EH1`–`EH5`) & Strategic Directions (`SD1`–`SD6`)
- **`EH1`:** Single-import `FiniteDimension` closure accounts for `+88.94 MiB` `.ndjson` and `> 90%` of the `+1.3–2.2 GiB` RSS jump.
- **`EH2`:** Internal `N11Gate2` kernel `rfl`/`decide` WHNF reduction causes the `5.93x` `leanchecker` RSS jump (`316 -> 1,874 MiB`).
- **`EH3`:** Multi-thread `.ndjson` AST buffering + worst-case `1,200`-word chunk collisions drive full-tree `j = 4` / `j = 14` RSS.
- **`EH4`:** Uncompacted prefix granularity (`47` words/peel) causes `+20–25 MiB` unmodeled `.ndjson` overflow even after trimming `GlobalBridge`.
- **`EH5`:** macOS vs Linux allocator discrepancy and monolithic `Erdos103` packaging incompatibility.
- **`SD1`–`SD6`:** (`SD1`) `GlobalBridge` trim only + direct emit; (`SD2`) dual-lever compaction (`GlobalBridge` + compact sharded prefix + `Batch360` + clean `Challenge`); (`SD3`) `W_max` reduction (`1,200 -> 800`); (`SD4`) standalone `Erdos103N11` packaging + fast Tier-2 `h 11 = ⊤`; (`SD5`) threshold governance waiver; (`SD6`) strict Gate 2A NO-GO -> Option C clean stop.

---

## 3. Stage 2 Cross-Challenge & L3 Empirical Calibration (`ctx_0b6259a2444b`)

After receiving both Stage 1 and L3 Opus `xhigh`'s independent experimental audit (`ctx_1c236a1f61cd`), the Lead Researcher injected L3's verified measurements and four cross-challenges (`C1`–`C4`):

### 3.1 How L3's Direct Experiments Updated Stage 1
1. **`EH1` Half-Confirmed on `.ndjson` Entry Point, Refuted on Post-Trim Base & RSS:**
   - L3's cumulative layered export proved `FiniteDimensional.proper_real` adds **`+57.29 MiB` (`+8,834` decls)**, NOT `+88.94 MiB`, because `Lemma31 + VMSoundness + GridBBridge + coneOptimal` add `+31.86 MiB` above `CoreAlgebra` (`80.23 MiB`), yielding a **`~112.1 MiB` post-`ProperSpace` base** (not `82–85 MiB`). Therefore **`SD1` is FALSIFIED** (`202–213 MiB > 185 MiB`).
   - L3 proved `e_m3` (`0` VM words!) **already** hits `leanchecker = 1,804.5 MiB`, `nanoda (j = 4) = 2,059 MiB`, and `con-ron (j = 14) = 2,714 MiB` (`e_gb` adds only `+0.07 GiB` to `leanchecker` and `+0.25 GiB` to `con-ron`). And `lake comparator` does not pass `--jobs` to `con-ron`/`con-leche`, spawning **`16` `con-ron` workers (`6,355 MiB = 6.206 GiB`)** on the 18-thread host.
2. **`EH2` Vindicated in Mechanism & Relocalized to `M3` (`CoreData.lean`):**
   - `CoreData.checkLemma31Dir` runs `6 × 32 × 16 × 17 = 52,224` steps of **polymorphic `Int` typeclass arithmetic inside lazy `List.foldl` accumulators** (and `all_frame_coords_ok` runs `60` `List Int` polynomial checks), flooding kernel WHNF/DAG caches with millions of intermediate `Int` nodes.
   - **Critical Multi-Thread Trap Caught in Stage 2 (`C1`):** Merely splitting `all_frame_weights_ok` into 6 `Int` theorems helps `j = 1` but fails in `con-ron (j = 16)` (6 concurrent threads) and `nanoda (j = 4)` (global non-evicting DAG arena). The clean fix is **strict Core-10 `Nat` recursion** (`(posSum, negSum) : Nat × Nat`, zero `Int`, zero `List.foldl`) **plus** 6 per-frame `rfl` lemmas.
3. **First-Principles `.ndjson` Byte Proof (`C2`) — Falsifying `Word420 + blk32`:**
   - Exact breakdown of `M1`'s `34.925 B/word`: `18.06 B/w` (decimal-digit floor) + `5.80 B/w` (JSON wrapper) + `8.50 B/w` (curried `Expr.app`) + `1.06 B/w` (`.node4`) + `1.51 B/w` (`BoxKey` + theorem header) = **`34.93 B/word`** (matches measured `34.925` to `0.02%`).
   - Because `14.30 B/w` is per-`nat_lit` framing (`86 B / 6 words`), `Word420 + blk32` (`7` words/lit) only drops to `~32.0 B/w` -> **`~198.8 MiB > 185 MiB` (STILL FAILS!)**.
   - **Clean Cure (`<= 120` chars/line, `0` extra axioms):** Combine (a) `GlobalBridge` coordinate compactness (`-57.3 MiB`), (b) replacing `mutual theorem prefixCovered_sound_aux` (`5.33 MiB`) with direct `@PrefixCovered.rec` (`-4.5 MiB` -> `~107.3 MiB` base), and (c) a 10-line pure-syntax `hex_pack!` multi-line `nat_lit` macro (`Word2880` = `48` words/lit, binary-tree unpacked, `< 0.001%` CPU cost, `0` axioms, macros erased before kernel/export -> **`21.1 B/word`**) + compact inline-0-word prefix + `Batch` leaf batching -> **`164.8–169.5 MiB <= 185 MiB`** (`15–20 MiB` margin!) and **`.lean <= 46 MiB <= 60 MiB`**!
4. **Two-Law Multi-Thread RSS Model (`C3`):**
   - `con-ron (j = 16)` saturates: `C1` (`-1.5 to -1.9 GiB`) + `C2` (`-0.2 GiB`) + lowering `W_max` `1,200 -> 700` (`-1.2 GiB` transient across 16 workers, `+1.8 MiB` `.ndjson`) predicts full-tree `con-ron (j = 16) ≈ 3.1–3.8 GiB <= 5.5 GiB`.
   - `nanoda (j = 4)` grows linearly (`0.71–2.06 KiB/word` via global hash-consed `Expr` arena retention): `W_max` alone does NOT stop it, so `C1` (`-0.9 to -1.1 GiB` base) + `Word2880` (`-1.0M` AST nodes) + optional 25-line `cur`-only `OP_A3` block fast-path (`-25–30%` `VMState` `Expr` allocations if Cell-8 slope `> 0.95 KiB/word`) MUST be measured directly at high scale (**Cell 6 = `38.9%`** and **Cell 6 + Cell 4 = `68.1%`**) rather than extrapolated from Cell 8 (`5.8%`).

---

## 4. Converged Decision (`Path G2A-Remediate` = `Gate 2A.2`)

Both Lead Researcher and Carbon High converged unanimously that **`Path G2A-Remediate` (`Gate 2A.2`, time-boxed to ~2.5–3 hours)** strictly dominates both immediate threshold waiver (`G2A-Amend`, which risks hitting `nanoda > 6.0 GiB` or `comparator > 8.0 GiB` Hard Kills) and premature Option C stop (which forfeits an already `100%`-proved continuous formalization before testing clean surgical fixes):

1. **Step 1 (`~25 min` — `C1` `e_m3` RSS Attribution & Strict-`Nat` Refactor):** Isolate `CoreData` vs `CoreAlgebra` vs `Lemma31` in 90s; rewrite `Int`/`List.foldl` checkers to strict Core-10 `Nat` recursion + 6 per-frame `rfl`s. *Pass gate:* `e_m3` `leanchecker <= 500 MiB`, `nanoda (j=4) <= 1,250 MiB`, `con-ron (j=14) <= 1,450 MiB`.
2. **Step 2 (`~35 min` — `C2` Base `.ndjson` Trim & L3 Cleanup `D-3..D-7`, `R-2`):** Coordinate compactness on `Fin 11 → ℝ × ℝ` in `GlobalBridge.lean` (`-57.3 MiB`) + `@PrefixCovered.rec` in `GridBBridge.lean` (`-4.5 MiB`) + decoupled closed-form quartic `Challenge` + cleanup of `D-3..D-7` and `R-2`. *Pass gate:* base bridge `.ndjson <= 110 MiB` (`107–109 MiB`).
3. **Step 3 (`~45 min` — `hex_pack!` `Word2880` + `W_max = 700` + Compact Sharded Prefix & `Batch` on Cell 8):** Verify Cell 8 across all 6 kernels (with optional 25-line `cur`-only `OP_A3` fast-path if `nanoda` marginal slope `> 0.95 KiB/word`). *Pass gate:* marginal `.ndjson <= 23.5 B/word` (projected full `<= 174 MiB <= 185 MiB`, `.lean <= 46 MiB`), quiet-host `leanchecker <= 0.43 ms/word`.
4. **Step 4 (`~45 min` — Decisive High-Scale Empirical Gate at `38.9%` [`Cell 6`] and `68.1%` [`Cell 6 + Cell 4`]):** Direct measurement of `.ndjson`, `lake comparator --paranoid` (`con-ron j=16`), `nanoda (j=4)`, `con-ron (j=4)`, and quiet-host `leanchecker-paranoid (j=1)`, followed by a pre-committed 3-branch decision:
   - **Branch 1 (`CLEAN GO -> Gate 2B Full Emission`):** All original pre-registered thresholds satisfied on `68.1% -> 100%` empirical curve.
   - **Branch 2 (`BOUNDED USER GOVERNANCE CHOICE`):** `.ndjson <= 185 MiB`, wall-clocks PASS, zero Hard Kills approached, but `nanoda (j=4) ∈ (3.8, 5.2] GiB` or `con-ron (j=16) ∈ (5.5, 6.4] GiB` with `con-ron (j=14) <= 5.5 GiB` -> present exact `68.1%`-verified numbers to user to choose between tightly bounded clarification vs Option C.
   - **Branch 3 (`AUTOMATIC HARD KILL -> Option C`):** Any `68.1% -> 100%` projection breaches a Hard Kill (`nanoda > 6.0 GiB`, `comparator > 8.0 GiB`, `leanchecker > 35 min`) -> halt emission immediately and archive the `sorry`-free conditional master theorem + closed-form quartic upper bound + external `2.758M`-word certificate.
