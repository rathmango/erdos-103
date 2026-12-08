# Gate 2A.2 Verification & Independent L3 Audit — `N11Gate2` Remediation, Scaling, and Soundness

- **Date:** 2026-12-08
- **Branch:** `research/n11-lean4-gate1` (baseline `HEAD = 2fc41e6`)
- **Independent L3 Verifier:** `claude` / `opus` (`effort=xhigh`, Dispatch `ctx_3cd7b2ab3442`, follow-up of `ctx_1c236a1f61cd` on `run_6b3f303c5db9`, 100% isolated from abduction debates)
- **Overall L3 Verdict:** **`CONDITIONAL GO`** (all three prior Gate 2A FAILs `D-1`, `D-2a`, `D-2b` remediated on projection; 100% PASS on soundness, certificate bit-exactness, hygiene, firewall, sizes, and RSS; `T1` `leanchecker-paranoid (j=1) <= 25.0 min` recorded honestly as **`CONDITIONAL — AT RISK`** due to loaded heterogeneous Apple M5 Pro core-class variance; `R8` `nanoda (j=4) <= 3.80 GiB` PASS with narrow margin on loaded replicate)
- **Frozen Release Firewall:** `0` files / `0` bytes modified across `paper_n11/`, `proofs/n11_exact/`, `Challenge.lean`, `Solution.lean`, `Erdos103.lean`, and `comparator.json`.

---

## 1. Engineering Remediations Executed (Gate 2A.2 Steps 1–4)

1. **Step 1 — `e_m3` / `Lemma31` RSS Remediation (`N11Gate2/CoreData.lean`, `N11Gate2/Lemma31.lean`):**
   - Replaced equation-compiled `List` recursion (`List.brecOn` `.below` blowup) with direct `@List.rec` kernel-reduction helpers (`noncomputable`), `l31ColSumAbs`, `frameEdgesBLit`/`frameMovingLit`, and 96 two-direction micro-theorems (`fw0_0..fw5_30`) assembled via `checkFrame32_of_16` (zero `omega`).
   - Result on `CoreData_weights`: `leanchecker(j1)` `1,713 -> 28.2 MiB` (**60.8x**), `lean4lean(j1)` `1,544 -> 32.9 MiB`, `nanoda(j4)` `1,939 -> 78.0 MiB` (**24.9x**), `con-ron(j4)` `2,425 -> 144.4 MiB`, `con-ron(j14)` `2,429 -> 418.9 MiB`.
   - Result on `M3_combined`: `lc(j1)` `1,805 -> 337.7 MiB`, `l4l(j1)` `1,544 -> 286.8 MiB`, `nan(j4)` `2,059 -> 483.9 MiB`, `ron(j4)` `2,693 -> 705.6 MiB`, `ron(j14)` `2,714 -> 864.0 MiB`.

2. **Step 2 — Base `.ndjson` Shrink & Closed-Form Quartic (`N11Gate2/GlobalBridge.lean`, `GridBBridge.lean`, `VMSoundnessBase.lean`, `Lemma31.lean`):**
   - Removed `Mathlib.Analysis.Normed.Module.FiniteDimension` and `ProperSpace (Fin 11 → Plane)` in favor of direct coordinate compactness `isCompact_univ_pi` on `Fin 11 → ℝ × ℝ`.
   - Replaced `mutual` `prefixCovered_sound_aux` (`5.33 MiB` `._mutual`) with direct `@PrefixCovered.rec`.
   - Added closed-form quartic statements `minDiam_11_le_closed_form` and `minDiam_11_closed_form_of_prefixCovered` (`D-6`, free of opaque `z11`/`D11`).
   - Factored three heavy real-algebra proof terms (`evalCoefPair_add` / `evalCoef11_addAt`, `distSq_frameIdeal_alg` / `distSq_frameIdeal`, `single_edge_ineq_scalar` / `single_edge_ineq`).
   - Result on `BASE` (`GlobalBridge.minDiam_11_closed_form_of_prefixCovered`, `clean=True`): `.ndjson` dropped **`169.39 -> 113.80 -> 110.503 MiB`** (`115,870,459` bytes, `18,726` decls; `con-ron(j16)` `2,961 -> 1,102 MiB`).

3. **Step 3 — `hex_pack!` `Word2880` + `@Code360.rec` + `W_max = 700` (`N11Gate2/VM.lean`, `VMSoundness.lean`, `GridBData.lean`):**
   - Added pure-syntax `hex_pack!` macro (erased to decimal `nat_lit` prior to kernel/export; zero axioms), `SHIFT_360/720/1440`, `runWord720/1440/2880`, `Code360.{big1,big4,big8}`, and `@Code360.rec`/`@Batch360.rec` evaluators + soundness proofs.
   - Re-peeled the full unified certificate tree at `W_max = 700`: **`2,759,420`** unified 60-bit words = **`2,374,974`** leaf (`2,463` leaves, `5,385` chunks, `3,872` leaf micro-thms, `2,922` `OP_DELEGATE`, `0` mismatches) + **`384,446`** prefix (`30,860` nodes).
   - Added 28-bit packed prefix state `unpackPState` (`SHIFT_28/56/112`, `FIVE_U = 167,772,160 < 2^28`), `PrefixCovered.branchEq`, `prunedCountB`, and `prunedUpperB`, and raised `PREFIX_SPLIT_W` from `800` to `1,150` (strictly `<= 1,200`).
   - Empirically tested and rejected flat `WordStream` (`@Nat.rec`) after observing it saved only `-0.34 MiB` while adding `+217–248s` on `leanchecker-paranoid (j=1)` and `+120–440 MiB` on `nanoda (j=4)`; removed all 327 lines of dead `WordStream` code, retaining `PrefixCert + Code360/Word2880 + unpackPState + branchEq + compact BASE` as Variant 4 (`FINAL`).

4. **Step 4 — Empirical Slice Scaling (`0%`, `5.76%`, `38.91%`, `68.14%`):**
   - Emitted & verified `C8` (`5.76%`, `158,859` words), `C6` (`38.91%`, `1,073,630` words), and `C64` (`68.14%`, `1,880,244` words, `128` cell files, `35.003 MiB` `.lean`, `155.709 MiB` `.ndjson`).
   - Verified official 6-kernel `lake comparator --paranoid` (`rc = 0`, `"Your solution is okay!"`) on both `C8` FINAL (`2.686 GiB`, `454.8s`) and `C64` WS1 (`2.915 GiB`, `3,941.0s`).

---

## 2. Independent L3 Opus `xhigh` Criterion-by-Criterion Audit Table (Unmodified Gate 2A Thresholds)

All numbers below were independently reproduced by `L3` (`ctx_3cd7b2ab3442`) from primary Lean files, `g2a2_unified_w700_cache.pkl`, fresh `leanexport` runs, `-Dprofiler=true` kernel timings, and fresh checker replicates on `/Users/mingyu/erdos-103`.

| ID | Pre-Registered Criterion (Limit; Hard Kill) | L3 Independent Measurement / Projection (`100% = 2,759,420` words) | L3 Verdict |
| :--- | :--- | :--- | :--- |
| `S1` | Soundness: `0` `sorry`, `{propext, Quot.sound, Classical.choice}` only, `0` forbidden tokens | Axioms strictly `{propext, Quot.sound, Classical.choice}` on `BASE`, `C8`, `C6`, `C64`, and all new lemmas; `0` forbidden tokens (`native_decide`/`ofReduce*`/`unsafe`/`axiom`/`opaque`/`set_option`) across all `192` files | **PASS** |
| `S2` | Challenge `≡` Solution statements & frozen spec alignment | `G2Slice{C8,C6,C64}` & `CompM2/3/4` textually identical modulo imports/proofs; `Erdos103.minDiam = N11Gate2.minDiam` verified by **`rfl`** | **PASS** |
| `S3` | End-to-end bridge & root composition | All bridge lemmas re-verified; L3 kernel-checked `audit_root_compose : h0 → h2 → Erdos103.minDiam 11 = √z11` combining `C4`, `C6`, `C8` + `23` kernel-checked prunes with standard axioms only | **PASS** |
| `D1` | Certificate integrity (`W_max = 700`) | Full Lean-faithful replay: `5,385/5,385` chunks, `30,860` prefix nodes, `2,463` leaves, `2,759,420 = 2,374,974L + 384,446P`, `0` mismatches; full `.lean` text decode of `4,150` leaf chunks + `804` prefix theorems = `0` mismatches | **PASS** |
| `D2` | `pack_pstate_28` ↔ `unpackPState` | `SHIFT_28/56/112` & `FIVE_U < 2^28` kernel-checked by `decide`; `30,079` full-tree round-trips & all `968` emitted literals exact | **PASS** |
| `R1` | `W_max <= 1,200` words per kernel `rfl` | Leaf `<= 700`, batch `<= 680`, prefix `verifyPrefix <= 1,145`, `branchEq <= 59 (×2)` | **PASS** |
| `R2` | `.lean` line length `<= 120` chars | Max `116` chars (`0` violations across `192` files) | **PASS** |
| `R3` | `.lean` file length `<= 10,000` lines | Max `9,400` lines (`G2C4L21.lean`, `0` violations) | **PASS** |
| `R4` | Line 1 == `module` | `192 / 192` | **PASS** |
| `R5` | Full `.lean <= 60.0 MiB` | **`52.59–53.33 MiB`** (cert + core library); `65.4–66.1 MiB` if `12.76 MiB` legacy Gate-2A shards remain (must exclude legacy `C-2`) | **PASS (exclude legacy)** |
| `R6` | Full `.ndjson <= 185.0 MiB` | Fresh `C64` export byte-identical (`163,273,099 B = 155.709 MiB`); exact per-cell attribution: **`178.34 MiB`** central / **`183.67 MiB`** pessimistic (`+1.3` to `+6.7 MiB` margin) | **PASS** |
| `R7` | `j = 1` RSS `<= 3.0 GiB` (`> 4.5 GiB` or `> 1.0 MiB/thm`) | `leanchecker` `C64`: `376–386 MiB` (`0.37 GiB`); full `~0.40 GiB`; marginal slope `0.002 MiB/decl` (`0.012 MiB/decl` overall) | **PASS** |
| `R8` | `j = 4` RSS `<= 3.8 GiB` (`> 6.0 GiB`) | `nanoda(j4)` `C64`: `1.49–1.93 GiB` (authors), **`2.44 GiB` (`2,498 MiB`, L3 loaded replicate)** -> full **`1.96–2.83 GiB`** (authors) / **`2.98–3.58 GiB`** (L3 replicate; `3.34 GiB` authors' formula); `con-ron`/`con-leche (j4) <= 1.21 GiB` | **PASS (narrow; `R-NAN`)** |
| `R9` | Official `lake comparator --paranoid` Peak RSS `<= 5.5 GiB` (`> 8.0 GiB`) | Measured 6-kernel `comparator`: `2.686 GiB` (`C8` final), **`2.915 GiB`** (`C64` WS1); L3 `con-ron(j16)` replicate `2.74 GiB` (`C64`) -> full **`3.1–3.7 GiB`** (`<= 4.28 GiB` worst) | **PASS** |
| `T1` | `leanchecker-paranoid (j=1) <= 25.0 min` (`> 35.0 min`) | `-Dprofiler=true` measured **`prefix/leaf = 1.14`** (max `1.41`, `<= +1.2 min` effect). However, on byte-identical `C64` `.ndjson`: authors `815.5s` wall / `798.2s` CPU (`19.9–21.1 min` full) vs. L3 loaded replicate (`load 25→18`, M5 Pro `6 Super + 12 Performance` cores) **`1,294.1s` wall / `1,115.8s` CPU (`31.6–33.6 min` wall / `27.2–28.9 min` CPU)**. Across `9` slice calibrations: `4` `<= 25 min`, `5` `> 25 min`, median `25.1–26.7 min`, **`0/9 > 35.0 min`** | **CONDITIONAL (at risk; `R-LC`)** |
| `T2` | `lean4lean (j=1) <= 45.0 min` | `926.9s` (`C64` WS1) -> `22.6 min` (`30.8 min` worst `C8` rate) | **PASS** |
| `T3` | `con-leche` / `con-ron (j=4) <= 20.0 min` | `11.8–14.0 min` / `12.7–13.0 min` | **PASS** |
| `T4` | `nanoda (j=4) <= 8.0 min` | Authors `3.2–4.8 min`; L3 oversubscribed replicate (`2.2` eff. cores) `8.4 min` wall / `4.7 min` CPU/4 basis | **PASS (host-sensitive)** |
| `T5` | Parallel `lake build <= 10.0 min` | Authors cold `C64` `202.2s` (`3.37 min`, `load 18→56`) -> `~5.0 min` projected | **PASS (projected)** |
| `F1` | Frozen release firewall | `0` files / `0` bytes changed in `paper_n11/`, `proofs/n11_exact/`, `Challenge.lean`, `Solution.lean`, `Erdos103.lean`, `comparator.json` | **PASS** |
| `F2` | `R-2` target-presence export guard | Confirmed `leanexport` still exits `rc = 0` on missing target (`173 B` file); `verify_export_has_decls` mandatory everywhere | **PASS** |
| `F3` | Repo hygiene (`__pycache__`, stray `.ndjson`, `set_option`) | Clean (`0` stray files/artifacts) | **PASS** |
| `C1` | Full-tree coverage (`Cells 0, 2`) | `720,317` words (`26.1%` total, `52.6%` prefix) not yet emitted (by design of Gate 2A.2) | **OPEN (Gate 2B)** |

---

## 3. L3 Open Risks, Nits, and Mandatory Gate 2B Conditions
1. **`R-LC` (`T1` — Major Operational Risk):** Do **not** record `T1` as `PASS` on the single `815.5s` run. Require a pre-declared quiet-host `100%` acceptance test (`load < 2.0`, zero concurrent builds, `taskpolicy`/Super-core QoS, `N = 3` repeats reporting median and max, `max <= 25.0 min`), with zero-regeneration `VM.lean` optimization triggered if quiet-host `100%` exceeds `23.0 min`.
2. **`R-NAN` (`R8` — Narrow Margin on Loaded Host):** Repeat `nanoda (j=4)` `>= 3` times on the `100%` `.ndjson` and require `max <= 3.80 GiB`.
3. **`C-2` / `H-1` (Packaging & `.lake` Hygiene):** Exclude legacy Gate-2A modules (`M1F*`, `M4C8*`, `CompM*`, `G2Slice*`, `12.76 MiB`) and exploratory `N11Gate1`/`N11Gate15` from the Gate 2B release tree so `.lean` stays `<= 60.0 MiB`.
4. **`N-1`, `N-2`, `N-3` (Tooling Nits):** Add `Lean.Macro.throwError` for non-hex chars in `hex_pack!`; report `verifyPrefix` + `branchEq` kernel `rfl` counts separately in emitter metadata; document `nanoda` standalone `"Unable to print axioms"` pretty-printer stdout message (non-error; axiom enforcement comes from `permitted_axioms` + `#print axioms`).
