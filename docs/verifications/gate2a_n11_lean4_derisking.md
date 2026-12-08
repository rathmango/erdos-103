# Gate 2A (`M1`–`M4`) Verification & Independent L3 Audit Report — `n = 11` Lean 4 Formalization

- **Date:** 2026-12-08
- **Branch:** `research/n11-lean4-gate1` (`/Users/mingyu/erdos-103`)
- **Toolchain:** Lean `v4.36.0` (`leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`, `leanchecker`)
- **Host:** macOS ARM64, 18 hardware threads (`hw.ncpu = 18`), 48 GiB RAM
- **Independent L3 Verifier:** Claude Code (`opus`, `xhigh`, 100% isolated from abduction debates), dispatch `ctx_1c236a1f61cd` (follow-up of `ctx_958813a222b1`, task `task_53f7976cd572`)
- **Pre-Registered Gate 2A Charter:** [cycle30_n11_gate15_abduction_debate.md](../debates/cycle30_n11_gate15_abduction_debate.md)

---

## 1. Executive Verdict

| Area | Verdict | Summary |
| :--- | :--- | :--- |
| **Mathematics & Formalization (`M2`–`M4`)** | **PASS (0 gaps)** | `Erdos103.{Plane, IsSeparated', separatedSets, diamImage, minDiam} = N11Gate2.*` holds by `rfl`. Line-by-line audit of `VM`, `VMSoundnessBase`, `VMSoundness`, `CoreData`, `CoreAlgebra`, `Lemma31`, `GridBData`, `GridBBridge`, and `GlobalBridge` found **0 soundness gaps**. `435` Lean-vs-emulator differential & mutant tests had **0 disagreements** and rejected all mutants. All non-Challenge theorems depend strictly on `[propext, Classical.choice, Quot.sound]`, with `0` `sorry`, `0` custom axioms, and `0` `native_decide`/`ofReduceBool`/`ofReduceNat`. |
| **Unified Prefix + Leaf Data & Replay (`M4`)** | **PASS (0 mismatches)** | Independent Python VM emulator replayed **100%** of the `2,758,009`-word unified certificate (`30,860` prefix nodes, `2,463` surviving depth-9 leaves, `3,974` peeled chunks, `W_max = 1,200`, `1,511` `OP_DELEGATE`) with **0 failures** and **0 `stateEq`/`BoxKey` mismatches**. Independent rebuild of `g2a_m4_build_unified.py` was bit-identical. Cell 8 (`158,759` real words) is kernel-checked across all 6 paranoid kernels (`rc = 0`, `"Your solution is okay!"`). |
| **Hygiene & Frozen Release Firewall** | **PASS** | All `49 / 49` files in `N11Gate2/` start with `module`, max `7,796 <= 10,000` lines, max `115 <= 120` chars. Frozen release paths (`paper_n11/`, `proofs/n11_exact/`, `Challenge.lean`, `Solution.lean`, `Erdos103.lean`, `comparator.json`) have **`0` bytes changed** and `0` `.pyc`/`__pycache__` files near `proofs/n11_exact/`. |
| **Wall-Clock Projections** | **PASS (projected)** | Quiet-host `leanchecker-paranoid (j = 1)` projects to `18.5–19.2 min <= 25 min` (`23%` headroom); `lean4lean (j = 1)` `21.9–22.5 min <= 45 min`; `con-ron (j = 4)` `6.8–9.3 min <= 20 min`; `con-leche (j = 4)` `7.8–13.0 min <= 20 min`; `nanoda (j = 4)` `2.9–4.1 min <= 8 min`. |
| **Resource Gates (`.ndjson`, `comparator` RSS, `nanoda j = 4` RSS)** | **FAIL (3 pre-registered criteria; Hard-Kill risk)** | (1) Exported `.ndjson` projects to **`259–269 MiB`** vs `<= 185 MiB` (`D-1`); (2) official `lake comparator --paranoid` Peak RSS hit **`6.21–6.25 GiB`** at Cell 8 vs `<= 5.5 GiB` (`con-ron` running 16 default workers; full-tree projection `6.5–8.1 GiB`, `8.0 GiB` Hard Kill possible, `D-2`); (3) `nanoda (j = 4)` grows linearly at `0.71–2.06 KiB/word` and projects to **`4.7–8.1 GiB`** (central `6.4 GiB > 6.0 GiB` Hard Kill, `D-2`). |

**Gate 2A Overall Status:** **HOLD FOR `Gate 2A.2` REMEDIATION** (do not proceed directly to full Gate 2B emission until `D-1` and `D-2` are remediated and empirically verified at `38.9%–68.1%` scale; see [cycle30_n11_gate2a_abduction_debate.md](../debates/cycle30_n11_gate2a_abduction_debate.md)).

---

## 2. Milestone-by-Milestone Build & 6-Kernel Verification Summary (`M1`–`M4`)

### 2.1 `M1` — Capped-Chunk Real-Mathlib Kill-Switch (`k = 100 -> 250 -> 500`)
- Modules: `N11Gate2/VM.lean` (`992` lines), `M1MathlibHeader.lean` (`36` lines), `M1F00..M1F19.lean` (`500` micro-theorems = `521,125` words, `W_max = 1,200`), `CompM1K{100,250,500}{Challenge,Solution}.lean`.
- Official 14/16-worker `lake comparator --paranoid`: `rc = 0`, `"Your solution is okay!"` on all three points with flat Peak RSS: `3.901 -> 3.886 -> 3.873 GiB`.
- Quiet-host re-run of `M1 K = 500` (`N11Gate2.gate2a_m1_k500`, `92.859 MiB` `.ndjson`, `21,647` decls, host load `3.88 -> 1.95`):
  - `leanchecker-paranoid (j = 1)`: `wall = 217.33s`, `user = 215.76s`, `sys = 1.28s`, `RSS = 316.05 MiB` (`0.31 GiB`).
  - L3 reruns of `nanoda (j = 4)` on byte-identical `M1` exports: `1,246 MiB` (`k = 100`) -> `1,818 / 1,945 MiB` (`k = 500`, vs Lead's `1,497 MiB`).

### 2.2 `M2` — Complete `VM.lean` `ℝ²²`-Soundness
- Modules: `N11Gate2/VMSoundnessBase.lean` (`766` lines), `N11Gate2/VMSoundness.lean` (`1,009` lines), `CompM2{Challenge,Solution}.lean`.
- Proves `vmStep_sound`, `runCode360S_sound`, `verifyChunk360_sound`, `boxCovered_sound`, and `coneOptimal_of_diamCount_min`.
- Initial `CompM2` comparator passed (`rc = 0`, `649.96s`, `3.994 GiB`, `93.951 MiB` `.ndjson`) prior to a 2-line `LocalFramesRefuted` anchor-endpoint tightening; the updated `VMSoundness` was built cleanly (`0` errors, `0` warnings) and verified end-to-end inside `CompM4` (see defect `D-5` regarding stale `CompM2` `.olean`s).

### 2.3 `M3` — `CoreAlgebra` (`minDiam 11 ≤ D11`) + All 6 Frames of Huang Lemma 3.1
- Modules: `N11Gate2/CoreData.lean` (`1,152` lines), `N11Gate2/CoreAlgebra.lean` (`751` lines), `N11Gate2/Lemma31.lean` (`1,209` lines), `CompM3{Challenge,Solution}.lean`.
- `z11` is the unique root `>= 8` of the **quartic** `P11 z = 9z^4 - 90z^3 + 132z^2 - 6z + 19 = 0` (`z11 ≈ 8.222295311686450687`, `D11 = √z11 ≈ 2.867454500369003359`, `L11 = 136932555224861 = ⌊2^50 / z11⌋` with slack `0.41381`). L3 independently verified a closed-form restatement `audit_closed_form` using only `[propext, Classical.choice, Quot.sound]`.
- `Lemma31.localFramesRefuted_of_strict_sStar` discharges all `6` frames (`0..5`) × all `4` Klein-4 reflections (`sx, sy ∈ {0, 1}`).
- Official 6-kernel `lake comparator --paranoid` on `CompM3`: `rc = 0`, `wall = 79.28s`, `Peak RSS = 2.651 GiB`, `.ndjson = 89.736 MiB` (`18,024` decls).
- **Critical L3 Measurement on `e_m3` (`0` VM words):** `leanchecker-paranoid (j = 1) = 1,804.5 MiB`, `nanoda (j = 4) = 2,059.1 MiB`, `con-ron (j = 4 / j = 14) = 2,693.2 / 2,714.1 MiB`, `con-leche (j = 4 / j = 14) = 1,768.3 / 1,773.0 MiB`.

### 2.4 `M4` — Zero-Mismatch Unified Prefix + Leaf Certificate & Global Compactness Bridge
- Modules: `N11Gate2/GridBData.lean` (`455` lines), `N11Gate2/GridBBridge.lean` (`1,210` lines), `N11Gate2/GlobalBridge.lean` (`388` lines), `N11Gate2/M4C8L0..5.lean` (`6` leaf shards), `N11Gate2/M4Cell8.lean` (`4,721` lines), `CompM4{Challenge,Solution}.lean`.
- Unified Python builder (`g2a_m4_build_unified.py`, bit-identically reproduced by L3 in `123.4s`):
  - `30,860` visited prefix nodes (`9,122` `BRANCH`, `9,372` `PROP`, `79` `MIRROR`, `2,463` `LEAF`, `8,879` `COUNT`, `945` `UPPER`).
  - `384,446` prefix words (`166,377` branch + `218,069` prop), concentrated in `5` of `28` top-level cells (`v0 = 0`: `40,480`; `v0 = 2`: `161,756`; `v0 = 4`: `114,050`; `v0 = 6`: `63,738`; `v0 = 8`: `4,422`; remaining `23` cells are single-node prunes).
  - `2,463` surviving leaves (`3,974` raw peeled chunks, `W_max = 1,200`, `1,511` `OP_DELEGATE`, `2,373,563` leaf words; **grand total `2,758,009` unified words**).
  - Repair accounting (`D-3`): `690 / 2,463` leaves (`28%`) received Farkas (`1,525`) or cone (`323`) patches for tightened V8 boxes, of which `5` leaves (`lids 1076, 1634, 2016, 2134, 2434`) needed full local re-solves; **all `3,974` chunks and `30,860` prefix nodes pass independent VM replay with `0` failures and `0` `stateEq`/`BoxKey` mismatches**.
- Kernel-checked Cell `v0 = 8` (`M4C8L0..5.lean` + `M4Cell8.lean` + `CompM4Solution.lean`):
  - `471` prefix nodes (`4,422` prefix words, `87` `verifyPrefix` kernel `rfl`s, `max_w = 583`) + `93` leaves (`206` peeled chunks, `154,337` leaf words) = `158,759` real unified words; L3 cross-checked every literal against the pickle with `0` mismatches.
  - Official 6-kernel `lake comparator --paranoid`: `rc = 0`, `"Your solution is okay!"`, `wall = 378.77s` (L3 reproduced `381s`), `Peak RSS = 6.252 GiB` (L3 reproduced `6.206 GiB`).

---

## 3. L3 Forensic Resource Attribution & Pre-Registered Threshold Audit

### 3.1 Layered `.ndjson` Attribution of `GlobalBridge` (`169.16 MiB`, `27,586` Declarations)

| Cumulative Export Layer | + Decls | + MiB | Cumulative MiB |
| :--- | ---: | ---: | ---: |
| `minDiam` (`M1MathlibHeader`) | 17,329 | 75.504 | 75.50 |
| `+ minDiam_11_le_D11` (`CoreAlgebra`) | 323 | 4.726 | 80.23 |
| `+ localFramesRefuted_of_strict_sStar` (`Lemma31` = `M3`) | 367 | 9.536 | 89.77 |
| `+ boxCovered_sound` (`VMSoundness`) | 309 | 10.042 | 99.81 |
| `+ admissible11_refuted_of_prefixCovered` (`GridBBridge`) | 370 | 10.869 | 110.68 |
| `+ coneOptimal_of_diamCount_min` (`VMSoundness`) | 53 | 1.415 | 112.09 |
| **`+ exists_admissible11_of_minDiam_lt_D11` (`GlobalBridge`)** | **8,834** | **57.290** | **169.38** |
| `+ minDiam_11_eq_D11_of_prefixCovered` | 1 | 0.003 | 169.39 |

- **Root Cause (`+57.29 MiB`):** `Metric.isCompact_of_isClosed_isBounded` on `Fin 11 → Plane` triggers `FiniteDimensional.proper_real` (`8,662` constants) -> `ContinuousLinearEquiv.ofFinrankEq` (`7,333`) -> `CommRing.orzechProperty` / Noetherian ring machinery (`2,929`).
- **Second Significant Term (`GridBBridge`):** `prefixCovered_sound_aux._mutual` alone accounts for **`5.33 MiB`** of `.ndjson`.
- **Standalone Certificate Density:** `Word360` exports at `34.3–37.8 B/word` (`18.06 B/word` decimal-digit floor + `~16–20 B/word` per-literal JSON / curried `Expr.app` wrapping).

### 3.2 Per-Process Comparator Peak & Checker Scaling (`L3` Direct Measurements)
- `lake comparator` (`v4.36.0` `Lake/CLI/Check.lean`) passes `num_threads: 4` to `nanoda`, and **no `--jobs` flag** to `con-ron` (defaults to `min(ncpu, 16) = 16` workers) or `con-leche` (defaults to `ncpu = 18` workers).
- Per-process peak RSS during `CompM4` `lake comparator --paranoid`: `leanchecker-paranoid 1,879 MiB`, `lean4lean 1,543 MiB`, `nanoda (j4) 2,786 MiB`, `con-leche (j18) 4,790 MiB`, **`con-ron (j16) 6,355 MiB` (`6.206 GiB` comparator peak)**, `leanchecker (default) 1,576 MiB`.
- `con-ron` and `con-leche` saturate (`~150–230 MiB/worker` transient on `W_max = 1,200` chunks + `~3.1 MiB/MiB_ndjson`), while `GlobalBridge` adds only `~0.25 GiB` above `e_m3` (`2,714 -> 2,961 MiB`).
- **`nanoda (j = 4)` grows linearly** at `0.71–2.06 KiB/word` across `4` independent slopes (`M1` Lead `0.71`, `M1` L3 `1.39` & `1.70`, Cell-8 VM-only `2.06`), projecting **`4.7–8.1 GiB`** (central `6.4 GiB > 6.0 GiB` Hard Kill) on `2,758,009` words.

### 3.3 Complete Pre-Registered Gate 2A Verdict Table

| Criterion | Pre-Registered Gate 2A Threshold | Measured / Projected | L3 Verdict |
| :--- | :--- | :--- | :--- |
| Spec equivalence, `z11` quartic, soundness, differential tests | `0` gaps, `rfl` eq | `rfl` eq, `435/435` diff tests, `0` gaps | **PASS** |
| Axioms, `sorry`, `native_decide`, hygiene, frozen firewall | Standard axioms, `<= 120` ch, `<= 10k` L, `0` B frozen | Clean, max `115` ch / `7,796` L, `0` B frozen | **PASS** |
| Full unified replay (`2,758,009` words, `0` mismatches) | `100%` exact | `30,860` nodes, `3,974` chunks, `0` mismatches | **PASS** |
| `W_max` per chunk theorem | `<= 1,200` words | `1,200` | **PASS** |
| Full-tree `.lean` size | `<= 60 MiB` | `55.5–59.5 MiB` (central `57.3`) | **PASS (tight)** |
| Full-tree exported `.ndjson` | **`<= 185 MiB`** | **`259–269 MiB`** (`202–213` w/o `ProperSpace` alone) | **FAIL (`D-1`)** |
| `j = 1` RSS (`k = 500 <= 1.5`, full `<= 3.0`, slope `<= 1 MiB/thm`) | `<= 1.5 / 3.0 GiB` (HK `> 4.5`) | `0.31 GiB` (`M1 k=500`) / `~1.9–2.1 GiB` (full) | **PASS** |
| `j = 4` RSS (`k = 500 <= 2.5`, full `<= 3.8`, HK `> 6.0`) | `<= 3.8 GiB` | `con-leche ~2.6` PASS; `con-ron ~3.8–4.0` COND; **`nanoda ~4.7–8.1 GiB`** | **FAIL (`D-2`, HK likely)** |
| Official `lake comparator --paranoid` Peak RSS | **`<= 5.5 GiB`** (HK `> 8.0`) | **`6.21–6.25 GiB`** at Cell 8 (`con-ron j16`); full `6.5–8.1 GiB` | **FAIL (`D-2`, HK possible)** |
| `leanchecker-paranoid (j = 1)` wall-clock | `<= 25 min` (HK `> 35`) | `18.5–19.2 min` (quiet projected) | **PASS (projected)** |
| `lean4lean (j = 1)` wall-clock | `<= 45 min` | `21.9–22.5 min` | **PASS (projected)** |
| `con-leche` / `con-ron (j = 4)` wall-clock | `<= 20 min` | `7.8–13.0` / `6.8–9.3 min` | **PASS (projected)** |
| `nanoda (j = 4)` wall-clock | `<= 8 min` | `2.9–4.1 min` | **PASS (projected)** |
| Parallel `lake build` wall-clock | `<= 10 min` | `8.42 min` (authors' `M1` linear proj; unverified read-only) | **UNVERIFIED (PASS est.)** |

---

## 4. Defect & Risk Register (From L3 Audit)

- **Blocking (Resource, not Soundness):**
  - **`D-1`:** `.ndjson` projects to `259–269 MiB` (`> 185 MiB`). Requires BOTH base trimming (`ProperSpace` + `@PrefixCovered.rec`) AND denser literal packing.
  - **`D-2`:** `comparator` Peak RSS (`6.21–6.25 GiB` via `con-ron j16`) and `nanoda (j = 4)` linear growth (`4.7–8.1 GiB`, `6.0 GiB` Hard Kill risk). Must be remediated and empirically measured on a large real slice (`Cell 6`, `1.073M` words = `38.9%`).
- **Non-Blocking (To Clean Up in Gate 2A.2):**
  - **`D-3`:** Accurate repair count reporting (`690` leaves patched with `1,525` Farkas + `323` cone fixes, of which `5` needed full local re-solves).
  - **`D-4`:** Rename `gate2a_m4_end_to_end` -> `gate2a_m4_bridge_and_cell8` to reflect exact scope.
  - **`D-5`:** Rebuild or mark stale `CompM2Challenge`/`CompM2Solution` `.olean`s as superseded by `CompM4`.
  - **`D-6`:** `P11` is a **quartic** (`9z^4 - 90z^3 + 132z^2 - 6z + 19`), not a cubic; expose a closed-form statement (`audit_closed_form`) free of opaque `Classical.choose` in final `Challenge`/`Solution`.
  - **`D-7`:** Invalid `quiet_host_leanchecker.m1_k500` row (`0.0063s`, `7 MiB`) in `scratch/g2a_m4_results.json` (caused by wrong theorem name; superseded by `g2a_m4_diagnostics.json`: `217.33s`, `316.05 MiB`).
  - **`D-8` / `R-1` / `R-2`:** Shared-host load variance during timing (`1.8–32`), Cell 8 non-representativeness (`6.5%` leaf words, `1.5%` prefix nodes), and `leanexport` silently dropping misspelled declaration names (packaging scripts must verify exported declaration lists).
