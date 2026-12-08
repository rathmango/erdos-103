# Cycle 30 — Gate 2A.2 Two-Stage Zero-Anchoring Abduction Debate (`N11Gate2` Remediation Verdict & Gate 2B Architecture)

- **Date:** 2026-12-08
- **Branch:** `research/n11-lean4-gate1`
- **Protocol:** `AGENTS.md` Rule 1 (Strict Two-Stage Zero-Anchoring Abduction) & Rule 2 (Independent `L3` Opus `xhigh` Audit Isolation)
- **Abduction Debate Partner (`L2`, fresh uncontaminated):** `antigravity` / `gemini-4-carbon` (`effort=high`, Stage 1 Dispatch `ctx_4f66533bcb4b`, Stage 2 Follow-up `ctx_43bba4475c2f` on `run_6b3f303c5db9`)
- **Independent Verifier (`L3`, 100% isolated from debate):** `claude` / `opus` (`effort=xhigh`, Dispatch `ctx_3cd7b2ab3442`, follow-up of `ctx_1c236a1f61cd`)
- **Converged Decision:** **`CONDITIONAL GO → Gate 2B`** (full `100%` `Erdos103.minDiam 11 = √z` emission + gated `sqSum` proof of `Erdos103.h 11 = ⊤`, under a strict quiet-host `N = 3` acceptance test for `T1` and `R-NAN`; Option C rejected prematurely, retained strictly as fallback if quiet-host `100%` breaches an unmodified threshold).

---

## 1. Raw Facts Provided in Stage 1 (Zero Anchoring)
In Stage 1 (`ctx_4f66533bcb4b`), **ONLY** raw verified facts were supplied (zero Lead hypotheses, zero "Gate 2B vs Option C" candidate seeding, zero verdict framing):
1. Unmodified pre-registered Gate 2A thresholds (`W_max <= 1,200`, `<= 120` cols, `<= 10,000` lines/file, `module` line 1, `.lean <= 60.0 MiB`, `.ndjson <= 185.0 MiB`, `j=1 RSS <= 3.0 GiB`, `j=4 RSS <= 3.8 GiB`, `comparator RSS <= 5.5 GiB`, `leanchecker(j1) <= 25.0 min`, `lean4lean <= 45.0 min`, `con-leche/ron(j4) <= 20.0 min`, `nanoda(j4) <= 8.0 min`, `lake build <= 10.0 min`, standard 3 axioms only, 0 bytes changed in frozen release paths).
2. Full `W_max = 700` tree partition (`2,759,420` unified words = `2,374,974L + 384,446P`, per-cell breakdown across `Cells 0, 2, 4, 6, 8`, noting unemitted `Cells 0 + 2` hold `26.10%` of words and `52.60%` of prefix words).
3. Complete empirical logs across all 4 architecture variants (`Pre-WS`, `WS1`, `WS2`, `FINAL`) including host load, `.ndjson`/`.lean` sizes, `C8`/`C6`/`C64` standalone checker measurements, official `lake comparator --paranoid` runs (`C8` FINAL `2.686 GiB`, `C64` WS1 `2.915 GiB`), hygiene scan across `192` files, and the scope relationship between `N11Gate2.minDiam` and frozen `Challenge.lean`'s `Erdos103.h`.

---

## 2. Carbon High Unanchored Stage 1 Output (`ctx_4f66533bcb4b`)
Independently — and after performing its own read-only audit of `g2a2_unified_w700_cache.pkl` and `N11Gate2/` — Carbon High originated nine distinct hypotheses (`H1–H9`) and four candidate paths (`Paths A–D`):
- **`H1` (`0% → >0%` Verifier Closure Step Jump):** Identified an exact `+60` decl / `+0.630 MiB` step jump when exporting any `> 0%` slice, explaining why 4-point OLS tilted `b_pref` down by `-16.5%`.
- **`H2` (Intra-Prefix Zero-Word AST Node Inflation):** Discovered from `g2a2_unified_w700_cache.pkl` that unemitted `Cell 0 + Cell 2` holds **`17,945` prefix AST nodes (`58.15%` of all `30,860`)** and **`6,005` zero-word `COUNT` nodes (`67.63%`)**, tightening the `.ndjson` upper-envelope projection from `178.43 MiB` to **`179.97 MiB <= 185.0 MiB` (`+5.03 MiB` margin)**.
- **`H3` (Prefix WHNF Cost Asymmetry):** Hypothesized `verifyPrefixChildren` (`Nat.pow 2 b`, `pref ++ [v]`) could inflate `leanchecker` time if `r = c_P / c_L > 6` *(subsequently falsified as primary driver by L3 `-Dprofiler=true` measuring `r = 1.14`)*.
- **`H4` (Apple Silicon Core-Class / Load Confounding):** Identified `0.425–0.427 ms/w` (low load) vs `0.669–0.757 ms/w` (`+57% to +77%` under `load 12–27`) as the dominant operational risk for `T1 <= 25.0 min`.
- **`H5` (Unexercised `Cell 2` `OP_LOCAL` Frames & Depth-0 Stitch):** Found that `fIdx ∈ {0, 2, 3}` and `(sx, sy) = (0, 0)` occur *exclusively* in unemitted `Cell 2` (`9` of `19` `OP_LOCAL` instructions total), and specified the depth-0 28-branch stitch (`H5-B` subsequently kernel-checked by L3's `audit_root_compose`).
- **`H6` (Legacy Dead-Shard Directory Accumulation):** Dry-ran `emit_cell` across all 5 active cells (`227` files = `52.363 MiB`, + `0.420 MiB` core = **`52.783 MiB <= 60.0 MiB`**), exposing that leaving `12.767 MiB` of legacy `M1F*`/`M4C8*` files in `N11Gate2/` would inflate the directory to `65.55 MiB > 60.0 MiB`.
- **`H7` (`comparator` Harness Timeout & Arena RSS):** Flagged `g2a2_bench_slice.py`'s `5,400s` (`90 min`) timeout as too tight for `100%` `lake comparator --paranoid` (`~78–87 min` quiet, `> 93 min` loaded), recommending `10,800s`.
- **`H8` (`Erdos103.h 11 = ⊤` vs. `185.0 MiB` `.ndjson` Cap):** Distinguished `Erdos103.h 11 = ⊤` (achievable in `~90–250` lines without refactoring `Lemma31`, but pulling `IsometryEquiv`/`ENat.iSup` into `leanexport` and therefore requiring a 2-minute `BASE` `.ndjson` probe) from DCG Theorem 1.2 (which requires dualizing `Lemma31` at equality `sStar = U2 / z11` and should be explicitly deferred).
- **`H9` (Baseline Clean-Convergence Null Hypothesis):** Variant 4 already satisfies all invariants once dead shards are cleaned and benchmarks run on a quiet host.

---

## 3. Stage 2 Cross-Challenge & Converged Synthesis (`ctx_43bba4475c2f`)
After receiving `L3` Opus `xhigh`'s independent audit (`CONDITIONAL GO`, `docs/verifications/gate2a2_n11_lean4_remediation.md`), the Lead Researcher cross-challenged Carbon High on four concrete design questions. Carbon High resolved L3's Cell-8 vs. Cell-4 `+20%` leaf cost observation quantitatively (Cell 8 has **`16.14%` `OP_FARKAS_TERM`** vs Cell 4's `8.87%`, whereas unemitted **`Cell 0 + Cell 2` has a *lower* `9.19%` Farkas share** than `C64`'s `10.10%`, offsetting the `1.14x` prefix factor), and both sides converged unanimously on the following four decisions:

1. **Gate 2A.2 Closing Verdict — `CONDITIONAL GO → Gate 2B`:**
   - All three Gate 2A FAILs (`D-1`, `D-2a`, `D-2b`) are remediated on projection; `0` Hard Kills are breached under any calibration; soundness, data integrity, and firewall pass `100%`.
   - Record `T1` (`leanchecker-paranoid j=1 <= 25.0 min`) and `R-NAN` (`nanoda j=4 <= 3.80 GiB`) honestly as **`CONDITIONAL`** (not `PASS`). Gate 2B's binding acceptance test is a pre-declared **quiet-host (`load < 2.0`, zero concurrent `lean`/checker builds, Super-core user-interactive QoS) `N = 3` repeat test on the actual `100%` `.ndjson`** requiring `max <= 25.0 min` (`T1`) and `max <= 3.80 GiB` (`R-NAN`). Option C remains the fallback only if quiet-host `100%` breaches an unmodified threshold even after triggered contingency optimizations.
2. **`T1` Execution Sequencing (Measure `100%` First; Trigger Zero-Regeneration `VM.lean` Speedup Only if Quiet `100%` `> 23.0 min`):**
   - Emit `Cell 0` (`16` files) + `Cell 2` (`74` files) + depth-0 root stitcher incrementally (`~2–3 min` build with warm leaf `.olean`s) to immediately falsify `H5-A` (`Cell 2` `OP_LOCAL` frames `{0,2,3}`), measure the exact-to-the-byte `100%` `.ndjson`, and run the quiet-host `100%` `leanchecker` probe.
   - Trigger 4 ISA-preserving `VM.lean` optimizations (`fCnt : Nat → fOpen : Bool`; unbox `Option` in `execA3`/`execFarkasTerm`; zero-skip `CoefPair` updates in `OP_FARKAS_TERM`; drop redundant internal `== 0` GMP checks & fuse `State11T.modify` — `0` of `5,385` chunks regenerated) **iff** quiet-host `100%` `leanchecker` exceeds `23.0 min`.
3. **Integrating `Erdos103.h 11 = ⊤` Alongside `Erdos103.minDiam 11 = √z` (`sqSum` Rattler-Segment Proof + Gated Design 1 / Design 2):**
   - Switch to canonical `Erdos103.Defs` (`Erdos103.minDiam = N11Gate2.minDiam` already verified by `rfl`).
   - Prove `Erdos103.minDiam 11 = D11 → Erdos103.h 11 = ⊤` via an ultra-compact `~90–120`-line `sqSum` invariant on the vertical rattler segment `x = 451103/10^6, y ∈ [950717/10^6, 995717/10^6]` (`min_distSq >= 1.107357 > 1`, `max_distSq <= 8.065954 < zLoR`, `∑(y₁ + y₂ - 2 y_i) >= 14.59 > 0`; zero graph automorphism or `Cardinal`/`Set.Infinite` imports).
   - Run a 2-minute `BASE_h11` `.ndjson` probe (`Δ_BASE`):
     - **Design 1 (Primary):** Bundle BOTH `Erdos103.minDiam 11 = √z` AND `Erdos103.h 11 = ⊤` into a single `lake comparator --paranoid` target iff `N_100 + Δ_BASE <= 184.0 MiB` and quiet `T1 <= 24.0 min` (applying a `<= 20 min` `BASE` algebraic trim if `184.0 < N_100 + Δ_BASE <= 186.5 MiB`).
     - **Design 2 (Fallback):** If combined `.ndjson > 184.0 MiB` persists, verify (i) unconditional `Erdos103.minDiam 11 = √z` (`<= 185.0 MiB`) and (ii) conditional `Erdos103.minDiam 11 = √z → Erdos103.h 11 = ⊤` (`~80–85 MiB`) via `lake comparator --paranoid`, plus unconditional `sorry`-free `Erdos103.h 11 = ⊤` in Lean 4.
   - Explicitly defer DCG Theorem 1.2 (`∀ A ∈ Ω(D(11)), A ≅ B_{10}^* ∪ {p}`) to a post-Gate-2B extension.
4. **Mandatory Gate 2B Hygiene & Release Checklist:**
   - Remove/exclude legacy `12.77 MiB` shards in `N11Gate2/` (`M1F*`, `M4C8*`, `CompM*`, `G2Slice*`) and deregister exploratory `N11Gate1/` (`16.91 MiB`) and `N11Gate15/` (`2.11 MiB`) from `lakefile.toml` so repo-wide `Erdos103/ (4.70 MiB) + N11Gate2/ (52.78 MiB) = 57.48 MiB <= 60.0 MiB`.
   - Fix `hex_pack!` (`Macro.throwError` on non-hex/empty input), fix emitter `prefix_rfls` metadata accounting, enforce `R-2` export guard everywhere, bump `run_comparator` timeout to `10,800s`, document `N-3` `nanoda` standalone pretty-printer output, preserve `0`-byte frozen firewall, and pass `palomar-preflight` (`Stage A` + `Stage B` independent 7-pass review) before tagging/archiving.
