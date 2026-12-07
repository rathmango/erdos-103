# Cycle 30 — Gate 1 Lean 4 Pure-Kernel Architecture Abduction Debate (`n = 11`)

- **Date:** 2026-12-08
- **Branch:** `research/n11-lean4-gate1` (completely isolated from frozen v1.0.0 release on `research/cycle30` / Zenodo `10.5281/zenodo.24939551`)
- **Partner:** Fresh uncontaminated Carbon High (`antigravity / gemini-4-carbon-high`, Stage 1 `ctx_b1e45fd39811`, Stage 2 `ctx_fcadd14edbad`, `run_6b3f303c5db9`).

## 1. Stage 1 — Zero-Anchoring Raw-Facts-Only Divergence (Carbon High)

Raw verified measurements supplied (zero candidate architectures or encodings seeded):
- Frozen certificate (`proofs/n11_exact/n11_certificate.json.gz`): `75,790` canonical Grid B roots (`71,841` implicit + `3,949` nontrivial), `1,606,449` nontrivial nodes, `877,040` leaves (`281,255` interval, `467,159` Farkas [`4,942,523` pairs, `max_w = 86,569,053`], `128,574` cone, `52` local rigidity across `6` frames).
- Stratified telemetry (`gate1_cert_telemetry.json`, `gate1_liveness_telemetry.json`): extrapolated `321.96M` pair visits, `1,802.05M` naive `isqrt`/`ceil_isqrt` calls, `58.14M` raw bound updates, `82.28%` conservative backward liveness (`47.04M` live updates), `24.2%` Farkas and `25.5%` Cone passing without per-leaf `propagate`.
- Local Lean `v4.36.0` + Mathlib `v4.36.0` with all 6 checkers (`lean`, `leanchecker-paranoid`, `lean4lean`, `nanoda_bin`, `con-leche`, `con-ron`), strict `{propext, Quot.sound, Classical.choice}` axiom policy, and Palomar repo limits (`<= 500 MiB`, `<= 10,000` lines/file, `module` header).

### Partner-Originated Diagnoses & Hypotheses (Unanchored)
- **Why conservative liveness stayed at `82.28%`:** (1) All-endpoint syntactic fan-in at Farkas/Cone leaves (`67.9%` of leaves), (2) split broadcast union across `801,250` splits, (3) slack blindness + `96.77%` no-op `isqrt` waste.
- **Five competing bottleneck hypotheses (`H1`–`H5`):** (`H1`) kernel WHNF reduction + `Int`/80-bit BigInt arithmetic, (`H2`) per-declaration `whnf` cache RSS wall requiring `K >= 64..256` chunking, (`H3`) constructor AST / `leanexport` DAG size wall, (`H4`) cross-checker primitive asymmetry (`Core-10 Nat` primitives only: zero `Nat.land`/`shiftRight`, zero `Array`/`ByteArray` indexing, zero `String` byte unpacking), (`H5` skeptical/null) uncompressed `877,040`-leaf replay exceeds joint CI + Palomar budgets without offline subtree distillation (`A4-Distill`).
- **Four competing pure-kernel architectures:** `A1` (naive `Int`/AST baseline), `A2` (zero-hint shifted-`Nat` 1-multiply algebraic-prefiltered + dirty-mask replay), `A3` (zero-`isqrt` slack-pruned relational witness VM + 1-pair `(i*, j*)` cone/interval witnesses), `A4` (hybrid / offline distillation contingency).

## 2. Stage 2 — Cross-Challenge, Critical Bug Catches & Converged Gate 1 Spec

Lead critiques tested in Stage 2: (1) `A3` witness `.lean` source-size trap + `A2-SqrtStream` (26-bit exact `k` witness stream packed 2-per-60b word, 1-mul verification), (2) unboxed `<= 60`-bit `E2-60` (`blk8`/`node4`) vs `E2-256`/`E2-1024` (dropping `E3: String`), (3) edge-case soundness audit of shifted-`Nat` algebraic pre-filters, (4) phased `Gate 1a -> Gate 1b` execution, (5) Two-Tier (`Tier-CI` 5 compiled checkers vs `Tier-Local-Paranoid` `lean4lean`) thresholds.

### Two Critical Pre-Implementation Bug Catches (Stage 2)
1. **Zero-False-Positive Pure-`Nat` Lower Pre-Filter:** Checking only `b <= c` fires falsely on already-separated boxes. Exact pure-`Nat` (truncating `-`) filter with `0%` false positives and `0%` false negatives:
   - `K1 := max (b - c) (min (d - v) (u_q - a))`
   - `K2 := max (d - a) (min (u - c) (b - v_q))`
   - `K  := min K1 K2`
   - Lower update moves an endpoint iff `(K + 1) * (K + 1) <= z`.
2. **Coordinate Shift Must Be `OFFSET = 2 * U = 2^26` (Not `+U`):** Under `+U`, `-7U/8` shifts to `U/8 = 4.19M < isqrt(L_11) = 11.70M`, risking `Nat` underflow on `d - lower`. Under `+2U`, all coordinates lie in `[9U/8, 3U] = [37.75M, 100.66M]`, guaranteeing `c - upper >= U/8 > 0` and `d - lower >= 26.0M > 0` with zero underflow while staying `< 2^27` (`d^2 < 2^53`, unboxed 63-bit scalars).

### Empirical `P0a` Confirmation (24,114 Real Sampled Nodes)
- Verified `100.00%` bit-exact parity (`22,066 / 22,066` nontrivial + `2,048 / 2,048` implicit) of `A2` prefiltered + dirty-mask propagation vs baseline Python `propagate`.
- Extrapolated `isqrt` calls dropped **`45.95x`** from `1,802.05M` down to **`39.22M`** (`10.29M` `ceil_isqrt` + `31.68M` `isqrt` full, `39.22M` with F/C zero-prop fast path) with **0 hint bytes**; `A2-SqrtStream` would require `127.45 MB` raw binary (`~255 MiB` hex `.lean`), confirming the witness-size risk.
- Leaf minimum-sweep census (`5,150` Farkas): `24.2%` pass at `0` sweeps, `52.4%` at `<= 1` sweep, avg `1.77` sweeps (vs `3.68` default).

## 3. Converged Gate 1 Execution Plan (`Gate 1a -> Gate 1b`)
- **Gate 1a:** `P0b` (all 6 checkers baseline: `Init`-only & Mathlib closure), `M1` (`E1` vs `E2-60` vs `E2-256` vs `E2-1024` + `<63`-bit Farkas probe on `500` vs `2,500` real Farkas leaves), `M2` (`A1` vs `A2` vs `A2-SqrtStream` vs `A3` on `200` vs `2,000` real narrowing steps & `55`-pair vs `1`-pair on `200` vs `1,000` real Cone leaves), and tamper tests `T1–T3, T7`.
- **Gate 1b:** Top 1–2 winners on `M3` (bitwise-free `enumerate_grid_b_roots == 75,790` + 1% stratified mini-forest `Monolithic` vs `Chunked-16`, including `lake comparator --paranoid`) + tamper tests `T4–T6` + independent `Claude Code Opus xhigh` (`L3`) verification and binding Two-Tier Go / Pivot / No-Go verdict.
