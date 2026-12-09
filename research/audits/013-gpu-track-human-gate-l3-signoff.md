## VERDICT: BLOCK / FAIL [V]

Spec 007 v5 closes the benchmark findings from Audit 012. The First Human Gate remains blocked on `B5` and `B6`. The manifest omits two required budget fields, an interruption during receipt finalization can lose accrued usage, and Cell 4 accepts rehashed bundles with inconsistent or missing budget metadata.

| Item | Disposition | Finding |
|---|---|---|
| B1 · Eligibility, seal, frozen scope | Closed [V] | Primary authentication outage confirmed. All eight sealed inputs verified. Prior seals and audits are preserved. The frozen diff is 0 bytes. |
| B2 · Gate partition | Closed [V] | `P0-0` through `P0-4`, including override precedence and budget limits, are byte-identical to v4. |
| B3 · Benchmark locks | Closed [V] | All ten distinct mutations were rejected. The estimator, both bootstrap regimes, and the x-major equal-work schedule are specified. |
| B4 · Exact proof contracts | Closed [V] | The rigid-subcore equality argument and the G1 and G2 contracts are unchanged. The G1 ceiling control passed. |
| B5 · Execution and budget | **Open [V]** | Early interruption recovery passed. Three-way accounting failed, and a kill during receipt finalization lost usage. |
| B6 · Notebook verification | **Open [V]** | Cells 2 and 3 passed their controls. Cell 4 rejected every listed tamper case but accepted contradictory manifest fields and omitted cumulative CU fields after rehashing. |
| O1 · Literature wording | Closed [V] | The survey and `C044` retain the A3-specific scope. `C053` preserves Audit 009’s caveats. |
| O2 · `4×9` grid | Closed [V] | Independent exact reconstruction reproduced 30 valid cells, 30 incompatible pairs, and 54,627,300 raw tuples. |
| O3 · Strict lint | Closed as documented | Scoped strict lint passed on 13 files [V]. Repository-wide lint remains the maintainer result recorded in `C054` [L]. |

### Audit Header

- **`as_of` UTC** `2026-12-09T07:07:24Z`. Scope is committed Spec 007 v5 on `research/103-gpu` at `4aed7f96b81acbe0ac94ab69763f85e35db21df2`. This report supersedes Audits `009`–`012` for the First Human Gate.
- **Fallback eligibility [V].** Read-only `claude auth status` returned exit `1` and `loggedIn: false`, satisfying Spec 007 §7. The audit brief supplies the fresh-context, distinct-family, `xhigh` provenance for `fallback_verifier_1` [L]. Provider-side runtime metadata was outside the authorized scope [U].
- **100% path-firewall compliance [V].** All repository file access stayed within the authorized scope. No quarantined debate, decision, or `N_CONFIRM` artifact was opened, read, stat-probed, searched, or globbed. This audit added zero confirm peeks. No subagents were spawned.
- **Toolchain and writes [V].** Darwin arm64, CPython 3.14.6, Git 2.54.0, assay 0.1.0, and Claude Code 2.1.339. Zero tracked repository edits. Scratch files stayed under `/tmp/`. The audit spent **0 Colab CUs** and ran **zero Phase 0 solver campaigns**. The sealed package records the same pre-audit totals [L].

### Verification Details

**Seal and frozen scope.** `assay verify` returned `8 checked, 0 failed` and resolved the committed anchor to `4aed7f9`. The on-disk seal and committed blob both matched `fe05a124c1ef007345204a3b42604b4369c3271b93d6fdab7396c76e52d07922`. The seal records parent `5cf8508`, `git_dirty: false`, and `sealed_at_utc = 2026-12-09T07:00:46Z`, after the spec date of `06:51Z`. Scoped history showed addition-only entries for the v2–v5 seals and Audits `009`–`012`. Scoped status was clean and the frozen diff from `3c3a4b9` was 0 bytes. The certificate and verifier hashes matched their locks. Structural traversal reproduced 75,790 roots, 801,250 splits, 877,040 leaves, and depth 66.

**Benchmark 2a.** The binding formula is `L_est = N_d0 + sum_{i in S_easy} w_i * L_i + sum_{j in S_hard} w_j * mean_{r in R_j}(2^{d_r})`. For `|S_split| <= 5,000`, the bootstrap holds `N_d0` and `S_easy` fixed, uses unit weights, and draws `|R_j|` walks with replacement within every hard root. Above 5,000, it draws `m_d` roots with replacement within each decile and resamples walks within each drawn hard root. The spec fixes 2,000 replicates, percentile indices `[50, 1950]`, fractional boundary weight `K - W_prev`, and the inclusive `S_stall` prefix.

**Benchmark 2b.** Probe 0.4b and the benchmark design agree on x-major `cid = ny * ix + iy`, pool IDs in increasing `cid`, `ymax = 7/8 U`, `U = 9 * 2^25` for `4×9`, and `U = 5 * 2^25` for `5×8` and `4×10`. Both bind `L_13 = floor(U² / U_13²)` to the locked Huang threshold. Exact reconstruction over the recorded threshold bracket reproduced pool sizes `30 / 32 / 32` and incompatibility counts `30 / 41 / 56`. The strides `27 / 64 / 64` have periods above two million. Independent rank checks agreed with `unrank_lex` at sampled ranks. CPU and GPU share the lexicographic 55-pair Pass 0 and the same ordered two-sweep propagation with identical early stops.

**Gate and proof regressions.** The v4 and v5 gate, proof-contract, and budget sections matched byte for byte. This preserves the `P0-2` exact-complement rule, the `P0-3B` known-kill short circuit, and G1-only qualification at `P0-3A`. For an embedded rigid subcore `Y ⊆ X`, `D(X) ≥ D(Y) ≥ U_n` supplies the global lower bound and allows multiple equality configurations. The G1 ceiling predicate agreed with exact integer square roots on 4,102 remainder values, including zero. G1 still requires distinct in-range indices for each step and terminal pair. G2 retains the zero-offset PSD rule and the separate planar Cayley–Menger check. Ledger entries `C041`–`C055` were unchanged and `C056` was appended.

### Live Tests

| Test | Observed result [V] |
|---|---|
| Frozen certificate `T1`–`T10` | Ten distinct mutations were rejected. `T1`–`T9` failed the relevant archived-verifier checks. Root `"1805"` is the first explicitly stored Farkas-pruned root. Deleting only that key made the unchanged verifier CLI exit `1` with `unexcluded interval leaf at root 1805, depth 0`. |
| Fresh CPU `--test-resume` | Exit `0`. Exact parity after interruption at item `217/400`. The v2 ledger and report both recorded invocation `1`, cumulative wall `3.004773 s`, and cumulative CU `null`. The invocation elapsed time was `3.0041 s`, with no double-counting. All 27 unknown metrics were enumerated, including the five null package fields and `nvidia_smi_raw`. The manifest carried the CU field and omitted the two other accounting fields. |
| Completed-shard retry | Exit `0`, zero new roots, and a byte-identical main checkpoint. Invocation count advanced `1 → 2`, wall `2.976681 → 5.942554 s`, and estimated CU `0.297668 → 0.594255` at the supplied CPU test rate. |
| `SIGKILL` during completed-shard retry | Signal `9` after `0.555 s` left `IN_FLIGHT` at invocation `2`. A restart with a `3.226681 s` cap exited `2` in `0.0525 s` at `startup_prior_budget`, with zero telemetry or compute calls. The ledger recorded `3.539968 s` and `0.353996` estimated CU. The checkpoint remained intact. |
| Zero-byte startup ledger and tight deadline | Without `--fresh`, the corrupt ledger caused exit `1` before telemetry and retained its zero bytes, inode, and modification time. The `0.05 s` POSIX timer control exited `2` in `0.107 s` end to end. A controlled `1.25 s` telemetry import was interrupted and exited `2` in `0.112 s`. |
| `SIGKILL` during receipt finalization | A controlled pause at receipt-write entry exposed a persisted `PASS` at `9.393748 s` while the prior receipt remained on disk. The process was killed after another `0.564 s`. On restart with a `9.643748 s` cap, telemetry and both benchmark functions were entered before the timer returned exit `2`. |
| Notebook Cells 2 and 3 | Cell 2 passed on the actual pinned commit and seal with `8/8` inputs. Cell 3 rejected the default unset CU rate with `ENFORCE_CU_CAP=True` and made zero subprocess calls. |
| Notebook Cell 4 clean bundle | Both completed checkpoints and the integer witness replay passed. The printed receipt digest matched an independent SHA-256. |
| Cell 4 requested ledger tampering | After recomputing the manifest and receipt hashes, Cell 4 rejected the zero-byte ledger, `IN_FLIGHT`, separate wall and invocation disagreements with the report, and a ledger/report pair above the reported `max_wall_sec`. |
| Cell 4 checkpoint tampering | After rehashing, Cell 4 rejected a genuine `7/400` main prefix, a missing resume checkpoint, a zero-byte resume checkpoint, and a main digest disagreement with the report. |
| Cell 4 additional budget consistency controls | After rehashing, Cell 4 accepted a manifest with conflicting invocation and wall values. It also accepted omission of `cumulative_estimated_cu` from all three records in the uncapped fixture. It printed a receipt digest in both cases. A manifest-only CU value disagreement was rejected. |

### Blockers

1. **B5 · Complete the budget record and cover receipt finalization.** Write `invocation_count` and `cumulative_wall_sec` to `run_manifest.json` from the same ledger snapshot as the report. The probe currently persists `PASS` before publishing the receipt. A kill in that interval causes startup to skip interrupted-time recovery. Keep finalization recoverable until the bundle is committed and verify that both early and late interruptions accrue usage before telemetry or compute.
2. **B6 · Require and validate all three accounting fields across all three records.** Cell 4 checks invocation and wall agreement against the report alone. It also treats a missing CU field as equivalent to explicit `null`. Require field presence and valid types in the ledger, report, and manifest, then enforce exact agreement before issuing a receipt digest.

### Non-Blocking Notes

- Local timing and estimated CU figures came from CPU smoke controls. The metered control used a supplied test rate of 360 CU/h. Live CUDA performance, Colab debits, and Drive durability remain [U].
- Frozen proof verification covered hashes, exact core and frame checks, tree structure, and targeted archived-verifier mutations. A full clean tree replay and Lean rebuild were outside this signoff’s verified scope. External literature findings retain their historical evidence status.
