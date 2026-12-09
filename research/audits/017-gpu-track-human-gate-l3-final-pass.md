## VERDICT: BLOCK / FAIL [V]

Audit `017` supersedes `009`–`016`. The v10 package fixes Audit `016`’s delayed receipt-write failure. The write of `.budget_committed.json` itself can still drop elapsed time from the next invocation’s budget. Two genuine runs passed under an `8.0 s / 0.8 CU` cap after using **8.548048 s / 0.854805 estimated CU** through their final budget checks. Cell 4 accepted both bundles.

| Item | Disposition | Evidence |
|---|---|---|
| B1 | Verified within scope | Auth outage confirmed, v10 seal verified 8/8, Audits `009`–`016` were append-only, and the frozen diff was 0 bytes. Current v2–v9 seal history remains [U]. |
| B2 | Closed [V] | Gate precedence, partitions, and resource budgets matched v5–v9 byte for byte. |
| B3 | Closed [V] | Sealed benchmark contracts matched v5–v9 byte for byte. |
| B4 | Closed [V] | Exact proof contracts were preserved. The frozen certificate and verifier matched their locked SHA-256 hashes. |
| B5 | **Open [V]** | Receipt-write carry-forward passed. The committed-budget write introduced a reproducible cumulative cap overrun. |
| B6 | Listed regressions passed [V] | Cells 2–4 passed the specified controls. Cell 4 also accepted the genuine undercounted B5 bundle. |
| O1 | Closed for preservation [V] | The unchanged survey and `C044` retain the A3-specific qualification. |
| O2 | Closed [V] | Exact `4×9` reconstruction yielded 30 eligible cells, 30 incompatible pairs, and 54,627,300 raw tuples. |
| O3 | Closed for scoped lint [V] | Strict assay lint passed across 17 files. |

### Audit Header

- **`as_of`** `2026-12-09T08:09:20Z`. First Human Gate package on `research/103-gpu` at `eb34a62ad8f1575d3c9def2b3ffced391d9e032f`.
- **Fallback eligibility [V].** Read-only `claude auth status` returned exit `1`, `loggedIn: false`, and `authMethod: none`. The brief supplies the `fallback_verifier_1` assignment, distinct model family, fresh-session provenance, and `xhigh` effort [L]. Provider-side execution metadata remains [U].
- **100% path-firewall compliance [V].** Git status, diff, and lint were path-scoped. No quarantined debate, decision, or `N_CONFIRM` artifact was accessed. Zero confirm peeks, zero subagents, and zero repository edits. All test files stayed under `/tmp/`.
- **Toolchain [V].** Darwin arm64, CPython 3.14.6, Git 2.54.0, assay 0.1.0, and Claude Code 2.1.339. This audit spent **0 Colab CUs** and ran **zero Phase 0 solver campaigns**. Package-reported pre-audit totals are [L].

### Verification Details

`assay verify` returned `8 checked, 0 failed` at committed anchor `eb34a62`. All eight committed input blobs matched their sealed sizes and SHA-256 hashes at both the anchor and its recorded parent `69da33f`. The working seal and committed blob matched the pinned SHA-256 `f635da7ea89ca9df11a1def56ca7344c2891d8bab03cac02bfba38988e14c608`. The seal records `git_dirty: false` and `sealed_at_utc = 2026-12-09T08:03:18Z`, after the spec timestamp of `08:02Z`. Scoped status was clean, and the frozen `3c3a4b9..HEAD` diff was 0 bytes.

All 33,366 bytes of Spec 007 §§2.2–6 matched v5–v9. The oracle was unchanged, and the ledger preserved `C041`–`C059` byte for byte with only `C060` appended. The benchmark design, README, probe, and notebook agree on the v10 package and the ledger v3, lease v2, and committed-budget v1 roles.

### Live Tests

| Test | Observed result [V] |
|---|---|
| B5 · Delayed receipt, `8.0 s / 0.8 CU` | A `3.5 s` delay produced a valid first bundle at `6.568037 s / 0.656804 CU`. The v1 record matched the receipt SHA-256, the lease cleared, and Cell 4 passed. Invocation 2 loaded those exact totals and exited `2` (`BUDGET_EXCEEDED`). |
| B5 · Delayed receipt, `15.0 s / 1.5 CU` | Invocation 2 carried forward `6.507684 s / 0.650768 CU` and passed at `10.004131 s / 1.000413 CU`. Cell 4 accepted both bundles. |
| B5 · Interrupted unrated retry | Both restart variants recovered `0.422730` known CU. The unrated retry preserved it, and the metered retry finished at `0.731125` CU by charging only its own rated interval. Both bundles reported `unrated_wall_sec` and `unrated_interval_cu`. |
| B5 · Crash, corruption, and deadline | Early, `PASS`-to-lease, and receipt-write `SIGKILL` tests preserved the prior receipt and recovered enough usage to reject tighter caps before telemetry. Nine empty, malformed, or wrong-schema file cases exited `1` and preserved the affected bytes, inode, and mtime. The `0.05 s` POSIX timer interrupted a controlled `1.25 s` import delay, and the probe exited `2`. |
| B6 · Notebook positive controls | Cell 2 verified the pinned commit and seal with 8/8 inputs. Cell 3 rejected the unset default rate. Cell 4 accepted single and repeated metered runs, a wholly unrated run, and mixed runs with CU enforcement disabled. The bundles replayed both completed checkpoints and one exact integer witness, with resume parity at `217/400` and `n_unknown` of 25–28. |
| B6 · Notebook negative controls | Cell 4 rejected missing, empty, receipt-mismatched, invocation-mismatched, and over-cap committed records. It rejected all six rehashed checkpoint-floor reductions, rate-conservation violations, mixed usage under CU enforcement, and both configured cap overruns with intact, omitted, raised, or tightened reported caps. |

### Blockers

**B5 · The committed-budget write can escape cumulative accounting.** `persist_committed_budget` snapshots usage before writing `.budget_committed.json`. The subsequent `after_committed_budget` check sees the write latency, but the persisted snapshot used by the next invocation excludes it.

In a repeat test at `360 CU/h`, a controlled `2.65 s` delay during the first committed-budget write left invocation 1’s persisted total at `2.961472 s / 0.296147 CU`. Its own final budget check measured `5.622563 s` of local elapsed time. Invocation 2 loaded the smaller snapshot, measured another `2.925485 s` locally through its final check, and returned `PASS`. Cell 4 accepted the resulting `5.886738 s / 0.588674 CU` record. The sum measured through those two checks exceeded both approved caps. B5 requires durable accounting through the write that finalizes the budget record.

### Non-Blocking Notes

- The explicit seal allowlist names v10. Audit `016` supplies prior v2–v9 append-only evidence [L], and preservation of those older seal paths at the current HEAD remains [U].
- CU values are estimates at the supplied local test rate. Actual Colab debits, CUDA behavior, and Drive durability remain [U]. Full frozen certificate replay, a Lean rebuild, and fresh literature verification were outside scope.
