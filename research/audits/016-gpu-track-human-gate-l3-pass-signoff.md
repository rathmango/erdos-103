## VERDICT: BLOCK / FAIL [V]

The fixes for both failures in Audit `015` reproduced successfully. A separate test blocked signoff: two metered invocations passed under identical caps, and Cell 4 accepted the resulting bundle even though measured cumulative time and its CU equivalent exceeded both caps. The first invocation’s successful receipt write consumed time that the next invocation did not carry forward.

| Item | Disposition | Evidence |
|---|---|---|
| B1 | Closed [V] | Primary authentication outage confirmed. Seal verified 8/8. Prior seals and audits were preserved. Frozen diff was 0 bytes. |
| B2 | Closed [V] | Gate precedence, partitions, and budgets were byte-identical to v5–v8. |
| B3 | Closed [V] | Sealed benchmark contracts were byte-identical to v5–v8. |
| B4 | Closed [V] | Exact proof contracts were unchanged. Frozen calibration hashes matched their locks. |
| B5 | **Open [V]** | Interrupted unrated recovery passed. Successful finalization can drop usage from the cumulative budget. |
| B6 | Audit `015` checks closed [V] | Cell 4 rejected all specified rehashed controls. The end-to-end cap failure originates in the B5 ledger snapshot. |
| O1 | Closed for preservation [V] | The survey and `C044` retain the A3-specific qualification. |
| O2 | Closed [V] | Exact `4×9` reconstruction reproduced 30 eligible cells, 30 incompatible pairs, and 54,627,300 raw tuples. |
| O3 | Closed for scoped lint [V] | Strict lint passed on all 16 scoped files. |

### Audit Header

- **`as_of`** `2026-12-09T07:58:59Z`. Scope is the First Human Gate package on `research/103-gpu` at `5913be4a106d23e5b74b1c09fcda44b21924a52d`. This report supersedes Audits `009`–`015`.
- **Fallback eligibility [V].** Read-only `claude auth status` returned exit `1`, `loggedIn: false`, and `authMethod: none`, satisfying the outage condition in Spec 007 v9 §7. Fallback assignment, distinct model family, fresh-session provenance, and `xhigh` effort are supplied by the dispatch brief [L]. Provider-side execution metadata is [U].
- **100% path-firewall compliance [V].** Status, diff, and lint were path-scoped. No quarantined debate, decision, or `N_CONFIRM` artifact was accessed. Zero confirm peeks, zero subagents, and zero repository edits. All test files stayed under `/tmp/`.
- **Toolchain [V].** Darwin arm64, CPython 3.14.6, Git 2.54.0, assay 0.1.0, and Claude Code 2.1.339. The audit spent **0 Colab CUs** and ran **zero Phase 0 solver campaigns**. Pre-audit totals are recorded by the sealed package [L].

### Verification Details

`assay verify` returned `8 checked, 0 failed` and resolved the committed anchor to `5913be4`. The seal’s recorded input commit is its parent `fad14a6`. The working seal and committed blob both hashed to `1d2eaf0f4c6b974ae09ecf9b08c793cd831909c20e9daebfa7cba9609b2753b7`. All eight committed inputs matched their sealed hashes and sizes. The seal records `git_dirty: false` and `sealed_at_utc = 2026-12-09T07:51:47Z`, after the spec’s `07:51Z` timestamp. Scoped history showed a single addition for each v2–v9 seal and Audit `009`–`015`. Scoped status was clean, and the frozen `3c3a4b9..HEAD` diff was 0 bytes.

All 33,366 bytes of Spec 007 §§2.2–6 matched v5–v8. The oracle was unchanged, and the ledger preserved `C041`–`C058` with only `C059` appended. The notebook, README, and benchmark design agreed on package v9, ledger v3, and lease v2.

### Live Tests

| Test | Observed result [V] |
|---|---|
| B5 · Interrupted unrated retry | `SIGKILL` left both snapshots with a null rate. Both restarts recovered the same `0.723065` known CU subtotal at startup. The unrated restart finished at `0.723065` CU, while the metered restart charged only its own invocation and finished at `1.031334` CU. Ledger, report, and manifest agreed on `3.564448 s` and `3.619704 s` of unrated time, respectively. Both bundles listed `unrated_interval_cu`. |
| B5 · Paired heartbeat and crash recovery | A kill after the `PASS` ledger write left the lease heartbeat `0.330861 s` behind. Recovery used the newer ledger’s own heartbeat. Early telemetry and receipt-write kills preserved the previous receipt, and both capped restarts rejected recovered over-budget usage before telemetry. |
| B5 · Completed retries, corruption, and timer | A completed unrated retry preserved `1.052830` known CUs. A tighter capped retry stopped at startup. All six empty, malformed, or wrong-schema ledger or lease controls failed before telemetry and preserved file bytes, inode, and mtime. The `0.05 s` POSIX timer interrupted a controlled `1.25 s` import, and the process exited `2` in `0.111 s`. |
| B6 · Cells 2–4 positive controls | Cell 2 passed at the pinned commit and seal hash with 8/8 inputs. Cell 3 rejected the unset default rate before launch. Cell 4 accepted six genuine bundles covering single and repeated metered runs, a wholly unrated run, and mixed runs with cap enforcement disabled. Each replayed both completed checkpoints and one integer witness, with exact resume parity at `217/400`. `n_unknown` ranged from 25 to 28. |
| B6 · Rehashed negative controls | Cell 4 rejected all six reductions below the unchanged main or resume checkpoint’s wall, unrated wall, or CU floor. It rejected the mixed bundle under cap enforcement and rejected its rehashed unrated-time erasure by rate conservation (`1.031334` recorded versus `1.393304` expected CU). It also rejected both configured cap overruns with intact, omitted, or raised reported limits, 24 accounting-key omissions or disagreements, a lingering lease, empty and non-PASS ledgers, and genuine `100/400` prefixes substituted for either completed checkpoint. |

### Blockers

**B5 · Successful receipt finalization can bypass cumulative caps.** The probe takes the final ledger snapshot before writing the report, manifest, and receipt. After the receipt commits, it clears the recovery lease, so the next invocation starts from the earlier snapshot. In a local test with a controlled delay in the first receipt write, two invocations used identical caps of `8.0 s` and `0.8 CU` at `360 CU/h`. Both returned `PASS`. Measured time through the two receipt commits totaled **9.761431 s**, equivalent to **0.976143 CU** at the test rate. The ledger, report, and manifest recorded **5.919685 s** and **0.591968 CU**, and Cell 4 accepted the bundle. Usage through successful receipt commit must carry forward before the cumulative caps can be certified.

### Non-Blocking Notes

The CU rates were local test inputs. Actual Colab debits, CUDA behavior, and Drive durability remain [U]. Frozen-proof checks covered preservation and calibration. Full certificate replay, a Lean rebuild, and fresh external literature verification were outside this audit’s scope.
