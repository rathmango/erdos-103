## VERDICT: PASS [V]

Audit `018` supersedes Audits `009`–`017`. Spec 007 v11 closes B5. After a controlled `2.65 s` committed-budget write delay, the next invocation carried forward `5.647882 s`, rejected the original `8.0 s / 0.8 CU` cap, and passed under `15.0 s / 1.5 CU`. The requested regressions passed.

| Item | Disposition | Evidence |
|---|---|---|
| B1 | Closed [V] | Fallback eligibility confirmed. Pinned seal verified 8/8. Prior seals and audits are append-only. Frozen diff was 0 bytes. |
| B2 | Closed [V] | Gate precedence, partitions, and resource budgets are byte-identical to v5–v10. |
| B3 | Closed [V] | Sealed benchmark contracts are byte-identical to v5–v10. |
| B4 | Closed [V] | Exact proof contracts and frozen certificate and verifier hashes match. The smoke probe replayed the frozen core algebra. |
| B5 | Closed [V] | Committed and receipt write latency carried forward. Crash recovery, invalid-file rejection, and deadline tests passed. |
| B6 | Closed [V] | Notebook Cells 2–4 passed the specified positive and negative controls. |
| O1 | Closed for preservation [V] | The sealed survey and `C044` retain the A3-specific qualification. |
| O2 | Closed [V] | Exact `4×9` reconstruction gave 30 eligible cells, 30 incompatible pairs, and 54,627,300 raw 11-cell tuples. |
| O3 | Closed for scoped lint [V] | Strict assay lint passed across 27 files. |

### Audit Header

- **`as_of`** `2026-12-09T08:19:03Z`. First Human Gate package on `research/103-gpu` at `6ef8a4bbd75cfa89f79ce137cf476d3c113f780f`.
- **Fallback eligibility [V].** `claude auth status` exited `1` with `loggedIn: false` and `authMethod: none`, satisfying the Spec 007 §7 outage condition. The brief supplies the `fallback_verifier_1` assignment, distinct model family, fresh session, and `xhigh` effort [L]. Provider-side execution metadata remains [U].
- **100% path-firewall compliance [V].** Status, diff, and lint were path-scoped. Zero quarantined file accesses, confirm peeks, subagents, or repository edits. All scratch files stayed in `/tmp/`.
- **Toolchain [V].** Darwin arm64, CPython 3.14.6, Git 2.54.0, assay 0.1.0, and Claude Code 2.1.339. This audit spent `0` Colab CUs and ran zero Phase 0 solver campaigns. Package-reported pre-audit totals are [L].

### Verification Details

`assay verify` reported **8 checked, 0 failed**. The seal was committed at `6ef8a4b` and matched SHA-256 `45f35e34dce26063ada92c731100852e7dc99d82b4d45f848257581dc0c242a4`. Its recorded `git_head` is the anchor’s parent, and all eight input blobs matched at both commits. The seal records `git_dirty: false` and `sealed_at_utc = 2026-12-09T08:12:56Z`, after the spec timestamp of `08:12Z`. Path-scoped history showed one addition and no subsequent changes for each prior seal and Audit `009`–`017`. Scoped status was clean, and the frozen `3c3a4b9..HEAD` diff was 0 bytes.

All 33,366 bytes of Spec 007 §§2.2–6 match v5–v10. The oracle is unchanged. The ledger preserves `C041`–`C060` verbatim and appends only `C061`. The benchmark design, README, probe, and notebook agree on v11 and the ledger v3, lease v2, and committed-budget v1 formats.

### Live Tests

| Test | Observed result [V] |
|---|---|
| B5 · Delayed committed-budget write | Invocation 1 exited `0` and passed Cell 4. Its JSON recorded `2.985320 s`, and kernel `st_mtime` was `2.662562 s` after its heartbeat. Both retry branches loaded `5.647882 s`. The `8.0 s / 0.8 CU` retry exited `2`. The `15.0 s / 1.5 CU` retry passed at `8.625773 s / 0.862577` estimated CU and passed Cell 4. Wall-to-CU conservation held within `1.5 × 10⁻⁶ CU`. The wider-cap branch used a copy that preserved `st_mtime`. |
| B5 · Delayed receipt write | A `3.5 s` delay produced `6.856682 s` in the first committed record. The tight retry loaded `6.858609 s` and exited `2`. The wider retry passed at `9.834318 s / 0.983432` estimated CU. Both successful bundles passed Cell 4. |
| B5 · Interrupted unrated retry | Fresh crash fixtures preserved `0.390264` known CU. The unrated retry retained that value, and the metered retry finished at `0.722300` estimated CU by charging only its own interval. Both tracked the interrupted interval as unrated, listed `unrated_interval_cu`, and passed Cell 4. A first attempt that reused the interrupted snapshot after a longer wait hit the wall cap as designed. |
| B5 · SIGKILL, invalid files, deadline | Early, `PASS`-to-lease, receipt-write, and post-committed kills recovered the paired totals and heartbeat once, preserved the receipt present at restart, and rejected a tighter cap before telemetry. All nine invalid-file cases exited `1` with bytes, inode, and mtime preserved. The `0.05 s` timer interrupted a `1.25 s` injected import delay and exited `2`. |
| B6 · Positive controls | Cell 2 verified the pinned commit and seal with 8/8 inputs. Cell 3 rejected the unset rate under CU enforcement. Cell 4 accepted single and repeated metered bundles, plus unrated and mixed bundles with enforcement disabled. Both completed checkpoints and one integer witness replayed. Resume parity held at `217/400`, with `n_unknown` ranging from 25 to 28. |
| B6 · Negative controls | Cell 4 rejected 23 controls covering missing, empty, mismatched, and over-cap committed records, rate-conservation violations, mixed usage under CU enforcement, all six rehashed checkpoint-floor reductions, and both configured cap overruns with intact, omitted, raised, or tightened reported caps. |

### Blockers

None.

### Non-Blocking Notes

- The tight delayed-commit retry reported the timer exception at `8.456 s` and produced no accepted `PASS`. The local tests establish fail-closed acceptance. Actual Colab debits, CUDA behavior, and Drive timestamp durability remain [U].
- The README directs users to archive the entire `RUN_DIR`. Its parenthetical inventory omits `.budget_committed.json`, which Cell 4 requires and the notebook explicitly lists.
