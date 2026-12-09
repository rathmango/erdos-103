## VERDICT: BLOCK / FAIL [V]

Spec 007 v7 fixes both failures reproduced in Audit 014. Two further tests blocked signoff. A metered restart applied its new CU rate to an interrupted unrated invocation, and Cell 4 issued receipts for bundles whose accounting totals contradicted an unchanged checkpoint.

| Item | Disposition | Finding |
|---|---|---|
| B1 | Closed [V] | Fallback eligibility confirmed. Seal verified 8/8. Prior seals and audits were preserved, and the frozen diff was 0 bytes. |
| B2 | Closed [V] | Gate precedence, partitions, and budgets were byte-identical to v5 and v6. |
| B3 | Closed [V] | Benchmark contracts were byte-identical to v5 and v6. |
| B4 | Closed [V] | Exact proof contracts and frozen calibration hashes matched their locks. |
| B5 | **Open [V]** | Paired-heartbeat recovery and completed uncapped retries passed. A metered restart retroactively charged an unrated interval. |
| B6 | **Open [V]** | All listed cap and tamper regressions passed. Cell 4 accepted understated totals despite an unchanged checkpoint recording over-cap usage. |
| O1 | Closed [V] | The survey and `C044` preserved the A3-specific qualification. `C053` retained the prior audit caveats. |
| O2 | Closed [V] | Exact `4×9` reconstruction reproduced 30 eligible cells, 30 incompatible pairs, and 54,627,300 raw tuples. |
| O3 | Closed [V] for scoped lint | Strict lint passed on 15 files. Repository-wide lint remains the maintainer result recorded in `C054` [L]. |

### Audit Header

- **`as_of` UTC** `2026-12-09T07:34:35Z`. Scope is the First Human Gate package on `research/103-gpu` at `b7522f253d4f841fe03a70ee174eff5c45ed0f98`. This report is for `research/audits/015-gpu-track-human-gate-l3-verified-signoff.md` and supersedes Audits `009`–`014`.
- **Primary authentication outage [V].** Read-only `claude auth status` returned exit `1`, `loggedIn: false`, and `authMethod: none`. The local configuration names `fallback_verifier_1` as `codex:gpt-6.2-sol-xhigh`, a distinct family from the configured Gemini Proposer and Abductor, satisfying Spec 007 v7 §7 fallback eligibility. Fresh-session and `xhigh` execution provenance come from the dispatch brief [L]. Provider-side execution metadata is [U].
- **100% path-firewall compliance [V].** All status, diff, and lint checks were path-scoped. No quarantined debate, decision, or `N_CONFIRM` artifact was read, opened, stat-probed, searched, or globbed. Zero confirm peeks and zero subagents.
- **Toolchain and writes [V].** Darwin arm64, CPython 3.14.6, Git 2.54.0, assay 0.1.0, and Claude Code 2.1.339. Zero tracked repository edits. Scratch files stayed under `/tmp/`. The audit spent **0 Colab CUs** and ran **zero Phase 0 solver campaigns**. The package records the same pre-audit totals [L].

### Verification Details

**Seal and preservation.** `assay verify` resolved the committed anchor to `b7522f2` and returned `8 checked, 0 failed`. The working seal and committed blob both hashed to `8ae9f1189bda715c6963dd64a7a17f793e97701fbc63ab08c59ca230819a3f75`. All eight committed input blobs matched their sealed sizes and hashes. The seal records parent `f2bd161`, `git_dirty: false`, and `sealed_at_utc = 2026-12-09T07:26:33Z`, after the spec date of `07:24Z`. Scoped history showed a single addition for each v2–v7 seal and each Audit `009`–`014`. Scoped status was clean. The frozen `3c3a4b9..HEAD` diff was 0 bytes, and the certificate, verifier, and Lean challenge hashes matched their locks.

**Spec and ledger.** All 33,366 bytes of §§2.2–6 matched v5 (`4aed7f9`) and v6 (`09c93b6`). The oracle was unchanged. The entire prior ledger, including `C041`–`C057`, was preserved byte for byte, with only `C058` appended. The notebook introduction and benchmark design revision are marked v7.

### Live Tests

| Test | Observed result [V] |
|---|---|
| B5 · `SIGKILL` after `PASS`, before lease refresh | The stale lease heartbeat lagged by `0.658913 s`. Startup added `0.435732 s` to the newer ledger snapshot, recovering `8.114865 s` and `0.811488 CU` within the independently measured restart interval. It reached telemetry under an `8.385202 s` cap. Pairing that ledger total with the stale heartbeat would have yielded `8.773778 s` and stopped startup. |
| B5 · Metered → completed uncapped → capped | Metered usage rose from `0.411154` to `0.696957 CU`. The uncapped retry advanced invocation `2 → 3` and preserved `0.696957 CU` identically across ledger, report, and manifest. Invocation `estimated_cu` was `null`. The next `360 CU/h`, `0.5 CU` run exited `2` at `startup_prior_budget` in `0.037 s`, before telemetry or compute. The completed main checkpoint stayed byte-identical across the retries. |
| B5 · Early and receipt-write `SIGKILL` | Startup recovered `4.544051 s / 0.454405 CU` and `7.567312 s / 0.756732 CU`, respectively. Both restarts under the test cap exited `2` before telemetry. The previous receipt survived both kills. |
| B5 · Corruption and deadline | All six zero-byte, malformed, and wrong-schema ledger or lease fixtures exited `1` before telemetry while preserving both files’ bytes, inodes, and mtimes. `ITIMER_REAL` interrupted a controlled `1.25 s` import under a `0.05 s` cap. The process exited `2` in `0.095 s` end to end. |
| B6 · Cells 2 and 3 | Cell 2 passed at the exact pinned commit and seal SHA-256 with `8/8` inputs. Cell 3 rejected the default unset CU rate before launching a subprocess. |
| B6 · Clean Cell 4 controls | Both bundles passed at `MAX_WALL_SEC=120`. The metered bundle used `360 CU/h` and `MAX_CU=5.0`. The uncapped bundle used `ENFORCE_CU_CAP=False` and an unset rate. Both had exact resume parity at `217/400`, replayed both completed checkpoints and one integer witness, and printed receipt digests matching independently computed SHA-256 values. The bundles reported `n_unknown=25` and `27`, respectively. |
| B6 · Rehashed rejection cases | Cell 4 rejected `6.0 CU` against `5.0 CU` and `200 s` against `120 s` with the corresponding reported caps removed, raised, or intact. It rejected the uncapped bundle under both explicit and implicit cap enforcement, all individual accounting-key omissions and disagreements, a lingering lease, zero-byte and `IN_FLIGHT` ledgers, and checkpoint tampering. Checkpoint tests included a genuine `7/400` prefix and a forged rolling digest with a recomputed internal hash. |

### Blockers

1. **B5 · Recovery invents a rate for an unrated interval.** A real `SIGKILL` left both snapshots with `in_flight_cu_per_hour: null` and `0.411154 CU` in known prior usage. An unrated restart preserved that subtotal. A restart from the same snapshots at `360 CU/h` applied the new rate to the previous heartbeat gap, raised recovery to `0.533834 CU`, and exited `2` at `startup_prior_budget` under a `0.5 CU` cap. The recovery loader needs to preserve known metered usage and account explicitly for the unrated interval as unknown under Spec 007 §5 and `assay I6.a`.
2. **B6 · Cell 4 accepts totals below an unchanged checkpoint’s recorded usage.** A genuine CPU fixture recorded `5.810781 CU` in the ledger and `5.791272 CU` in the main checkpoint. With an approved `MAX_CU=5.0`, the truthful control was rejected. Changing the three final cumulative totals to `4.0 CU` and rehashing the manifest and receipt made Cell 4 issue a receipt with the checkpoint byte-identical. A second fixture passed at `2 s / 0.2 CU` after the three records were lowered to `1 s / 0.1 CU`, while its unchanged checkpoint recorded `4.101730 s / 0.410173 CU`. Cell 4 replays checkpoint geometry but ignores checkpoint accounting when checking the final totals. It must reject a final total below the usage recorded by either verified checkpoint.

### Non-Blocking Notes

- The benchmark design uses v7 for the revision and package, with two older `v3` cross-references remaining in the gate and verifier sections.
- CU rates in this audit were local test inputs. Live CUDA behavior, actual Colab debits, and Drive durability remain [U].
- Frozen-proof checks covered preservation and calibration. Full certificate replay, a Lean rebuild, and fresh external literature verification were outside this audit’s scope.
