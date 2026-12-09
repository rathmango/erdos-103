## VERDICT: BLOCK / FAIL [V]

The pinned v6 package passes the seal, frozen-proof, and three-record consistency checks. Two budget defects still block the First Human Gate. Startup can charge the same time twice or discard previously metered usage, and notebook Cell 4 can issue a receipt for a bundle that exceeds the configured CU cap.

| Item | Disposition | Finding |
|---|---|---|
| B1 | Closed [V] | Fallback eligibility confirmed. Eight sealed inputs verified, prior seals and audits preserved, and the frozen diff was 0 bytes. |
| B2 | Closed [V] | The gate partition, precedence, and resource limits are byte-identical to v5. |
| B3 | Closed [V] | Benchmark contracts are byte-identical to v5. |
| B4 | Closed [V] | Exact proof contracts and frozen calibration locks are intact. |
| B5 | **Open [V]** | Both requested crash points recover. A kill between the final ledger write and lease refresh double-counts time. An uncapped retry erases previously metered usage. |
| B6 | **Open [V]** | Cells 2 and 3 and Cell 4’s three-record checks pass. Cell 4 accepts a rehashed over-cap bundle when the report’s cap is removed or raised. |
| O1 | Closed [V] | The survey and `C044` preserve the A3-specific scope. `C053` retains the earlier audit caveats. |
| O2 | Closed [V] | Exact reconstruction reproduced 30 valid `4×9` cells, 30 incompatible pairs, and 54,627,300 raw tuples. |
| O3 | Closed [V] for scoped lint | Strict lint passed on 14 files. Repository-wide lint remains the maintainer result recorded in `C054` [L]. |

### Audit Header

- **`as_of` UTC** `2026-12-09T07:20:25Z`. Scope is the First Human Gate package on `research/103-gpu` at `09c93b6fcf16a0c0a6af0e037ff31b857de131c8`. This report is for `research/audits/014-gpu-track-human-gate-l3-final-signoff.md` and supersedes Audits `009`–`013`.
- **Fallback eligibility [V].** Read-only `claude auth status` returned exit `1` and `loggedIn: false`. The local configuration names `fallback_verifier_1`, satisfying the fallback condition in Spec 007 v6 §7. The dispatch brief supplies distinct-family, fresh-session, and `xhigh` provenance [L]. Provider-side metadata remains [U].
- **100% path-firewall compliance [V].** No quarantined debate, decision, or `N_CONFIRM` artifact was read, opened, stat-probed, searched, or globbed. All status, diff, and lint checks were path-scoped. Zero confirm peeks and zero subagents.
- **Toolchain and writes [V].** Darwin arm64, CPython 3.14.6, Git 2.54.0, assay 0.1.0, and Claude Code 2.1.339. Zero tracked repository edits. Scratch scripts and outputs stayed under `/tmp/`. This audit spent **0 Colab CUs** and ran **zero Phase 0 solver campaigns**. The sealed package records the same pre-audit totals [L].

### Verification Details

**Seal and preservation.** `assay verify` returned `8 checked, 0 failed` and resolved the committed anchor to `09c93b6`. The on-disk seal and committed blob both matched SHA-256 `d64feeedffc66184121527c938524e9e33c272d75fc5a884dc233f1c91939178`. The seal records its parent `651096f`, `git_dirty: false`, and `sealed_at_utc = 2026-12-09T07:13:40Z`, after the spec date of `07:12Z`. Scoped history showed addition-only entries for v2–v6 seals and Audits `009`–`013`. Scoped status was clean. The frozen `3c3a4b9..HEAD` diff was 0 bytes, and the certificate, verifier, and Lean challenge hashes matched their locks.

**Spec and ledger.** All 33,366 bytes of §§2.2–6 matched v5 at `4aed7f9`. The oracle was unchanged. The entire previous ledger, including `C041`–`C056`, was preserved byte for byte, with only `C057` appended.

### Live Tests

| Test | Observed result [V] |
|---|---|
| Fresh uncapped and metered CPU `--test-resume` | Both exited `0`, cleared the lease, and reproduced exact resume parity at `217/400`. Each accounting key was present and exactly equal across ledger, report, and manifest. The uncapped tuple was `(1, 4.100833 s, null)`. The metered tuple at `360 CU/h` and `--max-cu 5.0` was `(1, 4.102092 s, 0.410209 CU)`. The reports enumerated 27 and 25 unknowns, respectively. |
| Completed metered retry | Invocation count advanced `1 → 2`, with zero newly processed main roots and a byte-identical main checkpoint. Wall time rose to `7.227843 s` and estimated usage to `0.722784 CU`, consistent with one additional invocation. |
| Early `SIGKILL` on completed-shard retry | A kill after `0.561 s` left the ledger `IN_FLIGHT` and the startup lease on disk. Restart accrued `4.699560 s` and `0.469956 CU`, then exited `2` at `startup_prior_budget` in `0.039 s`, before telemetry or compute. |
| Late `SIGKILL` at receipt write | A kill after `0.562 s` left a `PASS` ledger, the finalization lease, and the previous receipt. Restart accrued `7.873136 s` and `0.787314 CU`, then exited `2` at `startup_prior_budget` in `0.068 s`, before telemetry or compute. |
| Corrupt records and deadline | Zero-byte, malformed JSON, and wrong-schema fixtures for each budget file all exited `1` before telemetry. Both files retained their bytes, inodes, and modification times. The `0.05 s` POSIX deadline interrupted a controlled `1.25 s` telemetry import and exited `2` in `0.095 s` end to end. |
| Notebook Cells 2 and 3 | Cell 2 passed with the exact pinned commit, seal digest, and `8/8` inputs. Cell 3 rejected the default unset CU rate with `ENFORCE_CU_CAP=True` before launching any subprocess. |
| Notebook Cell 4 clean bundles | Both bundles passed completed main and resume checkpoint replay and exact integer witness replay. Each emitted receipt digest matched an independent SHA-256. |
| Notebook Cell 4 rehashed tampering | Rejected 31 distinct fixtures, including a lingering lease, conflicts in each accounting field, cumulative CU omitted from all three records, individual accounting-key omissions, invalid field types, zero-byte and `IN_FLIGHT` ledgers, overages against intact reported caps, a genuine `7/400` prefix, missing and zero-byte resume checkpoints, and a report/checkpoint digest disagreement. The two cap-bypass variants below issued receipts. |

### Blockers

1. **B5 · Startup budget accounting.** A `SIGKILL` between the `PASS` ledger write and the finalization lease refresh left two snapshots from the same invocation. Recovery combined the newer ledger total with the older heartbeat and charged about `0.461 s` twice. Even allowing through restart completion, cumulative usage was at most `8.383727 s` against an `8.627531 s` cap. Recovery recorded `8.838727 s` and falsely exited `2` at startup. Separately, an uncapped retry replaced `0.722784 CU` of recorded usage with `null`. A subsequent restart under a `0.5 CU` cap fell back to an older checkpoint subtotal of `0.409218 CU` and entered telemetry and calibration. The matched control without the uncapped retry stopped at startup. Recovery must pair each total with its own heartbeat and preserve previously accrued CU across rate changes.
2. **B6 · Independent cap validation.** With `ENFORCE_CU_CAP=True` and `MAX_CU=5.0` in the notebook context, Cell 4 issued a receipt for `6.0 CU` recorded consistently across all three documents. It accepted both removal of `probe_report.json`’s `max_cu` and an increase to `7.0`, after the manifest and receipt were rehashed. Cell 4 must bind cap verification to the approved run configuration before issuing a receipt digest.

### Non-Blocking Notes

- The supplied `360 CU/h` rate was a CPU test input. Live CUDA behavior, actual Colab debits, and Drive durability remain [U].
- The notebook introduction and parts of the benchmark design still say `v5`. The audited code cells, runtime artifacts, and seal use v6.
- Frozen-proof checks covered preservation and calibration. Full certificate replay, a Lean rebuild, and fresh external literature verification were outside this signoff’s scope.
