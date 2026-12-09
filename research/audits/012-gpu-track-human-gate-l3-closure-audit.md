## VERDICT: BLOCK / FAIL [V]

First Human Gate approval remains blocked. Spec 007 v4 closes the gate partition and exact proof contract findings. Three blockers remain in benchmark reproducibility, budget accounting after interruption, and notebook validation of the budget ledger.

| Item | Disposition | Finding |
|---|---|---|
| B1 · Eligibility, seal, frozen scope | **Closed [V]** | Primary CLI authentication unavailable. The v4 seal passed 8/8 checks. Prior seals and audits are preserved, and the frozen diff is 0 bytes. |
| B2 · Gate partition | **Closed [V]** | `SIZE-UNKNOWN` is the exact complement of the two certified outcomes. Gate precedence and budget boundary controls passed. |
| B3 · Benchmark locks | **Open [V]** | `T10` is a no-op on the frozen certificate. Benchmark 2a leaves the full-census bootstrap underspecified, and Benchmark 2b permits different physical tuple sets under different cell orders. |
| B4 · Exact proof contracts | **Closed [V]** | Rigid subcores support the global diameter lower bound. G1 covers the zero-remainder ceiling and requires distinct in-range indices. |
| B5 · Execution and budget | **Open [V]** | Fresh accounting, completed retries, startup rejection, the tight deadline, and Cell 3 passed. A killed retry lost its accrued usage. |
| B6 · Notebook artifact verification | **Open [V]** | Cell 4 rejected all requested checkpoint tamper cases. It accepted a rehashed zero-byte budget ledger. |
| O1 · Literature and evidence wording | **Closed [V]** | The unsupported novelty claim remains removed. `C044` scopes the claim to A3, and `C053` preserves Audit 009’s caveats. |
| O2 · `4×9` grid | **Closed [V]** | Both benchmark documents register it. Exact reconstruction gives diagonal squared `65/648`, 30 valid cells, 30 incompatibilities, and 54,627,300 raw tuples. |
| O3 · Maintainer strict lint | **Closed as documented** | `C054` records the maintainer’s repository-wide lint [L]. This audit’s scoped strict lint passed on 12 files [V]. |

### Audit header

- **`as_of` UTC** `2026-12-09T06:49:38Z`. This audit supersedes `009`–`011` and covers committed Spec 007 v4 on `research/103-gpu` at `62f8b6f9620a78970df321e9235d5b8c206c7585`.
- **100% path-firewall compliance [V].** Repository file access stayed within the authorized scope. No quarantined debate, decision, or `N_CONFIRM` artifact was opened, read, stat-probed, searched, or globbed. The oracle records one spent confirm peek. This audit added zero.
- **Fallback eligibility [V].** Read-only `claude auth status` returned exit `1` and `loggedIn: false`, satisfying Spec 007 §7. The brief supplies the distinct-family, fresh-context `fallback_verifier_1` provenance and `xhigh` effort [L]. Provider-side runtime metadata was outside scope [U]. Zero subagents.
- **Toolchain and writes [V].** Darwin arm64, CPython 3.14.6 and 3.9.6, Git 2.54.0, and assay 0.1.0. Zero tracked repository edits. Scratch work stayed in `/tmp/`. This audit spent **0 Colab CUs** and launched **zero Phase 0 solver campaigns**. Package history reports the same pre-audit totals [L].

### Verification details

**Seal and frozen scope.** `assay verify` reported `8 checked, 0 failed`. The working seal and committed blob matched the pinned SHA-256 `6b6540b3a6401eff2c4c740456679d2c2f9d33e2e8a1faeb8c8d91352aeff836`. The seal was added at `62f8b6f`, records pre-seal parent `14bbb37` and `git_dirty: false`, and was sealed at `06:42:16Z` after the spec date of `06:38Z`. Scoped status was clean. Scoped history showed addition-only entries for the v2 and v3 seals and Audits `009`–`011`. The frozen binary diff from `3c3a4b9` was **0 bytes**. Certificate and verifier hashes matched their locked references. Structural traversal reproduced **75,790 roots, 801,250 splits, 877,040 leaves, and depth 66**.

**Gate and proof regressions.** The 96-case `P0-2` control returned `SIZE-UNKNOWN` at `min_inactive - 1 == 100*r`, `delta_cert == 0`, and equality at the triangle-margin boundary. Aggregate controls returned pass with a certified pass, hard kill with `13/13` kills, and hold with an unknown and no pass. The `P0-0` prerequisite, `P0-1` route boundaries, G1-only `P0-3A` qualification, `P0-3B` known-kill short circuit, and `P0-4` Rule 0 precedence passed. The direct, extended, and hybrid caps remain `12 h`, `72 h`, and `24 h / 60 CU`. Phase 0 totals are `5 CU` base and `7 CU` with contingency.

For an embedded rigid core \(Y\subseteq X\), the local lower bound \(D(Y)\ge U_n\) gives \(D(X)\ge U_n\). Full equality-case coverage can establish one isometry class. An open optimal rattler ball with a finite-to-one isometry quotient can establish infinitely many. Both are compatible with \(D(n)=U_n\). The G1 ceiling predicate matched exact integer square-root controls, including `rem_hi == 0` with `k_int == 0`. Spec §2.3 requires distinct in-range indices for every step and `terminal_pair`. The G2 zero-offset rule remains intact.

**Benchmark controls.** Targeted archived-verifier checks rejected nine distinct mutations, `T1`–`T9`, covering both `L_11` shifts, the polynomial edit, both split edits, both Farkas edits, the cone sign flip, and the local label swap. Benchmark 2a locks the weighted root and within-root walk resampling unit, `B = 2,000`, percentile endpoints `[sorted[50], sorted[1950]]`, fractional boundary weight \(K-W_{\rm prev}\), and the inclusive ranked prefix for `S_stall`. Benchmark 2b’s `unrank_lex` is a bijection on ordered cell IDs by the binomial prefix counts. The strides `27 / 64 / 64` yield no repeated rank in any two-million-rank arm. Pass 0 fixes the 55 free-cell pairs in lexicographic order. The two propagation sweeps fix pair order, contraction order, and early stops.

### Live tests

| Test | Observed result [V] |
|---|---|
| Fresh CPU `--test-resume` | Exit `0`. Resume parity passed. Elapsed and reported cumulative time both `6.2164 s`. Ledger recorded `6.217576 s` at invocation `1`. All five null `pkg_*` fields and `nvidia_smi_raw` appeared among 27 unknowns. |
| Two retries of a complete shard | Both exited `0` with zero newly processed items. The main checkpoint stayed byte-identical. Ledger advanced to `10.726230 s` at invocation `2` and `15.141429 s` at invocation `3`. |
| Exhausted and tight budgets | Prior `180 s` under a `120 s` cap exited `2` at `startup_prior_budget` in `0.136 s`, before telemetry or compute. The `0.05 s` control exited `2` in `0.188 s` end to end. The same cap interrupted a controlled `1.25 s` telemetry import and exited `2` in `0.122 s`. |
| Interrupted completed-shard retry | `SIGKILL` after `0.505 s` left both budget and checkpoint bytes unchanged. The next invocation entered telemetry with only `0.200 s` of recorded headroom. |
| Notebook Cells 2 and 3 | Cell 2 passed on the actual pinned commit and digest with 8/8 sealed inputs. Cell 3 rejected the default unset CU rate before launching a subprocess. |
| Notebook Cell 4 clean control | Passed both completed checkpoint replays and witness replay. The printed receipt digest matched an independent hash. |
| Notebook Cell 4 checkpoint tampering | Rejected a genuine rehashed `7/400` main prefix, a rehashed zero-byte resume checkpoint, and a missing resume checkpoint with `TEST_RESUME=True`. It also rejected a mismatched main digest. |
| Notebook Cell 4 ledger tampering | **Accepted** a zero-byte `budget_ledger.json` after updating the manifest and receipt hashes, then printed a fresh receipt digest. The probe rejected the same ledger on restart with a JSON parse failure. |

### Blockers

1. **B3 · Finish locking the benchmark inputs and estimator.** In the frozen certificate, root `0` is an implicit interval leaf. `global_tree.nontrivial` has no `"0"` entry, so the specified deletion changes nothing. Target an explicitly stored root and specify the exact JSON edit. Restore the binding `L_est` formula and define the bootstrap strata and draws for the `|S_split| <= 5,000` branch. Lock the cell-to-ID order for each deductive grid. On `4×9`, the first selected physical tuple under x-major numbering has rank `21,975,612` under y-major numbering. That rank is outside the stride’s residue class, so the two numberings produce different workloads.
2. **B5 · Account for interrupted invocations.** The ledger persists at handled exit or during final artifact writes. A kill before either point can leave the ledger and an already-complete checkpoint unchanged. Persist or reserve usage so a restart accounts for interrupted work before starting telemetry or compute.
3. **B6 · Validate the budget ledger before accepting a completed bundle.** Cell 4 checks the ledger’s hash and byte count but never parses it. Require a valid ledger schema, finite nonnegative usage, and agreement with the report’s invocation and budget fields before issuing the receipt digest.

### Non-Blocking Notes

- Live CUDA execution, GPU timing, Drive durability, actual CU debits, and deployed solver performance remain [U]. The runtime controls used local CPU smoke fixtures.
- Frozen proof checks covered hashes, structure, probe algebra, and targeted archive-verifier controls. A full archived proof replay and Lean rebuild were outside this audit’s verified scope.
