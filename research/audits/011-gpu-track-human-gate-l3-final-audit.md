## VERDICT: BLOCK / FAIL [V]

First Human Gate approval remains blocked. The committed seal and frozen \(n=11\) artifacts passed integrity checks. Five blockers remain. The sealed rules still leave reachable outcomes undefined, the proof contract conflicts with the infinite-multiplicity path, and the notebook accepts incomplete run bundles.

| Audit 010 item | Disposition | Final finding |
|---|---|---|
| B1 · Eligibility, seal, firewall | **Closed [V]** | Primary CLI authentication unavailable, fallback authorized by Spec 007, v3 seal verified 8/8, and frozen binary diff empty. Verifier runtime provenance is supplied by the brief [L]. |
| B2 · Gates and budgets | **Open [V]** | Rule 0 overrides, Track 1 caps, and G1-only qualification agree. `P0-2` still has reachable per-size fallthroughs. |
| B3 · Benchmark parameters | **Open [V]** | The three-grid workload and primal limits are specified. Benchmark 1 lacks ten reproducible tamper fixtures, and Benchmark 2a leaves gate-driving estimator choices open. |
| B4 · Exact proof contracts | **Open [V]** | The free-offset PSD flaw is closed. G1 has an uncovered square-root boundary, and the global equality contract is incompatible with \(h(n)=\infty\). |
| B5 · Fail-closed execution | **Open [V]** | Cell 2 passes. Cell 3 can omit the CU cap, deadlines remain cooperative, and cumulative accounting and unknown-field coverage are incomplete. |
| B6 · Restart and artifacts | **Open [V]** | Local resume and the requested main-checkpoint controls pass. Cell 4 accepts a genuine incomplete main checkpoint and a missing or empty resume-test checkpoint. |
| O1 · Literature and evidence wording | **Closed [V]** | The novelty claim was removed. `C044` scopes the claim to A3, and `C053` preserves Audit 009’s fallback-eligibility and status-scope caveats. |
| O2 · Register \(4\times9\) | **Closed [V]** | Both benchmark documents include the grid. Exact rational reconstruction reproduced its occupancy bound, cell count, incompatibilities, and tuple count. |
| O3 · Maintainer repository-wide lint | **Closed as a documentation item** | `C054` records Audit 010 and the maintainer’s clean repo-wide lint [V as recorded, L as execution evidence]. This audit’s scoped strict lint passed on 11 files [V]. |

### Audit header

- **`as_of` UTC** `2026-12-09T06:35:48Z`. Scope is Spec 007 v3 and the authorized First Human Gate package on `research/103-gpu` at `a3add781fc8e124d2794b616dccdca0675991b24`. This report supersedes Audits 009 and 010.
- **100% path-firewall compliance [V].** Repository reads and file-oriented Git and lint checks stayed within the authorized scopes. No quarantined debate, decision, or `N_CONFIRM` file was opened, read, stat-probed, grepped, or globbed. The oracle records `confirm_peeks = 1/1`; this audit added zero peeks.
- **Fallback eligibility [V].** Read-only `claude auth status` returned exit 1 and `"loggedIn": false`. Spec 007 §7 authorizes the fallback under that condition. The brief supplies the distinct-family, fresh-context `gpt-6.2-sol` `xhigh` provenance [L]. Provider-side model and effort metadata were outside scope [U]. No subagents were used.
- **Toolchain and writes [V].** Darwin arm64, CPython 3.14.6 and 3.9.6, Git 2.54.0, assay 0.1.0. Zero repository edits. Scratch scripts, fixtures, and outputs stayed under `/tmp/`. This audit used **0 Colab CUs** and launched **zero Phase 0 solver campaigns**. Pre-audit spend and execution history are reported in the package and brief [L].

### Verification details

**Seal and frozen scope.** `assay verify` returned **8 checked, 0 failed** and found the seal committed at `a3add78`. The seal names parent `68d02f1`, records `git_dirty: false`, and was sealed at `06:29:07Z`, after the spec date of `06:25Z`. The working and committed seal hashes both equal `1ba69133e3487c4df26278925af3f814fc5662bdd285399b78c673af9ec99c61`. The v2 seal is byte-identical to its version at `805d583`, and both preceding audits are unchanged from their respective addition commits. Scoped status was empty. The frozen binary diff from `3c3a4b9` was **0 bytes**. The compressed and decompressed certificate hashes and verifier hash matched their references. Structural traversal reproduced **75,790 roots, 801,250 splits, 877,040 leaves, and depth 66**.

**Gate replay.** A 51-case scratch transcription exercised the Audit 010 counterexamples and cap boundaries. `P0-1` routes \(L=10^6,\ T=20\) h to `PASS-CPU-EXTENDED` and \(L=10^6,\ T=73\) h, \(S_{1\%}=0.5\) to `P0-1G`. In `P0-1G`, unknown projections block first, and either `>60` CUs or `>24h` kills the GPU route before the marginal row. The design’s §3.1 includes that subtable. `P0-3B` short-circuits a known G1 hard kill before the census. `P0-3A` qualifies G1 only, with GPU G2 reserved for Spec 008+. Both budget tables reconcile at one core for pre-gate smoke and 18 cores for parallel rows, including the **12 h direct**, **72 h extended**, and **24 h / 60 CU hybrid** limits and the **5 CU base / 7 CU contingency-inclusive** totals.

**Benchmark locks.** Benchmark 1 specifies six \(B_{10}^*\) frames, twelve Huang \(S^*\) walks, and the top-500 Farkas denominator of every HiGHS dual-simplex infeasible attempt. Benchmark 2a specifies the decile score and root-index tie break, `compute_shard_range`, Horvitz–Thompson weights, 5,000 walks with round-robin allocation on reachable sample sizes, capped \(2^{d_r}\), 2,000 bootstrap resamples, and identical pre/post `S_stall` inputs. For Benchmark 2b, exact reconstruction reproduced **54,627,300 / 129,024,480 / 129,024,480** raw tuples for \(4\times9,\ 5\times8,\ 4\times10\). The sealed rank formula gives strides **27 / 64 / 64**, with no repeated rank in any two-million-item arm. The spec requires five timed repeats and includes off-VM serialization and transfer in `T_GPU_e2e`. The primal arm fixes eleven sizes, 150 seconds per size, seed `103400 + n`, the 50-step gradient stop, B1 reference precedence, and right-censored time to first verified target.

**Proof checks.** With \(Y=LDL^\mathsf{T}\succeq0\) and \(G(X)\succeq0\), \(\operatorname{tr}(YG(X))\ge0\). The `c == 0` rule and strict negative interval upper bound defeat the former \(Y=0,c=-1\) case. The planar CM4 zero test is sound. G1 binds the trace to verifier-owned `(grid_id, U_scale, L_target, U2_target)` and `box_id`, names all three replay rules, checks intermediate arithmetic, and counts both invalid and missing witnesses in `r_rej`. The contract requires exact feasible-witness replay for \(D(n)\le U_n\), full root and child coverage for equality, coverage of every equality case for uniqueness, and an open optimal rattler ball with a finite-to-one isometry quotient for infinite multiplicity. Frontier sizing reproduces **16 / 40 / 44 bytes** at depths **80 / 272 / 298**.

### Live tests

| Test | Observed result [V] |
|---|---|
| CPU smoke and GPU requirement | CPU smoke passed on Python 3.14.6 and isolated Python 3.9.6. Grid B counts were **39,988 / 61,726 / 75,790 / 75,114**. `--require-gpu` exited **1** on CPU. |
| CU CLI and restart | `--max-cu 0.5` without a rate exited **2** before creating run artifacts. A supplied test rate triggered exit **2**. A restart retained previously checkpointed estimated CUs and rejected a lower cap. |
| Exact standalone replay | False stored witness `n` exited **1**. Clean checkpoint exited **0**. Zero-byte and self-consistently rehashed false-progress checkpoints exited **1**, the latter on exact prefix replay. |
| Actual local preemption | Killed at cursor **200**. Restart replayed the prefix, processed **1,800** new items, and matched the uninterrupted digest at cursor **2,000**. |
| Wall cap and accounting | A checkpoint with **180 s** prior use under a **120 s** cap exited **2**, after roughly **3.2 s** of new work. With a **50 ms** cap, a slow telemetry command crossed the cap at **84 ms** internally, and a slow telemetry import took **1.40 s** end to end. |
| CPU unknowns | The normal CPU run listed **21** unknowns, including VRAM and precision. The empty-shard test listed unavailable resume parity. Null package versions and `nvidia_smi_raw` were absent from `unknown_fields`. |
| Notebook Cell 2 | Passed on actual `a3add78` with the approved digest and **8/8** inputs. On a path-scoped scratch repository at the same commit, rejected a modified seal, removed entry, wrong digest, and dirty sealed input. |
| Notebook Cell 4 | Passed the clean CPU fixture and printed an `OUT_OF_BAND_RECEIPT_SHA256` that matched an independent hash. Rejected the missing main receipt row and the rehashed zero-byte main checkpoint. **Accepted** a rehashed main checkpoint at cursor **7/400** and accepted both a missing and a zero-byte resume-test checkpoint in rehashed bundles. |

### Blockers

1. **B2 · Complete the `P0-2` partition.** The original missing, above-threshold, rounded-only, and inconclusive-triangle examples now map to `SIZE-UNKNOWN`. An exact feasible witness with certified zero triangles can still fail the strict inactive-contact gap or the declared triangle margin. For example, `min_inactive - 1 == 100*r` fails `SIZE-PASS`, and the size meets none of the listed `SIZE-UNKNOWN` conditions. Make the unknown row the explicit complement of the certified pass and kill rows.

2. **B3 · Lock the inputs and rules that can change the verdict.** Benchmark 1 requires ten deterministic mutations but lists only six mutation categories, with no ten concrete targets and replacements. Benchmark 2a fixes a bootstrap count and seed but leaves the resampling unit, treatment of replicate walks and weights, interval construction, and weighted top-tail boundary undefined. Those choices can change `S_{1%}` and the selected `S_stall`. The deductive arm also needs a fixed rank-to-tuple ordering and exact inference schedule for the promised equal work.

3. **B4 · Repair the equality contract and G1 boundary.** Spec 007 §2.3 requires each local equality leaf to put the full configuration in the similarity class of the same \(A_n^*\), while every other leaf excludes \(D\le U_n\). At the fixed positive diameter \(U_n\), similarity between equality configurations reduces to isometry. The stated contract therefore allows at most one equality class, contradicting the open rattler ball and finite-to-one quotient required for \(h(n)=\infty\). A local proof may establish the lower bound through a certified rigid core while retaining multiple equality configurations. Separately, `NARROW_UPPER` rejects the correct ceiling \(k=0\) at `rem_hi=0` because its strict lower inequality becomes \(1<0\). The witness verifier should also require distinct, in-range pair indices.

4. **B5 · Enforce the promised caps and persist cumulative usage.** Default notebook Cell 3 omits `--max-cu` when the rate is unset, despite the stated 0.5-CU cap. Deadline checks leave telemetry imports, replay, and writes able to run past the cap. The same-process resume test counted current elapsed time again as prior usage, reporting **6.4212 s cumulative** on a fresh **3.2146 s** run. Conversely, two retries of an already-complete shard left its budget checkpoint byte-identical, dropping the first retry’s work from the next retry’s prior usage. Load prior consumption before new work, persist invocation usage independently of shard progress, and enumerate the remaining unknown telemetry.

5. **B6 · Verify the completed run against its expected inventory.** Cell 4 checks the standalone checkpoint process’s exit status, which correctly accepts a valid intermediate prefix for resume. It ignores `completed: false` for a final `PASS` bundle and does not independently require and replay the resume-test checkpoint when that test ran. The final check must enforce expected inventory, completion, and agreement with the recorded run. The printed receipt digest supports subsequent archive verification once retained independently.

### Non-blocking notes

- Live CUDA execution, GPU timing, Drive durability, actual CU debits, and deployed Phase 0 implementations remain [U]. The live checks used CPU controls and local storage.
- Frozen-proof verification in this audit covered hashes, tree structure, and the probe’s algebra checks. The full archived proof replay and Lean rebuild remain outside this audit’s verified scope.
