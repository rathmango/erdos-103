## VERDICT: BLOCK / FAIL [V]

Spec 007 is not ready for First Human Gate approval. The Grid B root counts reproduce exactly, and the frozen \(n=11\) artifacts match `HEAD`. The blockers are incomplete gate logic, unequal benchmark work, underspecified exact witness checks, and checkpoint and manifest failures reproduced on CPU.

| Audit dimension | Verdict | Principal finding |
|---|---|---|
| 1. Literature and reuse | Conditional pass [V] | Primary sources support the main baselines. Several source claims and portability claims need correction. |
| 2. Exact grid and symmetry | Conditional pass [V] | All four clique and orbit counts reproduce. The stability interval includes its upper endpoint, and a smaller valid \(n=13\) grid exists. |
| 3. Benchmark fairness | Block [V] | The planned CPU comparator is strong, but the design does not require equal deductive work or a reproducible primal timing comparison. |
| 4. Gates and holdout | Block [V] | Several gate predicates overlap or leave reachable outcomes undefined. The session cannot certify strict holdout metadata isolation. |
| 5. Proof trust and frozen artifacts | Block [V] | Frozen files pass integrity checks. G1/G2 and generalized proof closure lack exact acceptance rules. |
| 6. Colab starter and execution | Block [V] | CPU smoke passes. CLI restart discards progress, forged progress is accepted, and an empty manifest passes notebook verification. CUDA and Drive behavior remain [U]. |

### Audit header

- **`as_of` UTC** `2026-12-09T05:59:20Z`. **Scope** Spec 007 v1 and the authorized pre-gate materials on `research/103-gpu`, `HEAD` `3c3a4b94cd99eba5737a862827f6433df85dcbf2`.
- **Firewall attestation** I cannot certify 100% compliance with the strict no-stat requirement. The initial unscoped `git status` returned two quarantined pathnames already cited in the spec, with no file contents. No file in either quarantined directory was opened or read, and no holdout data or holdout-specific metadata was returned. Git may have checked holdout worktree metadata during that initial call. Later status and diff checks used explicit path scopes. There is no observed new content peek.
- **Independence** The local role configuration specifies a Codex-family fallback and Gemini-family proposer and abductor. This audit used a fresh conversation and no subagents. The primary login failure is reported in the brief [L]. Spec 007 §7 and the design’s §5 authorize fallback only for quota exhaustion. The dispatch effort and strict firewall are unconfirmed, so this report supplies independently reproducible findings but does not certify the sealed L3 approval requirement.
- **Toolchain and writes** Darwin arm64, CPython 3.9.6 and 3.14.6, Apple clang 21.0.0, Git 2.54.0, and assay 0.1.0. Zero repository files edited. Scripts, fixtures, and run outputs were confined to `/tmp/`. This audit consumed **0 Colab CUs** and launched no Phase 0 solver campaign. Earlier spend of 0 CUs is reported in the brief [L].

`[V]` denotes checks made in this session within the stated scope. `[L]` denotes an unreplayed report, `[S]` secondary evidence, `[E]` an estimate, and `[U]` an unknown.

### 1. Literature and code reusability

| Ledger | Independent result |
|---|---|
| `C041–C042` | [V] Verified the base commit locally. The Lean build, Comparator results, and registry status remain [L] in this audit. The indexed problem statements support the formulations, but live problem pages were inaccessible, so current proof-claim counters remain [U]. [Erdős #99 statement](https://www.erdosproblems.com/latex/99), [Erdős #103 indexed statement](https://www.erdosproblems.com/search_bib/Er94b/open) |
| `C043` / A5 | [V] Verified the displayed candidates and attributions, including \(n=10,12,13,16,21,22,29\), and proof annotations through \(n=8\). The table does not establish worldwide proof status or supply full-precision references for every entry. Write the \(n=12\) expression as a **candidate squared diameter**, \(5+2\sqrt3\). [Friedman’s table](https://erich-friedman.github.io/packing/maxmin/) |
| `C044` / A3 | [V] The publisher gives **585–595**, correcting **485–495** in both the survey and ledger. The abstract confirms the geometry relationships and upper bounds through 30 points. The derivative-free method is corroborated by B1. The A3 full text remained [U]. [Publisher record](https://link.springer.com/article/10.1007/s11590-010-0185-y), [B1 §2](https://arxiv.org/html/2601.05943v2#S2) |
| `C045–C046` / B1–B2 | [V] B1 gives squared ratios `12.88924`, `17.77499`, `19.05398`, `25.92460`, and 3D `4.16578`. Table 1 **rounds upward** to five decimals. B1 uses unmodified SCIP and Xpress, cites SCIP 10.0, and omits per-result solver attribution and dual-bound results. B2 Appendix B.8 reports squared ratios approximately `12.889266112` and `4.165849767`. These are primal comparisons. [B1 §§1–2](https://arxiv.org/html/2601.05943v2), [AlphaEvolve Appendix B.8](https://arxiv.org/html/2506.13131v1#A2.SS8) |
| `C047` / C1 | [V] The roughly \(10^3\) speedup uses CPU interval arithmetic without subdivision as its comparison. Against McCormick, CPU is faster below four dimensions in the reported scaling experiment, the GPU method closes the \(d=5\) case within one hour while CPU times out at two, and both time out at \(d=6\). The constrained test in §4.3.2 is two-dimensional. These results support skepticism about naive Cartesian subdivision. They do not establish a general impossibility at 16–20 dimensions. [C1 §§4.1–4.3](https://arxiv.org/html/2507.20769v1#S4) |
| `C048` / C2 | [V] The 11 test functions have box constraints, and the 10,000-variable demonstration is for Levy. The compact host frontier is documented. `C048` overstates the absence of symmetry. Rastrigin and Ackley are invariant under coordinate permutations on their respective boxes. The geometric \(S_n\times E(2)\) action is a distinct issue. [C2 §4 and SI Appendix A](https://arxiv.org/pdf/2507.01770) |
| `C049–C050` | C3’s comparison remains [S] and its quantitative results [U]. [V] Colab documents variable resources, GPU availability, and timeouts, with up to 24 hours for Pro+ given sufficient units. Treat 12 hours as general guidance subject to availability. This host reported 18 logical CPUs. Model and RAM inventory were not independently confirmed. [Colab FAQ](https://research.google.com/colaboratory/faq.html#resource-limits) |

**Historical scope.** Huang’s primary paper reports the \(n=9\) result, 15,873 roots and 27,132 leaves, and explicitly describes the \(n=10\)–20 configurations as upper-bound witnesses. The paper was checked this session [V]. Prior independent replays, rigidity radii, historical stress tests, and Lean claims in `C029–C041` remain [L] where unreplayed here. The \(n=11\) receipt and certificate structure were checked independently below. [Huang §§3–4](https://hexagonmath.org/pdf/2612.00404v1)

**Code and counts.** `wc -l` confirmed 695 lines for `verify_n11_certificate.py`, 1,558 for `cycle30_h2_killtest.py`, and 1,310 for `VM.lean`. The survey’s other generator and soundness-module line counts remain [L] because those files were outside the allowlist. `C052` incorrectly describes the Python Farkas verifier as reusable as-is for general \(n\). Lines 451–460 decode pair indices using `divmod(code // 2, 11)` and enforce `j < 11`. The separation calculation is reusable once the index encoding and validation are generalized.

### 2. Clean-room Grid B and \(n=13\) cliff

I ran a stdlib-only script importing zero author code. It calculated rectangle distance extrema with exact rationals, enumerated cliques by neighbor-set intersection, and independently counted each group element’s fixed sets.

For Grid B, the normalized cell dimensions are \(1/4\) and \(7/32\). For absolute column and row offsets \(a,b\), the squared-distance extrema in units of \(U^2/1024\) are
\[
m=64(a-1)_+^2+49(b-1)_+^2,\qquad M=64(a+1)^2+49(b+1)^2.
\]
These formulas give the exact spectrum for every cell pair. The two-anchor upper caps in the same units are \(113,260,305,452,505,697,848,1040\), each with multiplicity four. For \(q=1/D^2\), the maximal interval preserving the specified pool and graph is **\((113/1024,\,65/256]\)**, or \(D^2\in[256/65,\,1024/113)\). At the lower endpoint four anchor-adjacent cells enter. At the upper endpoint equality still passes the closed distance test. Immediately above it, cells and edges are lost. The stable pool has **28 cells** and **54 incompatible pairs**, all from minimum separation exceeding the diameter cap. `C051` gives a valid open subinterval, but its upper endpoint is not sharp.

| \(n\) | \(k\) | Cliques | Fixed by \(r_x,r_y,r_{xy}\) | Orbits of sizes \(1,2,4\) | Canonical roots | Legacy roots | Excess |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 9 | 7 | 159,952 | 0, 0, 0 | 0, 0, 39,988 | 39,988 | 39,988 | 0 |
| 10 | 8 | 246,246 | 406, 182, 70 | 6, 320, 61,400 | 61,726 | 72,658 | 10,932 |
| 11 | 9 | 303,160 | 0, 0, 0 | 0, 0, 75,790 | 75,790 | 75,790 | 0 |
| 12 | 10 | 299,728 | 476, 196, 56 | 0, 364, 74,750 | 75,114 | 85,888 | 10,774 |

**Legacy symmetry proof.** `cycle30_h2_killtest.py:960–991` keeps the upper-half majority and then minimizes under \(r_x\). With odd \(k\), \(r_y\) exchanges strict majorities, and \(r_x\) preserves the majority. A nonidentity reflection or half-turn has only two-cycles on these cells, so no odd subset is fixed. Exactly one representative survives per orbit. With even \(k\) and `ucnt == k/2`, both vertical orientations survive the majority test. The legacy rule keeps one representative per \(\langle r_x\rangle\) suborbit. It therefore keeps two unless \(r_yS\in\{S,r_xS\}\). There are 11,058 tied orbits at \(n=10\) and 10,900 at \(n=12\), with 126 single-representative exceptions in each. The excesses are 17.71% and 14.34%. Coverage is preserved.

**Exact \(L_{12}\).** Let \(N=2^{50}\). Binary search on the integer predicate \(N-5m>0\) and \((N-5m)^2>12m^2\) gives \(L_{12}=\mathbf{133{,}020{,}603{,}725{,}856}\). The two squared residuals at \(L_{12}\) and \(L_{12}+1\) are respectively `6,464,802,024,469,504` and `−1,335,661,347,084,467`, with both unsquared differences positive.

| Grid | \(\mathrm{diag}^2/U^2\) | Pool at \(q=100/993\) | Incompatible pairs | Raw distinct 11-tuples | One point per cell justified |
|---|---:|---:|---:|---:|---|
| \(4\times8\) | \(113/1024\) | 32 | 54 | 129,024,480 | No |
| \(5\times8\) | \(2249/25600\) | 32 | 41 | 129,024,480 | Yes |
| \(4\times10\) | \(149/1600\) | 32 | 56 | 129,024,480 | Yes |
| \(4\times9\) | \(65/648\) | 30 | 30 | 54,627,300 | Yes |

The published \(n=13\) candidate squared diameter lies between 9.930 and 9.931. Grid B fails the one-point condition at that candidate cutoff. With anchors \((0,0),(1,0)\), the points \((257,223)/1024\) and \((511,1)/1024\) lie strictly inside the same cell, and all six squared distances lie in \([100/993,1]\). The pair’s squared distance is \(14225/131072\). This is a counterexample to the cell-occupancy inference at the benchmark cutoff. The \(4\times9\) grid remains valid even at \(1/9.931\), refuting the unrestricted “minimum valid grids” claim. Its middle row requires full group canonicalization. The \(4\times10\) action on 11-cell subsets is free. Both proposed replacement grids need rational bounds or a scale divisible by five, since the legacy integer-grid divisibility assertion fails at \(U=2^{25}\). [Huang Table 4](https://hexagonmath.org/pdf/2612.00404v1)

### 3. Benchmark design fairness

- **Benchmark 0** is a hardware smoke probe. Spec 007 §3 correctly uses `CPU-C++18` for the proof-speed comparison. The starter cannot establish that comparison. It measures GEMM, all-pairs arithmetic, and one serialized 16 MiB transfer size. The design also promises directed-rounding and \(5\times5\) kernel measurements that the starter does not implement. Record the effective matmul precision, transfer-size curve, CPU-visible timing, and GPU memory use before interpreting the FP64 ratio or choosing a kernel.
- **Benchmark 1** needs two clocks. Replay immutable certificates with the same tree and inference rules for exact parity and verifier throughput. Measure generation plus replay independently for proof-production throughput. An optimized generator may produce a different valid tree. Comparing its search time against Python receipt replay would confound those costs. Seal the Huang inputs, the 500-subtree selection and tie rule, Farkas attempt denominator, and stress fixtures. The survey’s claim of “100% soundness” does not follow from finite parity tests (`design:30–40`, `Spec 007:49–60`).
- **Benchmark 2a** has no fully specified estimator. The spec calls for depth-0 coverage and conditional sampling of split roots. The design lists 1,000 sampled roots per size. Freeze the strata, inclusion weights, hard-root allocation, trees and splits held fixed for cut comparisons, treatment of censored walks, uncertainty on \(S_{1\%}\), and runtime calibration by depth and leaf type. Bootstrap intervals do not account for a rare stall that the sample never visits. The two stated radius lower bounds have ratio \(322256/64001\approx5.0352\), not \(5.8\) for the \(n=12\) versus \(n=10\) comparison.
- **Benchmark 2b deductive** explicitly includes both device transfer directions and exact CPU replay. The workload is unequal as written. GPU adds FBBT to clique screening, while the CPU baseline is described as a bitboard screen. Require equivalent inference budgets and output semantics. Time tuple generation, packing, dispatch, transfers, witness decoding, exact replay, rejected-witness fallback, and any transfer from Colab to the local verifier on the critical path. Prespecify the tuple ranks, grid allocation, ordering, and the median-of-three rule. Include direct CPU clique enumeration as a baseline for the claimed benefit of screening raw tuples. Screening throughput alone cannot estimate \(L_{\mathrm{est}}(13)\).
- **Benchmark 2b primal** can use B1 and A5 for solution quality. A hardware speed claim needs a timed CPU run with per-size budgets, starts, formulation, solver settings, stopping conditions, and time to first **verified** target. B1’s Table 1 value \(T\) implies a reported pre-ceiling value in \((T-10^{-5},T]\). `T + 10^-5` admits a result almost \(2\times10^{-5}\) worse than that value. Label it a display-based tolerance or tighten it. Ten-digit coordinates alone do not guarantee \(10^{-9}\) accuracy in the squared ratio. For A5, use replayable coordinates, an exact expression, or a justified enclosure. A strict improvement needs to beat the reference’s lower endpoint by the declared margin. Rounded displays and missing coordinates cannot establish a \(10^{-9}\) record. [B1 Table 1](https://arxiv.org/html/2601.05943v2#S2.SS2), [Friedman’s table](https://erich-friedman.github.io/packing/maxmin/)

### 4. Gate logic, unknowns, and holdout

| Gate | Verified defect in Spec 007 §4 |
|---|---|
| `P0-0` | Exact parity and zero false exclusions with 97.9% Farkas recovery trigger neither outcome. Missing inputs, empty recovery denominators, and timeout are also undefined. Specify which earlier-numbered probes can run before calibration. |
| `P0-1` | The design’s CPU trigger omits the spec’s integrity guard. Missing `S_{1%}`, leaf or time estimates, and incomplete census coverage have no defined route. Estimates and hard resource caps need explicit precedence when one routing threshold passes but the other resource would exceed its cap. |
| `P0-1M` | The post-cut CPU route drops the unresolved-box and depth-cap guard. A 3× reduction with \(L_{\rm est}=3\times10^8\) simultaneously meets the marginal and hard-kill predicates. The 72-hour cap appears in the kill conditions but is absent from the earlier eligibility predicate. |
| `P0-1G` | The spec says to kill if P0-3 “fails,” while the design permits a marginal re-spec. P0-3 also requires closure of \(n=10\) or \(12\). If both sizes depend on this authorization for closure, the route deadlocks. Separate qualification of the screening engine from authorization of the \(n=13\) campaign. |
| `P0-2` | “Every evaluated candidate” can produce a kill from an incomplete or empty denominator. Unknowns can occur at any size. Exact positive counts apply to the named witnesses. A pinned proof for \(n=21,22\) also lacks a budget route in §6. |
| `P0-3` | A run at \(4\times\) with a false exclusion meets both the marginal and hard-kill predicates. A sound \(6\times\) result with neither prerequisite size closed meets neither. The design omits the spec’s \(L_{\rm est}(13)>2\times10^8\) hard kill. The leaf estimator, zero-witness denominator, rerun accounting, and outcomes for missing GPU metrics are undefined. |
| `P0-4` | Missing references, uncertain CU spend, and a result that first meets the quality targets after the cap lack an explicit outcome. Probe 0.4a has a 2.5-CU cap, while P0-4 uses 5 CUs and the initial Colab allocation already sums to 5 CUs across arms. The possible 2-CU retest has no reconciled total. |

**P0-2 is also non-discriminating for rounded rational inputs.** Huang’s Table 4 already reports the unit-triangle counts for its \(n=10,\ldots,20\) witnesses as **2, 1, 7, 2, 1, 2, 1, 5, 3, 12, 2** [V as published]. A certified witness with a triangle and diameter at most \(U_n\) gives \(D_\triangle(n)\le U_n\) for that fixed threshold. Conversely, any distinct rational planar coordinates are equilateral-triangle-free. A nondegenerate equilateral triangle of rational squared side would have irrational area, whereas a rational-coordinate determinant gives rational area. Normalizing by minimum distance preserves that property. A rounded B1 configuration can therefore pass the triangle-count screen by construction while giving no evidence of a useful pinned gap. Lock a certified \(U_n\), record the known counts, and specify what new evidence the probe must produce. [Huang Table 4](https://hexagonmath.org/pdf/2612.00404v1)

**Holdout and seal.** `research/oracle.md:19–24` and `Spec 007:41–43` agree that `N_CONFIRM` is spent and quarantined at `confirm_peeks = 1/1`. The initial Git metadata caveat is recorded in the header. `assay verify` returned **7 checked, 0 failed**, with **`NOT COMMITTED`** for the anchor. The seal records a dirty worktree, and its timestamp precedes the spec’s displayed date. Before execution, commit the corrected spec and seal, and bind the oracle snapshot, external reference inputs, deterministic workloads, and comparator configuration. Publish a decision table with hard-stop precedence and an explicit `[U]` outcome for unavailable measurements, unretrieved coordinates, incomplete coverage, and censored results (`I4`, `I5`, `I6`).

### 5. Exact proof trust and frozen \(n=11\)

**Frozen artifacts [V].** Scoped `git status` and `git diff HEAD` were empty for `proofs/n11_exact/`, `N11Gate2/`, `Erdos103/`, `Challenge.lean`, `Solution.lean`, `paper_n11/`, and `experiments/cycle30_*`. The compressed certificate, decompressed certificate and verifier hashes matched the published values. A separate structural parse reproduced 75,790 roots, 801,250 splits, and depth 66, with the following leaf breakdown.

| Leaf type | Count |
|---|---:|
| Interval | 281,255 |
| Farkas dual | 467,159 |
| Anchor cone | 128,574 |
| Local rigidity | 52 |
| **Total** | **877,040** |

The anchor counts are 80,271 and 48,303. The local frame counts are 9, 2, 6, 7, 14, and 14. The archived `348.139 s` rounds to `348.1 s` and corresponds to 2,519.2 leaves/s. It is an archived timing. The optional full replay of the frozen verifier was still running at the cutoff [U]. This audit independently verified the structural counts and hashes, and did not rebuild Lean.

**VM capacity [V].** `N11Gate2/VM.lean:614–630` gives total widths, including the three opcode bits, of 40, 35, 42, 54, and 38 bits for `OP_A3`, `OP_SPLIT_CUT`, `OP_EMPTY`, `OP_CONE1`, and `OP_FARKAS_TERM` respectively. Four-bit point fields can encode 16 slots. `OP_CONE1` has a separate one-bit selector for the two anchors. An 8-bit compact pair-bound encoding has capacity for \(2\binom{16}{2}=240\) codes. The current state is `State11T`, and `OP_LOCAL` actually contains ten labels. A redesigned local payload takes \(8+4n_{\rm core}\) bits with eight frames. It takes 60 at 13 labels, 64 at 14, and 68 at 15. A 64-bit word only extends that layout through 14 labels. New types, decoders, coefficient range checks, and soundness lemmas are required. Leaf count alone cannot guarantee the stated Lean export or checking budget.

**Layer 0 → 1 → 2.** The zero-trust rule is sound in intent. The following obligations are missing from `Spec 007:37–40,91–105` and `design:95–138`.

- **G1** needs a versioned contraction trace binding the exact input box, pair and axis, cutoff, inference rule, and output. The CPU must derive each outer bound and strict exclusion with integer or rational arithmetic. An invalid or missing witness must preserve the box or trigger exact fallback. Specify canonical root coverage and verify every omitted root and child.
- **G2** needs an exact distance-to-Gram map and a certificate valid throughout the bounded region. For a PSD separator, verify the rational matrix factorization with nonnegative pivots and the strict separating inequality across the region. Planarity additionally requires rank at most two. PSD alone admits higher-rank embeddings. Rank-based cuts need a certified minor identity and a strict interval or polynomial contradiction. Freeze overflow and widening rules for every arithmetic path.
- **Global claims** need a locked target, a feasible upper-bound witness, exhaustive coverage, and distinct obligations for optimality and multiplicity. Krawczyk local existence or uniqueness cannot establish \(h(n)\). Dual-blind parity checks deterministic proof claims on locked inputs. A sample and a matching aggregate count cannot establish coverage. The proposed fixed 16-byte frontier record also needs a specified long-path encoding, given the historical depth beyond 250 in `C033` [L].

### 6. Colab starter, code review, and execution

| Test | Result [V] |
|---|---|
| Normal and `-B -I -S` smoke from `/tmp/`, Python 3.9.6 | Both fail at `int.bit_count()` (`probe:617`). Declare Python 3.10+ or provide a compatible implementation. |
| Normal and `-B -I -S` smoke, Python 3.14.6, shard `0/4` | Both exit 0. Same four root counts, same rolling digest, and resume parity at item 217. Both process `[0,400)` within `[0,18779)`, with 400 pruned and 0 surviving. Six declared GPU/CU fields are null. |
| `-B -I -S` full mode, CPU, one shard | Exit 0. Processes `[0,2000)` of `[0,75114)`, with 2,000 pruned and 0 surviving. Resume parity at item 1,017. This is a bounded prefix. |
| Shard and arithmetic controls | 2,950 small partition cases covered all indices exactly once. `shard_id=4, num_shards=4` exits 1. Seven nonterminal resume offsets reproduce the baseline digest. In 3,000 rational feasible-point propagation cases, every point remained in its output box, including 601 strict contractions. |
| Checkpoint tamper and restart | A forged terminal cursor, false counts, and digest `fake` were accepted as complete. CLI orchestration overwrote a pre-existing checkpoint. An empty shard reported a successful preemption test after one nominal item. |
| Notebook integrity and CU controls | All four cells compile. The local fallback raises `FileNotFoundError` when `nvidia-smi` is absent. A report-only tamper was rejected, but an empty artifact map and a rehashed report with a conflicting top-level digest passed. `--cu-per-hour nan` exits 0, emits nonstandard JSON `NaN`, and drops the CU field from the unknown count. |
| Seal and hygiene | `assay verify` passed 7/7. Allowlisted `assay lint --strict-repo` returned clean across 12 scanned files. Repository-wide lint remains [U] because the unscoped command reads quarantined paths. |

**Line review.**

- **Telemetry and transfers (`probe:170–417`).** CUDA detection supports Torch and CuPy, but only Torch executes the GPU benchmarks. The CLI still exits `PASS` when required GPU metrics are absent. The Torch path uses warmup, synchronization, correct byte accounting, and separate pinned H2D/D2H measurements for serialized copies. It does not measure overlap or real witness traffic. GEMM settings are unpinned, so the ratio classifies this configured workload and can vary with TF32 settings. The largest differential tensor alone is about 736 MiB, before another copy, the square temporary, and the distance tensor. These are allocation-heavy framework operations. CUDA execution, memory behavior and runtime telemetry remain [U]. [PyTorch CUDA semantics](https://docs.pytorch.org/docs/main/notes/cuda.html#tensorfloat-32-tf32-on-ampere-and-later-devices)
- **Geometry and primal handoff (`probe:424–810,996–1151`).** Gap and reach extrema and outward square-root rounding are sound for the validated box inputs. The \(L_{12}\) proof and frozen \(n=11\) modular identities reproduced. The Torch update has the expected repulsive sign for separation violations and attractive sign for the soft farthest-pair term. It is a heuristic pairwise descent with a different CPU fallback. The exact bound \(\max d^2/\min d^2\) is valid for distinct integer coordinates. The checker does not validate literal integer types, uses removable assertions, and serializes only extrema and summaries. A downstream verifier cannot reconstruct the points from the artifacts. Preserve the integer coordinates and replay them independently. Report degenerate, nonfinite, and unrecoverable candidates explicitly.
- **Shards and persistence (`probe:106–153,817–989`).** The quotient/remainder partition is a bijection over index ranges. The rolling digest is independent of the interruption point on a genuine checkpoint. Local file replacement uses `fsync` and `os.replace`, with best-effort directory sync. The externally visible CLI unlinks checkpoints before work, and the notebook generates a new run directory. Resume state lacks cursor bounds, counter consistency, input hashes, and prefix verification. Drive durability remains [U].
- **Execution and provenance (`probe:1159–1278`, `notebook:22–123,130–132`).** The notebook permits an empty repository URL and bypasses the pin. Its clone path asserts only that the pin is nonempty and does not verify the actual checkout and seal before running. The manifest inventories current directory files, can include stale outputs, omits a sealed input set, and is self-referential as an integrity authority. The notebook iterates whichever artifacts are declared and does not cross-check the mandatory report digest or schema. Archiving only the two instructed JSON files can also omit manifest-listed checkpoints. CPU output correctly signals several absent GPU measurements, but misses other required null or skipped fields. No entry point enforces the time or CU caps.

### Blockers

1. **Resolve audit eligibility and timestamp the preregistration.** Reconcile the fallback rule with the reported login failure, obtain a fresh strictly scoped audit under the corrected rule, and commit the updated spec and seal before execution.
2. **Make the gate outcomes exhaustive and mutually exclusive.** Resolve every case in §4, lock the control flow across documents, make P0-2 discriminating at a fixed certified threshold, and reconcile all wall-clock, CPU-hour, and CU budgets.
3. **Seal like-for-like benchmark protocols.** Lock comparators, workloads, resource accounting, censoring, and precision references. Match the inference work across CPU and GPU and include all verified work in the timing window.
4. **Specify the exact proof contract.** Seal G1/G2 witness schemas, exact arithmetic and rank checks, fallback handling, exhaustive proof coverage, and the distinct evidence required for \(D(n)\) and \(h(n)\).
5. **Make Colab execution fail closed.** Verify checkout and seal, require a working GPU benchmark backend in Colab mode, validate finite CU inputs, implement the budget stops, and export independently replayable integer witnesses.
6. **Repair resume and receipt integrity.** Retain real progress under a stable run directory, bind checkpoints to immutable inputs, validate resume state, and verify the required artifact set against an independently retained digest or receipt.

### Non-blocking observations and recommendations

1. Correct the source, interval, and portability claims in `C043–C052`. Keep novelty, feasibility probabilities, projected GPU speedups, and automatic Lean capacity estimates at their supported evidence levels.
2. Register the \(4\times9\) alternative if the benchmark will support a claim about the grid cliff or GPU necessity across grid choices. The two originally selected grids remain valid at the stated candidate cutoff.
3. Have a firewall-authorized maintainer perform repository-wide strict lint. The accessible-scope result above cannot establish repository-wide hygiene.
