## VERDICT: BLOCK / FAIL [V]

First Human Gate approval remains blocked. The committed seal and frozen \(n=11\) artifacts passed integrity checks. Five blockers remain open. In particular, the proposed Gram-PSD rule can certify a false exclusion, and the notebook accepted a modified seal and an incomplete run receipt.

| Audit 009 item | Disposition | Re-audit finding |
|---|---|---|
| B1 · Eligibility, seal, firewall | RESOLVED [V] | Primary CLI login unavailable, fallback authorized by both documents, committed seal verified 8/8, and frozen diff empty. |
| B2 · Gates and budgets | OPEN | Original speed and reduction examples now route correctly. Gate precedence, per-size outcomes, and CPU time limits still conflict. |
| B3 · Like-for-like benchmarks | OPEN | Two clocks, equal-work requirements, and replayable quality references are specified. Several workload and analysis choices remain unsealed. |
| B4 · Exact proof contracts | OPEN | `g2_cut_v1` admits a false exclusion. G1 input binding and global proof coverage remain underspecified. |
| B5 · Fail-closed Colab execution | OPEN | CPU rejection and basic validation passed. Cell 2 trusts a mutable seal, and the budget checks are cooperative. |
| B6 · Restart and artifact integrity | OPEN | Real restart and prefix replay passed. Cell 4 accepted a missing checkpoint receipt entry and a zero-byte checkpoint. |
| O1 · Literature, geometry, portability, evidence tags | OPEN | The requested numerical and source corrections check out. Unsupported novelty and prior-audit eligibility wording remain. |
| O2 · Register \(4\times9\) | RESOLVED [V] | Both benchmark documents include \(4\times9\), and exact reconstruction confirms its counts and occupancy bound. |
| O3 · Maintainer repository-wide lint | OPEN | Exact-file strict lint passed on 10 files. Maintainer-wide verification remains [U]. |

### Audit header

- **`as_of` UTC** `2026-12-09T06:19:39Z`. **Scope** `research/103-gpu`, `HEAD` `805d5838928e8a72dbacdc2269fa1fd73cc16571`, Spec 007 v2 and the authorized First Human Gate materials. This report supersedes Audit 009.
- **100% path-firewall compliance [V].** All repository file reads, status checks, diffs, and lint scans stayed within the supplied scopes. No file in the quarantined debate, decision, or `N_CONFIRM` locations was opened, read, stat-probed, grepped, or globbed. The sealed oracle records `confirm_peeks = 1/1` [V as recorded]. This audit added zero peeks [V].
- **Fallback eligibility [V].** Read-only `claude auth status` returned `"loggedIn": false`. Spec 007 §7 and the design §5 both authorize `fallback_verifier_1` for that condition. The dispatch brief supplies the distinct-family `gpt-6.2-sol` `xhigh` provenance [L]. Provider-side model and effort metadata were outside the allowlist. The audit used the supplied fresh context and no subagents.
- **Toolchain and writes [V].** Darwin arm64, CPython 3.9.6 and 3.14.6, Git 2.54.0, Apple clang 21.0.0, assay 0.1.0. Zero repository edits. All execution fixtures and outputs stayed under `/tmp`. This audit used **0 Colab CUs** and launched no Phase 0 campaign. Pre-audit spend of zero CUs is reported in the brief [L].

### Seal, frozen artifacts, and observations

`assay verify` returned **8 checked, 0 failed**. The seal was added at `805d583`. Its `git_head` names the parent `e6cd955`, `git_dirty` is `false`, and `sealed_at_utc` is `06:13:13Z`, after the spec date of `06:10Z`. Scoped status was empty. The binary diff from `3c3a4b9` was **0 bytes** across the frozen proof, Lean, paper, and Cycle 30 scopes. The frozen verifier and both compressed and decompressed certificate hashes matched their references. A structural parse reproduced **75,790 roots, 801,250 splits, 877,040 leaves, and depth 66**, with the archived leaf breakdown. The archived `348.139 s` gives `2,519.2 leaves/s`. Full frozen-verifier replay and a Lean rebuild were outside this re-audit.

Independent exact-rational enumeration reproduced Grid B’s 28 cells, 54 incompatible pairs, and stability interval **\((113/1024,65/256]\)**. The lower endpoint admits four additional cells. The upper endpoint retains the graph, and an exact rational test immediately above it changes the graph. The canonical root counts were **39,988 / 61,726 / 75,790 / 75,114** for \(n=9,10,11,12\). The legacy even-\(k\) excesses were **10,932** and **10,774**, consistent with the upper-half tie rule in `cycle30_h2_killtest.py:960–991`. Exact squaring reproduced \(L_{12}=133{,}020{,}603{,}725{,}856\). At the \(n=13\) candidate cutoff, \(4\times9\) has diagonal squared \(65/648\), 30 cells, 30 incompatible pairs, and **54,627,300** raw tuples. The \(5\times8\) and \(4\times10\) controls each have **129,024,480** raw tuples.

The publisher confirms A3 pages **585–595**. C2’s published Ackley and Rastrigin formulas are coordinate-permutation invariant on their respective boxes. Huang Table 4 gives **2, 1, 7, 2, 1, 2, 1, 5, 3, 12, 2** unit triangles for the named \(n=10,\ldots,20\) witnesses. These are published witness counts. Friedman displays \(5+2\sqrt3\) as the \(n=12\) candidate squared diameter. [A3 publisher record](https://link.springer.com/article/10.1007/s11590-010-0185-y) · [C2 Appendix A](https://arxiv.org/pdf/2507.01770) · [Huang Table 4](https://hexagonmath.org/pdf/2612.00404v1#page=7) · [Friedman’s table](https://erich-friedman.github.io/packing/maxmin/)

`verify_farkas` decodes indices with `divmod(code // 2, 11)` and enforces `j < 11`. The five VM widths reproduce as **40/35/42/54/38 bits**, including opcodes. For the proposed `OP_LOCAL` layout, \(8+4n_{\rm core}\) gives 60 bits at 13, 64 at 14, and 68–72 at 15–16. The stated radius lower bounds give ratios **5.04×** relative to \(n=10\) and **5.82×** relative to \(n=11\). Feasibility probabilities and Lean leaf thresholds are now tagged [E]. O1 remains open because the design still asserts an unsupported “first witness-emitting” prover, `C044` needs to scope its \(n\ge9\) proof statement to A3, and `C053` labels Audit 009 as L3 despite that audit’s explicit eligibility caveat.

### Remaining blockers

#### B2 · Gate precedence and resource limits

I transcribed the gate predicates into a scratch decision-table harness and exercised the original counterexamples and boundary cases.

| Gate | Verified result |
|---|---|
| Global Rule 0 | Missing required data, zero denominators, invalid telemetry, and pre-completion cap trips block in the ordinary cases. `P0-2` permits missing-size outcomes, and `P0-3B` hard-kills on a known engine failure even with a missing census. The documents leave the precedence of these cases ambiguous. |
| `P0-0` | Exact parity and zero exclusions with **97.9%** recovery yield `CALIBRATION_WARNING / [U]`. At **98%**, the same inputs pass. Zero attempts and timeout block. |
| `P0-1` | Censored or unresolved work routes to `P0-1M`. The accepted route at \(L=10^6,\ T=20\) h is `PASS-CPU`, while both budget tables cap direct CPU runs at **12 h**. At \(L=10^6,\ T=73\) h and \(S_{1\%}=0.5\), it routes to `P0-1G` without a stated hybrid wall-time cap. |
| `P0-1M` | **3×** reduction with \(L_{\rm est,post}=3\times10^8\) hard-kills before the marginal row. Unresolved boxes, the depth-cap threshold, and \(T_{\rm CPU,post}>72\) h also hard-kill before CPU approval. |
| `P0-1G` | A clean `P0-3A` pass can authorize hybrid work before either prerequisite size closes. The local table leaves unknown projected spend to the implicit global rule. Its marginal row also precedes the `>60` CU kill row. The design’s gate summary omits this subtable. |
| `P0-2` | Rounded-only zero counts are excluded explicitly. A certified witness above \(U_n\), or a valid witness with inconclusive triangle status, matches no per-size row. Define these as unknown and specify how they interact with the aggregate. A positive triangle count kills the shortcut at its own threshold. A zero count supplies a candidate threshold for the pinned proof. The exact-algebraic route needs a contact-certification rule that prevents relabeling rounded coordinates as an algebraic witness with an arbitrarily small positive gap. Sizes 21–22 correctly require a separate Human Gate and budget. |
| `P0-3A` / `P0-3B` | **4× with a false exclusion** hard-kills in `3A`. A clean **6×** passes `3A` independently of \(n=10,12\). With a valid \(n=13\) census and neither size closed, `3B` defers. \(L_{\rm est}(13)>2\times10^8\) hard-kills. The `3A` pass currently qualifies G2 using a timed workload that specifies G1. |
| `P0-4` | Missing CU data or a target reached after the cap blocks. A completed within-cap run that misses either quality criterion hard-kills. |

The nominal CU arithmetic reconciles: **2.5** for `0.4a`, **5.0** base, **7.0** with the single **2.0** contingency. The main table conversions satisfy \(18\times\text{wall-h}=\text{CPU-h}\). The pre-gate `<1 min` and `<0.01 CPU-h` row needs its own accounting basis, and the Track 1 direct and extended execution limits need a single binding interpretation.

#### B3 · Reproducible benchmark work

Benchmark 0 is correctly scoped as hardware smoke. Benchmark 1 now separates immutable replay from generation plus replay, fixes the top-500 ordering by depth, leaf count and root index, and describes finite parity at its supported scope. Its stress fixtures and exact Farkas attempt protocol still need binding.

Benchmark 2a specifies the full depth-zero partition, 10 deciles, fixed seeds, Horvitz–Thompson weighting, and 5,000 depth-capped walks. Seal the decile boundary and tie rules, hard-root walk allocation and inclusion probabilities, censored-walk estimator, bootstrap procedure, and identical pre/post-cut inputs. Reporting cap counts alone leaves \(L_{\rm est}\) and \(S_{1\%}\) implementation-dependent.

Benchmark 2b specifies equal G1 inference on \(4\times9\) and \(5\times8\), direct clique-DFS control, and timing through exact replay and fallback. The tuple ranks, per-grid allocation, actual seed and stride, and fixed repeat count are unspecified. The spec also permits \(4\times10\) to win a later selection although the timed arm lists two grids. Off-VM transfer must enter the timed critical path. The current text requires its disclosure.

For the primal arm, the timed 18-core matched baseline and replayable A5 requirement are improvements. B1’s four display bounds are `12.88924`, `17.77499`, `19.05398`, and `25.92460`. A match at `<= T_B1` is a display-quality match. The optional full-precision tolerance needs a fixed precedence rule, and the per-size caps, seeds, stopping criteria, and time-to-target censoring need to be sealed before execution. [B1 Table 1](https://arxiv.org/html/2601.05943v2#S2.SS2) · [A5 reference table](https://erich-friedman.github.io/packing/maxmin/)

#### B4 · Exact proof acceptance

- **G2 is unsound as specified.** Choose \(Y=0\), \(D=0\), \(L=I\), and \(c=-1\). The rational factorization and pivot checks pass, and \(\langle Y,G\rangle+c=-1<0\) throughout every box, including a feasible one. Require a proof that the full affine functional is nonnegative on every feasible Gram matrix, or remove the free offset. The PSD versus rank-\(\le2\) distinction and strict CM interval test are correct. With the standard four-point Cayley–Menger determinant, \(\mathrm{CM}_4=8\det G\), so the zero sets agree.
- **G1 needs binding to verifier-owned state.** Check witness-supplied cutoffs against the sealed target and bind each trace to the exact root or child box being certified. Specify the contraction updates, terminal contradiction and clique-prune replay. Apply checked arithmetic to intermediate sums, differences, casts and products. The invalid-witness CPU fallback is sound in principle, but the comparison needs explicit counting for missing expected witnesses.
- **Global closure needs verified child coverage and a lower bound.** Replaying a feasible witness suffices for \(D(n)\le U_n\). Equality also requires complete parent-to-child coverage and exclusion of every strictly smaller diameter, including the precise implication supplied by each local leaf. Uniqueness requires coverage of every equality case by one isometry class. Infinite multiplicity requires a feasible open rattler ball at the proven optimum and a finite-to-one argument modulo isometry. The proposed record uses \(6+\lceil d/8\rceil\) bytes, giving 16, 40 and 44 bytes at depths 80, 272 and 298. Tier-2 Lean feasibility appropriately remains conditional on actual instruction storage and verification cost.

#### B5 and B6 · Live execution and tamper results

| Test | Observed result [V] |
|---|---|
| Python 3.9.6 and 3.14.6, normal, `-B -I -S`, and `-O` | **6/6 exit 0.** Identical root counts and prefix digest. The bounded smoke prefix pruned 400 roots, with unaligned resume at item 217. All 18 frozen core identities replayed. |
| CPU `--require-gpu` and invalid CU rates | CPU path exited **1** with `cuda_unavailable`. `nan`, `inf`, and `-1` each exited **2** before creating run artifacts. |
| Wall and CU stops | `--max-wall-sec 0.0001` and a supplied rate that exceeded the CU cap each exited **2**. A 50 ms cap with an injected slow telemetry command took **1.47 s** before exit. `--max-cu` alone allowed a **PASS** with `estimated_cu: null`. |
| Actual restart without `--fresh` | Killed a full-mode process after cursor **300**. Relaunch verified the prefix, processed **1,700** new items, and matched the uninterrupted digest at **2,000**. Unrelated stale files were excluded from the manifest. |
| Checkpoint tamper | Bad count and `"fake"` digest were rejected. A forged state with a correct self-hash failed prefix replay with `--verify-checkpoint-prefix` and passed without it. |
| Empty shard | `span=0` gave `parity_pass: null`, with `resume_parity_pass` in `unknown_fields`. |
| Standalone witness replay | Clean witness passed under `-O`. Float coordinates, bool coordinates, and modified `min_d2_int` were rejected. A false stored `n` was accepted, even though replay recomputed the correct cardinality. |
| Notebook Cells 1 and 2 | Cell 1 handled absent `nvidia-smi`. Cell 2 rejected blank and wrong pins, verified **8/8** against actual `805d583`, and rejected modified spec bytes. With one seal entry removed, the same pinned HEAD passed **7/7** despite the modified spec. |
| Notebook Cell 4 | Clean control passed. Empty artifacts, conflicting top-level report digest, and missing report receipt were rejected. Removing the main checkpoint receipt row passed. A zero-byte checkpoint with updated hashes passed. Rehashing altered report telemetry and the local receipt also passed. |

Cell 2 must bind the seal itself to the pinned commit and require the pinned input inventory. Cell 4 must require every expected checkpoint in the receipt and validate its content. Bundle-local hashes require an independently retained digest to authenticate an archived run. The CLI’s budget checks need a deadline covering telemetry, compute and writes, plus enforceable cumulative CU accounting across retries. With no rate, CU spend remains [U]. The CPU report lists 11 unknown fields but omits unmeasured fields such as VRAM and effective matmul precision.

### Non-blocking notes

- Scoped strict lint passed across 10 explicit files with an empty lint configuration. Repository-wide lint and local role configuration remain outside this audit’s verified scope.
- Live CUDA behavior, GPU timings, Drive durability, and actual CU debits remain [U]. The restart result applies to local storage. The smoke results supply no comparative GPU performance evidence.
