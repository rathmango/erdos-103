<!-- Archived verbatim from independent L3 xhigh audit 019 output; local workspace path prefix and ephemeral tmpdir path redacted for assay I7.d / strict-repo compliance. -->

# Project 103 — L3 Audit 019

| Field | Value |
|---|---|
| Verifier | Codex GPT-6.2-Sol `xhigh`, independent L3 `fallback_verifier_1` |
| Fallback trigger | Primary Claude CLI reported `loggedIn: false` in the audit brief |
| Branch and commit | `research/103-gpu` at `a8f5363fb71fd6ae344c6395fd1c1636747ce1c0` |
| Evidence as of | 2026-12-09 10:46 UTC |
| Firewall | Debate, decision, and quarantined holdout contents remained unopened. All audit writes went to `<gitignored-audit-tmp-dir>/`. The Git index and tracked working tree remained unchanged. |

The CPU replays reproduced the substantive numerical results. The audit fails on the sealed verifier memory contract, undefined behavior in the G1 control, and GPU shootout protocol defects.

## 1. Integrity and seal

- **`[V]`** `assay verify` exited `0`. All **8/8** entries matched, and the seal was anchored at `6ef8a4b`. The requested Git diff was empty. A separate diff covered the remaining sealed paths and was also empty. The frozen certificate, Python verifier, and Lean challenge each matched the SHA-256 in Spec 007. [Active seal](research/seals/007-gpu-certified-geometry-phase0-v11.seal.json) · [Spec 007 v11](research/specs/007-gpu-certified-geometry-phase0.spec.md:24)
- **`[V]`** Firewall-scoped `assay lint --strict-repo` exited `0`, scanning **354 files**. I filtered the three prohibited paths before lint read file contents, as required by Spec 007 §7. The unrestricted maintainer lint outcome is **`[U]`** in this audit.
- **`[V]`** `gpu_certified/` contained **zero native executable binaries**. Two pre-existing, untracked `.pyc` caches had non-executable permissions.

## 2. Probe 0.1 — Erdős #99

**`[V]` Gate P0-2 = `HOLD / [U]`.** The Huang input matched SHA-256 `d4a1cf9ad9c1ffdcd9c5a215802b2261908f8799994d76d7afb9e03bc780eb8f`. The rerun exited `0` and matched the archived JSON apart from timestamp and elapsed time. The rational Newton-contraction and polynomial checks establish exact active contacts. A separate `Fraction` interval calculation checked all inactive pairs and proved a unit-distance gap greater than `0.000072866` across the 11 sizes. [Probe 0.1 verifier](gpu_certified/phase0/probe01_erdos99_k3.py:244) · [Archived result](gpu_certified/results/probe01_erdos99_k3.json)

| \(n\) | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Exact \(K_3\) count | 2 | 1 | 7 | 2 | 1 | 2 | 1 | 5 | 3 | 12 | 2 |

All **11/11** Huang cases are `SIZE-KILL` at their locked thresholds. There are **0 `SIZE-PASS`** cases. Sizes **21 and 22** are `SIZE-UNKNOWN [U]`, with **21 null certificate fields each**. The integer primal witness at size 21 certifies a diameter bound and leaves its exact algebraic contact graph unknown.

## 3. Probe 0.2 — C++20 calibration

**`[V]` Gate P0-0’s numerical rule returns `PASS`.** A fresh Clang C++20 build ran with **18 OpenMP threads and HiGHS 1.16.1**. The suite exited `0` in **82.62 s** and reproduced the archived non-timing fields.

| Check | Independently reproduced result |
|---|---|
| Clock 1A, Huang \(n=9\) | 27,132 leaves |
| Clock 1A, frozen \(n=11\) | 75,790 roots, 877,040 leaves, 801,250 splits, depth 66 |
| Frozen \(n=11\) leaf types | 281,255 interval, 128,574 cone, 467,159 Farkas, 52 local |
| Clock 1B, fresh \(n=11\) | 877,029 leaves produced and replayed in 14.899438 s |
| Clock 1B, fresh \(n=9\) | 27,126 leaves without cone pruning, 26,382 with it |
| Non-exclusion | 6/6 \(B_{10}^*\) plus rattler frames and 12/12 Huang \(S^*\) walks in each applicable clock, zero false exclusions |
| Tamper suite | T1–T10 rejected, including the deleted root `1805` |
| Top-500 Farkas | 459,540/459,540 infeasible attempts exactly certified, recovery `1.000000` |

I traced the integer and rational acceptance paths. The fixed-width square root uses a floating seed and determines the final floor by exact squared comparisons. The ceiling is `isqrt(x−1)+1` for positive \(x\). HiGHS proposes multipliers, and the verifier rebuilds the tangent and secant inequalities, checks positive weights, and requires the exact box minimum to exceed the combined right-hand side. Replay recomputes the roots and contractions, visits both closed children at each strictly interior cut, and verifies `leaves = roots + splits`. Against Python, **15,270** big-integer cases and **10,019** fixed-width floor and ceiling cases passed. [Exact arithmetic](gpu_certified/cpp/exact_bigint.hpp:237) · [Exact kernel](gpu_certified/cpp/exact_kernel.hpp:142) · [Archived result](gpu_certified/results/probe02_benchmark1.json)

The standalone `verify-n11` command also exited `0` and peaked at **713.671875 MiB RSS**. The full suite peaked at **1,695.968750 MiB**. The standalone replay alone exceeds the sealed **`< 50 MiB`** streaming verifier requirement. [Layer-1 contract](research/specs/007-gpu-certified-geometry-phase0.spec.md:61)

## 4. Probe 0.3 — Benchmark 2a census

**`[V]` Both reruns reproduced `PASS-CPU-DIRECT` under P0-1’s numerical rules, with \(n=12\) first.** I obtained the integer cutoffs directly from Huang’s rational brackets by checking \(Lz_{\rm hi}\le U^2<(L+1)z_{\rm lo}\). A separate integer clique enumeration and Burnside count reproduced both \(V_4\) root counts. Every split root entered the census exactly once at weight 1. Root subsampling variance is zero, with Knuth walk variance retained for hard roots. [Census implementation](gpu_certified/phase0/run_probe02_03.py:841) · [Archived result](gpu_certified/results/probe03_benchmark2a_census.json)

| Metric | \(n=12\) | \(n=10\) |
|---|---:|---:|
| Exact \(L_n\) | 133,020,603,725,856 | 145,965,703,161,741 |
| Canonical roots | 75,114 | 61,726 |
| Depth-zero closures | 73,884 | 58,138 |
| Split roots evaluated | 1,230/1,230 | 3,588/3,588 |
| Easy / hard census roots | 1,228 / 2 | 3,489 / 99 |
| False exclusions on Huang frames | 0/6 | 0/5 |
| Depth-capped walks / observed unresolved unit boxes | 0 / 0 | 0 / 0 |
| Exact leaf lower bound | 88,876 | 219,729 |
| Exact arithmetic for \(L_{\rm est}\) `[E]` | \(55{,}738{,}414/625 = 89{,}181.4624\) | \(119{,}022{,}871/425 \approx 280{,}053.814118\) |
| Binding \(T_{\rm CPU}\) `[E]`, archived / fresh calibration | 1.318 s / 1.515 s | 4.137 s / 4.758 s |

The hard census roots exceeded the **500-leaf census budget** and each size received **5,000** completed walks. A separate, higher-budget slice closed \(n=12\) roots `71774` and `71942` at **1,395** and **556** leaves, and \(n=10\) roots `55613` and `55883` at **12,994** and **2,674** leaves. Four easy roots also closed with their archived counts. Additional full-tree replay followed all **6** and **5** Huang placements to local leaves with zero false exclusions. The route estimates retain uncertainty from unvisited branches.

## 5. Probe 0.4a — Primal CPU baseline and CUDA code

Both requested verifier commands exited `0` and certified **11/11** coordinate payloads. A separate all-pairs integer calculation reproduced every `max_d2 / min_d2`. The exact ratios meet **9/11** locked targets. Sizes **16 and 21** strictly beat their B1 display values, while the sealed record-improvement result remains empty. Sizes **22 and 29** have `null` target times and are listed in both the censoring and unknown-field inventories. The times below are archived observations. [CPU baseline](gpu_certified/results/probe04a_cpu_baseline.json) · [Witnesses](gpu_certified/results/probe04a_cpu_witnesses.json)

| \(n\) | Exact `max_d2 / min_d2` | Target | First verified target, s |
|---:|---|---|---:|
| 16 | `12889229907694712216726754/999999999998927950941922` | Met | 0.8619 |
| 21 | `17774980554238610594085664/999999999999070834730837` | Met | 0.3643 |
| 22 | `19053984509853759472273465/999999999999329335252937` | Missed | `null` |
| 29 | `25924603994068423565896241/999999999998920542931488` | Missed | `null` |
| 10 | `7713455164158191893692097/999999999999154983313801` | Met | 0.3012 |
| 12 | `8464101615142277701493396/999999999999756486243610` | Met | 0.2463 |
| 13 | `9930035788776734649992129/999999999999195323365305` | Met | 0.2217 |
| 14 | `10994717905674732170235785/999999999998877146290717` | Met | 0.2929 |
| 15 | `12038438277931084454051732/999999999999705731122681` | Met | 0.2666 |
| 18 | `14725276091691202969807525/999999999998566048014224` | Met | 2.7871 |
| 20 | `16734525500924909387228245/999999999999012867586789` | Met | 0.4293 |

The CUDA code disables matmul and cuDNN TF32, and the notebook selects the default FP64 path. The ordered-pair factors in the smooth diameter and separation gradient agree with the intended unclipped objective. At the `−80` exponential clamp, the objective and supplied gradient differ because the gradient still weights clipped pairs. The L-BFGS code uses the expected two-loop order, curvature filtering, and descent fallback. Integer replay carries all proof trust. Seed generation, perturbation and polishing schedules, and the earliest stopping wave differ between the CPU and GPU paths, which prevents a sealed like-for-like speed claim. [CUDA objective and L-BFGS](gpu_certified/phase0/probe04a_primal_shootout.py:960) · [CUDA execution](gpu_certified/phase0/probe04a_primal_shootout.py:1145)

## 6. Probe 0.4b — Kernel G1 and Colab notebook

The fresh 18-thread CPU run exited `0`. The portable multiplication, carry and borrow logic, signed representation, and integer square root cases were sound on the sealed ranges. The host test passed **100,576 cases with zero mismatches**, and Layer 1 rejected **7/7 tamper cases per grid**. A separate rational placement check reproduced **24/24 per grid, 72/72 overall**, with zero false exclusions. All stable counts matched the archived baseline. [G1 arithmetic](gpu_certified/phase0/g1_int128_common.hpp:32) · [CPU baseline](gpu_certified/results/probe04b_cpu_baseline.json)

| Grid | Exact \(L_{13}\) | Pass 0 pruned | Sweeps 1–2 pruned | Survived | Contraction steps | Post-sweep canonical roots |
|---|---:|---:|---:|---:|---:|---:|
| `4x9` | 9,184,044,689,683,951 | 1,834,537 | 144,298 | 21,165 | 4,211,222 | 132,528 |
| `5x8` | 2,834,581,694,346,898 | 1,851,749 | 135,854 | 12,397 | 3,791,667 | 195,945 |
| `4x10` | 2,834,581,694,346,898 | 1,936,720 | 51,410 | 11,870 | 1,664,939 | 177,339 |

Each grid processed **2,000,000 tuples** with zero invalid or missing witnesses and zero CPU oracle mismatches. The CUDA code uses a ballot and prefix popcount to compact pass-zero survivors, emits terminal witnesses and contraction steps, and reconstructs verifier-owned boxes for 192-bit host replay. `T_GPU_e2e` includes host packing, tuple H2D, kernels, witness D2H, host replay, and fallback within the VM. All five notebook code cells parse. CUDA compilation and execution remain **`[U]`**. [CUDA timing and replay](gpu_certified/phase0/probe04b_kernel_g1.cu:622) · [Colab notebook](gpu_certified/colab/phase0_gpu_benchmarks.ipynb)

## Blockers

1. **The C++ Layer-1 replay exceeds the sealed memory ceiling.** Isolated \(n=11\) replay used **713.67 MiB** against the **`< 50 MiB`** limit. The numerical P0-0 row still returns `PASS`. [Spec 007 §2.3](research/specs/007-gpu-certified-geometry-phase0.spec.md:61)
2. **Probe 0.4a lacks a matched, hard-capped timing protocol.** The seed, perturbation, polish, and stop differences affect time to target. Four archived CPU runs exceeded 150 s, ranging from **150.0738 s to 150.5672 s**. CUDA checks elapsed time between stages and polishes, and evaluates the total CU budget after the run. [CPU timing loop](gpu_certified/phase0/probe04a_primal_shootout.py:801) · [CUDA timing loop](gpu_certified/phase0/probe04a_primal_shootout.py:1180)
3. **P0-4 can pass without archived A5 evidence.** The gate accepts any `strict_record_improved` flag and takes no B1 or A5 archive receipts. An isolated guard test with all targets met and only a B1-derived improvement returned `PASS`. [P0-4 implementation](gpu_certified/phase0/probe04a_primal_shootout.py:1336)
4. **The committed G1 full-grid control has undefined behavior.** UBSan stopped on `1U << 32` when the 32-cell loop reached `v0 = 31`. A scratch-only build that skipped the impossible final seed passed UBSan and reproduced every count in the table. [Undefined shift](gpu_certified/phase0/probe04b_kernel_g1.cpp:1067)
5. **The GPU launch and qualification path leaves sealed prerequisites unenforced.** The notebook follows the moving branch without verifying a pinned commit and seal inventory. Its default omits the Bench 0 CU cap without the explicit opt-out required by the spec. Probe 0.4b lacks a binding wall/CU guard, and isolated P0-3A checks returned `PASS` with both `estimated_cu = null` and `estimated_cu = 3.0`, above the **2.0 CU** cap. [Colab notebook](gpu_certified/colab/phase0_gpu_benchmarks.ipynb) · [P0-3A implementation](gpu_certified/phase0/run_probe04b.py:464) · [Sealed budgets](research/specs/007-gpu-certified-geometry-phase0.spec.md:192)

## Non-blocking observations

- UBSan found two boundary failures outside the sealed inputs. `floor_midpoint(INT64_MIN, INT64_MAX)` overflows on subtraction, and `BigRat(1, INT64_MIN)` overflows while negating the denominator. The verified ranges for these executions avoid both cases. [Midpoint](gpu_certified/cpp/exact_kernel.hpp:161) · [Rational constructor](gpu_certified/cpp/exact_bigint.hpp:453)
- The archived primal timings were checked against the recorded censoring fields and code. The optimization run itself was not repeated. G1 CPU timings were remeasured and varied across runs, while exact counts matched.

**`[V]`** The CPU evidence covers Probe 0.1’s 11 counts and HOLD decision, Probe 0.2’s exact replay and numerical P0-0 outcome, Probe 0.3’s census and route calculations, Probe 0.4a’s exact witness quality, and Probe 0.4b’s CPU counts, replay and non-exclusion results.

**`[U]`** Bench 0 on a high-FP64 Colab GPU, Probe 0.4a GPU quality and timing, and Probe 0.4b GPU parity, timing and qualification await execution. The exact contact graphs for \(n=21,22\) also remain unknown.

VERDICT: FAIL
