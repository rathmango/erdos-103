<!-- Archived verbatim from independent L3 xhigh Re-Audit 020 output; local workspace path prefix stripped for assay I7.d compliance. -->

# Project 103 · L3 Audit 020

| Field | Value |
|---|---|
| Verifier | Independent L3 `fallback_verifier_1` · Codex GPT-6.2-Sol · `xhigh` |
| Fallback trigger | `claude auth status` returned `loggedIn: false` |
| Branch | `research/103-gpu` |
| HEAD | `dcfc2c61e99986fa0d64156942f2fba992cb4a98` |
| Evidence as of | 2026-12-09 12:29 UTC |
| Firewall | Debate, decision, and quarantined holdout contents remained unopened. All audit writes stayed in the designated scratch directory. The tracked working tree remained unchanged. |

**Four blockers remain open.** The frozen certificate meets the RSS ceiling in both thread modes, the numerical CPU gates reproduced, and both prior UBSan boundary failures are closed. The streaming verifier still accepts an invalid certificate field, and the GPU launch path still has gaps in deadline enforcement, reference validation, and prerequisites.

## Closure matrix

| Audit 019 item | Status | Independent finding |
|---|---|---|
| 1. Streaming Layer-1 verifier | **OPEN** | Both RSS measurements passed, and the frozen certificate replayed at `tol = 0`. Both thread modes also accepted a certificate whose local slot label was changed from `4` to `4294967300`. The verifier narrows the parsed integer before validating the slot. |
| 2. Matched primal timing and hard caps | **OPEN** | Shared seeds, continuation stages, perturbations, elite polish settings, and masked gradients are present. Both backends condition the KKT stop on first meeting the target, while the sealed stopping rule allows KKT convergence to stop the run independently. Native solver calls can also run past the deadline. |
| 3. P0-4 archived A5 evidence | **OPEN** | The requested B1-only, verified-reference, and CU guard cases behaved correctly. A self-contained receipt carrying an unchecked all-zero digest and an arbitrary collinear reference nevertheless produced `PASS` in an isolated gate test. |
| 4. G1 full-grid control | **CLOSED [V]** | Five repetitions plus warmup on all three grids reproduced the archived counts under UBSan. The 32-cell DFS shift is widened and its seed loop is bounded. |
| 5. GPU launch and qualification | **OPEN** | The notebook seal checks and requested P0-3A guard cases passed. Probe 0.4b starts its budget clock after compilation, and the notebook can launch it without checking the sealed P0-0 prerequisite. The default checkout follows the branch for code outside the eight-file seal. |
| UBSan observation · `floor_midpoint` | **CLOSED [V]** | `floor_midpoint(INT64_MIN, INT64_MAX) == -1`. Zero UBSan diagnostics. |
| UBSan observation · `BigRat` | **CLOSED [V]** | `BigRat(1, INT64_MIN)` normalized to `-1/2^63`. Zero UBSan diagnostics. |

## Integrity and CPU results `[V]`

`assay verify` matched **8/8** entries anchored at `6ef8a4b`. Firewall-scoped `assay lint --strict-repo` scanned **355 files with zero errors**. The frozen and sealed path comparisons were empty, with the quarantined file checked through Git path metadata only. The executable-file scan under `gpu_certified/` returned zero entries. [Active seal](research/seals/007-gpu-certified-geometry-phase0-v11.seal.json)

### Probe 0.2 · Frozen certificate replay

| Standalone `verify-n11` | Fresh peak RSS | Archived peak RSS | `< 50.0 MiB` |
|---|---:|---:|---|
| 1 thread | **6.750000 MiB** | 6.671875 MiB | Met |
| 18 threads | **26.734375 MiB** | 27.593750 MiB | Met |

Both `/usr/bin/time -l` runs reached verifier `PASS`, but the sandbox denied `sysctl kern.clockrate` before `time` emitted RSS. The fresh values come from macOS `wait4().ru_maxrss` on separately spawned verifier processes. The plain `.json` replay passed too. The UBSan boundary self-test and full 18-thread replay exited zero with no sanitizer diagnostics.

Both thread modes reproduced **75,790 roots, 877,040 leaves, 801,250 splits, and depth 66**, with **281,255 interval, 128,574 cone, 467,159 Farkas, and 52 local leaves**. The replay regenerates canonical roots, checks both closed children at each split, and independently proves interval exclusion for every omitted root. Proof predicates use exact integer or rational checks. The square-root seed is floating point and the final floor is corrected by exact squared comparisons.

The full Probe 0.2 rerun reproduced numerical **P0-0 = `PASS`**, **10/10** prescribed tamper rejections, **zero** false exclusions, and **459,540/459,540** exact Top-500 Farkas recoveries. The 18-thread Clock 1A end-to-end speedup was **106.22×** against the archived **348.139 s** Python reference. The archived C++ report records **53.05×**. The additional invalid-label test passed through both verifier modes because the label wrapped to `4`. Code inspection also found unsynchronized reads of the OpenMP error flag on rejection paths. These findings leave the verifier contract open despite the numerical gate result. [Streaming verifier](gpu_certified/cpp/phase0_cli.cpp:446) · [Probe 0.2 archive](gpu_certified/results/probe02_benchmark1.json)

### Probes 0.1, 0.3, 0.4a, and 0.4b

- **P0-2 remains `HOLD / [U]`.** Probe 0.1 reproduced the archived non-timing fields, with 11 `SIZE-KILL` results and unknown contact graphs at \(n=21,22\). **P0-1 remains `PASS-CPU-DIRECT`** for \(n=12,10\), with \(n=12\) first. Fresh censuses reproduced all stable fields. Both archives are unchanged from `0e3b158`.
- **Probe 0.4a.** All **11/11** archived elapsed times satisfy the cap. The maximum was **148.2076 s** at \(n=21\). Both witness verifiers passed **11/11**, and a separate all-pairs integer calculation matched every distance ratio. Nine targets were met. Sizes **22 and 29** have correctly recorded `null` times. These are archived optimizer timings.
- **Probe 0.4b.** The UBSan run passed **100,576** integer arithmetic cases with zero mismatches and zero sanitizer diagnostics. Each grid processed **2,000,000** tuples with zero invalid or missing witnesses, zero oracle mismatches, and **7/7** tamper rejections. Full-grid post-sweep counts matched the archive at **132,528** (`4x9`), **195,945** (`5x8`), and **177,339** (`4x10`). Replay of the hash-verified Huang input reproduced **72/72** non-excluded placements.

## GPU preflight and qualification

- **P0-4.** The built-in self-test and isolated gate checks passed. A B1-only improvement returned `HARD KILL`. A strict improvement against C029 returned `PASS` at the CU boundary. Missing or excessive CU, excessive suite wall time, and excessive per-size elapsed time returned `BLOCKED / [U]`. The NumPy masked-gradient finite-difference error was **\(1.16\times10^{-7}\)**, and the CUDA expression uses the same pair mask and weights. A simulated slow call through the shared polish function returned at **150.70 s** against a **150.0 s** deadline. The notebook supplies no A5 receipt, and the loader accepts a self-contained receipt without verifying its claimed digest. [Primal driver](gpu_certified/phase0/probe04a_primal_shootout.py)
- **P0-3A.** The built-in self-test and independent cases returned `BLOCKED / [U]` for `CU=None`, `CU=3.0`, and wall time above `1800 s`. The driver correctly selected the tighter CU-derived or wall timeout for the child process. In a simulated clock test, it still launched that child after **1,801 s** of setup. The separate witness replay also grants at least one second after the remaining budget reaches zero. [G1 driver](gpu_certified/phase0/run_probe04b.py:824)
- **Notebook.** All **five code cells** parsed. Cell 1 rejected the default missing CU rate with opt-out disabled, accepted the intact seal, and rejected independent alterations to the seal and to each of its eight files. Captured metered commands from Cells 2–4 passed **0.5**, **2.5**, and **2.0 CU** caps respectively. Cell 4 invokes `nvcc` before entering the timed driver. [GPU notebook](gpu_certified/colab/phase0_gpu_benchmarks.ipynb)

**`[U]` pending Colab execution.** Bench 0, Probe 0.4a CUDA quality and timing, and Probe 0.4b CUDA parity and speed remain unmeasured. CUDA compilation and device-side gradient execution were outside the verified local runs.

VERDICT: FAIL
