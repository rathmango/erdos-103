<!-- Archived verbatim from independent L3 xhigh Closure Audit 021 output; local workspace path prefix stripped for assay I7.d compliance. -->

# L3 Audit 021

**Verifier** `fallback_verifier_1` · Codex GPT-6.2-Sol · `xhigh`  
**Branch and commit** `research/103-gpu` · `4f072a2d4294ba98da7cadb8b963dfa3cfa48b33`  
**Evidence as of** 2026-12-09 13:18 UTC  
**Firewall** Complied. Debate, decision, and quarantined holdout contents remained unopened. All audit writes stayed in the designated scratch directory. The tracked working tree was clean after the audit.

Three residual items remain open. The CPU results reproduced, but the GPU pre-flight code still allows native work to outlast a hard deadline and accepts invalid gate evidence.

## Closure matrix

| Audit 020 item | Status | Independent finding |
|---|---|---|
| **1. Streaming verifier** | **CLOSED [V]** | Parsed integers were checked before narrowing, and all three OpenMP rejection flags use `std::atomic<bool>`. Changing one local slot from `4` to `4294967300` produced `REJECT: local slot out of range` in all four build/thread combinations. [Verifier](gpu_certified/cpp/phase0_cli.cpp:485) |
| **2. KKT stop and hard deadline** | **OPEN** | Both backend control paths stopped after 50 consecutive steps below `1e-12` with the target unmet. The CUDA path used test doubles. With a simulated slow `linprog` and a **0.380 s** deadline, polish returned after **0.305 s**, the native thread finished after **1.105 s**, and the process exited after **1.192 s**. The timeout limits the caller’s wait while native work continues. [Deadline wrapper](gpu_certified/phase0/probe04a_primal_shootout.py:164) |
| **3. A5 archive provenance** | **OPEN** | The self-test passed, and independent fixtures rejected missing source, zero or mismatched digest, collinear coordinates, and a ratio above the B1 ceiling. A crafted dictionary with a valid digest and a self-asserted geometry flag still produced `PASS`. A receipt containing coordinates different from those in its hashed source also produced `PASS`. Both credited a false archived improvement at \(n=21\). [A5 validator and loader](gpu_certified/phase0/probe04a_primal_shootout.py:287) |
| **5. GPU launch and qualification** | **OPEN** | The self-test and independent simulations confirmed that compilation consumes the budget, 1,801 s of setup blocks child launch, zero remaining time grants zero replay grace, and an explicit non-`PASS` prerequisite blocks execution. However, Cell 4 and the driver accepted a `PASS` archive with `farkas_recovery_rate: "NaN"` or zero LP-infeasible attempts. In both cases the driver reached the compilation step. [Prerequisite check](gpu_certified/phase0/run_probe04b.py:128) |

## Verified `[V]`

- **Integrity and notebook pins.** `assay verify` matched **8/8** seal entries. Firewall-scoped strict lint scanned **356 files with zero errors**. Both requested Git diffs were empty, and `gpu_certified/` contained zero executable binaries. All five notebook code cells parsed. Cell 1 rejected a missing commit pin with opt-out disabled. The seal manifest, **8/8** sealed entries, and **8/8** driver hashes matched disk and the specified commit. The notebook rejected **17/17** independent hash corruptions. Cell 4 delegated `nvcc` to the timed driver. [Notebook](gpu_certified/colab/phase0_gpu_benchmarks.ipynb)
- **P0-0 — `PASS`.** Both thread modes replayed **877,040 leaves** across **75,790 roots**, with zero parity differences. Standalone `wait4` peak RSS was **6.73 MiB** at 1 thread and **24.44 MiB** at 18 threads on `-O3`, and **16.69 MiB** and **34.05 MiB** under UBSan. All were below **50.0 MiB**. The UBSan self-test and both full replays produced zero diagnostics. The full calibration reproduced **10/10** tamper rejections, zero false exclusions, and **459,540/459,540** exact Farkas recoveries. [Calibration archive](gpu_certified/results/probe02_benchmark1.json)
- **P0-1 — `PASS-CPU-DIRECT`** for \(n=12\) and \(n=10\), with \(n=12\) first. The census reproduced estimated leaf counts of **89,181.46** and **280,053.81**, respectively. **P0-2 — `HOLD / [U]`** reproduced with **11 `SIZE-KILL`**, zero `SIZE-PASS`, and two unknown sizes, \(n=21,22\). [Census archive](gpu_certified/results/probe03_benchmark2a_census.json) · [Triangle audit](gpu_certified/results/probe01_erdos99_k3.json)
- **Probe 0.4a CPU baseline.** Both witness verifiers and a separate all-pairs integer calculation matched **11/11** archived witnesses. All archived elapsed times met the **150.0 s** cap, with a maximum of **148.1041 s**. Exact ratios verified **9/11** targets. The first-target times for \(n=22,29\) were correctly right-censored as `null`. [CPU baseline](gpu_certified/results/probe04a_cpu_baseline.json)
- **Probe 0.4b CPU baseline.** The 18-thread rerun matched the archived exact results across five repetitions plus warmup on **2,000,000 tuples per grid**. All three grids had zero invalid or missing witnesses, zero oracle mismatches, zero false exclusions, and **7/7** tamper rejections. Full-grid post-sweep canonical counts matched at **132,528**, **195,945**, and **177,339** for `4x9`, `5x8`, and `4x10`. All **100,576** integer arithmetic cases passed. [CPU baseline](gpu_certified/results/probe04b_cpu_baseline.json)

## Pending Colab execution `[U]`

Bench 0 hardware measurements, Probe 0.4a CUDA quality and timing, and Probe 0.4b CUDA compilation, parity, and speed remain unmeasured. GPU gate outcomes `P0-4` and `P0-3A` remain `[U]`.

VERDICT: FAIL
