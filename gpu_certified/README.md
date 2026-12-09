# Project 103 — GPU-Accelerated Certified Geometry (`gpu_certified/`)

This directory houses the design documents, benchmarks, and Colab-ready Phase 0 starter package for the `research/103-gpu` track of Erdős Problem #103 (and linked Erdős Problem #99 unit-equilateral-triangle classification).

> **Strict Operational Guardrails**
> - **Zero Colab Compute Units (CUs) prior to First Human Gate approval.** Local CPU smoke tests consume `0` CUs.
> - **Frozen `n = 11` Artifacts Untouched.** Never modify `proofs/n11_exact/*`, `N11Gate2/*`, `Erdos103/*`, `paper_n11/*`, `Challenge.lean`, `Solution.lean`, or `experiments/cycle30_*`.
> - **Zero GPU Proof Trust (Layer 0 -> Layer 1 -> Layer 2).** Any CUDA/PyTorch floating-point output is treated strictly as an untrusted hint (`0%` proof trust) and must emit finite checkable witnesses verified independently in exact integer/rational arithmetic on CPU (Layer 1) and, where compact enough, unconditionally in Lean 4 (Layer 2).

---

## Directory Layout

- `gpu_certified/docs/01_literature_and_reusability_survey.md` — Primary-source literature audit (`A1`–`A5`, `B1`–`B2`, `C1`–`C3`, Colab FAQ) and Project 103 code reusability audit (`C051`–`C052`), including exact $V_4$ even-$k$ Grid B root counts (`n = 9: 39,988`, `n = 10: 61,726`, `n = 11: 75,790`, `n = 12: 75,114`), sharp stability interval `(113/1024, 65/256]`, and `n = 13` grid alternatives (`4x9`, `5x8`, `4x10`).
- `gpu_certified/docs/02_human_gate_design_and_benchmarks.md` — Candidate goal evaluation (`Goal A`–`Goal E`), like-for-like CPU vs. GPU comparative benchmark suite (`Benchmark 0`, `1`, `2a`, `2b`), mutually exclusive PASS/KILL decision table and reconciled CU/CPU budgets, Colab starter architecture, and Layer 0–1–2 exact proof contracts (`G1`/`G2`/`D(n)`/`h(n)`).
- `gpu_certified/colab/benchmark0_colab_probe.py` — Standalone CLI-runnable Phase 0 hardware/geometry/checkpoint/witness probe (`schema v11`; Python 3.10+ recommended, Python 3.9 stdlib fallback supported; fail-closed `--require-gpu` mode for Colab; non-removable runtime checks safe under `python3 -O`; two-phase crash-safe `.budget_inflight.json` (`v2`) lease + `budget_ledger.json` (`v3`) + post-receipt-commit carry-forward `.budget_committed.json` (`v1`, kernel `st_mtime` stamped after `after_committed_budget` so even final write latency telescopes cleanly across invocations) pairing each snapshot total strictly with its own heartbeat, carrying forward 100% of finalization usage across invocations, preserving previously metered CU across rate changes or uncapped retries, and tracking unrated interrupted/completed intervals explicitly in `unrated_wall_sec` (including inside checkpoints) + `unrated_interval_cu` `[U]` without inventing synthetic rates (`assay I6.a`) + POSIX `ITIMER_REAL` cumulative wall/CU stops; full 3-way accounting snapshot across `budget_ledger.json`, `probe_report.json`, and `run_manifest.json`; standalone `--verify-witnesses` and `--verify-checkpoint [--require-completed]` Layer-1 integer replayers).
- `gpu_certified/colab/phase0_colab_starter.ipynb` — Fail-closed Google Colab notebook (`v11`) mounting Google Drive, binding `PINNED_COMMIT` + `PINNED_SEAL_SHA256` + `git show` blob + exact 8-file sealed inventory + clean worktree check, failing closed when `ENFORCE_CU_CAP=True` lacks an observed CU rate, executing `benchmark0_colab_probe.py --require-gpu --max-wall-sec 900 --verify-checkpoint-prefix --test-resume` under a stable resumable `RUN_DIR`, rejecting uncommitted `.budget_inflight.json` bundles, and independently verifying `run_receipt.sha256` (printing `OUT_OF_BAND_RECEIPT_SHA256`), `run_manifest.json`, explicit key presence & exact 3-way accounting agreement (`invocation_count`, `cumulative_wall_sec`, `unrated_wall_sec`, `cumulative_estimated_cu`) across `budget_ledger.json` / `probe_report.json` / `run_manifest.json`, post-receipt `.budget_committed.json` (`v1`) bound to `OUT_OF_BAND_RECEIPT_SHA256`, independent cap enforcement & metered billing-rate conservation bound to approved notebook configuration (`MAX_WALL_SEC`/`ENFORCE_CU_CAP`/`MAX_CU`/`OBSERVED_CU_PER_HOUR`), monotonic lower-bound accounting agreement (`wall`, `unrated_wall`, `cu`) against BOTH verified completed checkpoints (`--verify-checkpoint --require-completed`), and `--verify-witnesses`.

---

## Quick Start

### 1. Local CPU Smoke Test (`0` Colab CUs)

Run from the repository root (outputs to a gitignored scratch directory so the working tree stays clean):

```bash
python3 gpu_certified/colab/benchmark0_colab_probe.py \
  --mode smoke \
  --checkpoint-dir scratch/bench0_local_smoke \
  --shard-id 0 \
  --num-shards 4 \
  --seed 103001 \
  --verify-checkpoint-prefix \
  --test-resume
```

Verify the exported exact integer primal witness file independently (Layer 1):

```bash
python3 -B -I -S gpu_certified/colab/benchmark0_colab_probe.py \
  --verify-witnesses scratch/bench0_local_smoke/primal_witnesses.json
```

What this verifies locally (`0` CUs):
1. **Exact Grid B $V_4$-Canonical Enumeration & Regression Check:** Independently enumerates all `4x8` Grid B ($U = 2^{25}$, $y_{\max} = \frac{7}{8}U$) $V_4$-orbits for $n \in \{9, 10, 11, 12\}$ (`39,988`, `61,726`, `75,790`, `75,114`), verifies Burnside orbit sums (`159,952`, `246,246`, `303,160`, `299,728`), and reproduces the legacy `enumerate_grid_roots_exact` even-$k$ tie overcounts (`+10,932` at $n = 10$, `+10,774` at $n = 12$; `+0` at $n = 9, 11$).
2. **Zero-Float Exact Algebra Checks:** Proves exact integer $L_{12} = \lfloor U^2 / (5 + 2\sqrt{3}) \rfloor = 133{,}020{,}603{,}725{,}856$ via exact integer squaring, and (when `proofs/n11_exact/n11_certificate.json.gz` is present) verifies its frozen SHA-256 read-only plus all `18` active `B_10*` polynomial identities in $\mathbb{Q}[z]/(P_{11}(z))$.
3. **Resumable Deterministic Shards & Immutable-Input-Bound Checkpoints (`--test-resume`):** Retains genuine checkpoints across restarts (never unlinks unless `--fresh`), binds checkpoints to `input_roots_sha256` + self-hash + strict literal-`int` counter invariants, optionally replays the prefix (`--verify-checkpoint-prefix`) to defeat forged checkpoints, and proves unaligned preemption parity.
4. **Layer 0 -> Layer 1 Replayable Integer Primal Witnesses (`primal_witnesses.json`):** Exports full exact integer coordinate lists `[[X_i, Y_i], ...]` validated strictly for literal `int` types and independently replayable via `--verify-witnesses`.
5. **Strict Manifest & Compact Receipt (`run_manifest.json` + `run_receipt.sha256`):** Inventories only the current run's deterministic artifacts, rejects `NaN`/`Infinity`, enumerates every `null`/unmeasured metric in `unknown_fields` / `n_unknown`, and enforces `--max-wall-sec` / `--max-cu` hard stops.

### 2. Google Colab Execution (ONLY After Human Gate Approval)

1. Open `gpu_certified/colab/phase0_colab_starter.ipynb` in Google Colab and select a GPU runtime (T4, L4, A100, or H100).
2. Set `PINNED_COMMIT` (40-char commit SHA) AND `PINNED_SEAL_SHA256` (64-char SHA-256 of `research/seals/007-gpu-certified-geometry-phase0-v11.seal.json`) from the approved First Human Gate commit.
3. Run all cells. Cell 2 binds the seal blob to `PINNED_COMMIT` + `PINNED_SEAL_SHA256`, checks exact 8-file sealed inventory + clean worktree, and verifies all 8 file hashes before execution. Cell 3 enforces `ENFORCE_CU_CAP=True` (failing closed unless `OBSERVED_CU_PER_HOUR` is supplied from Colab's Resource Panel; set `ENFORCE_CU_CAP=False` only to opt out -> `estimated_cu: null [U]`) and runs with `--require-gpu --max-wall-sec 900` under a stable Drive `RUN_DIR` so disconnects resume cleanly.
4. Cell 4 verifies every required receipt row (`run_manifest.json`, `probe_report.json`, `primal_witnesses.json`, `budget_ledger.json`, main checkpoint, and resume-test checkpoint when `TEST_RESUME=True`), replays `--verify-checkpoint --require-completed` on both checkpoints + `--verify-witnesses`, and prints `OUT_OF_BAND_RECEIPT_SHA256` to record independently outside the archive bundle.
5. Archive the **entire `RUN_DIR`** (`run_receipt.sha256`, `run_manifest.json`, `probe_report.json`, `primal_witnesses.json`, `budget_ledger.json`, and all listed `*.ckpt.json` files) into `data/vault/<run_id>/` and verify locally against `OUT_OF_BAND_RECEIPT_SHA256` before advancing past Phase 0.
