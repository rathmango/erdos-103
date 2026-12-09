# Decision 014 — First Human Gate Approval (Option B) & 1,000-CU Compute Envelope

- **Date (UTC):** `2026-12-09T08:28Z`
- **Branch / Pinned Commit:** `research/103-gpu`, `b1ddf2bc8b088ea5fa01505fce74a1bfbe347700` (pushed to `origin/research/103-gpu`)
- **Verified Pre-Gate Seal & Audit:** `research/seals/007-gpu-certified-geometry-phase0-v11.seal.json` (`45f35e34dce26063ada92c731100852e7dc99d82b4d45f848257581dc0c242a4`, `8 checked, 0 failed`), `research/audits/018-gpu-track-human-gate-l3-signoff-pass.md` (`VERDICT: PASS [V]`, `0` blockers)
- **Preceding Decision & Spec:** `research/decisions/013-gpu-track-human-gate-charter.md`, `research/specs/007-gpu-certified-geometry-phase0.spec.md` (`v11`, preserved unmodified)

## Human Gate Authorization
1. **Option B Approved:** Full Phase 0 execution (`Bench 0`, `Probe 0.1`, `Probe 0.2`, `Probe 0.3`, `Probe 0.4a`, `Probe 0.4b`) and remote `git push` of `research/103-gpu` are authorized.
2. **Compute Envelope Updated:** The user explicitly authorized up to **`1,000` Colab Compute Units (CUs)** across `research/103-gpu` and directed that engineering time be focused squarely on core mathematics, high-performance CPU/GPU solvers, and exact proof certification rather than micro-budget accounting polish.
3. **Unchanged Non-Negotiable Invariants:**
   - **Zero GPU proof trust:** Every proof step (`n = 10, 12, 13, ...`) and every primal upper-bound witness remains strictly Layer-1 exact integer/rational verified (and Lean 4 conditional Layer-2 where applicable).
   - **Frozen `n = 11` artifacts & `N_CONFIRM` holdout firewall:** Remain 100% untouched.
   - **`Spec 007 v11` scientific PASS/KILL gates & like-for-like benchmark definitions:** Preserved intact as the Phase 0 evaluation protocol.

## Execution Plan & Ownership (`AGENTS.md` Rule 1.5)
- **Execution owner: Carbon High (swarm) —**
  1. `cpp-phase0` worker: Implement & execute `Probe 0.1` (Erdős #99 `#K_3` verification on Huang `n = 10..20`), `Probe 0.2` (`Benchmark 1`: 18-core C++20 + native `HiGHS 1.16.1` exact verifier & solver calibration on `n = 9` and frozen `n = 11`, Clock 1A/1B, Top-500 Farkas, stress & `T1`–`T10` tamper suite -> `Gate P0-0`), and `Probe 0.3` (`Benchmark 2a`: sealed stratified `n = 12` & `n = 10` Grid B $V_4$ census -> `Gate P0-1`).
  2. `gpu-phase0` worker: Implement & locally CPU-verify `Probe 0.4a` (GPU PyTorch/CUDA `10^4`-replica primal minimax + matched 18-core CPU baseline across the 11 sizes `{16, 21, 22, 29, 10, 12, 13, 14, 15, 18, 20}`, exporting Layer-1 exact integer `primal_witnesses.json`), `Probe 0.4b` (`Kernel G1` CUDA witness-emitting prescreener + matched 18-core C++20 baseline + direct bitboard clique-DFS across `4×9`, `5×8`, `4×10` `n = 13` grids), and a clean Colab runner notebook (`gpu_certified/colab/phase0_gpu_benchmarks.ipynb`) so the user can execute `Bench 0 + Probe 0.4a + Probe 0.4b` directly on Colab A100/H100!
