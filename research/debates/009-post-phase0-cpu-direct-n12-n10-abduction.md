# Debate 009 — Post-Phase-0 Landscape, CPU-Direct Exact Certification (`n = 12, 10, 13`) & GPU Trust-Boundary Bottleneck

- **Date:** 2026-12-09
- **Protocol:** `AGENTS.md` Rule 1 — Strict Two-Stage Zero-Anchoring Abduction (`assay I3`)
- **Partner:** Fresh uncontaminated Carbon High session (English-only inter-agent debate; session identifiers omitted per `assay I7.d`)
- **Baseline Commit:** `d390e58` (`research/103-gpu`, post-`L3` Closure Audit `021` + Colab `T4` real-CUDA run)

---

## 1. Stage 1 — Raw-Facts-Only Unanchored Input Sent to Partner

Only verified Phase 0 facts (`[V]`, Audits `019`–`021`) and raw Colab `Tesla T4` observations (`[L-PROBE]`) were provided, with **zero Lead-proposed hypotheses, candidate options, or proof sketches**:
- Frozen `n = 11` repository baseline (`proofs/n11_exact/`, `N11Gate2/`, `Erdos103/`) and verified local Huang (Dec 2026) archive `papers_local/huang_2026/zenodo_v1/ppl083_results.json` (SHA-256 `d4a1cf9ad9c1ffdcd9c5a215802b2261908f8799994d76d7afb9e03bc780eb8f`). *(Note: Stage 1 prompt contained a prose error writing `D(11) = sqrt(7 + 2*sqrt(3))`; independently caught and purged by the partner in Stage 1.)*
- `Gate P0-0 = PASS [V]`: Streaming C++20 + HiGHS 1.16.1 verifier replays frozen `n = 11` (`877,040` leaves) at `tol = 0`, peak RSS `6.73 MiB (1t)` / `24.44 MiB (18t)`, `106.2x` speedup vs Python, `0` UBSan errors, `10/10` tampers + `4294967300` slot-wraparound rejected, `459,540/459,540` Top-500 Farkas recovery.
- `Gate P0-1 = PASS-CPU-DIRECT [V]`: Full 100% Grid B census (`|S_split| <= 5,000`, `w_i = 1`): `n = 12` (`75,114` roots, `|S_hard| = 2`, both closed in an L3 slice at `1,395` & `556` leaves, `L_est = 89,181.46`, `T_CPU ~ 1.54 s`); `n = 10` (`61,726` roots, `|S_hard| = 99`, `L_est = 280,053.81`, `T_CPU ~ 4.85 s`).
- `Gate P0-2 = HOLD / [U] [V]`: Erdős #99 `#K_3(10..20) = [2,1,7,2,1,2,1,5,3,12,2]`, `11/11` `SIZE-KILL`, `min_inactive - 1 > 7.2866e-5`; `n = 21, 22` `[U]`.
- `Probe 0.4a` CPU `[V]` (`9/11` targets met, `11/11 <= 150 s`, `11/11` witnesses verified) and `Probe 0.4b` CPU `[V]` (`n = 13` full-grid bitboard clique-DFS + 2-sweep FBBT: `4x9 = 132,528` in `2.44 s`, `5x8 = 195,945` in `6.56 s`, `4x10 = 177,339` in `3.12 s`; `72/72` Huang non-exclusion).
- Colab `Tesla T4` `[L-PROBE]` (`0.11 CU` spent; `A100`/`H100`/`G4`/`L4` regionally unavailable across Pro+ and Pro accounts): `Bench 0` FP32/FP64 `3,998.4 / 251.3 GFLOP/s` (`0.0628`); `Probe 0.4a` failed at `torch.cuda.reset_peak_memory_stats(device)` before context init; `Probe 0.4b` CUDA `nvcc -O3` passed `exact_cpu_parity_verified = true` (`tol = 0`), `false_exclusions = 0`, kernel `28.5–64.3 ms` vs M5 Pro `94–249 ms`, PCIe `4–5 ms`, but 2-core host `tuple_pack + cpu_layer1_replay = 0.42–0.47 s` (`R_gpu = 0.21x–0.46x`).

---

## 2. Stage 1 — Partner-Originated Unanchored Findings & Competing Hypotheses

### Primary Catches Raised Independently by Partner
1. **Literature priority boundary:** Huang (4 Dec 2026, `arXiv:2612.00404v1`, Zenodo `10.5281/zenodo.24814202`) proved `n = 9` (`D(9)` deg-13 minimal polynomial, `h(9) = 1`, `#K_3 = 0`) and explicitly stated *"For $10 \le n \le 20$, global optimality remains open"*. Thus `n = 10` and `n = 12` are open with acute scooping urgency following Huang's publication 5 days ago.
2. **`D(11)` prose monotonicity catch:** Caught that `sqrt(7 + 2*sqrt(3)) = 3.2348 > D(12) = 2.9093`; true certified `D(11) ≈ 2.8674545` (`D(11)^2 ≈ 8.2222953`).
3. **Strict `h(n) : ℕ∞` vs. modulo-rattler multiplicity:** Strict congruence count alternates violently across $n = 7..12$: $1, \top, 1, \stackrel{?}{1}, \top, \stackrel{?}{1}$.
4. **`n = 12` vs. `n = 10` census gap:** Both hard roots of `n = 12` already closed (`~89,827` leaves total), whereas `n = 10` still has `99` hard roots capped at `500` leaves.

### Partner-Originated Competing Explanations (`H1`–`H4`) & Trajectories (`T1`–`T5`)
- **H1 (Shell-Closure Slack & Rattler Degeneracy):** $n = 12$ is ~10x smaller than $n = 11$ because $D_{11} \to D_{12}$ grows only `+1.46%` with zero rattlers, whereas $D_{12} \to D_{13}$ jumps `+8.31%` — predicting a possible post-shell B&B branching surge at `n = 13`.
- **H2 (Local-Rigidity & Carathéodory Razor's-Edge Risk):** At `n = 10`, $d = 16$ spatial DOFs have exactly $17 = d + 1$ active constraints — the Carathéodory minimum! First-order Lemma 3.1 holds iff all 17 kernel stresses are strictly positive (`R_f > 0`).
- **H3 (Trust-Boundary Amdahl Wall):** Under zero GPU proof trust, Colab's 2-vCPU host `tuple_pack + cpu_layer1_replay` (`0.42–0.47 s`) dominates end-to-end latency regardless of GPU speed, while `T4` FP64 (`251 GFLOP/s`) is weaker than local M5 Pro.
- **H4 (Skeptical / Null Hypotheses):** `Probe 0.4a` beating `B1` at `n = 16, 21` is likely a 5-decimal display-rounding artifact (`S2`); `Probe 0.1` supports the Erdős #99 finite null hypothesis $n_0 = 10$ (`S3`).
- **Competing Trajectories:** `T1` (CPU-direct `n = 12, 10` exact optimality + uniqueness + Lean 4, completing $2 \le n \le 12$), `T2` (`n = 13` `4x9` CPU B&B census), `T3` (asymptotic `h(n)` in Lean 4), `T4` (medium-$n$ primal / `n = 21, 22` Krawczyk), `T5` (stronger convex cuts for `n = 13, 14`).

---

## 3. Pre-Commitment Empirical Verification & Stage 2 Cross-Challenge

Before Stage 2, the Lead Researcher executed the partner's mandatory `0`-CU local checks:
1. **`Probe 0.1` tight inactive gap:** Occurs exclusively at `n = 18` (`7.2866e-5`). Target sizes have huge inactive gaps: `n = 12` (`0.41421`), `n = 10` (`0.24777`), `n = 13` (`0.06873`).
2. **S2 confirmed:** `strict_A5 = False` across all 11 sizes in `Probe 0.4a`.
3. **Priority check:** Zero preprints since 4 Dec 2026 claiming global optimality for `n = 10` or `n = 12`.
4. **First-Order Lemma 3.1 Rigidity LP Audit (`[L-PROBE]` — decisive breakthrough):**
   - `n = 12` (`6/6` $D_3$-symmetric frames): ALL `6/6` strictly first-order rigid, **`R_f = 1.4690e-2`** (`492,914` grid units at $2^{25}$ = `1.47%` of diameter).
   - `n = 10` (`5/5` frames): ZERO Carathéodory failure (all 17 stresses strictly positive!), ALL `5/5` strictly first-order rigid, **`R_f = 2.525e-3` to `4.557e-3`** (`84,733–152,900` grid units at $2^{25}$).
   - `n = 13` (`6/6` frames): ALL `6/6` strictly first-order rigid, **`R_f = 3.217e-3` to `4.439e-3`** (`107,957–148,940` grid units at $2^{25}$).

### Stage 2 Cross-Challenge Traps Audited & Resolved Together
1. **Relaxed-$L_n$ B&B + Exact-$D^*$ Lemma 3.1 Soundness:** Zero loophole when normalizing any candidate $A$ with $\operatorname{diam}(A) = d \le D^*$ by **$1/d$** (not $1/D^*$): every pair satisfies $L_n / U^2 \le 1/(D^*)^2 \le 1/d^2 \le \|q_i - q_j\|^2 \le 1$, so non-local leaves soundly refute $q(A)$ and surviving local leaves satisfy the unrelaxed $[1/(D^*)^2, 1]$ system directly.
2. **Single-Root Square-Root-Free Frame Congruence (`h(10) = 1` vs. `h(10) <= 5`):** For `n = 10`, certify ONE canonical root $(q_0^*, u^*)$ on frame `0` via $17 \times 17$ Krawczyk and propagate all other frames $f = 1..4$ via the exact integer-coefficient quadratic rigid motion using unit vector $\Delta_f = q_{0,b_f}^* - q_{0,a_f}^*$ (zero square roots, zero division). For `n = 12`, complex normalization divides by $|z_1 - z_0|^2 = 5 + 2\sqrt{3} \in \mathbb{Q}(\sqrt{3})$, canceling the outer square root so every normalized frame coordinate lies purely in $\mathbb{Q}(\sqrt{3})$.
3. **Interval-Tolerant Lemma 3.1 (`qf in {8, 2, 0}`) + Outward $Q_f^*$ Endpoint Containment:** Evaluate $E_v$ over exact rational interval box $Q_f^*$, check $E_v + R_f \sum_e \mathrm{qf}_e w_{v,e} < 1$, store explicit `(frame_id f, v4_op g, perm pi)` on each local leaf, and verify leaf box containment against transformed $Q_f^*$ endpoints (also soundly covering adjacent-cell boundary leaves where $\tilde{q}^* \notin B_\alpha$).
4. **Even-$k$ $V_4$ Completeness (`k = 8` for `n = 10`, `k = 10` for `n = 12`):** Replace any odd-$k$ `ucnt` heuristic with the exact full-orbit lexicographic minimum $S = \min_{\mathrm{lex}}\{\mathrm{sort}(S), \mathrm{sort}(\sigma_x(S)), \mathrm{sort}(\sigma_y(S)), \mathrm{sort}(\sigma_x\sigma_y(S))\}$ in generator, standalone verifier, and Lean 4.
5. **Flipped Ordering Improvement:** Run a `~3`-minute local CPU **Gate 0** (exact `min_lex` root audit, un-cap `n = 10`'s `99` hard roots at $U = 2^{25}$, 1-shot `500`-leaf `n = 13` `4x9` census, time-boxed `P_{10}(z)` LLL/PSLQ probe) **BEFORE** sealing `Spec 008` so grid resolution and whether `n = 13` joins the CPU-direct batch are settled up front.

---

## 4. Converged Decision & Execution Declaration

- **Adopted Sequence:**
  1. **Gate 0 (`~3 min` local CPU, `0` CUs):** Run exact `min_lex` audit for `n = 12, 10`, un-cap all `99` hard roots of `n = 10` at $U = 2^{25}$ (plus full un-capped `n = 12`), run 1-shot `500`-leaf CPU census on `n = 13` `4x9` (`132,528` roots: `< 5M` include vs `>= 20M` defer), and run time-boxed `<= 5 min` LLL/PSLQ probe for $P_{10}(z)$ ($\deg \le 24$).
  2. **Pre-Registration & Milestone 1 (`Spec 008` sealed + `L3 xhigh` audited):** Unified streaming C++20 emitter + zero-dependency Python Layer-1 exact verifier implementing all 4 Stage 2 soundness locks; lock **`n = 12`** (`D(12) = \sqrt{5 + 2\sqrt{3}}, h(12) = 1, \#K_3 = 7`) first, then **`n = 10`** (`D(10), h(10) = 1, \#K_3 = 2`), (plus `n = 13` iff Gate 0 passes `< 5M`).
  3. **Milestone 2 (Lean 4 Formalization in `Erdos103/`):** Reuse `N11Gate2` non-local exclusion soundness + formalize `local_rigidity_unique` and global optimality/`h(n) = 1` (`sorry`-free, completing $2 \le n \le 12$).
  4. **Deferred GPU Track:** Hold Colab A100/H100 re-run (with `Probe 0.4a` 1-line CUDA init fix + Audit 021's 3 GPU-launcher micro-items) until off-peak A100/H100 stock recovers after Milestone 1 is locked `[V]`.

Execution owner: Carbon High (swarm) — Gate 0 fast CPU feasibility checks (`n = 12`/`10` exact `min_lex` & uncapped closure, `n = 13` `4x9` 500-leaf census, time-boxed $P_{10}(z)$ LLL/PSLQ probe), followed after `Spec 008` seal by unified `n = 12` & `n = 10` exact certificate generation and zero-dependency Layer-1 verifier.
