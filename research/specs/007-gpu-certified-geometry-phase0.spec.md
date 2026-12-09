# Spec 007: Phase 0 Discriminating Triage, Like-for-Like CPU vs. GPU Benchmarks & Exact Proof Contracts for `research/103-gpu`

- **Version:** `v11` (remediates the final single runtime item `B5` from `research/audits/017-gpu-track-human-gate-l3-final-pass.md` — capturing `.budget_committed.json` write latency via telescoping kernel `st_mtime` (`os.utime`) after `after_committed_budget` while keeping all closed `B1`–`B4`, `B6`, `O1`–`O3` sections byte-identical to `v5`–`v10` — prior to any Phase 0 execution; `0` Colab CUs spent; `0` evaluation data touched)
- **Date (UTC):** `2026-12-09T08:12Z`
- **Branch / Base Commit:** `research/103-gpu` (branched from verified `n = 11` Lean 4 commit `3c3a4b94cd99eba5737a862827f6433df85dcbf2`; zero edits to frozen `n = 11` artifacts)
- **Regime (`I5.a`):** Hybrid — **Deductive** (exact integer/rational computer-assisted global optimality & multiplicity proofs; conditional Tier-2 Lean 4 formalization) with **Empirical** Phase 0 hardware/tree-complexity triage & primal discovery (`domains-math.md`, `I4.a`, `I5.b`, `I5.c`).
- **Pre-Execution Governance:** Strictly **0 Google Colab Compute Units (CUs)** consumed before First Human Gate approval of this committed & sealed `v11` spec, its hardened Colab starter package (`v11`), and a fresh strictly path-scoped unexposed `L3` `xhigh` final signoff (`research/audits/018-gpu-track-human-gate-l3-signoff-pass.md`, superseding `009`–`017` per `I7.b`).
- **Preceding Abduction & Charter:** `research/debates/008-gpu-certified-geometry-abduction.md` (`assay I3`), `research/decisions/013-gpu-track-human-gate-charter.md`.

---

## 1. Falsifiable Research Questions (`I4.a`)

Before committing substantial GPU credits or locking onto a single problem size `n`, Phase 0 evaluates four independent, falsifiable questions:

1. **Q1 (CPU-First Exact Closure of `n = 12` and `n = 10`):** On the exact Klein four-group $V_4$-canonical Grid B decompositions (`n = 12`: `75,114` roots, candidate $D^2 = 5 + 2\sqrt{3}$, exact $L_{12} = 133{,}020{,}603{,}725{,}856$; `n = 10`: `61,726` roots; `C051` `[V]`) with verified local rigidity radii (`C032` `[V]`: `min R_grid >= 322,256` at `n = 12`, `5.04x` `n = 10`'s `>= 64,001` and `5.82x` `n = 11`'s `>= 55,411`), does an optimized 18-core Apple M5 Pro C++20 engine close `n = 12` and/or `n = 10` within `<= 1.5e7` leaves and `<= 12h` wall-clock (`0` CUs), or do they exhibit localized deep-neck stalls (`Signal M`) vs. broad uniform volume (`Signal G`)?
2. **Q2 (Erdős #99 Pinned-Triangle Shortcut `D_triangle(n) > U_n`):** Huang (2026) Table 4 already publishes unit-equilateral-triangle counts **`[2, 1, 7, 2, 1, 2, 1, 5, 3, 12, 2]`** (`>= 1` for every `n = 10..20`, `C051` `[V]`), establishing $D_\triangle(n) \le U_n^{\text{Huang}}$ at Huang's thresholds once replayed. At locked certified thresholds $U_n$, does independent verification of `n = 10..20` plus Krawczyk-certified algebraic contact graphs (banning naive rounded-$\mathbb{Q}^2$ checks) for `n = 21, 22` — or any strictly tighter certified $U_n^{\text{new}} < U_n^{\text{Huang}}$ from `Probe 0.4a` — yield at least one certified `#K_3 = 0` configuration?
3. **Q3 (GPU `Kernel G1` Qualification — `Goal C` & `n = 13`):** On a **100% identical algorithmic workload** (`2,000,000` deterministic raw 11-tuples on each of the three valid `n = 13` `ymax = 7/8` grids: `4x9` [`30` cells, `54.63M`], `5x8` [`32` cells, `129.02M`], and `4x10` [`32` cells, `129.02M`], `C051` `[V]`), does a Colab CUDA witness-emitting prescreener (`Kernel G1`, exact 2-pass FBBT + 3/4-clique pruning) beat an 18-core Apple M5 Pro C++20 baseline running the **exact same inference rules** by **`>= 5.0x` end-to-end** (strictly including tuple packing, H2D/D2H transfers, witness decoding, exact CPU integer witness replay, rejected/missing-witness fallback, and off-VM network transfer time when verified off-VM)?
4. **Q4 (GPU Primal Competitiveness — `Goal B`):** Within a hard cap of `<= 2.5` CUs (`<= 30 min`, `150 s`/size across `11` fixed sizes), does an SRAM-resident FP64 multi-start GPU primal search match all four `B1` reference upper bounds (`n = 16, 21, 22, 29`, `C045` `[V]`), strictly improve at least one archived replayable `A5` record (`C043` `[V]`) with Layer-1 exact integer certification, and establish its timed speed vs. a matched local 18-core CPU multi-start baseline?

---

## 2. Sealed Inputs, Exact Proof Contracts & Firewall (`I4.a`, `I5.b`, `I5.c`)

### 2.1. Sealed Pre-Registration Inputs (`research/seals/007-gpu-certified-geometry-phase0-v11.seal.json`, append-only superseding `v2`–`v10` seals)
Committed & git-anchored (`anchor: COMMITTED`, `git_dirty: false`, `sealed_at_utc >= spec_date_utc`) BEFORE any Phase 0 execution:
1. `research/specs/007-gpu-certified-geometry-phase0.spec.md` (this file, `v11`)
2. `research/oracle.md` (oracle & exposure snapshot)
3. `gpu_certified/docs/01_literature_and_reusability_survey.md`
4. `gpu_certified/docs/02_human_gate_design_and_benchmarks.md`
5. `gpu_certified/colab/benchmark0_colab_probe.py` (`schema v11`)
6. `gpu_certified/colab/phase0_colab_starter.ipynb` (`v11`)
7. `gpu_certified/README.md`
8. `proofs/n11_exact/n11_verification_receipt.json` (read-only calibration anchor for `Benchmark 1`)

### 2.2. Frozen Read-Only Calibration Artifacts (Zero Modifications Allowed)
- `proofs/n11_exact/n11_certificate.json.gz` (SHA-256 `7daa2eceb2ad0408860f218006682eb78da3a793f29a23f4c8918017a72e335b`, `C035` `[V]`)
- `proofs/n11_exact/verify_n11_certificate.py` (SHA-256 `d856fec6e5afd4f332f1c58bfaa28a9a6092fe2f5dcb0b149ff5cbc909da729d`, `C035` `[V]`)
- `N11Gate2/N11FullChallenge.lean` (`S5-N11-Gate2B`, SHA-256 `01b2fc6e713070d12a73f0a156e3c1f720f90725982461c8ad051dd269afb80d`, `C041` `[V]`)
- External Huang `n = 9..20` reference files (`ppl083_results.json`, SHA-256 `d4a1cf9ad9c1ffdcd9c5a215802b2261908f8799994d76d7afb9e03bc780eb8f`, `C029` `[V]`) and archived `B1`/`A5` reference files will be archived & SHA-256 hashed in `data/vault/` before executing `Probes 0.1, 0.2, 0.4a` (any unarchived reference remains `[U]` and blocks dependent gates per Rule 0).

### 2.3. Mandatory Layer 0 -> Layer 1 -> Layer 2 Exact Proof Contracts (Blocker 4 Resolution)
- **Layer 0 (Untrusted Compute — `0%` Proof Trust):** Any Colab GPU execution emits **finite checkable witnesses only**. Opaque "infeasible/pruned" booleans are strictly banned.
  - **`Kernel G1` Witness Schema (`g1_contraction_v1` — Bound Strictly to Verifier-Owned State):**
    - Verifier owns the sealed target `(grid_id, U_scale, L_target, U2_target)` (using `9 | U_scale` for `4x9`, `5 | U_scale` for `5x8`/`4x10`, or exact `Fraction` grid endpoints) and independently reconstructs the exact closed integer box for `box_id = (root_id, depth, path_bits)`.
    - Witness payload `{grid_id, box_id, steps: [(rule_id, i, j, axis, k_int)], terminal_rule, terminal_pair}` where `rule_id ∈ {NARROW_UPPER, NARROW_LOWER, CLIQUE_INCOMPAT}` and `terminal_rule ∈ {GAP_GT_U2, REACH_LT_L, EMPTY_INTERVAL, CLIQUE_INCOMPAT_PAIR}`.
    - **Layer-1 CPU Acceptance Rule:** Verifier checks `witness.grid_id == sealed.grid_id` and `witness.box_id == expected.box_id` (NEVER trusting witness-supplied cutoffs or boxes!). For every step, verifier enforces distinct in-range point indices `0 <= i < n`, `0 <= j < n`, `i != j` (and `axis ∈ {0, 1}` for narrowing steps), and replays against verifier-owned `L_target`, `U2_target`:
      - `CLIQUE_INCOMPAT(i, j)`: verifies `dmin2(box_i, box_j) > U2_target` or `dmax2(box_i, box_j) < L_target` directly;
      - `NARROW_UPPER(i, j, axis, k_int)`: verifies `rem_hi = U2_target - min_o^2 >= 0` and **`(k_int == 0 and rem_hi == 0) OR (k_int > 0 and (k_int - 1)^2 < rem_hi <= k_int^2)`** (exact outward ceiling `ceil_isqrt`, handling the `rem_hi == 0` boundary cleanly!), then narrows `box_i[axis]` to `[max(a, c - k_int), min(b, d + k_int)]`;
      - `NARROW_LOWER(i, j, axis, k_int)`: verifies `z = L_target - max_o^2 > 0` and `k_int >= 0` with `k_int^2 <= z < (k_int + 1)^2` (exact outward floor `isqrt`), then applies the exact lower-exclusion narrowing rules (`b - c < k_int => v = min(v, d - k_int)`; `d - a < k_int => u = max(u, c + k_int)`);
      - Terminal contradiction: verifies `nx^2 + ny^2 > U2_target`, `fx^2 + fy^2 < L_target`, or `lo > hi` (with distinct in-range `terminal_pair` indices).
    - **Checked Arithmetic Scope:** Checked `__int128` (with explicit pre-checked bit-width bounds) or arbitrary-precision GMP `mpz_t`/`mpq_t` / Python `int`/`Fraction` applies to **every intermediate sum, difference, product, cast, and division**; silent integer wraparound is forbidden.
    - **Invalid / Missing Witness Accounting & Fallback:** Any rejected witness (`n_witness_invalid`) OR missing witness for a GPU-claimed pruned tuple (`n_witness_missing`) NEVER prunes the box; it increments `n_rejected_total = n_witness_invalid + n_witness_missing` in `r_rej = n_rejected_total / n_gpu_claimed_pruned` and falls back to exact CPU `propagate_exact_int` (whose wall-clock cost is included in `T_GPU_e2e`).
    - **Exhaustive Root & Child Coverage:** CPU independently enumerates `100%` of canonical $V_4$-roots and checks that every root index `[0, N_roots)` and every bisected parent-to-child split `[lo, hi] = [lo, cut] ∪ [cut, hi]` (`lo < cut < hi`) is completely covered with `0` gaps.
  - **`Kernel G2` Gram-PSD & 2D Planarity Witness Schema (`g2_cut_v1` — Zero Free Offset `c`!):**
    - Explicitly separates Euclidean PSD (`G >= 0`, which certifies only $\mathbb{R}^{m-1}$ embeddability) from **2D planarity** (`rank(G) <= 2`):
    - **PSD Separator (`G2-PSD`, strictly `c == 0`):** Emits vertex subset `(v_0, v_1, ..., v_{m-1})` (`m ∈ {4, 5}`), exact rational unit lower-triangular `L ∈ Q^{(m-1)×(m-1)}`, and exact rational diagonal `D` with every pivot `D_k >= 0`. Layer-1 CPU computes `Y = L D L^T` in exact rational arithmetic (guaranteeing $Y \succeq 0$). Because every real Euclidean centered Gram matrix $G(X)$ (`G_{ab} = (d_{0a}^2 + d_{0b}^2 - d_{ab}^2) / 2`) satisfies $G(X) \succeq 0 \implies \operatorname{tr}(Y G(X)) \ge 0$ unconditionally (**no free offset `c` permitted!**), Layer-1 evaluates the exact rational interval upper bound of $\operatorname{tr}(Y G(\text{box}))$ over pairwise squared-distance intervals `[dmin^2, dmax^2]` and accepts the cut **iff** $\operatorname{upper}(\operatorname{tr}(Y G(\text{box}))) < 0$ strictly!
    - **2D Planarity Cut (`G2-CM4`):** Emits 4 point indices `(i0, i1, i2, i3)`. For every planar point set $X \subset \mathbb{R}^2$, the standard four-point Cayley–Menger determinant satisfies $\operatorname{CM}_4(X) = 8 \det G_{3\times 3}(X) = 0$. Layer-1 evaluates $\operatorname{CM}_4$ in exact rational/big-int interval arithmetic over the 6 squared-distance intervals `[dmin^2, dmax^2]` (or exact rational Bernstein enclosure) and accepts **iff** `0 ∉ [CM_4_lo, CM_4_hi]` strictly!
    - **Checked Arithmetic Scope:** Same exact rational/GMP/`__int128` rule across every sum, difference, product, cast, and division.
  - **Compact Frontier Path Encoding:** Variable-length host frontier record `(root_id: u32, depth: u16, path_bits: ceil(depth/8) bytes)` = **`6 + ceil(depth / 8)` bytes** (`16 B` at `d = 80`, `40 B` at `d = 272`, `44 B` at `d = 298`; never truncating deep paths).
- **Layer 1 (Tier-1 Exact Proof Base — Mandatory for ALL Claims, `<= 2.0e8` leaves):**
  - Streaming C++20 `int128`/GMP verifier (`< 50 MiB` RAM, zero floats) + dual-blind clean-room stdlib Python/Rust verifier (`assay I2.d`, verifying deterministic proof claims on locked inputs) + unexposed `L3` `xhigh` audit.
  - **Distinct Proof Obligations for `D(n)` vs. `h(n)`:**
    - *Rigorous Upper Bound `D(n) <= U_n`:* Independently replayable exact integer/rational witness (`primal_witnesses.json` or exact algebraic/Krawczyk witness) verified in exact integer/rational arithmetic.
    - *Exact Global Optimality `D(n) = U_n`:* (i) Certified feasible witness `D(A_n^*) <= U_n`; (ii) exhaustive canonical root coverage (`0` skipped roots) + complete closed parent-to-child split coverage (`[lo, hi] = [lo, cut] ∪ [cut, hi]`, `0` unresolved boxes); (iii) every non-local leaf (`interval`, `cone`, `Farkas`, `G1`, `G2`) proves no feasible configuration with `D <= U_n` exists in the box, while every local leaf proves **`D(X) >= U_n` for every feasible configuration `X` in the box** — either by Lemma 3.1 local rigidity of the full `n`-point set (for `h(n) = 1`) OR by Lemma 3.1 local rigidity of an embedded `m`-point core `B_m*` (`m <= n`) whose diameter already equals `U_n` (preserving compatibility with multiple or continuum-many equality configurations when rattlers exist, as in `n = 11` `C035`/`C036`!).
    - *Uniqueness `h(n) = 1`:* Requires exact `D(n) = U_n` PLUS coverage of **every** equality configuration (`D = U_n`) by full `n`-point Lemma 3.1 local rigidity leaves mapping into the single isometry class `[A_n^*]` (Krawczyk local uniqueness alone proves ONLY local isolation and `D(n) <= U_n`, NEVER `h(n) = 1`!).
    - *Infinite Multiplicity `h(n) = infinity`:* Requires exact `D(n) = U_n` PLUS a feasible open rattler ball `B_eps(p)` at the proven optimum `D(n)` and an exact finite-to-one quotient argument modulo $E(2)$ isometry (e.g., `|Sym(core)| < infinity`, as in `C036`).
- **Layer 2 (Tier-2 Unconditional Lean 4 Bonus — Conditional, NOT Automatic):**
  - Re-engineering `N11Gate2/VM.lean` requires new per-`n` state/coefficient types, decoders, range checks, soundness lemmas, and `OP_LOCAL` sizing (`60`-bit fits `n_core <= 13` with `<= 8` frames; `64`-bit fits `n_core = 14`; two-word `OP_LOCAL` for `n_core >= 15`, `C052` `[V]`). Leaf thresholds (`<= 5e6` direct / `<= 1.2e7` DAG-compressed) are **`[E]` screening heuristics only**; Lean feasibility is governed by actual compiled instruction storage and `lake comparator --paranoid` RSS/runtime.

### 2.4. Empirical Splits & Holdout Firewall (`I5.c`)
- `explore = N_DEV` (prior `explore_trials = 31` cycles in `research/oracle.md`; increments by `+1` upon Phase 0 execution; sizes strictly in small-`n` `{9..22, 29}` / `<= 60`, disjoint from `N_CONFIRM`).
- `confirm = N_CONFIRM` (`{247, 264, 364, 384, 499, 517, 690, 704, 913, 928}`): **`confirm_peeks = 1/1` (spent, quarantined)**. Zero access (`evaluated_confirm_sizes = []`).

---

## 3. Sealed Like-for-Like Phase 0 Benchmarks & Protocols (Blocker 3 Resolution)

Mandatory baselines:
1. **`CPU-Py` (Archived Reference Verifier):** `proofs/n11_exact/verify_n11_certificate.py` (`348.139s` archived receipt = `2,519.2 leaves/s`, single-core Python, `C052` `[V]`).
2. **`CPU-C++18` (Primary Local Competitor):** Optimized C++20 (`clang++ -O3 -mcpu=native`), 18 logical threads on Apple M5 Pro (48 GiB RAM), exact `int64`/`int128` propagation, bitboard clique enumeration, warm-started dual simplex + exact integer Farkas check.
3. **`CPU-Solver` & Timed CPU Primal Baseline:** Archived `B1` Table 1 upward-rounded 5-decimal bounds (`12.88924, 17.77499, 19.05398, 25.92460` at `n = 16, 21, 22, 29`, `C045` `[V]`) + archived replayable `A5` records (`C043` `[V]`) for **solution quality**, PLUS a **timed local 18-core CPU multi-start baseline** running the identical smooth-minimax formulation, seed schedule, per-size `150 s` cap, stopping criteria, and Layer-1 exact witness checker for **hardware speed** comparison.

### Phase 0 Execution Sequence (Strictly Post-Human-Gate)

| Arm | Sealed Workload, Seeds, Allocation & Equal-Work Protocol | Hardware & Cap | Primary Metrics |
| :--- | :--- | :--- | :--- |
| **Bench 0** *(Colab Hardware Smoke Probe)* | Run `gpu_certified/colab/benchmark0_colab_probe.py --mode full --require-gpu --max-wall-sec 900 --verify-checkpoint-prefix --test-resume` (with `ENFORCE_CU_CAP=True` requiring finite `OBSERVED_CU_PER_HOUR` -> `--cu-per-hour <r> --max-cu 0.5`; opt out only via explicit `ENFORCE_CU_CAP=False`) on pinned commit (`HEAD` + immutable `PINNED_SEAL_SHA256` + 8-file seal inventory verified). Startup `budget_ledger.json` + POSIX `ITIMER_REAL` enforce cumulative wall/CU caps across retries; TF32 off (`ieee_fp32_fp64`); chunked pairwise (`chunk = 64`); pinned `4/16 MiB` H2D/D2H; exports `primal_witnesses.json`, `budget_ledger.json`, `run_receipt.sha256` (`OUT_OF_BAND_RECEIPT_SHA256`), and verifies completed main & resume-test checkpoints (`--require-completed`). *(Hardware smoke only; directed-rounding & `G1/G2` kernels belong to `Probe 0.4b` / `Spec 008+`.)* | Colab GPU (`<= 0.5` CUs, `<= 15 min`) | GPU SKU, VRAM, peak VRAM (`MiB`), IEEE FP32 & FP64 GFLOP/s, `FP64/FP32` ratio, `4/16 MiB` H2D/D2H `GB/s`, Grid B $V_4$ exact parity (`39,988 / 61,726 / 75,790 / 75,114`), unaligned resume parity, standalone `--verify-checkpoint --require-completed` & `--verify-witnesses`. |
| **Probe 0.1** *(Erdős #99 `#K_3` Verification)* | Verify exact/interval unit-triangle counts on Huang `C029` `[V]` Newton boxes (`n = 10..20`, confirming published `[2,1,7,2,1,2,1,5,3,12,2]`) against locked $U_n^{\text{Huang}}$; for `n = 21, 22` (and any strictly smaller certified $U_n^{\text{new}} < U_n^{\text{Huang}}$ from `Probe 0.4a`), require Krawczyk-certified polynomial/Newton-contraction contact proof (`radius r`, `min_inactive - 1 > max(100*r, 1e-6)`) — NEVER naive `#K_3 == 0` on rounded $\mathbb{Q}^2$ coordinates! | Local CPU (`0` CUs, `<= 30 min`) | Per-size outcome (`SIZE-KILL`, `SIZE-PASS`, or `SIZE-UNKNOWN [U]`), exact `delta_cert`, `n_unknown`. |
| **Probe 0.2** *(`Benchmark 1`: Two-Clock C++20 Calibration)* | **Clock 1A (Immutable Replay):** Replay archived Huang `n = 9` (`27,132` leaves) & frozen `n = 11` (`877,040` leaves) verbatim in `CPU-C++18` vs `CPU-Py` (`tol = 0`). **Clock 1B (Production + Replay):** Generate fresh `n = 9`/`n = 11` trees + verify in `CPU-C++18` (timed separately). **Top-500 Farkas Protocol:** Sort `n = 11` roots by `(max_depth desc, leaf_count desc, root_idx asc)`, take top `500`; count `n_lp_infeasible_attempts` (every node where HiGHS dual simplex returns infeasible) and `n_exact_int_verified` (exact `int128` Farkas `minimum > rhs`). **Locked Stress & 10 Concrete Tamper Fixtures (on `n11_certificate.json.gz`):** Non-exclusion on all `6` diameter frames of `B_10* ∪ {p_11^cert}` (`C037`) + `12` canonical walks of Huang `S*` (`C029`) (`0` false exclusions); `10` concrete mutations (`T1`: `L_11 -> L_11+1`; `T2`: `L_11 -> L_11-1`; `T3`: `P_11[0] 19 -> 20`; `T4`: first split `cut -> lo`; `T5`: swap children of first split; `T6`: negate first weight `w -> -w` in first `"F"` leaf; `T7`: empty weight list `[]` in first `"F"` leaf; `T8`: flip `hx -> -hx` in first `"C"` leaf; `T9`: swap `labels_10[0] <-> labels_10[1]` in first `"L"` leaf; **`T10`: delete key `"1805"` from `global_tree["nontrivial"]`** [first explicitly stored Farkas-pruned root; forces implicit interval check failure] -> `10/10` rejections required). | Local 18-core CPU (`0` CUs, `<= 2h`) | Clock 1A parity (`0` diff) & verifier leaves/s; Clock 1B production+replay leaves/s; `farkas_recovery_rate`; stress/tamper pass (`0` false excl, `10/10` tamper reject); per-leaf-type microseconds `(t_iv, t_cone, t_farkas, t_local)`; peak RSS (`MiB`). |
| **Probe 0.3** *(`Benchmark 2a`: Sealed Stratified `n = 12, 10` Census)* | Runs ONLY after `Gate P0-0 == PASS`. On exact $V_4$-canonical Grid B (`n = 12: 75,114`; `n = 10: 61,726`): (1) `100%` exact depth-0 partition (`N_d0` pruned roots); (2) exact `B_cap = 500` census on `100%` of `S_split` (`w_i = 1`) if `|S_split| <= 5,000`, else sort `S_split` by `(sum_i (w_{x,i} + w_{y,i}) asc, root_idx asc)` (zero ties), split into `10` contiguous deciles via `compute_shard_range(|S_split|, d, 10)`, sample `m_d = min(100, N_d)` roots without replacement per decile (`seed = 103020` for `n = 10`, `103022` for `n = 12`), Horvitz–Thompson weight `w_d = N_d / m_d`; (3) allocate `5,000` Knuth walks (`d_max = 60`, `seed = 103120`/`103122`) round-robin across `S_hard` (or `w_d`-weighted with replacement if `|S_hard| > 5,000`), where each walk contributes `Y_r = 2^{d_r}` (proven lower bound when capped), each root `i` has `L_hat(i)` (`1` for `d0`, exact `L_i` for `S_easy`, `mean_{r ∈ R_i}(2^{d_r})` for `S_hard`), and **binding total estimator `L_est = N_d0 + sum_{i ∈ S_easy} w_i * L_i + sum_{j ∈ S_hard} w_j * mean_{r ∈ R_j}(2^{d_r})`**; (4) **Exact Weighted Top-1% Boundary (`S_{1%}`) & `S_stall`:** sort census roots descending by `(L_hat(i) desc, root_idx asc)`, accumulate `W_cum = sum w_i` to `K = ceil(0.01 * N_roots)`, taking exact fractional weight `f = K - W_prev` on any straddling boundary root `i*` for `S_{1%} = (sum_{i < i*} w_i L_hat(i) + f * L_hat(i*)) / L_est`, and lock **`S_stall`** to the exact integer root set `{i <= i*}` (inclusive of `i*`) for identical pre/post-cut `P0-1M` comparison; (5) **Exact Stratified Bootstrap (`B = 2,000`, `seed + 77777`):** if `|S_split| <= 5,000` (full census), hold exact `N_d0` and exact `S_easy` fixed (`w_i = 1`, zero sampling variance) and resample `|R_j|` walks with replacement from `R_j` inside every hard root `j ∈ S_hard`; if `|S_split| > 5,000`, resample `m_d` roots with replacement within each decile `d ∈ {0..9}` (and resample `|R_j|` walks inside each drawn hard root); report percentile 95% CIs `[sorted[50], sorted[1950]]` on `L_est` and `S_{1%}`, plus calibrated `T_CPU` from `Probe 0.2`. *(Finite samples cannot rule out unvisited rare stalls.)* | Local 18-core CPU (`0` CUs, `<= 2h`) | `EXACT_LB`, `L_est` (95% CI), `S_{1%}` (95% CI), calibrated `T_CPU`, `max_depth`, `n_depth_capped`, `n_unresolved_unit_box`. |
| **Probe 0.4a** *(`Benchmark 2b-i`: Primal Quality & Timed Speed Shootout)* | Archive & SHA-256 hash `B1` & replayable `A5` references in `data/vault/` before launch. Fixed `11` sizes `{16, 21, 22, 29, 10, 12, 13, 14, 15, 18, 20}`, hard cap **`150 s`/size** (`1,650 s <= 30 min`, `<= 2.5` CUs total), base seed `103400 + n`, stopping on `150 s` cap or `grad_inf_norm < 1e-12` for `50` consecutive steps (`10^4` GPU replicas vs matched local 18-core CPU multi-start using identical formulation, seeds, caps, and Layer-1 `primal_witnesses.json`). `time_to_first_verified_target` is `null` (right-censored, listed in `censored_sizes` / `n_unknown`) if target not reached within `150 s`. **Reference Precedence:** for each `B1` size, if a `>= 12`-digit certified coordinate reference is archived before launch, match `exact_D2_ub <= D_ref^2 + 10^-9`; otherwise match display-quality bound `exact_D2_ub <= T_B1` (`12.88924, 17.77499, 19.05398, 25.92460`). For `A5`, strict improvement requires archived replayable/exact reference with `exact_D2_ub < ref_lower_endpoint - 10^-9`. | Colab GPU (`<= 2.5` CUs, `<= 30 min`) + local 18-core CPU baseline | Layer-1 exact `max_d2 / min_d2` vs `B1` & `A5`, right-censored `time_to_first_verified_target` (GPU vs 18-core CPU), Krawczyk/PSLQ count, CU spend. |
| **Probe 0.4b** *(`Benchmark 2b-ii`: Equal-Work `Kernel G1` `n = 13` Shootout)* | Runs ONLY after `Gate P0-0 == PASS`. Evaluates **all three valid `n = 13` `ymax = 7/8 U` grids**: `4x9` (`30` cells, `C(30,11)=54,627,300`, `U = 9 * 2^25`), `5x8` (`32` cells, `129,024,480`, `U = 5 * 2^25`), and `4x10` (`32` cells, `129,024,480`, `U = 5 * 2^25`), with exact integer `L_13 = floor(U^2 / U_{13}^2)` from locked Huang `n = 13` threshold (`C029`/`C051`). **Locked Cell-to-ID Order:** raw cells ordered strictly **x-major** `cid = ny * ix + iy` (`ix = 0..nx-1`, `iy = 0..ny-1`; `x ∈ [ix*dx, (ix+1)*dx]`, `y ∈ [-ymax + iy*dy, -ymax + (iy+1)*dy]`), with valid pool IDs `0..m-1` assigned in strictly increasing `cid` order (matching `benchmark0_colab_probe.py` & `cycle30_h2_killtest.py`). Per grid, generate exactly **`2,000,000`** deterministic raw 11-tuples via strided ranks `r_t = (103013 + t * floor(C(m,11) / 2_000_000)) mod C(m,11)` (`t = 0..1,999,999`) mapped via standard **lexicographic combinatorial unranking `unrank_lex(r_t, m, 11)`** (`0 <= v_0 < ... < v_{10} < m`: for each slot `s = 0..10`, choose smallest `v > prev` with `r < C(m - 1 - v, 10 - s)`, else `r -= C(...)`). **Sealed Identical Inference Schedule (CPU & GPU):** Pass 0 scans pairs `0 <= a < b <= 10` in lex order against `compat` bitmask (emitting `CLIQUE_INCOMPAT` on first failing pair); Passes 1–2 run exactly `2` outer sweeps of `propagate_exact_int` over `i = 1..12, j = 0..i-1` in lex order applying `(GAP_GT_U2, REACH_LT_L, NARROW x_i, y_i, x_j, y_j)` in fixed order (halting early on convergence or contradiction) and emit identical `g1_contraction_v1` witnesses. Also time a direct `CPU-C++18` bitboard clique-DFS control on each grid. Fixed **`R_rep = 5`** timed runs (+ 1 untimed warmup) per grid; report median, min, max. **Critical-Path Rule:** `T_GPU_e2e` strictly includes tuple generation/packing + H2D + GPU kernel + D2H + **off-VM serialization & network transfer time if verified off-VM** + witness decoding + 18-core CPU exact witness replay + exact CPU fallback on invalid/missing witnesses! | Colab GPU (`<= 2.0` CUs, `<= 30 min`) + local 18-core CPU | Per-grid median/min/max `R_gpu = T_CPU_med / T_GPU_e2e_med`, direct clique-DFS ratio, `r_rej = (n_invalid + n_missing) / n_gpu_claimed_pruned`, `false_exclusions` (`0` required). |

---

## 4. Exhaustive, Mutually Exclusive PASS / KILL Decision Table (Blocker 2 Resolution)

Every gate is evaluated **strictly top-to-bottom (first matching row wins)**, partitioning the outcome space exhaustively with zero overlap and zero silent fallthrough (`I4.a`, `I4.d`, `I6.c`).

### Global Rule 0 & Explicit Override Precedence
- **Standard Rule 0 (Priority 1 on `P0-0`, `P0-1`, `P0-1M`, `P0-1G`, `P0-3A`, `P0-4`):** If any required input/reference archive is missing, any required denominator is `0`, any required hardware/CU/timing telemetry is `null` or non-finite, or a hard budget cap triggers before completion -> **`BLOCKED / [U]`** (zero downstream auto-launch).
- **Explicit Override 1 (`Gate P0-2`):** Missing/uncertified individual sizes `n ∈ [10, 22]` map to per-size **`SIZE-UNKNOWN ([U])`** (counted in `n_unknown`) without blocking evaluation of other sizes; any certified `SIZE-PASS` activates `Track 2a` at the smallest such size, whereas aggregate `HARD KILL` requires `n_unknown == 0` (`13/13` `SIZE-KILL`).
- **Explicit Override 2 (`Gate P0-3B`):** A known `P0-3A == HARD KILL` immediately returns **`HARD KILL`** at Priority 1 even before an `n = 13` census is run; otherwise missing/invalid `n = 13` census triggers Priority 2 **`BLOCKED / [U]`**.

### Gate P0-0 — C++20 Calibration Prerequisite (Probe 0.2; prerequisite for `0.3` and `0.4b`, independent of `Bench 0`, `0.1`, `0.4a`)
| Priority | Condition | Verdict | Action |
| :---: | :--- | :--- | :--- |
| 1 | Rule 0 triggered (missing cert, `n_lp_infeasible_attempts == 0`, timeout) | **`BLOCKED / [U]`** | Resolve missing fixture / cap; do not unlock `0.3` or `0.4b`. |
| 2 | `parity_diff > 0` OR `false_exclusions > 0` OR `tamper_rejections < 10` | **`FAIL / HARD BLOCK`** | Halt `0.3` and `0.4b` immediately; fix bug and re-audit. |
| 3 | `farkas_recovery_rate < 0.98` | **`CALIBRATION_WARNING / [U]`** | Remediate LP/integer rounding before unlocking `0.3`/`0.4b`. |
| 4 | `farkas_recovery_rate >= 0.98` (with `0` diffs/exclusions, `10/10` tampers) | **`PASS`** | Unlock `Probe 0.3` and `Probe 0.4b`. |

### Gate P0-1 — Open `n = 12` & `n = 10` Route Selection (Probe 0.3, evaluated per size `n`)
*(Single binding Track 1 limits: Direct CPU `<= 12h` wall = `<= 216` CPU-h; Extended CPU `<= 72h` wall = `<= 1,296` CPU-h; Hybrid GPU+CPU `<= 24h` wall = `<= 432` CPU-h AND `<= 60` CUs.)*

| Priority | Condition | Verdict | Action |
| :---: | :--- | :--- | :--- |
| 1 | Rule 0 triggered (incomplete census coverage, `S_{1%}` / `L_est` / `T_CPU` is `[U]`) | **`BLOCKED / [U]`** | Hold compute; inspect missing/censored data. |
| 2 | `n_unresolved_unit_box > 0` OR `frac_depth_capped >= 0.01` | **`BRANCH P0-1M`** | Integrity guard (`C034`): tag `L_est` low-biased `[E]`; route to `P0-1M` (`0` GPU CUs). |
| 3 | `L_est <= 1.5e7` AND `T_CPU <= 12h` | **`PASS-CPU-DIRECT`** | Execute locally on CPU (`<= 12h` wall / `<= 216` CPU-h, `0` CUs); smaller `L_est` first (`n = 12` on tie). |
| 4 | `(L_est <= 1.5e7 AND 12h < T_CPU <= 72h)` OR `(T_CPU <= 12h AND L_est <= 2.0e8)` | **`PASS-CPU-EXTENDED`** | Execute locally on CPU (`<= 72h` wall / `<= 1,296` CPU-h, `0` CUs). |
| 5 | `S_{1%} >= 0.70` | **`BRANCH P0-1M`** | Localized stall (`Signal M`): stay on CPU (`0` CUs); test `4/5`-point planar Gram/CM cuts on locked `S_stall`. |
| 6 | `L_est > 2.0e8` | **`HARD KILL`** | Exceeds Tier-1 verification ceiling `2.0e8` under broad volume (`S_{1%} < 0.70`). |
| 7 | Otherwise (`S_{1%} < 0.70` AND `L_est <= 2.0e8`, incl. `T_CPU > 72h`) | **`BRANCH P0-1G`** | Broad volume (`Signal G`): evaluate GPU hybrid path via `P0-1G` (uses decoupled `P0-3A`, cap `<= 24h` hybrid wall & `<= 60` CUs). |

#### Gate P0-1M Sub-Table (Post-Gram-Cut Evaluation on CPU — Zero Overlap)
| Priority | Condition | Verdict | Action |
| :---: | :--- | :--- | :--- |
| 1 | Rule 0 triggered (missing cut evaluation or `[U]` metrics) | **`BLOCKED / [U]`** | Hold compute. |
| 2 | `n_unresolved_post > 0` OR `frac_depth_capped_post >= 0.01` OR `reduction < 2.0x` OR `L_est_post > 2.0e8` OR `T_CPU_post > 72h` | **`HARD KILL`** | Stop target `n` under current method (`0` GPU CUs spent). |
| 3 | `L_est_post <= 1.5e7` AND `T_CPU_post <= 12h` | **`PASS-CPU-DIRECT`** | Execute locally on CPU (`<= 12h` wall / `<= 216` CPU-h, `0` CUs). |
| 4 | `(L_est_post <= 1.5e7 AND T_CPU_post <= 72h)` OR `(T_CPU_post <= 12h AND L_est_post <= 2.0e8)` OR `reduction >= 5.0x` | **`PASS-CPU-EXTENDED`** | Execute locally on CPU (`<= 72h` wall / `<= 1,296` CPU-h, `0` CUs; or route to `P0-1G` if `S_{1%,post} < 0.70`). |
| 5 | `2.0x <= reduction < 5.0x` (within `2.0e8` & `72h` by row 2) | **`NO-GO / [U]`** | Requires new `I3` abduction & Human Gate; zero auto-compute. |

#### Gate P0-1G Sub-Table (Broad-Volume Hybrid Path — Uses Decoupled `P0-3A`, Zero Deadlock)
| Priority | Condition | Verdict | Action |
| :---: | :--- | :--- | :--- |
| 1 | Rule 0: `P0-3A == BLOCKED / [U]` OR `CU_proj` is `[U]` OR `T_hyb` is `[U]` | **`BLOCKED / [U]`** | Wait for valid `Probe 0.4b` & hybrid runtime/CU projection. |
| 2 | `P0-3A == HARD KILL` OR `CU_proj > 60` OR `T_hyb > 24h` | **`KILL-GPU`** | Kill GPU for this `n`; run CPU-only (`PASS-CPU-EXTENDED`) iff `T_CPU <= 72h`, else **`HARD KILL`** this `n`. |
| 3 | `P0-3A == PASS` (guaranteed `CU_proj <= 60` & `T_hyb <= 24h` by row 2) | **`PASS-HYBRID`** | Authorize `Kernel G1` hybrid proof for this `n` (`<= 60` CUs, `<= 24h` wall / `<= 432` CPU-h, `<= 15 min` checkpoints). |
| 4 | `P0-3A == MARGINAL / [U]` (within `<= 60` CUs & `<= 24h` by row 2) | **`NO-GO / [U]`** | At most one `<= 2.0` CU contingency re-spec; re-evaluate `P0-3A`. |

### Gate P0-2 — Erdős #99 Pinned-Triangle Shortcut (`D_triangle(n) > U_n`, Probe 0.1)
Evaluated **per size `n ∈ {10..22}`** against a locked certified threshold $U_n$:
- **Exhaustive Per-Size Partition (strictly top-to-bottom, mutually exclusive):**
  1. **`SIZE-KILL`:** A Krawczyk-certified algebraic/exact witness `A_n^*` with `D(A_n^*) <= U_n` has `#K_3(A_n^*) >= 1` (proves $D_\triangle(n) \le U_n$, killing the shortcut at $U_n$).
  2. **`SIZE-PASS`:** A Krawczyk-certified algebraic/exact witness `A_n^*` with `D(A_n^*) <= U_n` satisfies exact polynomial / Newton-contraction certification (radius `r`, exact contact-graph equations `f(x^*) = 0`, strict inactive-pair gap `min_{inactive}(d - 1) > max(100*r, 1e-6)`, preventing relabeling rounded $\mathbb{Q}^2$ points as algebraic!) AND proves `#K_3(A_n^*) == 0` with strictly positive triangle gap `min_{tri} max_edge(tri) > 1 + delta_cert` (`delta_cert > 0`).
  3. **`SIZE-UNKNOWN ([U])` (Exact Complement):** **Otherwise** — every size not satisfying Priority 1 (`SIZE-KILL`) or Priority 2 (`SIZE-PASS`) (including missing coordinates, `D(A_n^*) > U_n`, rounded-only $\mathbb{Q}^2$ coordinates, inconclusive triangle status, or boundary/insufficient gap `min_{inactive}(d - 1) <= max(100*r, 1e-6)` or `delta_cert <= 0`) -> counted in `n_unknown`.
- **Aggregate Decision (top-to-bottom):**
  1. `>= 1` size reaches `SIZE-PASS` -> **`PASS (`Track 2a`)`**: launch smallest `SIZE-PASS` size (`0` CUs for `n <= 15`; `<= 80` CUs iff `P0-3A == PASS` for `n = 16..20`; `n ∈ {21, 22}` requires a separate Human Gate & budget spec before launch).
  2. Zero `SIZE-PASS` AND `n_unknown == 0` (`13/13` `SIZE-KILL`) -> **`HARD KILL`** standalone `D_triangle > U_n` shortcut (retain `#99` as corollary of `Track 1`).
  3. Zero `SIZE-PASS` AND `n_unknown > 0` -> **`HOLD / [U]`** (`0` CUs spent; `n = 10..20` can only reopen if `Probe 0.4a` certifies a strictly tighter $U_n^{\text{new}} < U_n^{\text{Huang}}$ achieving `SIZE-PASS`).

### Gate P0-3A — GPU `Kernel G1` Qualification (Probe 0.4b — Qualifies `Kernel G1` ONLY!)
*(Note: Any future GPU deployment of `Kernel G2` requires its own pre-registered equal-work shootout spec `Spec 008+` with the same `>= 5.0x` / `0` false-exclusion standard.)*

| Priority | Condition | Verdict | Action |
| :---: | :--- | :--- | :--- |
| 1 | Rule 0 triggered (missing GPU metrics, `n_gpu_claimed_pruned == 0`, timeout) | **`BLOCKED / [U]`** | Do not qualify `Kernel G1`. |
| 2 | `false_exclusions > 0` OR `r_rej > 0.05` OR `max_grid(R_gpu) < 3.0` | **`HARD KILL`** | Kill GPU deductive `Kernel G1` (`Goal C`); stay 18-core CPU-only. |
| 3 | `max_grid(R_gpu) >= 5.0` (soundness guaranteed by row 2; winning grid recorded) | **`PASS`** | `Kernel G1` qualified for `P0-1G`, `Track 2a (n>=16)`, and `P0-3B`. |
| 4 | `3.0 <= max_grid(R_gpu) < 5.0` (soundness guaranteed by row 2) | **`MARGINAL / [U]`** | No campaign; permits at most ONE bounded `I3` re-spec (`<= 2.0` CU contingency reserve). If re-test `< 5.0` or unsound -> **`HARD KILL`**. |

### Gate P0-3B — `n = 13` Hybrid Wavefront Campaign Authorization
*(Requires a dedicated pre-registered `n = 13` stratified census using the identical `Probe 0.3` estimator on the winning `4x9` / `5x8` / `4x10` grid.)*

| Priority | Condition | Verdict | Action |
| :---: | :--- | :--- | :--- |
| 1 | `P0-3A == HARD KILL` OR (valid `n = 13` census yields post-cut `L_est(13) > 2.0e8`) | **`HARD KILL`** | Do not launch `n = 13` Colab campaign (override 2: short-circuits even before `n = 13` census if `P0-3A == HARD KILL`). |
| 2 | `P0-3A != PASS` OR `n = 13` census missing / `n_unresolved > 0` / `frac_depth_capped >= 0.01` | **`BLOCKED / [U]`** | Resolve `P0-3A` or `n = 13` census/cuts first. |
| 3 | `P0-3A == PASS` AND `L_est(13) <= 2.0e8` AND neither `n = 12` nor `n = 10` closed yet | **`DEFERRED-PENDING-TRACK1`** | Held (not failed) until `n = 12` or `n = 10` closes (`Track 1` priority). |
| 4 | `P0-3A == PASS` AND `L_est(13) <= 2.0e8` AND (`n = 12` OR `n = 10` closed) | **`PASS` (`Track 2b`)** | Authorize bounded `n = 13` `Kernel G1` wavefront (`<= 150` CUs, `<= 15 min` checkpoints). |

### Gate P0-4 — GPU Primal Record Sweep (Probe 0.4a, hard cap `<= 2.5` CUs)
| Priority | Condition | Verdict | Action |
| :---: | :--- | :--- | :--- |
| 1 | Rule 0 triggered (missing archived `B1`/`A5` refs, `estimated_cu` is `null` or non-finite, or `2.5` CU / `30 min` cap exceeded before finishing all 11 sizes) | **`BLOCKED / [U]`** | Do not authorize `Track 3`; resolve reference/telemetry gap. |
| 2 | Within `<= 2.5` CUs: every `B1` size (`16, 21, 22, 29`) meets its precedence target (`<= D_ref^2 + 10^-9` if `>= 12`-digit certified ref archived, else display-quality `<= T_B1`) **AND** `>= 1` archived replayable `A5` record is strictly improved (`exact_D2_ub < ref_lower_endpoint - 10^-9`, Layer-1 integer verified) | **`PASS` (`Track 3`)** | Authorize bounded `<= 30` CU sweep (`n = 13..60`), exporting replayable `primal_witnesses.json` + Krawczyk/PSLQ where algebraic. |
| 3 | Otherwise (completed within `<= 2.5` CUs, all refs archived, failed either condition) | **`HARD KILL`** | Kill standalone `Goal B` sweep; retain GPU primal strictly as 10-min `U_n` sanity check. |

---

## 5. Parity, Tolerance, Waivers & Unknown Accounting (`I2.d`, `I4.a`, `I6`)

- **Deductive & Witness Parity:** Exact integer/rational parity (`tol = 0`, waivers: `none`) across independent implementations.
- **Performance Telemetry:** Median + min/max of `R_rep = 5` timed runs on identical inputs with explicit `gpu_sku`, `tf32_disabled`, `matmul_precision`, and `gpu_peak_memory_mib`.
- **Unknown Accounting (`I6.a`–`I6.c`):** Every unmeasured hardware/telemetry field (including VRAM, SM count, CUDA/driver versions, TF32/precision settings, GFLOP/s, PCIe metrics, peak memory), unprovided `estimated_cu` / `cumulative_estimated_cu`, skipped tests, `n_depth_capped`, `n_unresolved_unit_box`, `n_nonfinite_replicas`, `n_degenerate_replicas`, right-censored `time_to_first_verified_target`, and unretrieved references stays explicitly `null` / `[U]` and is enumerated in `unknown_fields` / `n_unknown` (JSON strictly `allow_nan=False`).

---

## 6. Reconciled Resource Budgets (`0` CUs Before Human Gate)

*(Pre-Gate Local Smoke uses **1 core**: `CPU-h = 1 * wall-h`. All Phase 0+ parallel local rows use **18 cores** on Apple M5 Pro: `CPU-h = 18 * wall-h`.)*

| Phase / Track | Local Wall-Clock Cap | Local CPU-Hour Cap | Colab GPU CU Cap |
| :--- | :--- | :--- | :--- |
| **Pre-Gate Local Smoke (Completed, 1-core)** | `< 1 min` (actual `< 4 s`) | `< 0.017` CPU-h (`1 * wall-h`) | **`0` CUs** |
| **Phase 0 Local (`Probes 0.1–0.3`, 18-core)** | `<= 4.5h` (`0.5 + 2 + 2`) | `<= 81` CPU-h | **`0` CUs** |
| **Phase 0 Colab Base (`Bench 0 + 0.4a + 0.4b`)** | `<= 1.25h` (`0.25 + 0.5 + 0.5`) | `<= 22.5` CPU-h | **`<= 5.0` CUs** (`0.5 + 2.5 + 2.0`) |
| **Phase 0 Contingency (`P0-3A` marginal ONLY)** | `<= 0.5h` | `<= 9` CPU-h | **`<= 2.0` CUs** *(Phase 0 grand max = `7.0` CUs)* |
| **Track 1 Direct CPU (`P0-1` Priority 3, per size)** | `<= 12h` | `<= 216` CPU-h | **`0` CUs** |
| **Track 1 Extended CPU (`P0-1` Priority 4 / `P0-1M`, per size)** | `<= 72h` | `<= 1,296` CPU-h | **`0` CUs** |
| **Track 1 Hybrid (`P0-1G` + `P0-3A` PASS, per size)** | `<= 24h` | `<= 432` CPU-h | **`<= 60` CUs** |
| **Track 2a (Erdős #99 `D_triangle > U_n`)** | `<= 24h` | `<= 432` CPU-h | `0` (`n <= 15`) / `<= 80` (`16..20`, `P0-3A`) / separate Gate (`21..22`) |
| **Track 2b (`n = 13` Hybrid Wavefront)** | `<= 72h` | `<= 1,296` CPU-h | **`<= 150` CUs** (hard cap) |
| **Track 3 (`Goal B` Primal Sweep)** | `<= 6h` | `<= 108` CPU-h | **`<= 30` CUs** (hard cap) |
| **Track D (`Goal D` Asymptotic #103)** | `0` | `0` | **`0` CUs** (Deferred) |

---

## 7. Independent `L3` Audit & Fallback Eligibility Rule (`I2.b`, `I2.c`)

1. **Primary `L3` Verifier:** `claude:opus-xhigh` (`.assay.local.toml` `verifier`).
2. **Authorized `L3` Fallback (`assay I2.c`):** Step down to `.assay.local.toml` `fallback_verifier_1` (`codex:gpt-6.2-sol-xhigh`, distinct model family from Gemini Proposer/Abductor, fresh ephemeral zero-history session, full `xhigh` reasoning effort) **iff** the primary verifier experiences **confirmed quota exhaustion OR authentication/service outage** (e.g., `claude auth status` returning `loggedIn: false`), recorded transparently with primary evidence in the audit header and claim ledger. Never downgrade below `xhigh`, never pull an `I3` participant into `L3`, and never skip silently.
3. **Strict Path-Scoped Firewall:** The `L3` Verifier MUST remain `100%` unexposed to `research/debates/*`, `research/decisions/*`, and `experiments/results/cycle19_witnesses_and_coords.json.gz`, using **strictly path-scoped** Git and lint commands (repository-wide `assay lint --strict-repo` is run and logged separately by the firewall-authorized maintainer).
4. **Pre-Gate Closure Chain (`assay I7.b`):** Audits `009`–`017` (`BLOCK / FAIL [V]`; `016`–`017` closed `B1`–`B4`, `B6`, `O1`–`O3`) remain archived verbatim; this `v11` spec, hardened `v11` Colab starter, and clean append-only committed seal must pass a fresh strictly path-scoped unexposed `L3` Signoff Audit (`research/audits/018-gpu-track-human-gate-l3-signoff-pass.md`) before First Human Gate approval.
