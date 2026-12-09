# Spec 007: Phase 0 Discriminating Triage, Like-for-Like CPU vs. GPU Benchmarks & Exact Proof Contracts for `research/103-gpu`

- **Version:** `v2` (remediates all 6 Blockers + 3 Non-Blocking Observations from `research/audits/009-gpu-track-human-gate-l3-audit.md` prior to any Phase 0 execution; `0` Colab CUs spent; `0` evaluation data touched)
- **Date (UTC):** `2026-12-09T06:10Z`
- **Branch / Base Commit:** `research/103-gpu` (branched from verified `n = 11` Lean 4 commit `3c3a4b94cd99eba5737a862827f6433df85dcbf2`; zero edits to frozen `n = 11` artifacts)
- **Regime (`I5.a`):** Hybrid — **Deductive** (exact integer/rational computer-assisted global optimality & multiplicity proofs; conditional Tier-2 Lean 4 formalization) with **Empirical** Phase 0 hardware/tree-complexity triage & primal discovery (`domains-math.md`, `I4.a`, `I5.b`, `I5.c`).
- **Pre-Execution Governance:** Strictly **0 Google Colab Compute Units (CUs)** consumed before First Human Gate approval of this committed & sealed `v2` spec, its hardened Colab starter package, and a fresh strictly path-scoped unexposed `L3` `xhigh` re-audit (`research/audits/010-gpu-track-human-gate-l3-reaudit.md`, superseding `009` per `I7.b`).
- **Preceding Abduction & Charter:** `research/debates/008-gpu-certified-geometry-abduction.md` (`assay I3`), `research/decisions/013-gpu-track-human-gate-charter.md`.

---

## 1. Falsifiable Research Questions (`I4.a`)

Before committing substantial GPU credits or locking onto a single problem size `n`, Phase 0 evaluates four independent, falsifiable questions:

1. **Q1 (CPU-First Exact Closure of `n = 12` and `n = 10`):** On the exact Klein four-group $V_4$-canonical Grid B decompositions (`n = 12`: `75,114` roots, candidate $D^2 = 5 + 2\sqrt{3}$, exact $L_{12} = 133{,}020{,}603{,}725{,}856$; `n = 10`: `61,726` roots; `C051` `[V]`) with verified local rigidity radii (`C032` `[V]`: `min R_grid >= 322,256` at `n = 12`, `5.04x` `n = 10`'s `>= 64,001` and `5.82x` `n = 11`'s `>= 55,411`), does an optimized 18-core Apple M5 Pro C++20 engine close `n = 12` and/or `n = 10` within `<= 1.5e7` leaves or `<= 12h` wall-clock (`0` CUs), or do they exhibit localized deep-neck stalls (`Signal M`) vs. broad uniform volume (`Signal G`)?
2. **Q2 (Erdős #99 Pinned-Triangle Shortcut `D_triangle(n) > U_n`):** Huang (2026) Table 4 already publishes unit-equilateral-triangle counts **`[2, 1, 7, 2, 1, 2, 1, 5, 3, 12, 2]`** (`>= 1` for every `n = 10..20`, `C051` `[V]`), establishing $D_\triangle(n) \le U_n^{\text{Huang}}$ at Huang's thresholds once replayed. At locked certified thresholds $U_n$, does independent verification of `n = 10..20` plus Krawczyk-certified (NOT naive rounded-$\mathbb{Q}^2$!) contact graphs for `n = 21, 22` (or any strictly tighter certified $U_n^{\text{new}} < U_n^{\text{Huang}}$ from `Probe 0.4a`) yield at least one certified `#K_3 = 0` configuration?
3. **Q3 (GPU Deductive Engine Qualification — `Goal C` & `n = 13`):** On a **100% identical algorithmic workload** (`2 * 10^6` deterministic raw 11-tuples from `n = 13` grids `4x9` [`30` cells, `54.63M` raw tuples] and `5x8`/`4x10` [`32` cells, `129.02M` raw tuples], `C051` `[V]`), does a Colab CUDA witness-emitting prescreener (`Kernel G1`, exact 2-pass FBBT + 3/4-clique pruning) beat an 18-core Apple M5 Pro C++20 baseline running the **exact same inference rules** by **`>= 5.0x` end-to-end** (strictly including tuple packing, H2D/D2H transfers, witness decoding, exact CPU integer witness replay, rejected-witness fallback, and transfer overhead)?
4. **Q4 (GPU Primal Competitiveness — `Goal B`):** Within a hard cap of `<= 2.5` CUs (`<= 30 min`), does an SRAM-resident FP64 multi-start GPU primal search match all four `B1` reference upper bounds (`n = 16, 21, 22, 29`, `C045` `[V]`), strictly improve at least one archived replayable `A5` record (`C043` `[V]`) with Layer-1 exact integer certification, and establish its timed speed vs. a matched local 18-core CPU multi-start baseline?

---

## 2. Sealed Inputs, Exact Proof Contracts & Firewall (`I4.a`, `I5.b`, `I5.c`)

### 2.1. Sealed Pre-Registration Inputs (`research/seals/007-gpu-certified-geometry-phase0.seal.json`)
Committed & git-anchored (`anchor: COMMITTED`, `git_dirty: false`) BEFORE any Phase 0 execution:
- `research/specs/007-gpu-certified-geometry-phase0.spec.md` (this file, `v2`)
- `research/oracle.md` (oracle & exposure snapshot)
- `gpu_certified/docs/01_literature_and_reusability_survey.md`
- `gpu_certified/docs/02_human_gate_design_and_benchmarks.md`
- `gpu_certified/colab/benchmark0_colab_probe.py` (`schema v2`)
- `gpu_certified/colab/phase0_colab_starter.ipynb` (`v2`)
- `gpu_certified/README.md`
- `proofs/n11_exact/n11_verification_receipt.json` (read-only calibration anchor for `Benchmark 1`)

### 2.2. Frozen Read-Only Calibration Artifacts (Zero Modifications Allowed)
- `proofs/n11_exact/n11_certificate.json.gz` (SHA-256 `7daa2eceb2ad0408860f218006682eb78da3a793f29a23f4c8918017a72e335b`, `C035` `[V]`)
- `proofs/n11_exact/verify_n11_certificate.py` (SHA-256 `d856fec6e5afd4f332f1c58bfaa28a9a6092fe2f5dcb0b149ff5cbc909da729d`, `C035` `[V]`)
- `N11Gate2/N11FullChallenge.lean` (`S5-N11-Gate2B`, SHA-256 `01b2fc6e713070d12a73f0a156e3c1f720f90725982461c8ad051dd269afb80d`, `C041` `[V]`)
- External Huang `n = 9..20` reference files (`ppl083_results.json`, SHA-256 `d4a1cf9ad9c1ffdcd9c5a215802b2261908f8799994d76d7afb9e03bc780eb8f`, `C029` `[V]`) and archived `B1`/`A5` full-precision reference table will be archived & SHA-256 hashed in `data/vault/` before executing `Probes 0.1, 0.2, 0.4a` (any unarchived reference remains `[U]` and blocks dependent gates per Rule 0).

### 2.3. Mandatory Layer 0 -> Layer 1 -> Layer 2 Exact Proof Contracts (Blocker 4 Resolution)
- **Layer 0 (Untrusted Compute — `0%` Proof Trust):** Any Colab GPU execution emits **finite checkable witnesses only**. Opaque "infeasible/pruned" booleans are strictly banned.
  - **`Kernel G1` Witness Schema (`g1_contraction_v1`):** Versioned record `{grid_id, U_scale, L_int, U2_int, root_tuple_id, steps: [(rule_id, i, j, axis, k_int)], terminal_rule, terminal_pair}` where `rule_id ∈ {NARROW_UPPER, NARROW_LOWER}` and `terminal_rule ∈ {GAP_GT_U2, REACH_LT_L, EMPTY_INTERVAL}`.
    - **Layer-1 CPU Acceptance Rule:** Reconstructs exact closed integer grid boxes from `(grid_id, U_scale, root_tuple_id)` (using a scale divisible by grid denominators, e.g., `9 | U` for `4x9` or `5 | U` for `5x8`/`4x10`, or exact `Fraction` bounds). Replays each step in exact `__int128`/GMP integer arithmetic verifying `(k_int - 1)^2 < rem_hi <= k_int^2` (for `NARROW_UPPER`) or `k_int^2 <= z < (k_int + 1)^2` (for `NARROW_LOWER`), updating only monotonically outward-sound bounds, and verifies the strict terminal contradiction (`nx^2 + ny^2 > U2_int`, `fx^2 + fy^2 < L_int`, or `lo > hi`).
    - **Invalid / Missing Witness Fallback:** Any rejected or missing GPU witness NEVER prunes the box; it increments `n_witness_rejected` (numerator of `r_rej`) and falls back to exact CPU `propagate_exact_int` (whose wall-clock cost is included in GPU end-to-end time!).
    - **Exhaustive Root Coverage:** CPU independently enumerates `100%` of canonical $V_4$-roots and checks that every root index `[0, N_roots)` is either certified pruned (by `G1` witness or B&B subtree) or explicitly expanded, with `0` skipped indices.
  - **`Kernel G2` Gram-PSD & 2D Planarity Witness Schema (`g2_cut_v1`):** Explicitly distinguishes PSD (`G >= 0`, which certifies only Euclidean embeddability in $\mathbb{R}^{m-1}$) from **2D planarity** (`rank(G) <= 2`):
    - **PSD Separator (`G2-PSD`):** Emits exact rational dual matrix `Y = L D L^T` over $\mathbb{Q}$ (`4x4` or `5x5` centered Gram coordinates `G_{ij} = (d_{0i}^2 + d_{0j}^2 - d_{ij}^2)/2`) + rational offset `c`. Layer-1 CPU verifies every diagonal pivot `D_k >= 0` in exact rational arithmetic, verifies `Y = L D L^T` identically, and proves `<Y, G(box)> + c < 0` strictly across the entire box using exact outward interval arithmetic on squared-distance intervals `[dmin^2, dmax^2]`.
    - **2D Planarity Cut (`G2-CM4`):** Emits 4 point indices `(i0, i1, i2, i3)` whose centered Gram `3x3` determinant equals the Cayley–Menger volume polynomial `CM_4(d_{ab}^2) = 0` for every planar configuration. Layer-1 CPU evaluates `CM_4` in exact rational/big-int interval arithmetic over the box's exact pairwise squared-distance intervals `[dmin^2, dmax^2]` (or exact rational polynomial Taylor/Bernstein enclosure) and accepts the cut **iff** `0 ∉ [CM_4_lo, CM_4_hi]` strictly!
    - **Arithmetic Overflow Rule:** All intermediate products in `G1` and `G2` use exact checked `__int128` (with explicit pre-checked magnitude bounds) or arbitrary-precision GMP `mpz_t`/`mpq_t` / Python `int`/`Fraction`; silent integer wraparound is forbidden.
  - **Compact Frontier Path Encoding:** Variable-length host frontier record `(root_id: u32, depth: u16, path_bits: ceil(depth/8) bytes)` — `<= 16 B` for `depth <= 80` and `<= 40 B` for `depth <= 272` (never truncating deep paths like `C033`'s `d ~ 250–298`).
- **Layer 1 (Tier-1 Exact Proof Base — Mandatory for ALL Claims, `<= 2.0e8` leaves):**
  - Streaming C++20 `int128`/GMP verifier (`< 50 MiB` RAM, zero floats) + dual-blind clean-room stdlib Python/Rust verifier (`assay I2.d`, verifying deterministic proof claims on locked inputs) + unexposed `L3` `xhigh` audit.
  - **Distinct Proof Obligations for `D(n)` vs. `h(n)`:**
    - *Rigorous Upper Bound `D(n) <= U_n`:* Replayable exact integer/rational coordinates (`primal_witnesses.json` or exact algebraic/Krawczyk witness) verified in exact integer/rational arithmetic.
    - *Exact Global Optimality `D(n) = U_n`:* Certified feasible witness `D(A_n^*) <= U_n` + exhaustive canonical root coverage (`0` skipped roots, `0` unresolved boxes) + Layer-1 exact proof of every leaf (`interval`, `cone`, `Farkas`, `G1/G2`, or `local`).
    - *Uniqueness `h(n) = 1`:* Requires exact `D(n) = U_n` PLUS exact integer Lemma 3.1 local rigidity certificates (`d_f = 0`) covering every non-pruned leaf around the single isometry class `[A_n^*]` (Krawczyk local uniqueness alone proves ONLY local isolation and `D(n) <= U_n`, NEVER `h(n) = 1`!).
    - *Infinite Multiplicity `h(n) = infinity`:* Requires exact `D(n) = U_n` PLUS an exact certified open ball `B_eps(p)` of rattler positions and exact proof of finite core symmetry `|Sym(core)| < infinity` (as in `C036`).
- **Layer 2 (Tier-2 Unconditional Lean 4 Bonus — Conditional, NOT Automatic):**
  - Re-engineering `N11Gate2/VM.lean` requires new per-`n` state/coefficient types, decoders, range checks, soundness lemmas, and `OP_LOCAL` sizing (`60`-bit fits `n_core <= 13` with `<= 8` frames; `64`-bit fits `n_core = 14`; two-word `OP_LOCAL` for `n_core >= 15`, `C052` `[V]`). Leaf thresholds (`<= 5e6` direct / `<= 1.2e7` DAG-compressed) are **`[E]` screening heuristics only**; Lean feasibility is governed by actual compiled instruction word count and `lake comparator --paranoid` RSS/runtime.

### 2.4. Empirical Splits & Holdout Firewall (`I5.c`)
- `explore = N_DEV` (prior `explore_trials = 31` cycles in `research/oracle.md`; increments by `+1` upon Phase 0 execution; sizes strictly in small-`n` `{9..22, 29}` / `<= 60`, disjoint from `N_CONFIRM`).
- `confirm = N_CONFIRM` (`{247, 264, 364, 384, 499, 517, 690, 704, 913, 928}`): **`confirm_peeks = 1/1` (spent, quarantined)**. Zero access (`evaluated_confirm_sizes = []`).

---

## 3. Like-for-Like Pre-Registered Phase 0 Arms & Baselines (Blocker 3 Resolution)

Mandatory baselines:
1. **`CPU-Py` (Archived Reference Verifier):** `proofs/n11_exact/verify_n11_certificate.py` (`348.139s` archived receipt = `2,519.2 leaves/s`, single-core Python, `C052` `[V]`).
2. **`CPU-C++18` (Primary Local Competitor):** Optimized C++20 (`clang++ -O3 -mcpu=native`), 18 threads on Apple M5 Pro (48 GiB RAM), exact `int64`/`int128` propagation, bitboard clique enumeration, warm-started dual simplex + exact integer Farkas check.
3. **`CPU-Solver` & Timed CPU Primal Baseline:** Archived `B1` Table 1 upward-rounded 5-decimal bounds (`12.88924, 17.77499, 19.05398, 25.92460` at `n = 16, 21, 22, 29`, `C045` `[V]`) + archived replayable `A5` records (`C043` `[V]`) for **solution quality**, PLUS a **timed local 18-core CPU multi-start baseline** running the identical smooth-minimax formulation, start-seed schedule, per-size wall-clock cap, and Layer-1 exact witness checker for **hardware speed** comparison!

### Phase 0 Execution Sequence (Strictly Post-Human-Gate)

| Arm | Pre-Registered Exact Protocol & Equal-Work Rules | Hardware & Cap | Primary Metrics |
| :--- | :--- | :--- | :--- |
| **Bench 0** *(Colab Hardware Smoke Probe)* | Run `gpu_certified/colab/benchmark0_colab_probe.py --mode full --require-gpu --max-wall-sec 900 --max-cu 0.5 --verify-checkpoint-prefix --test-resume` on pinned commit (`HEAD` + seal verified). TF32 explicitly disabled (`ieee_fp32_fp64`); chunked pairwise benchmark (`chunk = 64`); pinned H2D/D2H at `4 MiB` & `16 MiB`; exports replayable `primal_witnesses.json` + `run_receipt.sha256`. *(Hardware smoke only — does not claim deductive speedup; directed-rounding & `5x5` Gram kernels are in `Probe 0.4b`.)* | Colab GPU (`<= 0.5` CUs, `<= 15 min`) | GPU SKU, VRAM, IEEE FP32 & FP64 GFLOP/s, `FP64/FP32` ratio, `4/16 MiB` H2D/D2H `GB/s`, peak VRAM (`MiB`), Grid B $V_4$ exact parity (`39,988 / 61,726 / 75,790 / 75,114`), unaligned resume parity, Layer-1 witness replay. |
| **Probe 0.1** *(Erdős #99 `#K_3` Verification)* | Verify exact/interval unit-triangle counts on Huang `C029` `[V]` Newton boxes (`n = 10..20`, confirming published `[2,1,7,2,1,2,1,5,3,12,2]`) against locked $U_n^{\text{Huang}}$; for `n = 21, 22` (and any improved $U_n^{\text{new}} < U_n^{\text{Huang}}$ from `Probe 0.4a`), perform Krawczyk algebraic/contact certification (NEVER naive exact `#K_3 == 0` on rounded $\mathbb{Q}^2$ coordinates!). | Local CPU (`0` CUs, `<= 30 min`) | Per-size certified `#K_3(A_n^*)` at locked $U_n$, exact minimum non-unit triangle gap `delta_cert`, `n_unknown` for unretrieved/uncertified sizes. |
| **Probe 0.2** *(`Benchmark 1`: Two-Clock C++20 Calibration)* | **Clock 1A (Immutable Certificate Replay):** Replay archived Huang `n = 9` (`27,132` leaves) & Project 103 `n = 11` (`877,040` leaves) certificates verbatim in `CPU-C++18` vs `CPU-Py` (`tol = 0`). **Clock 1B (Proof Generation + Replay):** Generate fresh `n = 9`/`n = 11` certificates from scratch in `CPU-C++18` + verify (timed separately from `CPU-Py` replay). **500-Subtree Farkas Recovery Test:** Select top `500` `n = 11` roots sorted deterministically by `(max_depth desc, leaf_count desc, root_idx asc)`; measure `farkas_recovery_rate = n_exact_int_verified / n_lp_infeasible_attempts` (`n_lp_infeasible_attempts > 0`) + non-exclusion/tamper controls (`0` false exclusions). | Local 18-core CPU (`0` CUs, `<= 2h`) | Clock 1A exact parity (`0` diff) & verifier leaves/s; Clock 1B generation+verify leaves/s; `farkas_recovery_rate`; per-leaf-type microseconds `(t_iv, t_cone, t_farkas, t_local)`; peak RSS (`MiB`). |
| **Probe 0.3** *(`Benchmark 2a`: Locked Stratified `n = 12, 10` Census)* | Runs ONLY after `Gate P0-0 == PASS`. On exact $V_4$-canonical Grid B (`n = 12: 75,114`; `n = 10: 61,726`): (1) `100%` exact depth-0 partition; (2) exact `B_cap = 500` census on `100%` of `S_split` if `|S_split| <= 5,000`, else 10-decile stratified sample (`100` roots/decile by contracted box-width sum, fixed seeds `103020`/`103022`, exact Horvitz–Thompson weights); (3) `5,000` deterministic Knuth walks (`d_max = 60`) over `S_hard` (explicitly reporting `n_depth_capped` & `n_unresolved_unit_box`); (4) compute `EXACT_LB`, `L_est` + bootstrap 95% CI, `S_{1%}` + bootstrap 95% CI, and calibrated `T_CPU` using `Probe 0.2` per-leaf-type timings. *(Explicitly notes finite samples cannot bound unvisited rare stalls.)* | Local 18-core CPU (`0` CUs, `<= 2h`) | `EXACT_LB`, `L_est` (95% CI), `S_{1%}` (95% CI), calibrated `T_CPU`, `max_depth`, `n_depth_capped`, `n_unresolved_unit_box`. |
| **Probe 0.4a** *(`Benchmark 2b-i`: Primal Quality & Timed Speed Shootout)* | Archive & SHA-256 hash `B1` Table 1 & replayable `A5` reference table in `data/vault/` before launch. Run SRAM-resident FP64 multi-start smooth-minimax + contact-graph refinement on `n ∈ {16, 21, 22, 29}` + `{10, 12..15, 18, 20}` (`10^4` replicas, hard cap `<= 2.5` CUs / `<= 30 min`, per-size caps logged), exporting full exact integer `primal_witnesses.json`. Run matched local 18-core CPU multi-start baseline with identical formulation/seeds for speed comparison (`time to first Layer-1 verified target`). | Colab GPU (`<= 2.5` CUs, `<= 30 min`) + local 18-core CPU baseline | Layer-1 exact `max_d2 / min_d2` vs `B1` (`<= T_B1`) & `A5` (`< ref_lo - 10^-9`), time-to-verified-target (GPU vs 18-core CPU), Krawczyk/PSLQ certification count, CU spend. |
| **Probe 0.4b** *(`Benchmark 2b-ii`: Equal-Work Deductive `n = 13` Shootout)* | Runs ONLY after `Gate P0-0 == PASS`. Sample deterministic `2 * 10^6` raw 11-tuples (fixed stride/seed) on **both `4x9` (`30` cells, `54.63M`, `9|U`) and `5x8` (`32` cells, `129.02M`, `5|U`)** grids (`ymax = 7/8`). **Equal Inference Rule:** Both `CPU-C++18` AND `GPU (Kernel G1)` execute the **identical 2-pass exact FBBT + 3/4-clique pruning specification** and emit identical pruned/survived semantics + contraction witnesses. Also time direct `CPU-C++18` bitboard clique DFS as an architectural control to verify whether raw-tuple screening beats direct clique enumeration! GPU critical-path wall-clock strictly includes: tuple generation/packing + H2D + GPU kernel + D2H + witness decoding + 18-core CPU exact witness replay + exact fallback on rejected witnesses (plus explicit disclosure of any Colab->local transfer time if replay runs off-VM). Report median + min/max of `>= 3` runs. | Colab GPU (`<= 2.0` CUs, `<= 30 min`) + local 18-core CPU | End-to-end verified tuples/s (`R_gpu = T_CPU_med / T_GPU_e2e_med`), direct-clique DFS comparison, `r_rej = n_rejected / n_witnesses`, `false_exclusions` (`0` required). |

---

## 4. Exhaustive, Mutually Exclusive PASS / KILL Decision Table (Blocker 2 Resolution)

Every gate is evaluated **strictly top-to-bottom (first matching row wins)**, partitioning the outcome space exhaustively with zero overlap and zero silent fallthrough (`I4.a`, `I4.d`, `I6.c`).

### Global Rule 0 (Applies First to Every Gate)
If any required input/reference archive is missing, any required denominator is `0` (`n_lp_infeasible_attempts == 0`, `n_witnesses == 0`, etc.), any required hardware/CU/timing telemetry is `null` or non-finite, or a hard budget cap triggers before completion -> Gate outcome is immediately **`BLOCKED / [U]`** (zero downstream auto-launch).

### Gate P0-0 — C++20 Calibration Prerequisite (Probe 0.2; prerequisite for `0.3` and `0.4b`, independent of `Bench 0`, `0.1`, `0.4a`)
| Priority | Condition | Verdict | Action |
| :---: | :--- | :--- | :--- |
| 1 | Rule 0 triggered (missing cert, `n_lp_infeasible_attempts == 0`, timeout) | **`BLOCKED / [U]`** | Resolve missing fixture / cap; do not unlock `0.3` or `0.4b`. |
| 2 | `parity_diff > 0` OR `false_exclusions > 0` | **`FAIL / HARD BLOCK`** | Halt `0.3` and `0.4b` immediately; fix bug and re-audit. |
| 3 | `parity_diff == 0` AND `false_exclusions == 0` AND `farkas_recovery_rate < 0.98` | **`CALIBRATION_WARNING / [U]`** | Remediate LP/integer rounding before unlocking `0.3`/`0.4b`. |
| 4 | `parity_diff == 0` AND `false_exclusions == 0` AND `farkas_recovery_rate >= 0.98` | **`PASS`** | Unlock `Probe 0.3` and `Probe 0.4b`. |

### Gate P0-1 — Open `n = 12` & `n = 10` Route Selection (Probe 0.3, evaluated per size `n`)
*(Wall-clock caps are on 18-core M5 Pro: `12h wall = 216 CPU-h`, `72h wall = 1,296 CPU-h`.)*

| Priority | Condition | Verdict | Action |
| :---: | :--- | :--- | :--- |
| 1 | Rule 0 triggered (incomplete census coverage, `S_{1%}` / `L_est` / `T_CPU` is `[U]`) | **`BLOCKED / [U]`** | Hold compute; inspect missing/censored data. |
| 2 | `n_unresolved_unit_box > 0` OR `frac_depth_capped >= 0.01` | **`BRANCH P0-1M`** | Integrity guard (`C034`): tag `L_est` low-biased `[E]`; route to `P0-1M` (zero GPU CUs). |
| 3 | `(L_est <= 1.5e7 AND T_CPU <= 72h)` OR `(T_CPU <= 12h AND L_est <= 2.0e8)` | **`PASS-CPU` (`Track 1`)** | Execute full exact proof 100% locally on CPU (`0` CUs); prioritize smaller `L_est` (`n = 12` preferred on tie). |
| 4 | `S_{1%} >= 0.70` | **`BRANCH P0-1M`** | Localized stall (`Signal M`): stay on CPU (`0` CUs); run `4/5`-point planar Gram/CM cuts on stalling roots. |
| 5 | `L_est > 2.0e8` | **`HARD KILL`** | Exceeds Tier-1 verification ceiling `2.0e8` under broad volume (`S_{1%} < 0.70`). |
| 6 | Otherwise (`S_{1%} < 0.70` AND `L_est <= 2.0e8`) | **`BRANCH P0-1G`** | Broad volume (`Signal G`): evaluate GPU via **`Gate P0-3A`** (engine qualification, decoupled from `n = 13`!). |

#### Gate P0-1M Sub-Table (Post-Gram-Cut Evaluation on CPU — zero overlap!)
| Priority | Condition | Verdict | Action |
| :---: | :--- | :--- | :--- |
| 1 | Rule 0 triggered (missing cut evaluation or `[U]` metrics) | **`BLOCKED / [U]`** | Hold compute. |
| 2 | `n_unresolved_post > 0` OR `frac_depth_capped_post >= 0.01` OR `reduction < 2.0x` OR `L_est_post > 2.0e8` OR `T_CPU_post > 72h` | **`HARD KILL`** | Stop target `n` under current method (`0` GPU CUs spent). |
| 3 | `(L_est_post <= 1.5e7 AND T_CPU_post <= 72h)` OR `(T_CPU_post <= 12h AND L_est_post <= 2.0e8)` | **`PASS-CPU`** | Execute locally on CPU (`0` CUs). |
| 4 | `reduction >= 5.0x` (guaranteed `L_est_post <= 2.0e8` & `T_CPU_post <= 72h` by row 2) | **`PASS-CPU-EXTENDED`** | Execute on CPU (`<= 72h` wall) or route to `P0-1G` if `S_{1%,post} < 0.70`. |
| 5 | `2.0x <= reduction < 5.0x` (within `2.0e8` & `72h` by row 2) | **`NO-GO / [U]`** | Requires new `I3` abduction & Human Gate; zero auto-compute. |

#### Gate P0-1G Sub-Table (Uses `Gate P0-3A` Engine Qualification — Zero Deadlock!)
| Priority | Condition | Verdict | Action |
| :---: | :--- | :--- | :--- |
| 1 | `Gate P0-3A == BLOCKED / [U]` | **`BLOCKED / [U]`** | Wait for valid `Probe 0.4b`. |
| 2 | `Gate P0-3A == PASS` AND projected Colab spend `<= 60` CUs | **`PASS-HYBRID`** | Authorize GPU+CPU proof for this `n` (`<= 60` CUs, `<= 15 min` checkpoints). |
| 3 | `Gate P0-3A == MARGINAL / [U]` | **`NO-GO / [U]`** | At most one `<= 2.0` CU re-spec (from contingency reserve); re-evaluate `P0-3A`. |
| 4 | `Gate P0-3A == HARD KILL` OR projected Colab spend `> 60` CUs | **`KILL-GPU`** | Kill GPU for this `n`; run CPU-only iff `T_CPU <= 72h`, else **`HARD KILL`** this `n`. |

### Gate P0-2 — Erdős #99 Pinned-Triangle Shortcut (`D_triangle(n) > U_n`, Probe 0.1)
Evaluated **per size `n ∈ {10..22}`** against locked certified threshold $U_n$ (explicitly disallowing naive `#K_3 == 0` checks on rounded $\mathbb{Q}^2$ coordinates due to the $\mathbb{Q}^2$ equilateral-triangle barrier `C026`):
- **Per-size:** (1) Unretrieved or non-Krawczyk/non-algebraic witness -> **`[U]`** (counted in `n_unknown`); (2) Certified witness with `D <= U_n` and `#K_3 >= 1` -> **`SIZE-KILL`** ($D_\triangle(n) \le U_n$ at this threshold); (3) Certified witness with `D <= U_n` and exact/interval-proved `#K_3 == 0` (`min_{tri} max_edge > 1 + delta_cert`, `delta_cert > 0`) -> **`SIZE-PASS`**.
- **Aggregate Decision (top-to-bottom):**
  1. Any `SIZE-PASS` exists -> **`PASS (`Track 2a`)`**: launch smallest `SIZE-PASS` size (`0` CUs for `n <= 15`; `<= 80` CUs iff `P0-3A == PASS` for `n = 16..20`; `n ∈ {21, 22}` requires a separate Human Gate & budget spec before launch!).
  2. Zero `SIZE-PASS` AND `n_unknown == 0` (all `13/13` sizes certified `SIZE-KILL`) -> **`HARD KILL`** standalone `D_triangle > U_n` shortcut (retain `#99` as corollary of `Track 1`).
  3. Zero `SIZE-PASS` AND `n_unknown > 0` -> **`HOLD / [U]`** (`0` CUs spent; `n = 10..20` can only reopen if `Probe 0.4a` certifies a strictly tighter $U_n^{\text{new}} < U_n^{\text{Huang}}$ with certified `#K_3 == 0`).

### Gate P0-3A — GPU Deductive Engine Qualification (Probe 0.4b — Decoupled from `n = 13`!)
| Priority | Condition | Verdict | Action |
| :---: | :--- | :--- | :--- |
| 1 | Rule 0 triggered (missing GPU metrics, `n_witnesses == 0`, timeout) | **`BLOCKED / [U]`** | Do not qualify GPU engine. |
| 2 | `false_exclusions > 0` OR `r_rej > 0.05` OR `R_gpu < 3.0` | **`HARD KILL`** | Kill GPU deductive B&B engine (`Goal C`); stay 18-core CPU-only. |
| 3 | `R_gpu >= 5.0` (soundness guaranteed by row 2) | **`PASS`** | GPU deductive engine (`Kernel G1/G2`) qualified for `P0-1G`, `Track 2a (n>=16)`, and `P0-3B`. |
| 4 | `3.0 <= R_gpu < 5.0` (soundness guaranteed by row 2) | **`MARGINAL / [U]`** | No campaign; permits at most ONE bounded `I3` re-spec (`<= 2.0` CU contingency reserve). If re-test `< 5.0` or unsound -> **`HARD KILL`**. |

### Gate P0-3B — `n = 13` Hybrid Wavefront Campaign Authorization
*(Requires a dedicated pre-registered `n = 13` stratified census using the identical `Probe 0.3` estimator on the winning `4x9` / `5x8` / `4x10` grid!)*
| Priority | Condition | Verdict | Action |
| :---: | :--- | :--- | :--- |
| 1 | `P0-3A == HARD KILL` OR post-cut `L_est(13) > 2.0e8` | **`HARD KILL`** | Do not launch `n = 13` Colab campaign. |
| 2 | `P0-3A != PASS` OR `n = 13` census missing / `n_unresolved > 0` / `frac_depth_capped >= 0.01` | **`BLOCKED / [U]`** | Resolve `P0-3A` or `n = 13` census/cuts first. |
| 3 | `P0-3A == PASS` AND `L_est(13) <= 2.0e8` AND neither `n = 12` nor `n = 10` closed yet | **`DEFERRED-PENDING-TRACK1`** | Held (not failed) until `n = 12` or `n = 10` closes (`Track 1` priority). |
| 4 | `P0-3A == PASS` AND `L_est(13) <= 2.0e8` AND (`n = 12` OR `n = 10` closed) | **`PASS` (`Track 2b`)** | Authorize bounded `n = 13` wavefront (`<= 150` CUs, `<= 15 min` checkpoints). |

### Gate P0-4 — GPU Primal Record Sweep (Probe 0.4a, hard cap `<= 2.5` CUs)
| Priority | Condition | Verdict | Action |
| :---: | :--- | :--- | :--- |
| 1 | Rule 0 triggered (missing archived `B1`/`A5` refs, `estimated_cu` is `null` or non-finite, or `2.5` CU / `30 min` cap exceeded before finishing all required sizes) | **`BLOCKED / [U]`** | Do not authorize `Track 3`; resolve reference/telemetry gap. |
| 2 | Within `<= 2.5` CUs: every `B1` size (`16, 21, 22, 29`) achieves Layer-1 exact `D^2 <= T_B1` (Table 1 upward-rounded display upper bound `12.88924, 17.77499, 19.05398, 25.92460`; or `<= D_ref^2 + 10^-9` if exact/certified full-precision coords archived) **AND** `>= 1` archived replayable `A5` record is strictly improved (`exact_D2_ub < ref_lower_endpoint - 10^-9`, Layer-1 integer verified) | **`PASS` (`Track 3`)** | Authorize bounded `<= 30` CU sweep (`n = 13..60`), exporting replayable integer witnesses + Krawczyk/PSLQ where algebraic. |
| 3 | Otherwise (completed within `<= 2.5` CUs, all refs archived, failed either condition) | **`HARD KILL`** | Kill standalone `Goal B` sweep; retain GPU primal strictly as 10-min `U_n` sanity check. |

---

## 5. Parity, Tolerance, Waivers & Unknown Accounting (`I2.d`, `I4.a`, `I6`)

- **Deductive & Witness Parity:** Exact integer/rational parity (`tol = 0`, waivers: `none`) across independent implementations.
- **Performance Telemetry:** Median + min/max of `>= 3` timed runs on identical inputs with explicit `gpu_sku`, `tf32_disabled`, and `gpu_peak_memory_mib`.
- **Unknown Accounting (`I6.a`–`I6.c`):** Every unmeasured hardware field, unprovided `estimated_cu`, skipped test, `n_depth_capped`, `n_unresolved_unit_box`, `n_nonfinite_replicas`, `n_degenerate_replicas`, and unretrieved external reference stays explicitly `null` / `[U]` and is enumerated in `unknown_fields` / `n_unknown` (JSON strictly `allow_nan=False`).

---

## 6. Reconciled Resource Budgets (100% Arithmetic Consistency; `0` CUs Before Human Gate)

*(Local CPU conversions assume 18 logical cores on Apple M5 Pro: `CPU-hours = 18 * wall-hours`.)*

| Phase / Track | Local Wall-Clock Cap | Local 18-Core CPU-Hour Cap | Colab GPU CU Cap |
| :--- | :--- | :--- | :--- |
| **Pre-Gate Local Smoke (Completed)** | `< 1 min` | `< 0.01` CPU-h | **`0` CUs** |
| **Phase 0 Local (`Probes 0.1–0.3`)** | `<= 4.5h` (`0.5 + 2 + 2`) | `<= 81` CPU-h | **`0` CUs** |
| **Phase 0 Colab Base (`Bench 0 + 0.4a + 0.4b`)** | `<= 1.25h` (`0.25 + 0.5 + 0.5`) | `<= 22.5` CPU-h (replay/baseline) | **`<= 5.0` CUs** (`0.5 + 2.5 + 2.0`) |
| **Phase 0 Contingency (`P0-3A` marginal re-spec ONLY)** | `<= 0.5h` | `<= 9` CPU-h | **`<= 2.0` CUs** *(Phase 0 grand max = `7.0` CUs)* |
| **Track 1 (`n = 12, 10` Full Proofs, per size)** | Direct PASS `<= 12h` (hard kill `<= 72h`) | `<= 216` CPU-h (hard kill `<= 1,296` CPU-h) | **`0` CUs** *(or `<= 60` CUs iff `P0-1G` + `P0-3A` PASS)* |
| **Track 2a (Erdős #99 `D_triangle > U_n`)** | `<= 24h` | `<= 432` CPU-h | `0` CUs (`n <= 15`) / `<= 80` CUs (`n = 16..20`, iff `P0-3A`) / separate Gate (`n = 21..22`) |
| **Track 2b (`n = 13` Hybrid Wavefront)** | `<= 72h` | `<= 1,296` CPU-h | **`<= 150` CUs** (hard cap) |
| **Track 3 (`Goal B` Primal Sweep)** | `<= 6h` | `<= 108` CPU-h | **`<= 30` CUs** (hard cap) |
| **Track D (`Goal D` Asymptotic #103)** | `0` | `0` | **`0` CUs** (Deferred) |

---

## 7. Independent `L3` Audit & Fallback Eligibility Rule (`I2.b`, `I2.c` — Blocker 1 Resolution)

1. **Primary `L3` Verifier:** `claude:opus-xhigh` (`.assay.local.toml` `verifier`).
2. **Authorized `L3` Fallback (`assay I2.c`):** Step down to `.assay.local.toml` `fallback_verifier_1` (`codex:gpt-6.2-sol-xhigh`, distinct model family from Gemini Proposer/Abductor, fresh ephemeral zero-history session, full `xhigh` reasoning effort) **iff** the primary verifier experiences **confirmed quota exhaustion OR authentication/service outage** (e.g., `claude auth status` reporting `loggedIn: false`), recorded transparently with primary evidence in the audit header and claim ledger. Never downgrade below `xhigh`, never pull an `I3` participant into `L3`, and never skip silently.
3. **Strict Path-Scoped Firewall:** The `L3` Verifier MUST remain `100%` unexposed to `research/debates/*`, `research/decisions/*`, and `experiments/results/cycle19_witnesses_and_coords.json.gz`, using **strictly path-scoped** `git status -- <paths>` and `git diff HEAD -- <paths>` (never unscoped `git status` or unscoped `assay lint`; repository-wide `assay lint --strict-repo` is run and verified separately by the firewall-authorized maintainer).
4. **Pre-Gate Closure Chain:** Round-1 `L3` Audit (`research/audits/009-gpu-track-human-gate-l3-audit.md`) returned `BLOCK / FAIL [V]`. This `v2` spec, its hardened code/docs, and its committed git-anchored seal must pass a fresh strictly path-scoped unexposed `L3` Re-Audit (`research/audits/010-gpu-track-human-gate-l3-reaudit.md`) before First Human Gate approval.
