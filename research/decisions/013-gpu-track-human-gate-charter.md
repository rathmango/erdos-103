# Decision 013 — First Human Gate Charter for `research/103-gpu` (Zero-Premature-Commitment Architecture)

- **Date (UTC):** `2026-12-09` (Updated post-Audit 009 & 010 remediation prior to Human Gate; `0` Colab CUs spent)
- **Branch / Worktree:** `research/103-gpu` (isolated worktree branched from verified `n = 11` Lean 4 commit `3c3a4b94cd99eba5737a862827f6433df85dcbf2`; zero bytes modified in frozen `n = 11` DCG / Palomar artifacts)
- **Preceding Debate:** `research/debates/008-gpu-certified-geometry-abduction.md` (`assay I3`)
- **Pre-Registration Spec:** `research/specs/007-gpu-certified-geometry-phase0.spec.md` (`v3`)
- **Independent `L3` Audits:** `research/audits/009-gpu-track-human-gate-l3-audit.md` (Round 1 `BLOCK / FAIL`), `research/audits/010-gpu-track-human-gate-l3-reaudit.md` (Round 2 `BLOCK / FAIL`, 100% path-firewall `[V]`), superseded by `research/audits/011-gpu-track-human-gate-l3-final-audit.md` (`assay I7.b`)

---

## 1. Decision Summary

Prior to spending any Google Colab Compute Units, we adopt a **zero-premature-commitment, evidence-gated Phase 0 triage plan** pending user approval at the First Human Gate:

1. **Do NOT assume GPUs are mandatory** for small open cases (`n = 10, 12`), and **do NOT pre-commit** to a single target `n` before running `0`-CU local discriminating measurements (`Probes 0.1–0.3`) and a tightly bounded (`<= 5.0` CU base; `<= 7.0` CU max including optional `2.0` CU marginal re-spec) Colab GPU shootout (`Bench 0 + Probe 0.4`).
2. **Primary Scientific Ranking (Governed Strictly by `Spec 007 v3` Mutually Exclusive Decision Table):**
   - **Track 1 (Priority #1 — `Goal A` / `H1+P1`, CPU-First):** Exact global optimality, multiplicity `h(n)`, and Erdős #99 classification for **`n = 12`** (candidate squared diameter $5 + 2\sqrt{3}$, exact $L_{12} = 133{,}020{,}603{,}725{,}856$, **`75,114`** true $V_4$-canonical Grid B roots — fewer than `n = 11`'s `75,790`, removing `10,774` legacy `ucnt == 5` tie duplicates; `C032` `min R_grid >= 322,256`, `5.04x` `n = 10` and `5.82x` `n = 11`) and **`n = 10`** (**`61,726`** true $V_4$-canonical Grid B roots, removing `10,932` legacy `ucnt == 4` tie duplicates; `C032` `min R_grid >= 64,001`), completing **`2 <= n <= 12` with zero gaps**. Direct CPU `<= 12h` (`<= 216` CPU-h), Extended CPU `<= 72h` (`<= 1,296` CPU-h), or Hybrid `P0-1G` (`<= 24h` wall & `<= 60` CUs iff `P0-3A` PASS).
   - **Track 2 (Conditional — `Goal A/C/E` / modified `H3`, Hybrid CPU+GPU):**
     - **(2a) Erdős #99 Shortcut (`D_triangle(n) > U_n`):** Huang Table 4 already lists `#K_3 >= 1` (`[2,1,7,2,1,2,1,5,3,12,2]`) for every `n = 10..20` witness (`C051` `[V]`); launched **iff** `Probe 0.1` (`0` CUs) or an improved `Probe 0.4a` witness achieves Krawczyk/algebraic contact-certified `SIZE-PASS` (`min_inactive - 1 > max(100*r, 1e-6)`, `#K_3 == 0`, `delta_cert > 0`, banning naive rounded-$\mathbb{Q}^2$ checks) at `n ∈ [10, 22]` (`n ∈ {21, 22}` requires a separate budget gate).
     - **(2b) `n = 13` (`4x9` `30`-cell `54.63M` / `5x8` & `4x10` `32`-cell `129.02M` grids) & GPU Deductive `Kernel G1`:** Witness-emitting CUDA FBBT/clique prescreening (`G1`, verifier-bound), decoupled into **`Gate P0-3A`** (equal-work `Kernel G1` qualification ONLY, `>= 5.0x` end-to-end vs `CPU-C++18` including off-VM transfer, `0` false exclusions, `r_rej <= 5%`; GPU `Kernel G2` requires separate `Spec 008+`) and **`Gate P0-3B`** (`n = 13` campaign authorization `<= 150` CUs once `L_est(13) <= 2.0e8` and `n = 12` or `n = 10` closes — zero deadlock!).
   - **Track 3 (Bounded Subordinate — `Goal B` / `P3+H4-4C`, SRAM FP64 Primal Scout):** Strictly capped (`<= 2.5` CU Phase 0 shootout `Probe 0.4a`, `150 s`/size across 11 fixed sizes, matching `B1` precedence bounds at `n = 16, 21, 22, 29` AND strictly improving `>= 1` archived replayable `A5` record `< ref_lo - 10^-9` with Layer-1 replayable `primal_witnesses.json`, plus timed 18-core CPU speed baseline; `<= 30` CU max full sweep ONLY on `Gate P0-4` PASS).
3. **Explicitly Killed / Deferred Directions (Zero Compute Allocated):**
   - **KILLED:** Naive GPU interval/float-ADMM B&B (`P2`), Cartesian subdomain splitting (`C1` `d = 6` wall), re-proving asymptotic `liminf c_n > 0` (`H4-4B`, already proved in Lean 4 `C007`), standalone uncertified large-`n` pocket-switch tweaks (`H4-4A`, blocked by `C012`/`C025`), and `k <= 10` Voronoi-excess `limsup h(n) = infinity` attempt (`H5`).
   - **DEFERRED (`0` CUs):** `Goal D` (asymptotic Erdős #103), reopened only if exact small-`n` / algebraic discoveries reveal a concrete plateau or finite-`n` mechanism.
4. **Mandatory Layer 0 -> Layer 1 -> Layer 2 Proof Trust Boundary (`Spec 007 v3 §2.3`):**
   - **Layer 0 (Untrusted GPU):** `0%` proof trust; outputs finite checkable witnesses only (`primal_witnesses.json` in `Z^2`, verifier-bound `g1_contraction_v1` traces, zero-free-offset `g2_cut_v1` rational `LDL^T` (`c == 0`) + exact `CM_4` intervals) with variable-length `6 + ceil(d/8)`-byte frontier checkpoints (`<= 15 min` atomic Drive sync).
   - **Layer 1 (Tier-1 Exact Proof Base, `<= 2.0e8` leaves):** Streaming C++20 `int128`/GMP verifier (`< 50 MiB` RAM) + dual-blind clean-room Python/Rust checker (`assay I2.d`) + unexposed `L3` `xhigh` audit, enforcing distinct obligations for `D(n) <= U_n`, `D(n) = U_n`, `h(n) = 1`, and `h(n) = infinity`.
   - **Layer 2 (Tier-2 Lean 4 Formalization Bonus — Conditional, Not Automatic):** Requires per-`n` VM/soundness engineering (`60`-bit `OP_LOCAL` fits `n_core <= 13` with `<= 8` frames; `64`-bit fits `n_core = 14`; two-word for `n_core >= 15`) + `lake comparator --paranoid`.

---

## 2. Human Gate Required Before Execution

No Phase 0 C++ solver campaign or Colab GPU credit expenditure (`Bench 0` / `Probe 0.4`) will be executed until the user reviews this First Human Gate package (`gpu_certified/docs/01_*`, `gpu_certified/docs/02_*`, `gpu_certified/colab/`, `research/specs/007-*`, and independent `L3` `xhigh` Audits `009`, `010`, and `011`) and authorizes:
- **Option A (Recommended):** Approve Phase 0 local Probes `0.1–0.3` (`0` CUs) first, then run Colab `Bench 0 + Probe 0.4` (`<= 5.0` CUs base / `<= 7.0` CUs max) and report branching results before committing full compute.
- **Option B:** Run local Probes `0.1–0.3` (`0` CUs) ONLY and hold Colab `Bench 0 + Probe 0.4` until the `n = 12` / `n = 10` CPU census returns.
- **Option C:** Adjust track priorities / resource caps before starting Phase 0.
