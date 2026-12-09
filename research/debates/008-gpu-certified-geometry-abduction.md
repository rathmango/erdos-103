# Abduction Debate 008 — Project 103 GPU-Accelerated Certified Geometry (`assay I3`)

- **Date (UTC):** `2026-12-09`
- **Branch / Base:** `research/103-gpu` (branched from verified `n = 11` Lean 4 commit `3c3a4b94cd99eba5737a862827f6433df85dcbf2`)
- **Protocol:** Strict Two-Stage Blind 1-on-1 Abduction (`assay I3.a`–`I3.c`)
  - **Proposer:** Lead Coordinator (blind Round-1 slate frozen prior to Abductor dispatch; SHA-256 `82dc2a3b81dde363ffa3cd2a659cd58383cec852b7da077b61b0d47f32e596bc`)
  - **Abductor:** Independent fresh uncontaminated session (`antigravity:gemini-4-carbon-high`, zero repository edits, zero pre-seeded goals/algorithms/literature in Phase 1)
  - **L3 Verifier Firewall:** `100%` unexposed to this debate (`assay I2.b`)

---

## Stage 1A — Proposer Frozen Blind Round-1 Slate (`P1`–`P4`)

Frozen before dispatching or reading the Abductor:

- **`P1` (Null / CPU-First Rival):** Grid B (`4x8`, 28 valid cells `[V]` `C051`) already covers BOTH open small-`n` cases: `n = 10` (`72,658` roots, `k_free = 8`, `d_f = 0`) and `n = 12` (`85,888` roots, `k_free = 10`, `d_f = 0`, quadratic `D(12)^2 = 5 + 2*sqrt(3)`). An optimized 18-core Apple M5 Pro C++/SIMD + warm-started LP solver may close `n = 10` and `n = 12` in minutes-to-hours with `0` GPU burn.
- **`P2` (Node-Parallel GPU Frontier B&B for `n = 10, 12, 13`):** If `n = 10`/`12` have `10x–1000x` deeper trees than `n = 11` (and `n = 13` hits the `5x8` `1.29e8`-tuple cliff), a node-parallel CUDA frontier engine (`10^5–10^6` boxes in parallel with outward-rounded interval propagation + batched cone + GPU ADMM/first-order Farkas hints -> exact CPU integer verification) targets `D(10), D(12), D(13)`.
- **`P3` (Massive GPU Multi-Start Continuous + Contact-Graph Search for `n >= 13`):** Run `10^4–10^5` simultaneous trajectories in CUDA/PyTorch + Krawczyk exact rational certification to beat published primal records (`n = 13..50+`) and mine structural conjectures (rattler-free twins, plateaus, triangle-free candidates).
- **`P4` (Artifact / Precision, Verification & Preemption Trap):** GPU acceleration collapses into an artifact under (1) FP32/FP64 rounding without hardware directed rounding or uncertified float Farkas rounding failures, (2) verification-bottleneck inversion where CPU exact verification / Lean Comparator dominates search, and (3) Colab 12h/24h preemption overhead.

---

## Stage 1B — Abductor Unanchored Phase-1 Slate (`H1`–`H5`)

Generated strictly from raw `[V]` baseline facts (`C001`–`C002`, `C029`, `C035`–`C041`, `C043`, `C050`–`C052`, `flagship-v1.0.0`) with **zero** Proposer slate, **zero** Goal A–E menu, and **zero** `B1`–`C3` algorithmic hints:

- **`H1` [Null / CPU-Wins]:** Exact resolution of open `n = 12` (`D(12) = sqrt(5 + 2*sqrt(3))`, `h(12) = 1`) and `n = 10` (`D(10)`, `h(10) = 1`) on existing Grid B (`< 86,000` roots `[V]`) is CPU-dominated on 18-core M5 Pro C++ (L1-resident `~4 KiB` warm-started dual-simplex tableaux, zero warp divergence/Colab overhead), completing `n <= 12` without GPU.
- **`H2` [Artifact / Verification Wall]:** Naive SIMT GPU interval/first-order ADMM B&B inflates tree leaves `20x–200x` `[E]`, collapses on tight critical necks (`Delta D^2 ~ 10^-6..10^-9`) during float-to-integer Farkas rounding, and hits a hard Lean 4 Comparator RAM/export wall (`n = 11`: `877k` leaves -> `181 MiB` export, `41.15m`, `2.79 GiB` RSS `[V]`). Proposes mandatory Certificate-Parsimony (`<= 5e6` leaves for Lean) & Exact-Dual Recovery (`>= 98%`) gates.
- **`H3` [Substantive Math 1 — Pinned-Triangle Erdős #99 Separation & Stateless GPU Wavefront Strong-Branching/Gram-SOS]:**
  1. Proving `D_triangle(n) > U_n` (pinning an exact unit equilateral triangle `p_1=(0,0), p_2=(1,0), p_3=(1/2, sqrt(3)/2)` eliminates 3 points / 6 coords, carves a 3-disk trefoil exclusion zone, upgrades symmetry to `D_3`) proves Erdős #99 fails at `n > 9` *without* proving exact `D(n)`, extending tractability `2–4` sizes further (`n in [10, 17]`) wherever the best candidate is `K_3`-free.
  2. Stateless wavefront GPU strong-branching (`4n` child probes) + batched 4-point Cayley–Menger/Gram SOS separating cuts shrink the CPU/Lean certificate tree (`5x–30x` fewer leaves `[E]`) while keeping `0` persistent tree state on GPU (preemption-proof).
- **`H4` [Substantive Math 2 — Oler Boundary-Overhang vs. Gauss-Lattice Discrepancy & SRAM-Resident GPU Basin-Hopping]:** Coordinates for `N <= 700` take only `11.2 KiB` FP64, fitting entirely inside CUDA thread-block SRAM (`2,000–10,000` concurrent replicas). Proposed testing/refuting `n = 217, 697` pocket-switches (`4A`), proving an asymptotic core-shell theorem `D_{A_2}(n) - D(n) >= gamma_0 > 0` (`4B`), and finding certified rational upper-bound improvements (`4C`).
- **`H5` [Substantive Math 3 — Fixed-Size `k <= 10` Voronoi-Excess Bounds & Rigidity-vs.-Rattler Dichotomy]:** Certify local `k <= 10` Voronoi/Delaunay area-excess constants `delta > 0` in Lean 4 and couple them with `flagship-v1.0.0`'s `deg >= 3` tensegrity rigidity (`h(n) = infinity` OR `deg >= 3` everywhere) to target `limsup h(n) = infinity`.

---

## Stage 2 — Cross-Examination, Mutual Kills & Convergence

After unsealing Proposer's `P1`–`P4`, primary-source literature (`A1`–`A5`, `B1`–`B2`, `C1`–`C3`), prior Project 103 ledger records (`C004`–`C032`), and User Charter Goals (`Goal A`–`Goal E`), both agents subjected every mechanism to mutual kill tests:

### Key Cross-Examination Outcomes
1. **Mutual Convergence on `H1 + P1` (CPU-First `n = 12` & `n = 10`):** Both agents independently identified that Grid B + `C032` `[V]` local rigidity (`min R_grid >= 322,256` for `n = 12`, `5.8x` larger than `n = 11`; `>= 64,001` for `n = 10`) makes completing `2 <= n <= 12` (establishing double non-monotonicity `(h(7),...,h(12)) = (1, inf, 1, 1, inf, 1)` and Erdős #99 through `n = 12`) a standalone high-impact math result achievable with `0` GPU use if C++ leaf counts stay manageable.
2. **Diagnostic Separation of Math Stall (`Signal M`) vs. GPU Throughput (`Signal G`):** Measured on a `1%` stratified C++ root census (`~727` roots for `n = 10`, `~859` for `n = 12`) + Knuth tree estimator via `(L_est, S_{1%})` where `S_{1%}` is the leaf share of the heaviest `1%` of roots:
   - **`Signal M` (`L_est > 1.5e7` AND `S_{1%} >= 0.70`, depth `> 45`):** Localized deep-neck stall around competitive secondary minima — GPU brute force fails (`100x` FLOPs buys only `~6` bisection depths); requires **mathematical cuts** (4/5-point planar Cayley–Menger/Gram cuts or secondary Krawczyk closers).
   - **`Signal G` (`L_est > 1.5e7` AND `S_{1%} < 0.70`, or `n = 13` `5x8` `1.29e8`-tuple frontier):** Broad uniform combinatorial volume — justifies Hybrid GPU acceleration (`Kernels G1/G2`).
3. **Proposer Concedes & Kills Naive `P2`:** Primary literature `C1` (Zhang et al. 2025 `[V]`, Cartesian GPU interval splitting stalls at `d = 6`) and `C2` (Zhang/Shan/Cagan 2026 `[V]`, zero coupled pairwise constraints) plus `H2`'s float-dual collapse on tight necks decisively kill naive GPU interval/ADMM B&B. Only `C2`'s compact implicit host-RAM frontier indexing (`16 bytes`/node) and witness-emitting FBBT prescreening survive.
4. **Abductor Concedes & Modifies `H3` (Hardware Physics + `D_triangle` Kill-Risk):**
   - Dropped GPU LP strong-branching on `n = 10, 12` (18-core M5 Pro L1-resident warm-started dual simplex at `~0.5–3 us`/probe beats CUDA transfer + cold-start).
   - Retained GPU deductive kernels strictly for **`Kernel G1`** (witness-emitting FBBT + 3/4-clique prescreening on `n >= 13` `5x8` `1.29e8` tuples) and **`Kernel G2`** (batched fixed-size `5x5` 2D planar Gram-PSD separating cuts, which simplex cannot generate).
   - Retained **`D_triangle(n) > U_n`** gated on a 0-CU Phase 0 Probe 0.1 confirming at least one `K_3`-free candidate in `n in [10, 22]`.
5. **Abductor Concedes & Kills `H4` (`4A`, `4B`) and `H5`:**
   - **`H4` `4A/4B` KILLED:** `C007` (`flagship-v1.0.0` `[V]` Lean 4) already proved `liminf c_n >= 1/250 > 0` and `(3/500)sqrt(n)` off-lattice defects unconditionally; `C012` `[V]` already found `0/153` discrete 1-vertex switches at large `n`; and `C025` (`Audit 003`) confirmed standalone non-minimizer tweaks at `n = 217, 697` are unpublishable. Only `H4-4C` fused with `P3` survives as a tightly budget-capped SRAM FP64 primal scout benchmarked against `B1` (SCIP 10.0/Xpress) and `A5` (Friedman).
   - **`H5` KILLED:** Local `k <= 10` Voronoi excess (`Theta(1)` per vacancy) is drowned by the `Theta(sqrt(n))` boundary-scar background (`C007`) and continuum `O(1/r)` elastic screening (`C012`).
6. **Two-Tier Trust Boundary & Lean Decoupling (`H2 + P4`):** Both agents agreed to decouple **Tier-1 Exact Computer-Assisted Proof** (streaming C++20 `int128`/GMP verifier `< 50 MiB` RAM + independent clean-room Python/Rust checker + `L3` `xhigh` audit, scaling to `<= 2e8` leaves) from **Tier-2 Unconditional Lean 4 Formalization** (`<= 5e6` leaves direct, `<= 1.2e7` DAG-compressed via `60`-bit packed VM + `lake comparator --paranoid`) so large proofs (e.g., `n = 13`) are never artificially blocked by Lean Comparator RAM.

### Mutual Disposition Summary

| Mechanism / Goal | Final Verdict | Converged Role |
| :--- | :--- | :--- |
| **`H1` + `P1`** | **`SURVIVES (FUSED)`** | **Track 1 (Priority #1):** CPU-first exact `n = 12` & `n = 10` on Grid B (`0` GPU CUs unless `Signal G`). |
| **`H2` + `P4`** | **`SURVIVES (FUSED)`** | **Mandatory Governance Gate:** Zero GPU trust; two-tier C++ (`<= 2e8`) / Lean (`<= 5e6`) boundary; host checkpointing. |
| **`P2` (naive)** | **`KILLED`** | Killed by `C1` (`d = 6` wall), `C2` (unconstrained gap), and `H2` float-dual collapse. |
| **`H3` (modified)** | **`MODIFIED / FUSED`** | **Track 2 (Conditional):** `D_triangle(n) > U_n` (iff `0`-`K_3` candidate found) + GPU `G1` (`5x8` FBBT prescreen) & `G2` (`5x5` planar Gram cuts) for `n >= 13` / `Signal G`. |
| **`H4` (`4A`, `4B`)** | **`KILLED`** | Subsumed by `C007` Lean 4 proof (`liminf c_n >= 1/250`) and blocked by `C012`/`C025`. |
| **`P3` + `H4-4C`** | **`MODIFIED / FUSED`** | **Track 3 (Bounded Subordinate):** Capped (`<= 5` CU probe, `<= 30` CU max) SRAM FP64 primal + Krawczyk/PSLQ exact certification vs `B1`/`A5`. |
| **`H5`** | **`KILLED`** | `Theta(1)` local patch excess swamped by `Theta(sqrt(n))` boundary scars + elastic screening. |
| **`Goal A`** | **`SURVIVES (#1)`** | Exact `n = 12, 10` (CPU-first), then `n = 13` (CPU or Hybrid `Track 2`); drop `n >= 16` full global proofs. |
| **`Goal B`** | **`MODIFIED (Subordinate)`** | Strictly gated on beating/matching `B1` (SCIP/Xpress) + improving `>= 1` `A5` record with exact rational/algebraic proof. |
| **`Goal C`** | **`MODIFIED (Instrumental)`** | C++ exact engine + conditional GPU `G1/G2` activated **iff** verified end-to-end speedup `>= 5x` over 18-core M5 Pro. |
| **`Goal D`** | **`DEFERRED (`0` CUs)`** | Zero GPU allocation unless exact small-`n` / algebraic results uncover a concrete `D(n) = D(n+1)` plateau or finite mechanism. |
| **`Goal E`** | **`MODIFIED / FUSED`** | Exact Erdős #99 status at `n = 10, 12 (, 13)` via `Goal A`, plus `D_triangle(n) > U_n` iff Probe 0.1 finds `K_3`-free candidates in `n = 10..22`. |

---

## Post-Debate Numerical Addendum (`2026-12-09T05:40Z`, `C051` Even-`k` Symmetry Audit)

Subsequent pre-seal audit of `experiments/cycle30_h2_killtest.py:enumerate_grid_roots_exact` revealed that while odd-`k` Grid B counts are exact (`n = 9: 39,988`, `n = 11: 75,790`, `0` duplicates), even-`k` calls double-counted `ucnt == k/2` ties (`r_y`/`r_{xy}` omitted): true $V_4$-canonical Grid B root counts are **`61,726`** for `n = 10` (`-10,932` vs. legacy `72,658`) and **`75,114`** for `n = 12` (`-10,774` vs. legacy `85,888`, strictly fewer roots than solved `n = 11`!). The historical Stage 1–2 text above is preserved unmodified (`assay I7.b`); this reduction strictly reinforces the `H1 + P1` CPU-first conclusion with zero change to the converged track rankings or branching rules.
