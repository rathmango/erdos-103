# Cycle 19 Summary — 400× Second-Order Defect & Off-Lattice Upgrade, `SharpOler` Stability, and Unexposed Peak-vs-Cliff / Jamming / `[U]` #8 Audit

- **Branch:** `research/cycle19`
- **Seal Commit (`assay I4.a`):** `08a5730d8b8a393d1222b5ccc2aece7e438861a4` (Lean Track 1A + Track 1B + pre-execution empirical spec `v2.1` and sealed script)
- **Empirical Results Commit:** `99196a8c7af924888cc050969579fd4df6dfb3c6` (results JSON + gzipped coordinates/witness archive only; `confirm_peeks = 1`)
- **Independent Verification Reports (Opus `xhigh`, read-only):**
  - Phase 2A (Lean 4 Tracks 1A + 1B): **`PASS WITH CAVEATS`** (`docs/verifications/cycle19_phase2a_opus_lean_audit.md`)
  - Phase 2B (Track 2 Empirical Audit): **`PASS WITH CAVEATS`** (`docs/verifications/cycle19_phase2b_opus_empirical_audit.md`)

---

## 1. Verified Lean 4 Achievements (`[V]` — Zero `sorry`, Zero Warnings, Standard Axioms Only)

All **9** public theorems added in Cycle 19 build cleanly (`lake build Erdos103 Solution`, `7339 jobs`, exit 0), elaborate with empty output from scratch, use zero `sorry` / `admit` / custom `axiom` / `native_decide` / `set_option maxHeartbeats`, touch zero frozen Lean modules (`Erdos103.lean` adds only two `public import` lines), and depend strictly on `[propext, Classical.choice, Quot.sound]`.

### Track 1A — `Erdos103/SharpOffLatticeAndStability.lean` (587 lines, 6 public theorems)
1. **`eventually_uniform_offLattice_ge_sqrt_of_defect_ge`:** Given any $\delta > 0$ with $\forall^\infty n,\ \delta \le \operatorname{secondOrderDefect}(n)$, uniformly over **every** `IsMinimiser n A`, **every** unit-separated planar lattice `planarLattice v₁ v₂` (including degenerate `covolume = 0` bases via set-separation, with **zero** `h n < ⊤` hypothesis), and **every** planar isometry `f : Plane ≃ᵢ Plane`,
   $$\forall^\infty n,\quad \frac{3}{2}\delta\sqrt{n} \le \left|\{x \in f(A) : x \notin \Lambda(v_1, v_2)\}\right|.$$
2. **`eventually_uniform_offLattice_ge_three_div_200000_sqrt`:** Immediate specialization at $\delta = 1/100000$ from `SecondOrderBounds.eventually_secondOrderDefect_ge`, giving $(3/200000)\sqrt{n}$.
3. **`sharpOler_master_deficit_le`:** Master geometric stability inequality tied to `IsMinimiser n A` and `P : CyclicPoly (extremePts A) m` (non-vacuous via `exists_cyclicPoly`):
   $$\frac{2}{\sqrt{3}}\left(\frac{\pi D^2}{4} - \operatorname{area}(P)\right) + \frac{1}{2}(\pi D - \operatorname{perim}(P)) \le \frac{\pi}{\sqrt{3}}\left(\frac{\sqrt{3}}{2} - \sigma\right) D - \frac{\pi}{2\sqrt{3}}\sigma^2 + 1.$$
4. **`linear_isodiametric_area_stability`:** $O(D)$ isodiametric area deficit bound for convex hulls of minimisers.
5. **`hull_cubic_edge_sum_le`:** Cubic hull-edge sum bound via `polyArea_isodiametric_cubic_deficit` (constant $1/(48 D)$).
6. **`hull_max_edge_le_five_mul_diam_rpow`:** Sublinear hull-edge bound $\operatorname{dist}(P.v\, i,\, P.v\,(\mathrm{next}\, i)) \le 5\,(\operatorname{minDiam} n)^{2/3}$.

### Track 1B — `Erdos103/SixSectorBounds.lean` (3,372 lines, 3 public theorems)
7. **`exists_sixSector_pack_gt_thue`** *(manifest item `C1`)*: For all $R \ge 200{,}000$, there exists a finite unit-separated packing $S \subset \overline{B}(0, R)$ with
   $$\frac{2\pi}{\sqrt{3}} R^2 + \frac{146}{10000} R \le |S|.$$
   Proved via 5-band uphill-shifted armchair modifications (`band0`–`band4` across $|x|/R \in [0, 3/40]$ with exact rational slopes `sl0`/`sl1` and kernel-certified separation margins `2e-4`–`9e-4`, `C2`), simultaneous 6-sector clockwise `60°` isometry `rot60`, exact discrete $C_6$ shift bijection `phi60 : (a, b) ↦ (-b, a + b)` on $(\mathbb{Z}/100000\mathbb{Z})^2$ via `Equiv.sum_comp`, 1D monotone semicircle Riemann sum, and finite pigeonhole.
8. **`eventually_secondOrderDefect_ge_inv_250`:** **400× upgrade** over Cycle 11's `1 / 100000` (threshold $n \ge 1.6 \times 10^{11}$):
   $$\forall^\infty n,\quad \frac{1}{250} \le \operatorname{secondOrderDefect}(n).$$
   *(Caveat `C3`: `1/250` is method-conservative — Lean certifies `0.0146 R` against a `~0.01567 R` model to absorb guard/discretization losses — and is NOT claimed sharp.)*
9. **`eventually_uniform_offLattice_ge_three_div_500_sqrt`:** **400× upgrade** of Track 1A's unconditional uniform off-lattice defect:
   $$\forall^\infty n,\quad \frac{3}{500}\sqrt{n} \le \left|\{x \in f(A) : x \notin \Lambda(v_1, v_2)\}\right|.$$

---

## 2. Independently Verified Empirical Findings (Track 2, Commit `99196a8`, `confirm_peeks = 1`)

All 168 initial seeds (`160` `N_confirm` + `8` exposed) regenerate bitwise from the sealed script; all `168/168` exact dyadic-integer brute-force oracles, all `271/271` Part A/C release certificates, all `125/125` Step B1 certificates, both Step B2.1 quadratic ladders (zero relative error), and both Step B3 witnesses independently verified by Opus `xhigh`.

### Part A — Peak vs Cliff Multi-Topology Audit on Unexposed `N_confirm` (`[E]`)
- **Pre-Registered Verdict:** **`Gate A-ShellPersist ([E])`**
  - $\overline{c}_{\text{cliff,hi}} = 0.277906$ (only `0.0021` below the `0.28` `Gate A-H2-CliffBreak` threshold — `K3`; sensitivity deliberately left untested to preserve read-once holdout discipline).
  - $\overline{c}_{\text{hi}} = 0.300608$, $\overline{\Delta c}_{\text{pair}} = +0.067315 \ge +0.06$.
  - **Per-$n$ winners (`N_confirm`):**
    - Peaks: `247` (`t1_a2_origin`, `0.40975`), `384` (`t1_a2_deep_hole`, `0.39294`), `499` (`t1_a2_origin`, `0.39178`), `690` (`t1_a2_deep_hole`, `0.37555`), `913` (`t1_a2_origin`, `0.29649`).
    - Cliffs: `264` (`t2_belt_hole_h52`, `0.34227`), `364` (`t1_a2_reul3_origin`, `0.35393`), `517` (`t1_a2_edge_mid`, `0.30332`), `704` (`t1_a2_deep_hole`, `0.26682`), `928` (`t3_vac3_origin`, `0.26358`).
    - Multi-grain wedges (`T4`) lost at every $n \in N_{\text{confirm}}$ (`-0.0876` to `0.2594`).
- **Mandatory Interpretation Caveats (`K1`–`K4`):**
  - `K1` (Three $A_2$ baselines): The script's origin-only seed-0 baseline gives $\overline{\Delta}_{A_2} = 0.1803$ (ratio `0.373`); Spec §1's Wyckoff full-disk prose values give `0.3233` (ratio `0.208`); the exact Cycle-16 best-shifted-$A_2$ baseline (196 shifted disks + peel + Reuleaux) gives `0.1052` (ratio `0.640`, where pairs `(384,364)` and `(913,928)` have pure-$A_2$ cliffs of only `0.017` and `0.057`).
  - `K2` (Inert float tie-break): `T1` sorted by float `r²`, rendering the `atan2` tie-break inert on exact shells (e.g., `n = 364` origin started at `0.034` instead of `0.336`, `n = 928` at `-0.011` instead of `0.240`).
  - `K4` (`T1`-driven ShellPersist): `8/10` winners are `T1` (`3` unoptimized origin $A_2$ disks with 0 accepted SLTP steps); on `no-T1` runs alone (`T2`/`T3`/`T4`), $\overline{\Delta c}_{\text{pair}}^{\text{no-T1}} = +0.0256$, $\overline{c}_{\text{cliff,hi}}^{\text{no-T1}} = 0.2599$, $\overline{c}_{\text{hi}}^{\text{no-T1}} = 0.2516$ (descriptively matching the `H3` profile).
  - `K8`: `8/14` non-KKT runs fail only exact unit separation by `~1e-16`; `3` KKT-certified non-winners (`704 t1_a2_edge_mid`, `364 t2_belt_hole_h52`, `264 t4_wedge3_10deg`) carry exact strict ratio-decreasing certificates (proving `kkt_certified` does not imply local optimality).

### Part C — Jamming Census (`H1` vs `H4`)
- **Primary Unexposed Stratum (`N_confirm`, 160 runs):** **`Gate C-H4-Penalty ([E])`**
  - **`0 / 160` jammed** (`jammed_robust = 0`, `jammed_raw = 0`), backed by **exact dyadic-integer brute-force full-$n$ release certificates on all 160 runs** (`159/160` have `n_stage1_rattlers ≥ 1`, including all `21` Stage-2/robust `solver_unknown` runs; the sole 0-rattler run `n = 499 t1_a2_origin` has Stage-2 `ok`, `|E+_robust| = 144`, `nullity = 72`, and exact collective release at `ε = 10^-2`).
  - **`10 / 10` winners certified** (`7/10` collective, `9/10` Round-0 rattler, `10/10` any).
  - **Caveat `K5`:** The `≥ 0.08` penalty clause holds vacuously on `N_confirm` because zero jammed packings occurred; no penalty magnitude was measured on `N_confirm`, and SLTP outputs carry rattlers in `159/160` runs.
- **Separate Exposed Descriptive Stratum (`[103, 127, 169, 217]`, 8 runs, NOT pooled):**
  - `n = 103 t1_a2_reul3_origin` (`c = 0.294313 [V]`) is **genuinely KKT-certified and completely unilaterally jammed** (independently confirmed: stress residual `6.0e-14`, Motzkin `0`, rank `203 = 2n - 3`, strictly positive self-stress on all 223 active edges with min `7.3e-4`, `E+ = ∅`, `nullity = 0`). It trails the archived `n = 103` flexible best (`0.434084`) by **`+0.140` (`[E]`)**.

### Part B — Replication (`B1`, `B2.1`) + `[U]` #8 (`B2.2`) + `n = 1057` Status-4 (`B3`)
- **Step B1 (`[V]` pre-documented replication):** Tier-A `68/71` certified (`9/9` winners), `506 kick_2` `1/1` (collective + Round-0), Part-3B non-91 `17/17` certified; only `n = 91` (`0.4503`) and the 3 `curved_hex_0` runs (`n = 127, 217, 331`) are genuinely jammed (full rank, strictly positive self-stress).
- **Step B2.1 (`[V]` pre-documented replication):** All-$S_1$-edges bounded-$a$ (`[-2, 2]`) second-order LP reproduces exact brute-force quadratic-arc curvature $q(t)$ matching $q_{\text{exp}} = \kappa^*(1 + 1/D^2)$ to 4–5 digits on archived `C15 n=217 a2_reul3_1` (`q = 0.0025337..0.0025345` vs `0.0025344`, `rel_delta = -2.5337e-9` at `t = 10^-3`) and `C16 n=697 a2_disk_02` (`q = 0.00150953` vs `0.00150953` at `t = 10^-6, 10^-7`; collision at `t ≥ 10^-5`).
- **Step B2.2 (`[U]` #8 remains open — `K7`):** Both `217` and `697` strictly classify **`polish_failed_target` (`[U]`)** under the pre-registered `stress_inf_res < 1e-13 ∧ zero gaps in (1e-10, 1e-6)` gate (verified under both HiGHS solvers). Exploratory `[E]` diagnostic on `217 t = 0.005` (`stress = 1.11e-14`, 3 gaps at `6.3e-7, 6.9e-7, 9.99e-7`) shows its 208-vertex core collapses from `nullity = 2` to **`nullity = 0`, `E+ = ∅`, `κ* = 0`** (rank `413 = 2·208 - 3`, smallest nonzero singular value `0.036`).
- **Step B3 (`n = 1057` status-4 resolved — `[V]`/`[E]`, `K6`):** Rescaling the Stage-2 box to `box = 1.0` resolves the `robust_status = solver_unknown` failure on both `C16 n=1057 a2_disk_06` (`|E+_robust| = 4`, collective exact brute-force release at `ε = 10^-5`) and `a2_reul3_15` (`|E+_robust| = 2`, collective exact brute-force release at `ε = 10^-2`, contact-monotone robust), alongside Round-0 certificates. *(Caveat `K6`: `box = 1.0` witnesses were not stored in the gzipped archive, though independently regenerated deterministically with matching SHA-256; robust threshold was evaluated at `box = 1.0` rather than `box = 10.0`.)*
