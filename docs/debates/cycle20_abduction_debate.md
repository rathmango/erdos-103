# Cycle 20 — Two-Stage Zero-Anchoring Abduction Debate & Converged Blueprint

- **Branch:** `research/cycle20` (branched from clean `research/cycle19` @ `9567567`)
- **Abduction Partner:** Fresh, uncontaminated Carbon High session (strictly English, read-only)
- **Protocol:** `AGENTS.md` Rule 1 (Strict Stage 1 Raw-Facts-Only Unanchored Divergence → Stage 2 Cross-Challenge & Synthesis → Decision After Convergence)

---

## 1. Stage 1 — Raw-Facts-Only Prompt Sent (Zero Anchoring)
The Lead Researcher sent ONLY:
- Problem definition (`h(n) → ∞`, `c_n := √((2√3/π) n) - minDiam(n)`),
- Literature baseline (`[L]`),
- Verified Lean 4 theorem corpus through Cycle 19 (`[V]`),
- Verified Opus-audited empirical record across Cycles 1–19 including all Phase 2A/2B caveats (`C1–C4`, `K1–K8`),
- Previously killed/deferred dead-ends.

**Zero** Lead-proposed hypotheses, candidate lists, proof sketches, or mechanism hints were sent in Turn 1.

---

## 2. Stage 1 — Carbon High Unanchored Output (Partner-Originated)

### 2.1 Primary-Source Premise Corrections Caught by Carbon High
1. **Bateman–Erdős / `BatemanErdos.lean`:** Proves `h(n) = 1` for `n ≤ 7`, `h(8) = ⊤`, and `IsLeast {n | 2 ≤ h n} 8` (correcting the prompt preamble's slip). Even eventual `h(n) ≥ 2` and `limsup h(n) ≥ 2` remain unconditionally open.
2. **Fodor (1999) at `n = 19`:** Proves minimal circumradius (not point-set diameter `D(19)`). Exact `D(n)` remains open in literature for all `n ≥ 9`.
3. **Pure-$A_2$ finite-$n$ scale crossover:** At `n ∈ [247, 1057]`, shifted-$A_2$ Eisenstein shell fluctuations remain `O(n^{-1/4}) ∈ [0.10, 0.41]`.

### 2.2 Eight Partner-Originated Competing Hypotheses (`H1`–`H8`)
- `H1-TransientCrossover` *(finite-$n$ transient)*: `c_n(A_found) = c_bdry(n) + δ_shell(n)` with `δ_shell(n) = Θ(n^{-1/4}) → 0`; Cycle 19's `ShellPersist` reflects finite-$n$ Eisenstein peaks and non-all-coset cliff selection (`K1`).
- `H2-SLTP-Decay` *(optimizer artifact)*: SLTP freezes on symmetric $A_2$ shells (`0` steps at `247, 499, 913`) and misses coordinated $O(\sqrt{n})$ boundary rearrangements.
- `H3-TrueModestAsymptote` *(structural)*: Single-crystal $A_2$ + coherent boundary layer converges to a single modest limit `c_∞ ∈ [0.12, 0.28]`.
- `H4-GenericPocketFlexibility` *(structural, `H4a`/`H4b`)*: Off-lattice boundary pockets force `h(n) = ⊤` generically, or polytypic/chiral discrete multiplicity `h(n_k) → ∞` at sparse jammed magic numbers.
- `H5-Artifact-SuboptimalRattlers` *(null/artifact on Part C)*: `159/160` rattlers reflect suboptimal SLTP local minima; exact core-stripping identity `c(S_1) = c(A_n) - (√3/(π D)) r - O(r²/D³)` shows $O(1)$ rattlers incur $o(1)$ asymptotic defect penalty.
- `H6-Skeptical-MagicUnique` *(skeptical counter-model to Erdős #103)*: Sparse $D_6$-symmetric jammed shell completions could yield `liminf h(n) = 1` while `limsup h(n) = ∞`.
- `H7-U8-Float64Horizon` *(numerical artifact on `[U]` #8)*: Quartic contact valleys in `float64` (`ε_mach ≈ 2.22e-16`) hit a `||Δx|| ~ ε_mach^{1/4} ~ 1.2e-4` objective floor with contact gaps `||Δx||² ~ ε_mach^{1/2} ~ 1.5e-8`, matching both `697`'s four `4.44e-8` struts and `217`'s residual `6e-7` gaps.
- `H8-Null-EmpiricalSaturation` *(strategic null)*: Further `float64` SLTP scans at `n ≤ 1057` have diminishing returns relative to deductive Lean 4 structural theorems.

### 2.3 Five Partner-Originated Candidate Directions (`D1`–`D5`)
- **`D1` (Lean 4):** $4A \le DL$, unconditional $O(1)$ Barbier perimeter stability, directional width $D - C\sqrt{D}$, and $O(D^{1/2})$ Bonnesen annular circularity.
- **`D2` (Lean 4):** Under `h(n) < ⊤`, sharp $O(D^{1/2})$ `diamHull` sagitta hull-edge bound (`< 2√(2D - 1)`), unconditional Hopf–Pannwitz `|E_diam| ≤ |extremePts A| ≤ π D`, and global bilateral flex nullity `dim V_flex ≤ |E_diam| + 2` / Maxwell strut lower bound `|E_unit| ≥ 2n - 2|E_diam| - 2`.
- **`D3` (Lean 4):** Complete unconditional `CurvedHex` optimality refutation for all `k ≥ 6` by closing `k = 6` (`n = 127`) and `k = 7` (`n = 169`) via zero-`native_decide` kernel `decide`.
- **`D4` (Exploratory Theory):** Unconditional `∃ᶠ n, 2 ≤ h n` (high risk; blocked by global force-chain decoupling and reflection inclusion in `Plane ≃ᵢ Plane`).
- **`D5` (Surgical Empirical):** 80–100-digit `mpmath` active-set SQP/Newton closure of `[U]` #8 on archived `217` and `697`, optionally paired with $D_6$-symmetry / jammed-manifold tests.

---

## 3. Stage 2 — Lead Researcher Cross-Challenges & Carbon High Verification
1. **`D1` Engine Selection (Steiner-Point Parseval vs Inward-Offset Bonnesen):**
   - Lead pointed out `HullDefectScaling.lean` already exports `sum_widthPartition_support_eq_two_mul_polyArea` and `two_mul_polyArea_le_half_sum_width_integral`, enabling `4A ≤ DL` + $O(1)$ Barbier + $D$-Lipschitz width + Steiner-point `oddSupportFun` Parseval (`|k| ≥ 3 ⟹ ∫ g'² ≤ (9/8) ∫ (g'² - g²)`) + 1D Cauchy–Schwarz for BOTH outer & inner $O(D^{1/2})$ disks without inward-offset polygon geometry.
   - Carbon High verified Mathlib `v4.36.0` exports `AddCircle.tsum_sq_fourierCoeffOn` and `fourierCoeffOn_eq_integral`, found a **2× tighter factor `1`** in `HullDefectScaling.lean:2110` (`∑_k ∫ (g_k'² - g_k²) ≤ π D²/4 - polyArea P`), and confirmed Engine (a) takes `~350–450` lines vs `~700–900` lines (with edge-collapse risk) for inward-offset Bonnesen. **Converged on Engine (a).**
2. **`D2` Exact Signatures & Edge-Case Verification:**
   - Lead flagged the sign check on `‖x - z_*‖²` in the sagitta proof (confirming triangle inequality + supporting half-plane yields `L < 2√(2D - 1)` without even needing `frontier_eq_extremePts`), proposed the clockwise-first-neighbor Hopf–Pannwitz injection, and asked to check `Tensegrity.collective_linear_release_h_eq_top` for weak `≤` / `v p = v q`.
   - Carbon High verified all three directly in Lean: `isUnitSaturated_of_isMinimiser_of_h_lt_top` works down to **`n ≥ 3`**; minimal-step surjection via `Eleven.diam_chords_alternate_of_disjoint` has zero edge cases; and `collective_linear_release_h_eq_top` ALREADY accepts `0 ≤ ⟪p - q, v p - v q⟫` and `Or.inr (v p = v q)` directly out of the box! **Converged on full `D2`.**
3. **`D3` Zero-`native_decide` `k = 6, 7` Witness & Kernel Benchmark:**
   - Lead checked archived `n = 127` (`c15_r3_ctrl_0`: `D = 11.4361 < 11.4737`, `2 R_circ = 11.6359 > 11.4737`), killing radial-disk pruning.
   - Carbon High found clean witnesses for BOTH `k = 6` (`n = 127`, `Q = 2000`, `hop_b0_5`, `D ≈ 11.4587 < 36/3.1416 < 1/sin(π/36)`) and `k = 7` (`n = 169`, `Q = 500`, exposed `t2_belt_hole_h48`, `D ≈ 13.3115 < 42/3.1416 < 1/sin(π/42)` — zero `N_confirm` touch!), and benchmarked a **3.00s exit-0 zero-`native_decide` kernel `decide`** proof using Cramer fan-triangle determinants (only `29` and `33` hull vertices!) + $x$-sorted sliding window! **Converged on `D3`.**
4. **`D5` Scope & Hyperstatic Discovery:**
   - Lead enforced strict `N_confirm` isolation (`247, 499, 913` untouched) and compared Option (A) (surgical `[U]` #8 only) vs Option (B) (+ $D_6$/jamming probes).
   - Carbon High converged on **Option (A)** (100% `[V]`-grade Cycle 20) and uncovered a critical pre-flight numerical fact on archived `217` and `697`: both cores are strongly **hyperstatic** (`499 > 431` on `217`; `1755 > 1391` on `697`, where the four `4.44e-8` struts are first-order linearly dependent on the 1726 tight struts and act purely at second order!), requiring **preconditioned Gauss–Newton / SQP** rather than square `lu_solve`.

---

## 4. Converged Cycle 20 Decision (Pending Opus `xhigh` Phase 1 Audit)
1. **Track 1A (`Erdos103/CircularityAndWidthStability.lean`):** Unconditional $O(1)$ Barbier perimeter deficit, $D - O(D^{1/2})$ directional width stability, and Steiner-point $O(D^{1/2})$ outer & inner annular circularity (`AddCircle.tsum_sq_fourierCoeffOn` + real Cauchy–Schwarz).
2. **Track 1B (`Erdos103/GlobalRigidityAndHullSharp.lean`):** Sharp $O(D^{1/2})$ `diamHull` sagitta hull-edge bound (`L < 2√(2D - 1)` for `n ≥ 3, h n < ⊤`), unconditional Hopf–Pannwitz `|diamEdges A| ≤ |extremePts A| ≤ π D`, and global bilateral flex nullity `finrank ≤ |diamEdges| + 2` + Maxwell unit-strut lower bound `2n ≤ |unitEdges| + 2|diamEdges| + 2`.
3. **Track 1C (`Erdos103/CurvedHexComplete.lean`):** Unconditional complete refutation `∀ k ≥ 6, minDiam (1 + 3k(k+1)) < 1 / sin(π/(6k))` via Cramer fan-triangle + $x$-window zero-`native_decide` kernel `decide` witnesses for `k = 6` (`n = 127`) and `k = 7` (`n = 169`).
4. **Track 2 (`docs/specs/cycle20_u8_highprec_spec.md` + `experiments/audit_c20_u8_highprec.py`):** Pre-sealed surgical 100-digit (`mpmath`, `dps = 100`) hyperstatic preconditioned Gauss–Newton / SQP closure of `[U]` #8 strictly on already-exposed `C15 n=217 a2_reul3_1` and `C16 n=697 a2_disk_02` (`N_confirm` completely untouched).
