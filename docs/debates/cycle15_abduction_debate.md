# Cycle 15 Two-Stage Zero-Anchoring Abduction Debate & Decision

**Date:** 2026-12-01 (UTC: 2026-11-30 / 2026-12-01)  
**Branch:** `research/cycle15` (branched from `research/cycle14` `cc1d93d`; `main` frozen at `v1.2.0` `86b1e4d`)  
**Protocol:** Strict Two-Stage Zero-Anchoring Abduction (`AGENTS.md` Rule 1, `assay` `I3.a`–`I3.d`)  
**Abduction Debate Partner:** `Gemini 4 Carbon (High)` — fresh uncontaminated session (`ctx_65cf818b3244` Stage 1 → `ctx_5d1b2af090ed` Stage 2)  
**Lead Researcher:** Coordinator (`run_a10bc22bedba`)

---

## 0. Contamination Recovery Record (`AGENTS.md` Rule 1 Compliance)

An initial Cycle 15 dispatch (`ctx_3c8cd1fbf9ff`) accidentally pre-seeded named candidate directions and Lead proof mechanisms in Turn 1. Under the mandatory contamination-recovery protocol:
- `ctx_3c8cd1fbf9ff` was **stopped and discarded** (`processAction=closed_agent_terminal`).
- `AGENTS.md` Rule 1 and `docs/RESEARCH_PROTOCOL.md` were permanently hardened with the **Zero-Anchoring / Two-Stage Abduction Rule**.
- A brand-new, uncontaminated Carbon High session (`ctx_65cf818b3244`) was started from scratch with **strictly raw verified repository facts only** (zero candidate lists, zero Lead hypotheses or proof hints).

---

## 1. Stage 1 — Carbon High Unanchored Divergence (`ctx_65cf818b3244`)

Starting solely from the verified Lean codebase (`Erdos103/*.lean`) and audited Cycle 14 data (`experiments/results/cycle14_gate1a_postcrossover.json`, `docs/verifications/cycle14_phase2_opus_audit.md`), Carbon High:

### A. Primary-Source Ledger Hygiene Catch
Caught a prose summary error in the brief vs. verified Lean primary sources (`SmallN.lean`, `BatemanErdos.lean`): actual proved values are `h 4 = h 5 = h 6 = h 7 = 1`, `minDiam 5 = (1 + √5)/2`, `minDiam 6 = √((5 + √5)/2)`, `IsLeast {n | 2 ≤ h n} 8`, and `IsLeast {n | h n = ⊤} 8`.

### B. Partner-Originated Candidate Space (5 Orthogonal Directions)
1. **`H1` (Deductive Impossibility — Ranked #1):** Zero-topology boundary-collar + half-plane height elimination of **all** (symmetric or asymmetric) `PlateauCollapse` realizations, proving **`∀ n ≥ 4, minDiam n = minDiam (n + 1) → h n = ⊤`** (equivalently `h n < ⊤ → minDiam n < minDiam (n + 1)`).
2. **`H2` (Second-Order Collective Mechanics — Ranked #2):** Unconditional second-variation prestress stability (`∑ s ‖v_p - v_q‖² ≤ ∑ c ‖v_p - v_q‖²`, Connelly 1982) + collective quadratic-arc release (`p + t v_p + t² a_p`), witnessed by a coupled 6-point Watt-arch linkage beating both `UnifiedCaging` and linear `Tensegrity`.
3. **`H3` (Skeptical Asymptotic Null + Lattice Deficit — Ranked #3):** Skeptical hypothesis that curvature–crystallinity frustration forces `c_n → 0` even off-lattice, paired with a zero-Jarník radial-triangle proof of `sup_{A ⊆ A_2} c_n(A) = O(n^{-1/6})`.
4. **`H4` (Asymptotic Hull & Off-$A_2$ Defect Scaling — Ranked #4):** Unconditional `|extremePts A| = Ω(n^{1/4})`, `Ω(n^{1/4})` active cables under `h n < ⊤`, and upgrading `DefectBridge` off-$A_2$ defects from `> n^{1/9}` to `> n^{1/5}`.
5. **`H5` (Numerical Artifact / Obstruction Diagnosis — Ranked #5):** Identified dual artifacts in Cycle 14 Gate 1A: (i) all 4 KKT-converged runs (`n = 126, 127, 128, 132`) descended from a single `r3` seed (`from_r3_t0`/`t1`), and (ii) all 8 unconverged runs stalled in dense SLSQP (`O(n²)` constraints) with rank `2–3` at `1e-9`. Proposed sparse `O(n)` **Sequential Linear Tensegrity Programming (SLTP)** whose dual is the exact `Tensegrity.lean` self-stress.

### C. Partner Self-Falsifications (Killed in Stage 1)
- **KILLED:** Unconditional plateau elimination via first-order KKT self-stress on all deletions `Y \ {y}` without `h n < ⊤` — refuted by exact `n = 7` centered regular hexagon saddle counterexample (empty hexagon carries exact KKT stress `c = 1/6, s = 1/3` yet buckles at order `t²`).
- **KILLED:** Global first-order Maxwell edge count `|E_1| + |E_D| ≤ 2n - 4` — refuted since `(3n - 3 - m) + m = 3n - 3 > 2n - 3`.
- **KILLED:** Unrelaxed circular boundary necklace + shifted $A_2$ core for `liminf c_n > 0` — scalloped inner envelope costs net deficit `π(1 - 2π/(3√3)) R < 0`, giving `c_n → -0.1812 < 0` (`c_{2259} = -0.09104` numerically).
- **CAUGHT & REPAIRED:** Naive Jarník $L^{2/3}$ application on polygonal hulls (fails on flat $A_2$-aligned segments) and global circumdisk height trap in `H1`.

---

## 2. Stage 2 — Lead Cross-Challenge & Zero-Trig Synthesis (`ctx_5d1b2af090ed`)

After receiving Stage 1, the Lead Researcher cross-challenged every step of `H1` and proposed three major algebraic tightenings, all adversarially stress-tested and extended by Carbon High (zero gaps across hand proof + 2,000 geometric-grid checks):

1. **Step 1 (Plücker `det2` wedge ordering + zero-$\varepsilon$ escape):** Pure `det2` strict total order on the $< \pi$ hull wedge $W \setminus \{0\}$ (zero `Complex.arg`) + exact orthogonal escape $w_0 = ((d_2)_y, -(d_2)_x)$ (zero $\varepsilon$ needed for `h_eq_top_of_strut_cable_cone_escape`) forces $\mathrm{det2}(w_1 - v, d_2) \ge 0$ and $\mathrm{det2}(d_2, w_2 - v) \ge 0$.
2. **Step 2 (Pure polynomial elimination of $L > 1$):** Both subcases collapse purely algebraically: `c_2 > 0 ⟹ 0 < s_1 < 1/2 ∧ c_1 > √3/2 ⟹ L > √3`, explicit barycentric membership $u_1 \in Y \setminus E$ for all $L \in (\sqrt{3}, D]$, and the exact 3-line polynomial identity $c_1(c_1 x + s_1 y) = (c_1^2 - s_1^2) x + s_1(s_1 x + c_1 y) < -c_1 / 2$ contradicting `robust_positive_span_of_plateau_interior` — forcing $\|P.v_{i+1} - P.v_i\| = 1$ for all $i$.
3. **Steps 3–4 (Complete zero-trig coordinate solution + $z_{i+1} = z_i \implies 7 \le m \le 6$ shortcut):**
   - In the positively oriented orthonormal frame with $P.v_i = (0,0)$, $P.v_{i+1} = (1,0)$, exact quadratic solving gives $B = (\frac{1}{2}, h)$ ($h = \sqrt{D^2 - \frac{1}{4}}$), $A = (\frac{3}{2} - \frac{1}{2D^2}, \frac{h(D^2-1)}{D^2})$, and mirrored $B', C'$ at $P.v_{i+1}$.
   - For all $D \ge \sqrt{2}$, any unit $u_0 \in \mathrm{cone}(A, B)$ and $u_1 \in \mathrm{cone}(B', C')$ satisfy $y_0, y_1 > \frac{3}{4}$, $0 \le 1 + x_1 - x_0 \le 1 - \frac{1}{D}$, and $|y_1 - y_0| < \frac{9}{7D^2}$, yielding
     $$\|z_{i+1} - z_i\|^2 < \left(1 - \frac{1}{D}\right)^2 + \frac{81}{49 D^4} = 1 - \frac{49 D^2(2D - 1) - 81}{49 D^4} < 1.$$
   - By `IsSeparated' 1 Y`, $z_{i+1} = z_i$ for every $i \in \mathrm{Fin}\; m$, hence $E \subseteq \mathrm{unitNeighbors}\; Y\; z_0$, contradicting `7 ≤ m` vs `unitNeighbor_card_le_six` (`≤ 6`) — eliminating all trigonometry, winding numbers, regularity, and $m \in \{7, 9\}$ case splits!
   - Combined with `SmallN.minDiam_three` (`1`) and `SmallN.minDiam_four` (`√2`), the theorem upgrades to **`∀ n ≥ 3, minDiam n = minDiam (n + 1) → h n = ⊤`** (sharp at `n = 2`, where `minDiam 2 = minDiam 3 = 1` and `h 2 = 1`).

---

## 3. Converged Cycle 15 Execution Decision

1. **Primary Deductive Flagship (`H1`):**
   - **Phase 1 Gate (Mandatory before Lean coding):** Independent L3 proof + literature novelty audit of L1–L4 and `∀ n ≥ 3, minDiam n = minDiam (n + 1) → h n = ⊤` by Claude Code Opus `xhigh` (`ctx_cea39d53a026`).
   - **Implementation (on Gate PASS):** Formalize `Erdos103/PlateauElimination.lean` (~320–420 lines, 100% zero-trig, 0 `sorry`, 0 `native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`), preserving `main`/`v1.2.0` and all frozen modules untouched.
2. **Lightweight Secondary Empirical Kill-Gate (`H5 + H3` SLTP Pilot):**
   - Pre-register and run an `r3`-independent sparse **SLTP** pilot on `n ∈ {127, 129, 217, 331}` with exact `Fraction` ratio oracle (`max_d / min_d`) and KKT dual self-stress tolerance `1e-10` to resolve the Gate 1A SLSQP/seed-heredity artifact and test `c_n → 0` vs `liminf c_n > 0` for Cycle 16.
3. **Phase 2 Independent Verification:** Full Lean recompile + `#print axioms` + statement-integrity + SLTP exact audit by Opus `xhigh`.
