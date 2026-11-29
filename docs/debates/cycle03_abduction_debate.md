# Cycle 3 Abduction Debate Log & Decision — Erdős Problem #103

- **Date:** 2026-11-30
- **Coordinator (Lead Researcher):** Gemini 4 Neon (XHigh)
- **Abduction Debate Partner:** Gemini 4 Carbon (High), Dispatch `ctx_474279dd143e` (follow-up of `ctx_16d12db80258`)
- **Pre-Debate Verified Input:** [cycle03_opus_audit.md](../verifications/cycle03_opus_audit.md) (Claude Opus 5.5 High, Dispatch `ctx_d708be1f8343`) and [Release.lean](../../Erdos103/Release.lean) (`lake build` clean, standard axioms only).

---

## 1. Key Abductive Conclusions

1. **Multi-Rattler Surge at $n = 36..42$ — Selection Bias vs. Two Competing Packing Species:**
   - **Selection bias is real:** Around normal-density $n = 31$ ($\Delta_{31} = 1.12, \Delta_{32} = 1.22$), neither $n = 30$ nor $n = 32^*$ rattled — both stayed asymmetric KKT-minimal rigid (`s+c = 2n-2`, `rat = 0`, `tri/n ≈ 0.13`). By contrast, $n = 36, 38$ are classic pre/post-magic neighbors of super-dense chiral $C_6$ $n = 37$ ($\Delta_{37} = 0.33, \Delta_{38} = 2.10$), and $n = 41, 42$ both ride the same rigid 39-point $A_2$ core.
   - **Genuine scaling tension (Species A vs. Species B):** Glassy KKT-minimal packings (Species A: $n = 16, 30, 32^*$) saw their asymptotic offset $c_n = \sqrt{\frac{2\sqrt{3}}{\pi} n} - D(n)$ drift downward ($0.610 \to 0.567 \to 0.534$), whereas crystalline/curved shells (Species B: $n = 24, 31, 37, 42$) keep higher offsets — and when a crystalline core's boundary fails antipodal pairing (as at $n = 42$), pockets now occur in **multiples of 2–3** (4D–6D continua).
   - **Updated Ranking:** **H8** ($\liminf h = 1,\; \limsup h = \top$) remains strongest across $n = 2..42$ (`0` discrete ties $2 \le h < \infty$ in 28 tested values); **H1** survives only if Species A loses out to crystalline pocketed packings at unselected mid-shell integers (testable in Cycle 5 on $n \in \{25..29, 33..35, 39, 40\}$ + $n = 36$ refinement).
2. **Exact Barrier Identification for Unconditional $\limsup h(n) = \top$:**
   - Every known local consequence of $h(n) < \top$ is simultaneously satisfied by verified rigid optima ($n = 16, 30, 31, 32^*, 37$).
   - Proving $D_{\text{hole}}(n-1) < D_{\text{stressed}}(n)$ infinitely often requires $o(n^{-1/2})$ diameter control, whereas even the $O(1)$ second-order asymptotic constant of $D(n)$ is open.
   - **Trap Avoided:** Pure translation cannot prove $G_1(X)$ connectivity (explicit 6-point antipodal counterexample on circle of radius 10); defer `connected_unit_graph` in Cycle 4.
3. **$A_2$ Discrepancy Explanation (Erdős's 1994 Remark):**
   - By Jarník/van der Corput curvature discrepancy, any $A_2$ subset of diameter $D$ has $D_{A_2}(n) \ge \sqrt{\frac{2\sqrt{3}}{\pi} n} - O(n^{-1/6})$, so $c_{A_2}(n) \to 0$ (while at $n = 31$, $D^{2/3} \approx 3.04$ is still large enough for $\|x\|^2 = 7$'s 12-point shell to give $c_{31} = 0.555$).
4. **Resolving Opus 5.5's Vacuity Warning — Non-Vacuous Unconditional Step & Saturation Dichotomy:**
   - Combining **Unit-Saturation Equivalence** (`minDiam n < minDiam (n+1) ↔ ∀ X optimal, diamHull X ⊆ ⋃ B°(x, 1)`) with Carbon High's Opus-verified Proof 2.2 (`plateau_h_ge_div`) and an elementary **4-monotone-chain boundary bound** (`|H| ≤ 10 D + 6`) yields a **100% non-vacuous, unconditional theorem** for all $n \ge 4$:
     - Either `minDiam n < minDiam (n + 1)` AND every $n$-minimiser unit-saturates `diamHull X`, OR `minDiam n = minDiam (n + 1)` AND `h n ≥ Ω(√n)`.
     - **Contrapositive Corollary:** Bounded multiplicity along any subsequence forces strict diameter growth `minDiam n < minDiam (n + 1)` and universal diametral-hull unit saturation for all sufficiently large terms!

---

## 2. Converged Decision: **Sharpened Option B (Cycle 4 Lean 4 Foundations Pack) + Cycle 5 Unbiased Mid-Shell Audit**

*(Note: Immediately after Cycle 3, user authorized adding `--agent claude --model opus --effort xhigh --keep-open` as automatic quota fallback in `AGENTS.md` and `docs/RESEARCH_PROTOCOL.md`, removing the 3-hour verification bottleneck!)*

1. **Cycle 4 (Kernel-Verified Lean 4 Foundations Pack, strictly `sorry`-free on `Erdos103/Defs.lean`):**
   - **`Erdos103/Minimiser.lean`:** `exists_isMinimiser`, `minDiam`, `one_le_h`, `minDiam_mono`, `minDiam_le_sqrt_two_mul`.
   - **`Erdos103/Plateau.lean`:** `h_eq_top_of_free_point`, `diamHull` & `minDiam_lt_succ_iff`, Carbon's Proof 2.2 (`plateau_h_ge_div`), elementary 4-monotone-chain hull cardinality bound (`|H| ≤ 10 D + 6`), and the **Non-Vacuous Step & Saturation Dichotomy Theorem** + **Bounded-Multiplicity Strict Monotonicity Corollary**.
   - **`Erdos103/SmallN.lean`:** Exact `sorry`-free `h 0 = 1`, `h 1 = 1`, `h 2 = 1`, `h 3 = 1` (plus `h 4 = 1`, `h 5 = 1`), and explicit regular-heptagon + rattler proof of `minDiam 8 ≤ 1 / (2 * sin (π / 14))` and `(minDiam 8 = 1 / (2 * sin (π / 14))) → h 8 = ⊤`.
2. **Audit Gate (Claude Code Opus `xhigh` Fallback Verifier):**
   - Launch persistent `--agent claude --model opus --effort xhigh --keep-open` to independently audit the complete Cycle 4 Lean 4 Foundations Pack (`lake build`, `#print axioms`, statement hygiene, zero hidden assumptions) AND audit `n = 32` + Cycle 5's unbiased mid-shell probe ($n \in \{25..29, 33..35, 39, 40\}$ + $n = 36$ refinement).
