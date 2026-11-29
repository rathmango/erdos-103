# Cycle 1 Abduction Debate Log & Decision — Erdős Problem #103

- **Date:** 2026-11-30
- **Coordinator (Lead Researcher):** Gemini 4 Neon (XHigh)
- **Abduction Debate Partner:** Gemini 4 Carbon (High), Dispatch `ctx_c3836c689f30` (follow-up of `ctx_ddb9a4f0b377`)
- **Pre-Debate Verified Input:** [cycle01_opus_audit.md](../verifications/cycle01_opus_audit.md) (Claude Opus 5.5 High, Dispatch `ctx_7f441a0c2075`) & primary sources (`erdosproblems.com/103`, `erdosproblems.com/99`, `PALOMAR-2026-10-16-000010` / `Naveen18888/Erdos-99-Partial`, `[Er94b]`, `[BeFo99]`, Audet et al. 2010, AlphaEvolve 2025).

---

## 1. Key Structural Catches Surfaced in Debate

1. **Catch A — Full $E(2)$ Congruence (Reflections Included):**
   In `Erdos103/Defs.lean`, `Congruent` uses `Plane ≃ᵢ Plane` (all Euclidean isometries, including reflections). Global mirror chirality does **not** create two classes; any discrete multiplicity ($2 \le h(n) < \infty$) must change genuine $E(2)$-invariants (distance multiset, `sqSum`, active graph isomorphism type).
2. **Catch B — Flat Hexagonal $n=19$ Already Fails; Curved $1+6+12$ Is a Razor-Sharp Test:**
   Flat hexagonal lattice patch $H_2$ ($n=19$) has diameter $4$, whereas Fodor's curved $1+6+12$ packing with $R_{12} = \frac{1}{2\sin(\pi/12)} = \frac{\sqrt{6}+\sqrt{2}}{2}$ satisfies $1^2 + R_{12}^2 - 2R_{12}\cos(\pi/12) = 1$ identically, giving $D(19) \le 2R_{12} = \sqrt{6}+\sqrt{2} \approx 3.863703 < 4$ *(pending Opus 5.5 verification in Cycle 2)*. Moreover, commensurate shell staggering breaks at $n=37$ ($\frac{18}{12} = \frac{3}{2} \notin \mathbb{Z}$, asymptotically $\pi\sqrt{3} \approx 5.4414 \notin \mathbb{Z}$), forcing topological defects for large $n$.
3. **Near-Circularity vs. Diametral-Thrackle Fourier Stress-Test:**
   - Near-circularity ($\frac{\pi}{4}D^2 - \operatorname{Area}(\operatorname{conv} X) = O(\sqrt{n})$) + `exists_diam_partner_of_frontier` + Hopf–Pannwitz **cannot alone** rule out $h(n) < \infty$: both antipodal circle star-thrackles and high-order odd Reuleaux/Reinhardt $M$-gons ($M \asymp \sqrt{n}$, area deficit $O(D^2/M^2) = O(1) \ll O(\sqrt{n})$) satisfy all boundary constraints.
   - The true structural tension under $h(n) < \infty$ is **bulk-to-boundary geometric frustration**: Oler's inequality + `pinned_count_of` crystallizes rigid $A_2$ interior triangles ($+6$ perimeter/layer) against a near-circular diametral hull ($+\pi\sqrt{3} \approx 5.4414$ perimeter/layer) with at most $c \le b \le \pi D(n)$ diametral cables.

---

## 2. Competing Abductive Hypotheses (H1–H6)

- **H1 (Eventual Universal Continuum: $h(n) = \infty$ for all $n \ge n_0$):** Bulk-to-boundary frustration always leaves $\ge 1$ under-constrained rattler, boundary slide, or shear mode.
- **H2 (Discrete Multiplicity on Rigid Subsequence):** Rigid optima exist ($h(n) < \infty$), yet $h(n) \to \infty$ via discrete non-congruent variations. *Key vulnerability:* Algebraic Coincidence Paradox (two combinatorially distinct full-rank tensegrity graphs generically have distinct algebraic diameters unless decoupled).
- **H3 (Counterexample: Infinitely Many Rigid Unique $h(n_k) = 1$):** Special symmetric curved shells maintain global rigidity and uniqueness along an infinite subsequence, making `erdos_103` and `two_le` FALSE.
- **H4 (Split Regime):** Empirical exploration of $n \ge 9$ is required first because zero data on $h(n)$ exists for $n \ge 9$.
- **H5 [Added in Debate] (Stress-Core Decoupling):** Resolves H2's Algebraic Coincidence Paradox — equilibrium stress $\omega > 0$ is supported on a proper core $X_{\text{core}} \subsetneq X$ fixing $D(n) = D(X_{\text{core}})$, while zero-stress passenger points occupy either continuous pockets ($h=\infty$, like $n=8$) or **discrete vacancies** ($2 \le h(n) < \infty$ sharing exact algebraic $D(n)$).
- **H6 [Added in Debate] (Subsequence Rattler Theorem First: $\limsup_{n\to\infty} h(n) = \infty$):** Capacity overshoot immediately after tight shell-completion numbers ($n = 7 \to 8$, test $n = 19 \to 20$) traps rattlers infinitely often.

---

## 3. Converged Decision: **Sharpened Option C (Cycle 2 Execution Plan)**

Both Lead Researcher and Carbon High converged on **Sharpened Option C** (rejecting premature pure theory before obtaining $n \ge 9$ data, and avoiding unfocused brute force up to $n = 37$ or $n \le 8$ Lean casework irrelevant to `atTop`):

1. **Targeted High-Precision Computational & Tensegrity Probe on $n = 9..20$** (calibrated on AlphaEvolve's $n = 16$ record $D(16)^2 \le 12.889266112$ and Audet et al.'s $n = 9$, with crucial tests at $n = 9, 10, 16, 19, 20$):
   - Active-set polish to `< 1e-13` residual before diameter comparison.
   - Rigidity matrix rank vs. $2n - 3$ and Farkas maximum-support positive equilibrium stress $\omega \ge 0$ (measuring $|\operatorname{supp}(\omega)|$ vs. $n$ to test **H5**).
   - Explicit nonlinear continuum certifier whenever $\text{rank} < 2n - 3$ or $|\operatorname{supp}(\omega)| < n$ (verifying $\min d \ge 1$, $\max d \le D$, and strictly varying `sqSum`).
   - Full $E(2)$ congruence clustering (modding out reflections).
   - **Mandatory Cycle 2 Audit:** Submit all candidate configurations, diameters, stress supports, rattler certificates, and Fodor $n=19$ exact algebra to **Opus 5.5** for independent verification BEFORE drawing conclusions.
2. **Parallel Read-Only Anatomy of `Naveen18888/Erdos-99-Partial` (`Core01.lean`–`Core05.lean`):**
   - Extract the exact quantitative chain from `h(n) < ∞` (`exists_diam_partner_of_frontier` + `pinned_count_of` + Oler face budget) to prepare Cycle 2's theoretical attack.
3. **Pre-Committed Falsifiable Decision Matrix for Cycle 2 Debate:**
   - *Outcome 1 (all $n \in [9,20]$, incl. $n=19$, have certified flex/rattler)* $\implies$ Attack **H1**.
   - *Outcome 2 (rigid unique optima $h=1$ recur at $n=19$ or elsewhere in $[9,20]$, interspersed with rattlers)* $\implies$ Probe up to $n=37$ (where shell staggering breaks) to test **H3** vs. small-$n$ boundary effects, and pursue **H6** ($\limsup h(n) = \infty$).
   - *Outcome 3 ($\operatorname{supp}(\omega) \subsetneq X$ with discrete multi-pocket swaps sharing exact $D(n)$)* $\implies$ Formalize **H5 / H2** stress-core decoupling.
