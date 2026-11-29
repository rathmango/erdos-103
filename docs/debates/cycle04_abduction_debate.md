# Cycle 4 Abduction Debate & Decision — Erdős #103

- **Date:** 2026-11-30
- **Debate Partner:** Gemini 4 Carbon (`high`), Dispatch `ctx_2045ef85feee` (follow-up of `ctx_474279dd143e`, Run `run_a10bc22bedba`)
- **Audited Inputs:**
  - [cycle04_opus_audit.md](../verifications/cycle04_opus_audit.md) (Claude Code Opus `xhigh`, Dispatch `ctx_0caff376d9b8`)
  - Lean 4 Foundations Pack (`Erdos103/`: `Defs`, `Minimiser`, `Release`, `Plateau`, `SmallN` — 53/53 public theorems verified)
  - Certified 80-digit Krawczyk `n = 32` Species A local minimum (`D² = 29.2237548655908259922165666429`)
  - Primary Palomar Registry policy (`submit.palomar-registry.org/llms.txt` & `PalomarPolicy/CONTRIBUTING.md`)

---

## 1. Abduction Debate Memo (Carbon High — Verbatim Summary)

### 1.1 Analytical Elimination of Two Sub-Hypotheses of H9
- **H9a Refuted (Concentric $6k$-Shells generalizing $n = 7, 19, 37$):**
  Placing $6k$ unit-separated points on the outer ring of $n_k = 1 + 3k(k+1)$ forces
  $$D \ge 2 R_{6k} = \frac{1}{\sin(\pi/(6k))} = \frac{2\sqrt{3}}{\pi}\sqrt{n_k} + O(1) \approx 1.10266\sqrt{n_k},$$
  strictly violating the unconditional lattice-averaging upper bound $\sqrt{\frac{2\sqrt{3}}{\pi} n_k} \approx 1.05008\sqrt{n_k}$ (equivalently $6k \approx 3.464\sqrt{n_k}$ exceeds Rosenthal–Szász $\pi D(n_k) \le 3.299\sqrt{n_k}$). Thus Jason Yang's chiral $C_6$ shell at $n = 37$ is a finite-size crossover ($c_7 = 0.778 \to c_{19} = 0.714 \to c_{37} = 0.629 \to c_{61} \le 0.540$; beaten by random lattice averaging by $k = 10$, $n = 331$), NOT an asymptotic rigid family.
- **H9b Refuted — New Unconditional Candidate Theorem (Erdős `[Er94b]` Lattice-Minimiser Bridge Theorem):**
  > *For all sufficiently large $n \ge N_0$, if some isometric copy $X$ of an $n$-point subset of the unit triangular lattice $A_2$ is a diameter minimiser (`IsMinimiser n X`), then `Erdos103.h n = ⊤`!*
  - **Elementary 4-Step Proof Architecture (to be audited by Opus `xhigh` in Cycle 5 before Lean formalization):**
    1. **Parallelogram Injectivity:** If $p_1 - q_1 = p_2 - q_2 = v$ with $\|v\|^2 = M = D^2$ in $X \subset A_2$, then $2M \ge \|p_1 - q_2\|^2 + \|p_2 - q_1\|^2 = 2M + 2\|p_1 - p_2\|^2 \implies p_1 = p_2$. Thus diametrally-paired vertices inject into $\{v \in A_2 : \|v\|^2 = M\}$, of cardinality $r_{A_2}(M) \le 6\, d(M) = O_\varepsilon(n^\varepsilon)$.
    2. **Disjoint Fundamental Parallelograms:** On $A_2$, $\operatorname{Area}(F) = \frac{\sqrt{3}}{2}$, giving both $D(n) \le \sqrt{\frac{2\sqrt{3}}{\pi} n} + O(1)$ and $\frac{\pi}{4} D^2 - \operatorname{Area}(\operatorname{conv} X) = O(D)$.
    3. **Polygon Area Deficit (`k = |ext(conv X)|` lower bound):**
       - *Route A (Carbon High — 3-line polar Pythagoras):* $\frac{\pi}{4} D^2 - \operatorname{Area}(P) \ge c' D^2 / k^3 \implies k = \Omega(D^{1/3}) = \Omega(n^{1/6})$.
       - *Route B (Lead Researcher — Central Symmetrization $K = \frac{1}{2}(P-P)$ + Jensen on $\sin$):* $K \subseteq \overline{B}(0, D/2)$ has $\le 2k$ edges and $\operatorname{Area}(K) \ge \operatorname{Area}(P)$, giving $\operatorname{Area}(P) \le \frac{D^2}{4} k \sin(\pi/k) \le \frac{\pi}{4} D^2 - \frac{\pi^3}{32}\frac{D^2}{k^2} \implies k = \Omega(D^{1/2}) = \Omega(n^{1/4})$ (sharper exponent, much smaller explicit $N_0$!).
    4. **Frontier Release:** For $n \ge N_0$, $k > r_{A_2}(D^2)$, so some extreme vertex $u \in \operatorname{ext}(\operatorname{conv} X) \subseteq \operatorname{frontierPoints}(X)$ has NO diametral partner in $X$; by `exists_diam_partner_of_frontier` (`Release.lean`), `Erdos103.h n = ⊤`!
  - *Physical interpretation:* $n = 31$ ($X_{31} \subset A_2$, $k = 12 = r_{A_2}(28)$) is a finite small-$n$ exception, whereas $n = 42$ ($X_{42} \subset A_2$, $r_{A_2}(39) = 12$, 3 hull rattlers) is the universal asymptotic fate of every $A_2$ minimiser.

### 1.2 Live Competing Hypotheses After Eliminating H9a & H9b
1. **H8 (Glassy KKT-Minimal Survival: $\liminf h = 1,\; \limsup h = \top$):** Species A (`s+c = 2n-2`, `rat = 0`, low `tri`) persists at generic mid-shell $n$ (so `erdos_103` is FALSE).
2. **H11 [Refined H9c] (Polycrystalline / Curved-Shell Rigid Windows: $\liminf h = 1$):** High-`tri` polycrystalline / curved-shell packings (shell increment $\approx \pi\sqrt{3} \approx 5.44$, like $n = 24$) lock into rigid `rat = 0` optima at infinitely many shell-completion integers.
3. **H1 (Asymptotic Multi-Rattler Dominance: $h(n) = \top$ eventually, `erdos_103` TRUE):** Crystalline cores overtake Species A and boundary/grain-scar incommensurability almost always leaves $\ge 1$ rattler.
4. **H10 (Suboptimal-Basin Artifact at `n = 36`):** The `1.70e-5` near-active core gap in our Cycle 3 `n = 36` candidate (`32.83385+`, 2 rattlers) may conceal a strictly deeper basin (beating Gomes's record and/or removing rattlers, as happened at `n = 32`).

### 1.3 Palomar Registry Gate Verdict
- **DO NOT SUBMIT TO PALOMAR YET (Reject Option 4).**
- Palomar's editorial rejection (`rejected`) is permanent, not `revision_required`. Submitting a foundations pack whose plateau dichotomy only bites at $n \ge 2640$ (zero known plateaus for $n \ge 4$) and whose `h 8 = ⊤` is conditional on BF99 risks permanent rejection.
- **Target Palomar-Grade Milestone:** Formalize the **Erdős `[Er94b]` Lattice-Minimiser Bridge Theorem** `sorry`-free in Lean 4 (`∀ᶠ n in atTop, (∃ A, IsTriangularLatticeSubset A ∧ IsMinimiser n A) → h n = ⊤`, ideally with explicit $N_0$ + full finite classification of rigid $A_2$ subsets!) paired with our Foundations Pack and Krawczyk-certified `n = 2..42` companion report.

---

## 2. Converged Decision for Cycle 5 (Hybrid Track)

1. **Track 1 (Empirical Discriminator — Complete Unbiased `n = 2..42` Census + `n = 36` Deep Refinement):**
   - Run multistart optimization + active-set high-precision polish + tensegrity/stress/rattler/`tri` classification on all **13 missing integers `n ∈ {21, 22, 23, 25, 26, 27, 28, 29, 33, 34, 35, 39, 40}`**, cross-checked against Erich Friedman's live `maxmin` table.
   - Run targeted contact-flip / basin-hopping refinement on **`n = 36`** around the `1.70e-5` near-active core pair to resolve **H10** (test whether Gomes's `32.83385+` can be beaten and/or whether the 2 rattlers vanish).
   - Build the full contiguous, selection-bias-free `n = 2..42` phase diagram (`c_n`, `tri/n`, `rat`, `|Aut|`, Species A vs. B).
2. **Track 2 (Pre-Lean Rigorous Proof & Explicit Constants for the Erdős `[Er94b]` Lattice-Minimiser Bridge Theorem):**
   - Write a self-contained, fully explicit proof document (`docs/BRIDGE_THEOREM_PROOF.md`) comparing Route A (3-line polar Pythagoras, $k = \Omega(D^{1/3})$, zero Brunn–Minkowski) vs. Route B (central symmetrization $K = \frac{1}{2}(P-P)$ + Jensen, $k = \Omega(D^{1/2})$, sharp explicit $N_0$), plus a complete Python computational scan of ALL squared norms $M = a^2 + ab + b^2$ below the crossover to find EVERY possible rigid $A_2$ candidate!
3. **Mandatory Independent Audit (Claude Code Opus `xhigh`, `ctx_0caff376d9b8`):**
   - Independently audit BOTH the 13 missing `n` + `n = 36` (80-digit Krawczyk / tensegrity / Friedman comparison) AND every single line and constant of `docs/BRIDGE_THEOREM_PROOF.md` before Cycle 6 Lean formalization!
