# Cycle 2 Abduction Debate Log & Decision — Erdős Problem #103

- **Date:** 2026-11-30
- **Coordinator (Lead Researcher):** Gemini 4 Neon (XHigh)
- **Abduction Debate Partner:** Gemini 4 Carbon (High), Dispatch `ctx_16d12db80258` (follow-up of `ctx_c3836c689f30`)
- **Pre-Debate Verified Input:** [cycle02_opus_audit.md](../verifications/cycle02_opus_audit.md) (Claude Opus 5.5 High, Dispatch `ctx_ac2a3738ec94`), [CORE_ANATOMY_ER99.md](../CORE_ANATOMY_ER99.md), Erich Friedman's live maxmin table (`erich-friedman.github.io/packing/maxmin/`, Nov 2026), and Plasma AI's research wiki (`erdosproblems.ai/wiki/research/distance_multiplicity_interfaces/exact_optimizers`, Oct 2026).

---

## 1. Key Findings & Abductive Synthesis

1. **Outcome 2 Fired Decisively in $n = 2..20$:**
   - 15/19 values ($79\%$, including asymmetric $|Aut|=1$ cases $n = 10, 15, 16, 17$) are locally rigid, full-rank ($2n-3$), strictly all-positive-stress, single-class optima ($h_{\text{cand}} = 1$).
   - 4/19 values ($n = 8, 11, 18, 20$) have a single 2-DOF isolated rattler ($h_{\text{cand}} = \infty$), all occurring at $m \pm 1$ adjacent to tight symmetric clusters ($m = 7, 12, 19$).
   - **Zero** cases of discrete multiplicity ($2 \le h_{\text{cand}} < \infty$) or non-rattler partial stress support appeared in $n = 2..20$.
2. **KKT Generic Rigidity & Unconditional MFCQ:**
   - Scaling $(X, D) \mapsto ((1+\epsilon)X, (1+2\epsilon)D)$ establishes global Slater/MFCQ at every global minimizer for every $n \ge 2$. By Farkas + Carathéodory in $\mathbb{R}^{2n-2}$, every minimizer admits a nonzero stress supported on at most $2n-2$ active constraints (attained cleanly at $n = 9, 10, 14, 16$).
   - Crucially, naive "Oler bulk over-constraint ($s \approx 3n$) destroys KKT-minimality" has a serious gap: relaxing non-essential bulk contacts to $1 + O(n^{-1})$ incurs only $O(1) \ll O(\sqrt{n})$ area loss while keeping $s + c = 2n - 2$ and $O(\sqrt{n})$ exact triangles blocking shear tracks.
   - Counterpoint: $n \le 20$ still has $D \le 4.1$ and Oler perimeter slack $\sim 35\%$ of $n$ (`tri` $\in \{0..5\}$ for asymmetric $n$), so genuine bulk crystallization has not yet emerged.
3. **New Competing Hypothesis H8 (Bimodal Split-Limit Law):**
   - **H8:** $\liminf_{n\to\infty} h(n) = 1$ (generic KKT-minimal jammed optima recur infinitely often, making both `erdos_103` and `two_le` FALSE) **AND** $\limsup_{n\to\infty} h(n) = \top$ (pre/post-shell-transition rattler pockets recur infinitely often).
4. **Two Exact Mathematical Results Surfaced in Cycle 2 Debate (Pending Opus 5.5 Audit):**
   - **Exact Local Rigidity of Flat $A_2$ Disk at $n = 31$ ($D^2 = 28$):** $X_{31} = \{x \in A_2 : \|x\|^2 \le 7\}$ has explicit positive equilibrium stress at outer vertices $p = (\frac{5}{2}, \frac{\sqrt{3}}{2})$ balancing the antipodal cable via $\epsilon u_1 + (2-\epsilon)u_2 + (1+\epsilon)u_3 = p$ ($\epsilon \in (0, 2)$), rank $59 = 2(31)-3$, locally tensegrity-rigid. Yet its Oler offset $c_{31} \approx 0.5551$ is noticeably weaker than $c_{19} \approx 0.7135$ and $c_{37} \approx 0.6286$ — making $n = 31$ (and $n = 42$, $D^2=39$) prime targets for curved-shell record challenges AND direct tests of Erdős's 1994 remark on $A_2$ subsets!
   - **Unconditional Plateau Multiplicity Theorem (H7) + Degree-$\le 1$ Strengthening:**
     - If $D(n) = D(n+1)$ ($n \ge 4$) and an optimal $(n+1)$-set $Y$ has ANY extreme hull vertex with $\le 1$ diametral partner in $Y$, deleting its partner (or any other vertex) leaves a frontier point without a diametral partner in an optimal $n$-set $\implies$ `exists_diam_partner_of_frontier` forces **$h(n) = \top$**.
     - Unconditionally (even if $G_D(Y)$ is a 2-regular odd cycle covering all of $H = Y \cap \partial\operatorname{conv}(Y)$), deleting interior points $p \in Y \setminus H$ yields **$h(n) \ge \lceil (n + 1 - |H|)/(2|H|) \rceil = \Omega(\sqrt{n}) \to \infty$**.

---

## 2. Converged Decision: **Sharpened Option 4 (Cycle 3 Execution Plan)**

Keep **both** proving (`H1/H5`) and disproving (`H3/H8`) hypotheses strictly open until bulk-scale data ($n = 21..42$) is audited:

1. **Empirical Track (Cycle 3A):**
   - Inspect Friedman's live `erich-friedman.github.io/packing/maxmin/` source for $n = 21..42$ and analyze $A_2$ lattice patches for $n = 31$ ($D^2=28$) and $n = 42$ ($D^2=39$).
   - Run high-precision optimization + tensegrity/stress/rattler audit on the critical diagnostic slice **$n \in \{24, 30, 31, 32, 36, 37, 38, 41, 42\}$** (and extend to remaining $n \in [21, 42]$):
     - Aggressively challenge $n = 31$ ($D^2 = 28$) and $n = 42$ ($D^2 = 39$) with curved concentric / Reinhardt / multistart seeds to test whether non-lattice packings beat the $A_2$ records.
     - Reconstruct and audit Jason Yang's $n = 37$ ($D = \csc(\pi/18)$) interior and test $n = 36, 37, 38$ for rigidity vs. rattlers vs. discrete multiplicity.
2. **Parallel Hypothesis-Neutral Lean 4 Track (Cycle 3B):**
   - Formalize `sorry`-free in `Erdos103/` on top of `Erdos103/Defs.lean`:
     1. `sqSum` congruence invariance + `h_eq_top_of_sqSum_infinite` (`false_of_release`).
     2. `exists_diam_partner_of_frontier` (frontier point without diametral partner $\implies h(n) = \top$).
     3. **Plateau Multiplicity Theorem** (`plateau_h_eq_top_of_deg_le_one` and `plateau_multiplicity_lower_bound`).
3. **Mandatory Verification & Cycle 3 Debate Criteria:**
   - Submit all Cycle 3 numerical candidates, $n = 31$ exact stress proof, $n = 37/42$ geometry, and the Plateau Theorem proof to **Opus 5.5** before Cycle 3 Abduction Debate.
   - *If $n = 21..42$ stays $\sim 65\text{--}80\%$ rigid unique + $\sim 20\text{--}35\%$ rattlers with $0$ discrete ties:* Elevate **H8** ($\liminf h = 1,\; \limsup h = \top$) and prioritize proving unconditional `limsup h = ⊤`.
   - *If $n = 21..42$ shows rattler dominance, multi-rattlers, or discrete multiplicity ($2 \le h < \infty$):* Pivot Cycle 4 theory directly onto that observed bulk mechanism.
