# Cycle 14 Strategic Abduction Debate — Blank-Slate Reassessment of Erdős Problem #103

**Date:** 2026-12-01  
**Debate Partner:** `Gemini 4 Carbon (High)` (`dispatch:ctx_068cfafcb5fe`, `task:task_a26ac415ea3b`, follow-up of `ctx_85cef2d49667`)  
**Archived & Tightened By:** Lead Researcher (`run_a10bc22bedba`)  
**Scope:** Clean-slate reassessment of Erdős Problem #103 (unconstrained by `n = 11` or Cycle 1–13 techniques), prioritizing new unconditional theorems, potential counterexamples/refutations, and generalizable proof methods.

---

## 0. Executive Diagnosis

1. **Why single-`n` finite casework (`n ≥ 9`) stalls:** At `n ≤ 8`, `|I| ≤ 1` interior point collapses geometry to 1D polar-angle inequalities (`BezdekFodor8`). For every `n ≥ 9`, `|I| ≥ 2` coupled interior points yield `≥ 15` non-convex quadratic constraints with `< 0.5%` gaps between uncaged optima and caged runners-up, where pure degree/contact-graph data is unsound (`cycle13_phase2_opus_audit.md` §B1c) and spatial B&B explodes (`> 10⁵` boxes).
2. **Why Cycles 1–13 only touched single-vertex statics:** Every obstruction proved in `Release`, `Caging`, and `UnifiedCaging` perturbs **one vertex at a time** while fixing the other $n - 1$ points. Single-vertex caging is blind to collective linkage shears (e.g., a $60.05^\circ$ sheared 4-regular rhombic patch of `n = 43` points has strict single-vertex `u_deg = 4` caging everywhere in the interior, `0` unit triangles, and near-Thue density, yet has 12 collective zero modes).
3. **Key breakthroughs & surprises from the Cycle 14 blank-slate debate (including Lead Researcher tightenings):**
   - **Global $n$-body tensegrity & $2 \times 2$ virial tensor without ODEs (Paradigm P1):** Simultaneous linear flows $F(t) = \{p + t v(p)\}$ yield zero-ODE collective release (`P1.1`), **unconditional** global self-stress equilibrium + $2 \times 2$ directional virial tensor identity for **every** $n$-minimiser (`n ≥ 2`, *without* requiring `h(n) < ⊤` — Lead tightening), and **Stiemke strictly-positive pinned-interior self-stress** + `ker Φ_S = {0}` + `|E_1^{inc}(S)| ≥ 2|S| + 1` for every $\emptyset \ne S \subseteq I$ whenever `h(n) < ⊤` (`n ≥ 4`).
   - **Skeptical post-crossover dichotomy on Erdős #103 & second-order $c_n$ law (Paradigms P2 & P4):** Past the $n \approx 120$ crystal-core + dislocation-skirt crossover, elastic relaxation breaks discrete lattice symmetry (`10^{-6}–10^{-10}` splittings). Either `rat = 0` jammed singletons survive infinitely often (**refuting Erdős #103 via $\liminf h(n) = 1$**), or grain-boundary dislocation cores trap $\ge 1$ rattler for all large $n$ (**forcing $h(n) = \infty$ eventually**). Simultaneously, pure $A_2$ cuts obey $c_n(A_2) = O(n^{-1/6}) \to 0$, leaving a sharp dichotomy between $\limsup c_n > 0$ (unconditionally refuting $A_2$ optimality without `h(n) < ⊤`) vs. $\lim c_n = 0$ globally (`~ 2 n^{-1/3}`).
   - **Erdős #99 $\leftrightarrow$ #103 unit-triangle bridge (Paradigm P3):** Scanning saved clusters across `n = 8..62` finds zero triangle-free clusters near $D(n)$ for $n \ge 10$; under `h(n) < ⊤`, P1.3 forces $|E_1(A)| \ge 2n - O(\sqrt{n})$, leaving only a 6-grain sheared-rhombus polycrystal as a potential obstruction.
   - **Tightened sharp plateau collapse for all $n \ge 4$ (Paradigm P5 + Lead tightening):** Under $D(n) = D(n+1)$ and $h(n) < \infty$ ($n \ge 4$), applying `UnifiedCaging` to all $(n+1)$ single-point deletions forces:
     1. $Y \cap \partial\operatorname{conv}(Y) = \operatorname{ext}(Y)$,
     2. $m = |\operatorname{ext}(Y)| \ge 7$ **odd** and $G_D(Y)$ an exact 2-regular odd Reuleaux star-cycle ($c_{\deg, Y}(E) = 2$),
     3. **$u_{\deg, Y}(v) = 3$ identically for every $v \in \operatorname{ext}(Y)$** (Lead tightening: deleting either strut of a `u_deg = 2` extreme vertex forces BOTH struts into the cable cone of opening angle $< 60^\circ$, contradicting unit separation! This kills `u_deg = 2` completely and forces $\alpha_v \ge 120^\circ$ at every extreme vertex, eliminating $m = 3, 5$), with the middle strut lying inside the cable cone $[\psi_1, \psi_2]$, and
     4. **$5 \le u_{\deg, Y}(z) \le 6$ for every interior vertex $z \in I_Y$** (with discrete Gauss–Bonnet parity forcing at least one interior degree-5 defect and at least one non-triangular bounded face whenever $G_1$ spans $\partial\operatorname{conv}(Y)$).

---

## 1. Comparative Matrix of the Six Orthogonal Paradigms

| Paradigm | Target Theorem / Refutation | Core Mechanism | Main Trap / Risk | Status |
|---|---|---|---|---|
| **P1: Global Tensegrity, $2\times 2$ Virial, & Stiemke Pinned-Interior Maxwell** | (1) `collective_linear_release_h_eq_top` (`∀ n ≥ 2`); (2) **Unconditional** global self-stress + $\sum_{E_1} s_e = D^2$ + $2\times 2$ directional virial tensor (`∀ n ≥ 2`, **no `h < ⊤` needed**); (3) Stiemke strictly-positive pinned stress + $\ker \Phi_S = \{0\}$ + $|E_1^{\text{inc}}(S)| \ge 2|S| + 1$ (`∀ ∅ ≠ S ⊆ I`, `h(n) < ⊤`). | Simultaneous linear flow $F(t) = \{p + t v(p)\}$ + Gordan/Stiemke Hahn–Banach separation + `sqSum` quadratic convexity (`C_2 > 0`). | Unpinned cable equality modes have $t^2 \|v(p)-v(q)\|^2 > 0$ violation (completely avoided by pinning cables on $S \subseteq I$ and requiring strict `< 0` on moving cables). | **TOP LEAN PRIORITY (#1)** *(pending Opus math audit)* |
| **P2: Skeptical Post-Crossover Jamming Census** | Test $\liminf h(n) = 1$ (infinite jammed singletons refuting #103) vs. universal post-crossover skirt rattlers ($h(n) = \infty$ eventually). | True pairwise-diameter (`max d_{ij}`) multi-seed Krawczyk + LP stress census on $n \in [125, 134]$. | Must NOT optimize `2R_enc` (`2R_enc - D ≈ 0.19`). Proving `h(n_k) = 1` in Lean is intractable; value is scientific direction-setting. | **PHASE 1 KILL-GATE 1A** |
| **P3: Erdős #99 $\leftrightarrow$ #103 Bridge** | `h(n) < ⊤ ⟹ HasUnitTriangle A` (for large $n$): any large counterexample to Erdős #99 has $h(n) = \infty$. | P1.3 (`|E_1| ≥ 2n - O(√n)`) + triangle-free planar Euler (`|E_1| ≤ 2n - 4`) forces almost all faces to be $60^\circ+\epsilon$ rhombi; test global packing defect. | A 6-grain sheared-$60.01^\circ$ rhombic polycrystal might absorb pentagon grain-boundary area into the $O(\sqrt{n})$ boundary margin. | **PHASE 1 KILL-GATE 1B** |
| **P4: Second-Order $c_n$ Law & $\Omega(n^{1/4-\epsilon})$ Defects** | (1) Pure-$A_2$ $c_n(A_2) = O(n^{-1/6}) \to 0$; (2) upgrade `DefectBridge` from $n^{1/9}$ to $n^{1/4-\epsilon}$; (3) test $\limsup c_n > 0$ (unconditional $A_2$ refutation without `h < ⊤`) vs. $\lim c_n = 0$. | Pick + Brunn–Minkowski circular-cap loss + Jarník primitive vectors + $\mathbb{Z}[\omega]$ divisor bound. | Flat core + concentric circular rings loses $-0.972 R$; must test unconstrained Reuleaux-$A_2$ + skirt at $n = 217, 331$. | **PHASE 1 GATE 1A + SECONDARY LEAN TRACK** |
| **P5: Tightened Sharp Plateau Collapse (`∀ n ≥ 4`)** | Under $D(n) = D(n+1)$ and $h(n) < \infty$: `frontier = ext`, `m ≥ 7` odd Reuleaux cycle, `u_deg(E) = 3` identically, `5 ≤ u_deg(I) ≤ 6`; test whether `[U5]` is empty (`⟹ h(n) = ⊤` for ALL $n \ge 4$). | $(n+1)$ single-point deletion sub-minimisers + `UnifiedCaging` cone-straddling + cable angle $< 60^\circ$. | Naive local relaxation of $n = 6 \to 7$ fails (punctured regular hexagon is self-stressed). Realizability of `[U5]` is open until Gate 1C. | **PHASE 1 GATE 1C + BUNDLE WITH P1** |
| **P6: Semi-Algebraic Geometry (`Tarski–Seidenberg`, `Milnor–Thom`)** | $D(n)^2 \in \overline{\mathbb{Q}}$ and $h(n) \in \mathbb{N} \cup \{2^{\aleph_0}\}$. | Classical RAG quantifier elimination + Betti bounds. | `> 5,000` lines of missing Mathlib RAG infrastructure with zero leverage on `h(n) → ∞`. | **KILLED FOR LEAN** *(paper remark only)* |

---

## 2. Adopted Cycle 14 Phase 1 Execution Plan (Pre-Registered PASS/KILL Gates)

Before committing to Cycle 14 Lean formalization, execute **three fast, decisive Phase 1 gates** and send them together with `[U1]–[U5]` and the tightened P1/P5 mathematical statements to **Claude Code Opus `xhigh`** for independent verification:

1. **Gate 1A (`P2` + `P4.3`):** True pairwise-diameter (`max d_{ij}`, unconstrained `2R_enc`) multi-seed optimization + LP/rigidity stress audit on $n \in [125, 134]$ and $n \in \{217, 331\}$.
   - *PASS/KILL:* Track jammed-singleton count (`0/10` $\implies$ universal skirt rattler regime; `≥ 2/10` genuinely jammed asymmetric singletons $\implies$ elevate skeptical $\liminf h(n) = 1$ alert) and track whether $c_{217}, c_{331}$ stay $\ge 0.30$ vs. decaying toward $0$.
2. **Gate 1B (`P3`, Erdős #99 $\leftrightarrow$ #103):** 6-grain sheared-$60.01^\circ$ triangle-free pinned-rigid polycrystal adversarial test at $n = 37, 61, 127$.
   - *PASS/KILL:* **GO** on Theorem P3 iff triangle-free pinned-rigid diameter suffers a growing bulk penalty over $D_{\text{Thue}}(n)$; **KILL P3** if a 6-grain sheared-rhombus polycrystal remains pinned-rigid and triangle-free with $D(n)/\sqrt{n} \to \sqrt{2\sqrt{3}/\pi}$.
3. **Gate 1C (`P5` / `[U5]`):** Combinatorial + metric realizability search for any planar unit-separated set $Y$ ($8 \le |Y| \le 30$) satisfying `frontier = ext`, $m \ge 7$ odd, $c_{\deg}(E) = 2$, $u_{\deg}(E) = 3$ identically (middle strut inside cable cone), and $5 \le u_{\deg}(I) \le 6$; plus numerical sanity verification of P1's unconditional $2 \times 2$ virial tensor and Stiemke pinned-interior stress on saved basins (`n = 7, 8, 10, 43, 48, 56, 61`).
4. **Independent Opus `xhigh` Phase 1 Audit:**
   - Literature checks `[U1]–[U4]` (unconditional $D(n) < D(n+1)$, infinitude of $\{n : h(n) \ge 2\}$, second-order $c_n$ asymptotics, rigidity-conditional Erdős #99);
   - Line-by-line mathematical soundness audit of tightened P1 (`P1.1, P1.2 unconditional, P1.3 Stiemke`) and P5 (`u_deg(E) = 3, m ≥ 7 odd, 5 ≤ u_deg(I) ≤ 6`);
   - Independent blind re-verification of Gates 1A, 1B, 1C.
