# Cycle 10 Abduction Debate — Asymptotic Floor of $c_n$, Uniform Lattice Quantifiers (`10B`), `CurvedHex` 3-Line Proof (`10A`), and Cycle 10 Plan

- **Date:** 2026-11-30
- **Branch:** `research/cycle10` (branched from Cycle 9 verified commit `1724388`; `main` remains frozen at Palomar-verified SHA `151464d8b74e12284ff6d11a2a4de154be4bcd6c`)
- **Abduction Debate Partner:** `Gemini 4 Carbon (High)` (`dispatchId=ctx_569a03b22aac`)
- **Lead Researcher:** Coordinator (`run_a10bc22bedba`)

---

## 1. Asymptotic Floor of $c_n$ & Prediction for $k = 6$ (`n = 127`)

1. **Exact Unconditional Floor (`c_n ≥ 0`):** Our proved theorem `pi_div_four_mul_minDiam_sq_le` (`Bridge.lean`) establishes $D(n) \le \sqrt{\frac{2\sqrt{3}}{\pi} n}$ for all $n \ge 1$ via translation-averaging of a flat $A_2$ lattice, so $c_n \ge 0$ holds unconditionally for every $n \ge 1$.
2. **Amorphous-to-Polycrystalline Drift (`0.58 → 0.50 → 0.42 → 0.372`):** For $n \le 60$, disordered Maxwell-isostatic packings win via boundary alignment despite lower bulk density ($\phi_{\text{MRJ}} \approx 0.84 < \frac{\pi}{2\sqrt{3}} \approx 0.9069$). As $n$ grows to $91\text{--}127$, bulk density deficit forces the transition to flat-$A_2$-core + thin curved boundary skirt ($c_n \in [0.20, 0.37]$), causing the linear $6k$-gon decay ($c_7 = 0.778 \to c_{91} = 0.450 \to c_{127} = 0.360$) to cross between $k = 5$ ($0.450 > 0.420$) and $k = 6$ ($0.360 < 0.372$).
3. **Falsifiable Prediction for `n = 127` ($k = 6$):** Shattering the unbroken $36$-gon shell (`cci127`, $D \le 11.46155 < \csc(\pi/36) = 11.47371$) reintroduces grain-boundary/vacancy defects and is predicted to yield $\ge 1$ free rattler/passenger (`h_cand(127) = ⊤`) right at the first post-Lubachevsky–Graham magic shell.

---

## 2. Stress-Test of `Track 10B` (Uniform-Over-Lattices Quantifier Swap — Palomar Comment)

- **Trap 10B-1 (Uniform `covolume = √3/2` is FALSE):** At any fixed $n$, stretching $A_2$ by $1 + 10^{-100}$ alters diameter by $O(\sqrt{n}\cdot 10^{-100})$ and cannot be excluded uniformly as $\epsilon \to 0^+$.
- **Trap 10B-2 (Uniform `h n = ⊤` as $\operatorname{covolume} \to (\sqrt{3}/2)^+$ hits Jarník's $D^{2/3}$ barrier):** Elementary arc-area pigeonhole gives $|\Lambda \cap \partial B(0, D)| \le O(D^{2/3}) \gg D^{1/2}$; beating $D^{1/2}$ uniformly over real quadratic forms requires ideal factorization across all imaginary quadratic fields (~2,000 lines).
- **Clean Provable Theorem (~120 Lines — `eventually_uniform_not_isMinimiser_of_covolume_ge`):**
  Using Lagrange/Gauss reduced bases ($1 \le \|b_1\| \le \|b_2\|$, $|\langle b_1, b_2\rangle| \le \frac{1}{2}\|b_1\|^2 \implies \Delta \ge \frac{\sqrt{3}}{2}\|b_1\|\|b_2\|$):
  1. For $\frac{\sqrt{3}}{2} + \eta \le \Delta \le 2$: $\|b_1\| + \|b_2\| \le \frac{4}{\sqrt{3}}\Delta \le \frac{8}{\sqrt{3}}$ uniformly, plugging into `BoxBM` for a lattice-independent threshold $N_1(\eta)$.
  2. For $\Delta > 2$: orthogonal strip counting onto $b_1^\perp$ gives $(D/h_\perp + 1)(D/\|b_1\| + 1) \le \frac{D^2}{2} + 3D + 1 < n$ uniformly for all $n \ge 50$.
  - **Theorem:** $\forall \eta > 0,\; \forall^\infty n,\; \forall v_1 v_2$ (unit-separated), $\frac{\sqrt{3}}{2} + \eta \le \operatorname{covolume}(v_1, v_2) \implies \neg \exists A,\; \operatorname{IsMinimiser} n A \wedge \operatorname{IsLatticeSubset} v_1 v_2 A$.

---

## 3. Selected Cycle 10 Plan (On `research/cycle10`)

*(Cycle 9 audit fixes `E1, C1, W1–W3, N1, F1` are already committed in `1724388`; `Track 10C` Bezdek–Fodor $n=8$ remains deferred.)*

1. **`Erdos103/CurvedHex.lean` (`Track 10A`, ~350–450 lines, zero tables, `sorry`-free):**
   - Formalize the Lubachevsky–Graham (1997) $S_k$ $120^\circ$-cone family for **all $k \ge 1$** ($n_k = 1 + 3k(k+1)$) using the 3-line midpoint-projection lemma on closed arcs of width $\le 120^\circ - 60^\circ/k < 120^\circ$, proving:
     - `curvedHex_card`, `curvedHex_isSeparated`, `curvedHex_diam` ($= 1 / \sin(\pi / (6k))$),
     - `minDiam_curvedHex_le`,
     - Exact congruence classification `Congruent (curvedHex k π) (curvedHex k π') ↔ DihedralEquiv k π π'`,
     - Unconditional existence of `max 1 (Nat.factorial (k - 1) / 2)` pairwise incongruent realizations of diameter `1 / sin(π/(6k))` for all $k \ge 1$,
     - Explicit `k = 5` (`n = 91`) corollary: `minDiam 91 = 1 / Real.sin (Real.pi / 30) → (12 : ℕ∞) ≤ h 91` (and `k = 4` recovery of `3 ≤ h 61`).
2. **Uniform Covolume-Gap Exclusion in `Erdos103/Lattice.lean` (`Track 10B`, ~120 lines):**
   - Prove `eventually_uniform_not_isMinimiser_of_covolume_ge` directly addressing Palomar's automated review note.
3. **Surgical `n = 127` ($k = 6$ Crossover) Probe (`Track 10D`):**
   - Test whether the broken-shell `n = 127` record ($D^2 < \csc^2(\pi/36) \approx 131.646$) reintroduces free rattlers/passengers (`h_cand(127) = ⊤`) with 90-digit Krawczyk + LP + pocket certification.
4. **Independent Verification Audit by Claude Code Opus `xhigh` (`ctx_a9be145dd419`), including 6-kernel extended comparator check.**
