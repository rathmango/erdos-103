# Cycle 8 Abduction Debate — Zonotopal Origin of `0.2982`, Quantitative Lattice-Defect & Interior-Caging Theorems (`C8-D`), and Uncharted `n = 51..62` Probe (`C8-B`)

- **Date:** 2026-11-30
- **Participants:** Lead Researcher (Gemini 4 Neon XHigh) & Abduction Debate Partner (Gemini 4 Carbon High, `ctx_c358262ffdca`, follow-up of `ctx_b5552469e8d9`)
- **Branch Isolation:** `main` remains frozen at Palomar-verified commit SHA `151464d8b74e12284ff6d11a2a4de154be4bcd6c` (`Palomar Mechanical Preflight` Run `#46321802790`: `status: pass`, 0 warnings, 0 errors, Lean + `nanoda` + `con-ron --verified`); all Cycle 8 work proceeds on branch `research/cycle8`.

---

## 1. Key Geometric Discovery from `n48_exact_tables.json`

- Every vertex of both `config48A` and `config48B` lies in the 12-direction projected $\mathbb{Z}$-module $A_2 \oplus R(+\theta^*)A_2 \oplus R(-\theta^*)A_2$ ($c_{48} = \cos\theta^* \approx 0.95553746$).
- The Cycle 6 uniform shift $\delta = 0.298203076\dots$ is the exact norm of the elementary Minkowski-sum rhombus swap:
  $$\|(c_{48}, -s_{48}) - (1, 0)\| = \sqrt{2 - 2 c_{48}} = 0.298203076\dots$$
- Thus $n = 19, 27, 37, 48$ are finite zonotopal patches, and Twin A $\leftrightarrow$ Twin B is an exact **Bohne–Dress / Kenyon zonotopal tiling flip** across a rhombus buffer band.

---

## 2. Abductive Stress-Test of Competing Cycle 8 Tracks (`C8-A/B/C/D`)

1. **Track C8-A (Infinite Rhombus-Buffer Family `n_k`) — Vacuity & Suboptimality Trap:**
   - Without `IsMinimiser`, producing infinitely many incongruent equal-diameter sets below $\sqrt{\frac{2\sqrt{3}}{\pi} n}$ is trivial (wiggle one interior point).
   - With `IsMinimiser`, any fixed-$m$-direction zonotope suffers $\Theta(D^2/m^2) = \Theta(n)$ polygonal boundary area loss and provably fails global optimality for large $n$.
   - **Decision:** Do NOT formalize an artificial non-optimal infinite family; repurpose the $A_2 \oplus R(\pm\theta)A_2$ zonotope generator as a high-leverage **seed generator** inside Track C8-B (`n = 51..62`).
2. **Track C8-C (Unconditional `h(8) = ⊤` via Bezdek–Fodor 1999) — High Reward, Heavy Line-Count (1,500–2,500 lines):**
   - Bounding the length-3 diagonal of a unit-separated 7-gon requires Reinhardt's constant-width arc inequality plus Bezdek–Fodor's separate $\ge 2$ interior-point analysis.
   - **Decision:** Defer full Lean formalization until after inspecting the primary 6-page text (`JCTA` 85, 1999, 105–111) in a lightweight recon gate.
3. **Track C8-D (Beyond Pure Lattices) — TWO HIGH-IMPACT UNCONDITIONAL / QUANTITATIVE BREAKTHROUGHS:**
   - **Breakthrough D-2 (`Erdos103/Caging.lean` — Unconditional $\forall n \ge 4$):** Strict Omni-Directional Interior Caging & `deg₁ ≥ 3`: for every $n \ge 4$, if `h n < ⊤`, every interior vertex $p \in A \setminus \operatorname{frontier}(\operatorname{conv} A)$ of every $n$-minimiser has zero diametral partners, no closed-halfplane escape vector $w \neq 0$ (even against collinear degree-2 bridges, via second-order circle curvature $\|(p + tw) - q\|^2 = 1 + t^2\|w\|^2 > 1$ and strictly convex quadratic `sqSum`), and hence **unit-strut degree $\ge 3$** (`3 ≤ (unitNeighbors A p).card`).
   - **Breakthrough D-1 (`Erdos103/Eisenstein.lean` & `Erdos103/DefectBridge.lean` — Quantitative Lattice-Defect Obstructions):**
     - General symbolic divisor bound: `∀ r : ℕ, ∃ C : ℕ, ∀ M > 0, M.divisors.card ^ r ≤ C * M` (zero `decide`, arbitrary exponent $r$!).
     - 15-line Cramer Gram-matrix concyclic-$A_2$ lemma: any off-lattice point $y \in \mathbb{R}^2$ at distance $D$ from $\ge 3$ points of $A_2$ satisfies $(3d)(y - u_1) \in A_2$ with $0 < |d| \le \frac{2}{\sqrt{3}} D^2$, injecting $X_{\text{lat}} \cap \partial B(y, D)$ into `normFinset ((3d)^2 D^2)` with $(3d)^2 D^2 \le 12 D^6$.
     - **Quantitative $A_2$-Defect Bridge Theorem (`∀ m ≥ 9`):** For every $m \ge 9$, for all sufficiently large $n$, if `h n < ⊤`, then **every** $n$-minimiser places strictly more than $n^{1/m}$ (in particular **$> n^{1/9}$**) points outside **every** isometric copy of $A_2$!
     - **Unconditional Linear-Defect Obstruction for Non-$A_2$ Lattices:** For every planar lattice $\Lambda(v_1, v_2)$ with $\Delta = \operatorname{covol}(\Lambda) > \sqrt{3}/2$ and every $\varepsilon > 0$, for all sufficiently large $n$, **every** $n$-minimiser places at least $\left(1 - \frac{\sqrt{3}}{2\Delta} - \varepsilon\right) n = \Omega(n)$ points outside every isometric copy of $\Lambda$!
     - **Combined General Unit-Separated Lattice Defect Theorem:** For EVERY unit-separated planar lattice $\Lambda$ and EVERY $m \ge 9$, for all sufficiently large $n$, if `h n < ⊤`, then EVERY $n$-minimiser places strictly more than $n^{1/m}$ points outside every isometric copy of $\Lambda$!
4. **Track C8-B (Uncharted Computational Frontier `n = 51..62` Beyond Friedman's Table):**
   - Tightly scoped multi-start + basin-hopping + zonotopal-seeded (`9/12/15`-dir) solver for `n = 51..62` (crossing hexagonal `n = 61`), followed by 90-digit Krawczyk/LP/pocket-inradius certification and Opus `xhigh` audit.

---

## 3. Converged Cycle 8 Execution Plan (Branch `research/cycle8`)

1. Formalize **`Erdos103/Caging.lean`** (Breakthrough D-2: interior zero-cable, no closed-halfplane escape, and `3 ≤ (unitNeighbors A p).card` for all `n ≥ 4` when `h n < ⊤`).
2. Upgrade **`Erdos103/Eisenstein.lean`** (arbitrary-exponent symbolic divisor bound `∀ r, ∃ C, τ(M)^r ≤ C * M`) and formalize **`Erdos103/DefectBridge.lean`** (Breakthrough D-1: unconditional $\Omega(n)$ defect lower bound for $\operatorname{covol} > \sqrt{3}/2$, Cramer Gram-matrix concyclic-$A_2$ bound, and the `> n^{1/m}` (`m ≥ 9`) defect lower bound for $A_2$ and all unit-separated planar lattices when `h n < ⊤`).
3. Run the uncharted **`n = 51..62`** zonotope-seeded multi-start optimization & 90-digit Krawczyk/LP/pocket-inradius census (`experiments/probe_n51_62.py`).
4. Independently audit all Cycle 8 Lean modules and `n = 51..62` discoveries with Claude Code Opus `xhigh`.
