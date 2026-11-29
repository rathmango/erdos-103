# Cycle 5 Abduction Debate & Decision — Erdős #103

- **Date:** 2026-11-30
- **Debate Partner:** Gemini 4 Carbon (`high`), Dispatch `ctx_de8a3da2d5af` (follow-up of `ctx_2045ef85feee`, Run `run_a10bc22bedba`)
- **Audited Inputs:**
  - [cycle05_opus_audit.md](../verifications/cycle05_opus_audit.md) (Claude Code Opus `xhigh`, Dispatch `ctx_b2d478079ea0`)
  - Complete contiguous 41-integer certified census (`n = 2..42`, 14 new `n ∈ {21..23, 25..29, 33..36, 39, 40}` Krawczyk-certified at 90 digits & registered against Erich Friedman's live November 2026 table)
  - [BRIDGE_THEOREM_PROOF.md](../BRIDGE_THEOREM_PROOF.md) (audited 100% logically gap-free; polygon-free **Route Ω** Lean 4 architecture added)

---

## 1. Abduction Debate Memo (Carbon High — Verbatim Archive)

### 1.1 Physics & Geometry of the Complete `n = 2..42` Census (`Species A + r` & H1/H12 vs. H8)

1. **Core-Inheritance & the `1.11e-10` Clearance Anomaly:**
   - **Do `n = 34` (`32`-core) and `n = 39` (`35`-core) inherit rigid optima from $n = 32, 35$? NO — they are *expanded* caging backbones:**
     Compare $D(34)^2 = 30.9047 > 29.2238 = D(32)^2$ and $D(39)^2 = 36.2838 > 32.0777 = D(35)^2$. By `minDiam_lt_succ_iff`, the optimal $32$-point configuration unit-saturates its entire diametral hull (`0` cavities); to host 2 or 4 rattlers, the optimizer selects a **different, slightly dilated $32$- or $35$-vertex Maxwell-isostatic cage** whose topology encloses 2 or 4 unit-clearance voids while still beating every fully-stressed $34$- or $39$-vertex tensegrity.
   - **Crucial Catch on Tiny Rattler Clearances (`4.65e-9` at `n = 26`, `3.13e-7` at `n = 34`, `1.11e-10` at `n = 39`):**
     A smooth algebraic root of a `35`-point square system does **not** accidentally create a cavity of true geometric radius $1 + 1.11 \times 10^{-10}$. Because a free rattler has **zero objective gradient** inside its feasible pocket, `float64` SLSQP stops updating the rattler coordinate the instant line-search steps $10^{-10}$–$10^{-7}$ inside the pocket wall. Polishing the *core* to 90 digits while holding the rattler at its input JSON coordinate measures **wall proximity of the uncentered point**, not the **Chebyshev inradius** $\rho_{\max} = \max_{z \in \text{pocket}} \min(\min_q d(z,q) - 1,\, D - \max_q d(z,q))$ of the pocket. Computing $\rho_{\max}$ explicitly in Cycle 6 will reveal the true geometric pocket sizes.

2. **The Unifying Physical Mechanism of `Species A + r`: 2D Maxwell-Isostatic Jamming (`H12`):**
   - Rattler incidence surged from **21%** (`n = 2..20`) $\to$ **31%** (`n = 21..33`, where pure Species A's offset stayed flat around $c_n \approx 0.56\text{--}0.573$) $\to$ **89%** (`n = 34..42`, `8/9`, up to 4 rattlers at `n = 39`, with only Yang's $k=3$ finite-size shell `n = 37` rigid).
   - **`Species A` IS a finite 2D disordered Maxwell-isostatic jammed packing** ($s + c = 2 N_{\text{core}} - 2$). A foundational law of 2D disordered hard-disk jamming (Donev–Torquato–Stillinger; O'Hern–Liu–Nagel) is that amorphous isostatic backbones inevitably enclose a nonzero bulk fraction $\phi_{\text{rat}} \approx 3\%\text{--}5\%$ of rattlers, giving Poisson zero-rattler survival $P(\text{rat} = 0) \approx e^{-\phi_{\text{rat}} n} \to 0$.
   - **Shift in Hypothesis Weights:** **H1 + H12 (`erdos_103` TRUE: $h(n) = \top$ for all sufficiently large $n$)** takes the **empirical lead**, while **H10** (`n = 36` hidden deeper basin) is definitively rejected.
   - **Sharp Out-of-Sample Test on `n = 43..50`:** $[43, 50]$ contains **zero** $1 + 3k(k+1)$ shell numbers (next is $61$). Under **H1/H12**, `rat = 0` in `n = 43..50` should be **0/8 or at most 1/8**; under **H8**, `Species A` (`rat = 0`, `c_n ≈ 0.56–0.57`) should rebound to **3/8–5/8**.

### 1.2 Pre-Code Mathematical & Lean 4 Trap Audit of Route Ω

Mathematically, **Route Ω** (`(Ω1)–(Ω7)`) is 100% sound. Four subtle Lean 4 implementation traps were identified with exact fixes:

1. **Trap Ω-1 (`BoxBM.lean` — Strict Descent & Symmetry in Hadwiger–Ohmann `(Ω2)`):**
   - Use **open** unit squares $F_0^\circ := T((-1/2, 1/2)^2)$ so $-F_0^\circ = F_0^\circ$ is strictly symmetric.
   - Generalize Hadwiger–Ohmann to a `Finset` of **pairwise-disjoint nonempty open axis-aligned rectangles** $A, B$, inducting on $m + r = |A| + |B|$.
   - When $m \ge 2$, pick *any* two distinct boxes $Q_1 \ne Q_2 \in A$, find a separating axis $j \in \{0, 1\}$ with $b_1 \le a_2$, and cut $A$ at $c := b_1$. Then $Q_2 \cap \{x_j < c\} = \emptyset$ and $Q_1 \cap \{x_j > c\} = \emptyset$, so BOTH $A^-$ and $A^+$ have $\le m - 1$ nonempty boxes while $B^-, B^+$ have $\le r$ nonempty boxes: **$m_\pm + r_\pm \le m + r - 1$ strictly on both branches without box-merging**, and $(A^- + B^-) \subseteq \{x_j < c + d\}$ is strictly disjoint from $(A^+ + B^+) \subseteq \{x_j > c + d\}$.
2. **Trap Ω-2 (`Bridge.lean` — Angle-Free `Finset.sup'` Continuous Polar Bound `(Ω3)–(Ω5)`):**
   - Never define $h_S(\theta)$ over an uncountable set or angular distance $\delta(\theta)$ via `Real.angle`!
   - Define $\hat{\Phi} := \left\{\frac{u-v}{\|u-v\|} : u, v \in \operatorname{ext}(P),\, u \ne v\right\} \subset S^1$ ($|\hat{\Phi}| \le k^2$, nonempty and centrally symmetric since $k \ge 3$), and define directly via `Finset.sup'`:
     $$c(\theta) := \sup_{w \in \hat{\Phi}} \langle w, u_\theta \rangle \ge 0, \qquad R(\theta) := \tfrac{1}{2}\big(D\, c(\theta) + \sqrt{3}\big).$$
   - `c(θ)` is manifestly continuous; `Measure.mono` + `integral_comp_polarCoord_symm` bounds `volume ((U - U)/2)` directly; and $\{\theta \in [0, 2\pi) : \langle w, u_\theta \rangle > \cos\eta\}$ has measure $2\eta$ per $w \in \hat{\Phi}$, yielding $\int_0^{2\pi} c(\theta)^2\,d\theta \le 2\pi - \pi/|\hat{\Phi}|^2$ with zero angle sorting!
3. **Trap Ω-3 (`Eisenstein.lean` — Fast Factor Counting via `Nat.card_divisors`):**
   - Prove uniformly `r_{A_2}(M) ≤ 6 * M.divisors.card` (`M > 0`) via `Prime.dvd_finset_prod_iff` and `Nat.card_divisors`, plus `(M.divisors.card)^9 ≤ C * M` over primes `< 512` (no mod-3 split needed).
4. **Trap Ω-4 (General Lattices vs. Near-$A_2$ Defects):**
   - **General Unit-Separated Planar Lattice Corollary (`Lattice.lean`, ~120 extra lines):** 100% viable via 2D Minkowski basis reduction ($\det \Lambda \ge \sqrt{3}/2$, equality iff $\Lambda \cong A_2$).
   - **Near-$A_2$ / Bounded-Defect Extension:** DO NOT pursue (Step 1 `|S_diam| ≤ r_{A_2}(M)` breaks when $O(\sqrt{n})$ boundary vertices move onto a circle).

---

## 2. Converged Decision for Cycle 6 (**Sharpened Option C**)

1. **Parallel Fast Empirical Track (`experiments/probe_n43_50.py` + `experiments/pocket_inradius.py`):**
   - Complete the final 8 integers of Erich Friedman's benchmark table (**`n = 43..50`**) to test out-of-sample H1/H12 (`0/8`–`1/8` rigid) vs. H8 (`3/8`–`5/8` rigid).
   - Compute the true **Chebyshev pocket inradius $\rho_{\max}$** for every rattler across `n = 8..50`.
2. **Primary Formalization Track (`sorry`-Free Lean 4 Route Ω in `Erdos103/`):**
   - `Erdos103/Eisenstein.lean` (`EisensteinInt`, Euclidean domain $\implies$ UFD, 6 units, `r_{A_2}(M) ≤ 6 * M.divisors.card`, divisor power bound `τ(M)^9 ≤ C * M`).
   - `Erdos103/BoxBM.lean` (open-box strict-descent Hadwiger–Ohmann 2D Brunn–Minkowski + `|U| ≤ |(U-U)/2|`).
   - `Erdos103/Bridge.lean` (`IsTriangularLatticeSubset`, Parallelogram Injectivity, `(Ω1)–(Ω7)`, unconditional `eventually_h_eq_top_of_triangularLattice_minimiser`), plus `Erdos103/Lattice.lean` (General Unit-Separated Planar Lattice Dichotomy).
3. **Unified Cycle 6 Independent Audit (Claude Code Opus `xhigh`, `ctx_b2d478079ea0`) & Cycle 6 Debate (Carbon High, `ctx_de8a3da2d5af`):**
   - Independently verify all new Lean modules (`lake build`, fresh `lake env lean`, `#print axioms`, statement faithfulness) + `n = 43..50` 90-digit Krawczyk certificates + Chebyshev pocket radii $\rho_{\max}$, preparing for Cycle 7 publication/Palomar evaluation.
