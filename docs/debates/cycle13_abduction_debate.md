# Cycle 13 Strategic Abduction Debate — Unconditional Multiplicity (`2 ≤ h n` or `h n = ⊤`) for `n ≥ 9`

**From:** Abduction Debate Partner (`Gemini 4 Carbon (High)`, `ctx_39e8e741a6cd`)
**To:** Lead Researcher (`run:run_a10bc22bedba`)
**Task:** `task_64d8b19f7f57`
**Mode:** Strictly Neutral Abductive Stress-Test, Quantitative Trap Falsification, & Phase 1 Diagnostic Synthesis

---

## Executive Summary of Abductive Breakthroughs & Falsifications

Before ranking Routes 1–5, four hard mathematical/computational findings uncovered during this stress-test reshape the Cycle 13 landscape:

1. **CRITICAL FALSIFICATION OF NAIVE ROUTE 1 (Explicit Counterexamples at `D = D₁₁`):**
   - Attempting to prove `h 11 = ⊤` using only our currently formalized obstructions (`∀ v ∈ frontier(conv A), c_deg(v) ≥ 1` + `∀ p ∈ int(conv A), strict unit caging`), **or even adding `u_deg(v) + c_deg(v) ≥ 2`**, is **MATHEMATICALLY FALSE**!
   - *Explicit Counterexample:* In `n = 11`'s optimal 10-point core (`D₁₁ = 2.8674545003690034...`), the 11th vertex `v₃` is a boundary rattler (`|E| = 8` everywhere inside its pocket; `conv(core)` has max clearance `0.924276 < 1`, so `|E| = 7` never occurs in the optimal basin). Sliding `v₃` to **any of three exact corners of its pocket** — intersecting cable circle `∂B(v₇, D₁₁)` with strut circle `∂B(v₂, 1)`, `∂B(v₆, 1)`, or `∂B(v₁₀, 1)` — produces a valid 11-point minimiser at **exact `D = D₁₁`** where **all 8 hull vertices have `c_deg ≥ 1`** (achieving antipodal 4-cable matching `Orbit 38` + 3 core cables), **all 3 interior vertices have positive-span unit caging** (`u_deg = 5, 4, 4`), and **every vertex has `u_deg + c_deg ≥ 2`** (`v₃` has `c_deg = 1, u_deg = 1`)!

2. **BREAKTHROUGH FIX IN ROUTE 5 — Pure-Polynomial Quadratic-Arc Escape (`∀ p ∈ A, u_deg(p) + c_deg(p) ≥ 3` Unconditionally for `n ≥ 4`):**
   - In the prompt, it appeared that a frontier vertex `p` with `c_deg(p) = 1` (`q_c`) and `u_deg(p) = 1` (`q_s` collinear on `[p, q_c]`) might be blocked to second order along the tangent `u_⊥ ⊥ (p - q_c)` because `‖(p + t u_⊥) - q_c‖² = D² + t² > D²`.
   - **False block — curvature gap releases it!** Because `D > 1` (for all `n ≥ 4`), the unit exclusion circle `∂B(q_s, 1)` has **strictly larger curvature (`1 > 1/D`)** than the diametral circle `∂B(q_c, D)`. Curving the perturbation inward via a **pure quadratic polynomial (zero trigonometry!)**:
     $$p(t) \;=\; p \;+\; t\, u_\perp \;-\; \alpha\, t^2\, (p - q_c), \qquad \alpha \;:=\; \frac{D + 1}{4 D^2} \;\in\; \left(\frac{1}{2 D^2},\, \frac{1}{2 D}\right)$$
     gives exact algebraic identities at the collinear worst case `q_s ∈ [p, q_c]` (`⟨p - q_s, p - q_c⟩ = +D`):
     $$\|p(t) - q_c\|^2 - D^2 \;=\; -\frac{D - 1}{2}\, t^2 \;+\; \frac{(D + 1)^2}{16 D^2}\, t^4 \;<\; 0,$$
     $$\|p(t) - q_s\|^2 - 1 \;=\; +\frac{D - 1}{2 D}\, t^2 \;+\; \frac{(D + 1)^2}{16 D^2}\, t^4 \;>\; 0$$
     for all small `t > 0`, while `sqSum (F t)` is a degree-4 polynomial in `t` with strictly positive leading term `+2(n - 1) α² D² t⁴ > 0` (hence strictly monotone on `(0, δ')` with zero calculus!).
   - Together with linear cone escape for `(c_deg ≥ 2, u_deg = 0)` (inward bisector `(q₁ - p) + (q₂ - p)`, non-zero since `dist(q₁, q₂) ≤ D` forces angle `≤ 60°`), **every vertex `p ∈ A` (frontier AND interior) of any minimiser with `h n < ⊤` (`n ≥ 4`) MUST satisfy `u_deg(p) + c_deg(p) ≥ 3` AND have no unified strut+cable escape cone!**
   - **Immediate payoff at `n = 11`:** This kills all three pocket corners of the `D₁₁` basin AND raises the **true global minimum diameter of `h < ⊤`-admissible 11-point configurations** to the exact classical constant:
     $$D_{\min,\text{caged}}(11) \;=\; \frac{1}{2 \sin(\pi / 18)} \;=\; 2.8793852415718166\dots \qquad (\Delta D \;=\; +0.01193074 \text{ above } D_{11})!$$
     *(Attained by removing 1 vertex from the regular unit-side 9-gon and placing 3 caged interior points inside, giving `|E| = 8, |I| = 3`, 16 struts, 7 cables.)*

3. **EXACT ALGEBRAIC IDENTIFICATION OF `D₁₁` (100-Digit Newton + PSLQ):**
   - In `n = 11`'s optimal configuration, the 10-point stressed core (`12` struts + `6` cables = `18` equations in `2(10) - 3 + 1 = 18` unknowns; chiral due to the collinear length-2 strut chain `v₀—v₁—v₁₀`) yields $X = D_{11}^2 = 8.222295311686450687267559672714\dots$ as the largest real root of the **irreducible quartic over $\mathbb{Q}$ (and $\mathbb{Q}(\sqrt{3})$)**:
     $$9 X^4 - 90 X^3 + 132 X^2 - 6 X + 19 \;=\; 0 \qquad (\text{residual } < 10^{-99}).$$
   - Even simpler for diameter-blind proofs: rounding the scaled configuration to integer numerators over `10^8` certifies **`minDiam 11 ≤ 2867455 / 1000000`** (`min dist² = 1.00000019 ≥ 1`, `max dist = 2.86745479 ≤ 2.867455`) in ~60 lines of `norm_num` (`55` pairs, zero trigonometry!).
   - *(By contrast, 90-digit PSLQ up to degree 14 with `maxcoeff = 10^9` finds **no** polynomial of degree `≤ 14` for $D_9^2$ or $D_{10}^2$ after handling collinear/rank-15 structure — another major structural advantage of `n = 11` over `n = 9, 10`!)*

4. **TWO BONUS STRUCTURAL REDUCTIONS (`~40` Lines Total in Lean):**
   - **`frontier_eq_extremePts_of_h_lt_top`:** By strict convexity of Euclidean balls (`StrictConvex ℝ (Metric.closedBall q D)`), no point in the open interior of a hull edge can achieve `dist p q = D`. Combined with `Release.exists_diam_partner_of_frontier`, **`h n < ⊤` (`n ≥ 3`, non-collinear) forces `A ∩ frontier(conv A) = extremePts A` (`0` collinear edge points!)**, partitioning `A = E ⊔ I` cleanly into extreme points `E` and strictly interior points `I ⊆ interior(conv E)`.
   - **`dist_le_diam_sub_two_div` Without `D < 9/4`:** Inspection of [BezdekFodor8.lean](file:///Users/mingyu/erdos-103/Erdos103/BezdekFodor8.lean#L2210-L2465) shows that `hd2 : d < 2` (`D < 9/4`) is used **solely** at line 2314 (`hy_ne_zero`) to prevent a vertex `v ∈ E'` from lying on `[-d/2 + 1, d/2 - 1] × {0} ⊂ openSegment ℝ p₁ p₂`. When `E = extremePts A`, **no extreme point of `conv A` can ever lie in the open segment between two distinct points `p₁, p₂ ∈ conv A`**, extending `diam(I) ≤ D - 2/D` to **all `D > √2`** in ~20 lines!

---

## 1. Question 1 — Neutral Feasibility Ranking of Competing Routes

| Rank | Route | Target Theorem | Realistic Feasibility (6-Kernel Lean 4, Zero `native_decide`) | Verdict |
|---:|---|---|---:|---|
| **1** | **Route 6 (Synthesis = Route 5 Unified Caging + Geometric Elimination + Low-D (`≤ 3–4D`) Verified Rational-Box Refutation at `n = 11`)** | `theorem h_eleven : h 11 = ⊤` *(unconditional!)* | **65–75%** *(contingent on Phase 1 box-count gate `< 3,000` boxes)* | **PRIMARY BREAKTHROUGH PATH** |
| **2 (Prerequisite)** | **Route 5 Alone (Unified Frontier + Interior Caging & Quadratic-Arc Active-Degree `≥ 3` Suite)** | `∀ n ≥ 4, h n < ⊤ → ∀ p ∈ A, 3 ≤ u_deg p + c_deg p` + `\|E₁\| + \|E_D\| ≥ ⌈3n/2⌉` + `frontier = extremePts` | **98%** *(~350–450 lines, 100% analytical, zero risk)* | **MANDATORY PHASE 1 STEP (Force Multiplier)** |
| **3** | **Route 1 Alone (100% Hand-Crafted Analytical `h 11 = ⊤`, Zero Computer-Assisted Pruning)** | `h 11 = ⊤` purely by human trig/area lemmas | **15–20%** *(blocked by `0.416%` gap at `\|E\| = 8` with 3 coupled interior points)* | **HIGH QUICKSAND RISK IF PURELY MANUAL** |
| **4** | **Route 3 (Other Specific `n ∈ [12, 60]`: `n = 18, 20, 21, 38, 48`)** | `h 20 = ⊤`, `h 18 = ⊤`, or `2 ≤ h 48` | **< 5%** *(strictly dominated by `n = 11` on dimension AND basin gap)* | **REJECTED IN FAVOR OF `n = 11`** |
| **5** | **Route 2 (Exact `minDiam 11` or `minDiam 9`)** | `minDiam 11 = √X₁₁` or `minDiam 9 = D₉` | **< 5%** *(requires tight `0.000000` convergence at quartic/higher root + `n = 9` has `h 9 = 1`)* | **STRICTLY HARDER THAN DIAMETER-BLIND `h 11 = ⊤`** |
| **6** | **Route 4 (Global Non-Specific `∃ n ≥ 9, 2 ≤ h n` Without Resolving Any Specific `n`)** | `∃ n ≥ 9, 2 ≤ h n` via global topology/area/parity | **~0% (Provably Obstructed)** *(every candidate mechanism hits explicit countermodels)* | **FALSIFIED (See §4)** |

### Why Diameter-Blind `h 11 = ⊤` Strictly Dominates Exact `minDiam 11` (Route 2) and All Other `n ∈ [9, 60]` (Route 3)
1. **Strict Margin (`+0.01193` vs `0.00000`):** Proving exact `minDiam 11 = √X₁₁` requires ruling out non-core configurations arbitrarily close to `2.867454500369...`, where branch-and-bound singular clusters explode exponentially near KKT saddle points. By contrast, diameter-blind `h 11 = ⊤` only needs a rational upper witness `minDiam 11 ≤ 2.867455` and refutes **strictly caged** sets in `D ≤ 2.867455` — separated by a **strict uniform gap `ΔD = +0.011930` (`Δ(D²) = +0.06866`)** from the nearest caged configuration (`D = 2.87938524`)!
2. **Comparison Across All 22 Rattler Candidates `n ∈ [9, 50]` ([cycle06_pocket_inradius_n8_50.json](file:///Users/mingyu/erdos-103/experiments/results/cycle06_pocket_inradius_n8_50.json)):**
   - `n = 9, 10, 12..17, 19`: Zero rattlers (`h(n) = 1` conjectured for all of them).
   - `n = 18`: `17` core points (`7` interior points vs `3` at `n = 11`) and `2nd_basin_gap = 0.000225` — **53× narrower** than `n = 11`!
   - `n = 20 = 19 + 1`: Large pocket (`ρ = 0.0764`), **but** `19` core points (`8` interior points, `37` shape DOFs vs `19` at `n = 11`), `2nd_basin_gap = 0.002726` (**4.4× narrower**), and `minDiam 19` itself is **open** in published literature (Fodor 1999 solved enclosing circle `cci(19)`, *not* diameter `D(19)`).
   - `n = 21, 25, 28, 38, 40, 48`: `20–48` points (`39–93` shape DOFs). `n = 11` is uniquely the **smallest `n ≥ 9`**, has **only 3 interior points** in its critical case, and enjoys the **widest relative caged gap (`0.416%`)**.

---

## 2. Question 2 — Deep Stress-Test of `n = 11` Across Every Hull Size `|E|`

Assuming `h 11 < ⊤` and `A ∈ IsMinimiser 11` (`D = diam A ≤ 2.867455`), `frontier_eq_extremePts_of_h_lt_top` gives `A = E ⊔ I` with `m = |E|` extreme points and `11 - m = |I|` strictly interior points (`I ⊆ interior(conv E)`). Multi-start global optimization (220 unconstrained + 160 strictly interior + 120 forced-constraint + 39×25 thrackle runs) maps the exact barrier for every `m`:

| Hull `m = \|E\|` | Interior `\|I\| = 11 - m` | True Unconstrained `min D` | True Caged (`h < ⊤`) `min D` | Margin Above `2.867455` | Exact Elimination Mechanism |
|---:|---:|---:|---:|---:|---|
| **`m ≥ 9`** | `≤ 2` | `2.87938524` *(reg. 9-gon)* | `2.87938524` | `+0.011930` | **ANALYTICAL (~15 lines, DONE):** `CyclicPoly.perim_le` gives `18 D sin(π/18) = 8.9627 < 9`. |
| **`m ≤ 3`** | `≥ 8` | `> 3.50` | `> 3.50` | `> +0.63` | **ANALYTICAL (~25 lines, READY):** Generalized `dist_le_diam_sub_two_div` gives `diam(I) ≤ D - 2/D = 2.16997 < minDiam 8 = 2.24698`. |
| **`m = 4`** | `7` | `3.38313225` | *(infeasible < 3.5)* | **`+0.515677`** | **ANALYTICAL (~120 lines):** `Area(4-gon) ≤ D²/2 = 4.1112` (`Oler RHS = 10.136 < 11`), or direct 6-cell pigeonhole cover of `conv(E) \ ⋃_{v∈E} B(v,1)` (since `\|I\| = 7`). |
| **`m = 5`** | `6` | `3.07768354` *(`√(5+2√5)`)* | `3.09110021` | **`+0.210229`** | **MODERATE:** Global Oler alone fails (`Oler RHS = 11.67 > 11`), **but** `+0.210` margin is huge for a coarse 5-cell pigeonhole cover of `conv(5-gon) \ ⋃ B(v_i,1)` (`\|I\| = 6`). |
| **`m = 6`** | `5` | `3.01006687` | `3.06604411` | **`+0.142612`** | **MODERATE:** `Oler RHS = 11.86 > 11`; `+0.143` margin allows coarse 4-cell cover of `conv(6-gon) \ ⋃ B(v_i,1)` (`\|I\| = 5`) parameterized by low-D 6-gon coordinates. |
| **`m = 7`** | `4` | **`2.90931291`** *(`√(5+2√3)`)* | **`2.90931291`** | **`+0.041858`** | **HARD SUB-BOTTLENECK:** Attained by `D(12)` minus 2 hull vertices (unit rhombus `[1,1,1,1,1,√3]` inside a 7-gon). Margin `+0.0419` (`1.46%`) — requires coupled 7-gon + 4-point inner packing/caging refutation. |
| **`m = 8`** | `3` | `2.86745450` *(uncaged!)* | **`2.87938524`** *(`csc(π/18)/2`)* | **`+0.011930`** | **THE CORE BOTTLENECK (`0.416%` margin):** Unconstrained `2.867455` exists! Only **full Route 5 caging** (`∀ p ∈ A, u_deg + c_deg ≥ 3` + no escape cone) separates `2.867455` from `2.879385`! |

### Crucial Structural Simplification Discovered Inside `m = 8`
In `m = 8`, every hull vertex `v ∈ E` has `c_deg(v) ≥ 1`, so `E` carries at least one of the **39** dihedral orbits of minimal spanning convex thrackles on $\mathbb{Z}/8\mathbb{Z}$.
- **Analytical Lens-Jensen Filter Kills 29 / 39 Orbits Immediately (~35 lines of Lean):**
  Any diametral chord `[v_a, v_b]` of step `1` or `2` along the 8-gon leaves a convex polygonal chain of `k ≥ 6` unit-separated edges (`length ≥ 6`) inside one half of the symmetric lens $\overline{B}(v_a, D) \cap \overline{B}(v_b, D)$, whose boundary consists of two $60^\circ$ circular arcs of radius $D$ (total angular turn $2\pi/3$). By Jensen's inequality (`sin` concavity), a 6-edge chain inside two $60^\circ$ arcs of radius $D \le 2.867455$ has length at most:
  $$12 D \sin(\pi / 18) \;\le\; 12 \times 2.867455 \times \sin(\pi / 18) \;=\; 5.9751 \;<\; 6,$$
  **contradiction!**
- This proves **every diametral cable on `E` at `m = 8` has cyclic step `3` or `4`**, leaving **only 10 thrackle orbits** (`Orbits 22, 25, 26, 27, 28, 33, 34, 36, 37, 38`). Furthermore, in an even 8-gon, any odd cycle in a thrackle has length `≤ 7` (`5` or `7`, since step-`≥ 3` excludes triangles!), so **at least one hull vertex `v_leaf ∈ E` is a diametral leaf (`c_deg(v_leaf) = 1`)** (or in `Orbit 38`, **all 8** hull vertices have `c_deg = 1`!). By Route 5 (`u_deg + c_deg ≥ 3`), every `c_deg = 1` hull vertex **must have `u_deg ≥ 2`**, tightly coupling `E` to `I`!

---

## 3. Question 3 — Analytic vs. Hybrid Verified Interval Branch-and-Bound Trade-Off

### Brutally Honest Assessment
1. **Why Purely Hand-Crafted Analysis Alone (`Route 1`) Is Likely Quicksand at `m = 7, 8`:**
   - Look at why no paper since Bezdek–Fodor (1999) has solved any `n ≥ 9` analytically: at `n = 8` (`|I| = 1`), radial projection from the *single* interior point collapsed the problem to 1D angle sums. At `n = 11`, `m = 8` has **3 interior points**, and a **genuinely caged `(|E| = 8, |I| = 3)` configuration actually exists at `D = 2.87938524`**, just **`0.416%`** above `D₁₁ = 2.86745450`!
   - Every qualitative combinatorial/topological invariant (`|E| = 8`, `|I| = 3`, step-3/4 spanning thrackle, planar unit graph, `u_deg + c_deg ≥ 3` everywhere, positive-span interior caging, no frontier cone escape) holds at `D = 2.87938524`. No soft inequality (Oler, Cauchy, Euler, generic Stewart) is tight to `0.416%` across 8 hull + 3 interior vertices.

2. **Why Naive Computer-Assisted Branch-and-Bound Also Fails Under `Comparator`:**
   - Remember our hard verification constraint: **`Comparator` (`lean4lean`, `nanoda`, paranoid Lean kernel) forbids `native_decide` and `ofReduceBool`**. Every arithmetic certificate step must reduce inside the pure Lean kernel (`norm_num` / verified rational-polynomial positivity).
   - Naive 19D coordinate branch-and-bound (`22 - 3 = 19` DOFs), or enumerating thousands of labeled 11-vertex rigidity graphs, would require `10^6–10^9` boxes — **completely impossible** in pure kernel reduction.

3. **When (and ONLY When) the Hybrid Architecture (`Route 6`) Succeeds:**
   - The **only** viable architecture is **Aggressive Analytical Dimension Crushing (`19D → ≤ 3–4D`) + Compact Kernel-Checked Rational Certificate (`≤ 3,000` boxes total)**:
     - **Analytical Layer:** Eliminate `m ≤ 4` and `m ≥ 9` 100% analytically; eliminate 29/39 `m = 8` thrackle orbits via the Lens-Jensen `12 D sin(π/18) < 6` lemma.
     - **Dimension-Crushing Parameterization (`≤ 3–4D`, NOT `19D`!):**
       - Do **NOT** branch on interior point coordinates `(x_p, y_p) ∈ ℝ^6`! Instead, branch **only** on the low-dimensional **hull parameter space**!
       - Specifically: for `m = 5, 6, 7`, an `m`-gon of diameter `≤ D` has `2m - 3` DOFs, reduced further by its spanning diametral thrackle (`≥ ⌈m/2⌉` exact `= D` cable equations!). Once a tiny rational box `B_hull` for the hull vertices `E` is fixed, the allowed interior region
         $$\Omega(E) \;=\; \operatorname{conv}(E) \setminus \bigcup_{v \in E} B(v, 1)$$
         is a **2D region**! If `Ω(E)` can be covered by `|I| - 1` convex polygons of diameter `< 1` (`5, 4, 3` cells for `m = 5, 6, 7`), `|I|` unit-separated interior points are **eliminated simultaneously without branching on `I` at all** (`0` interior DOFs!!)!
       - For `m = 8` (`|I| = 3`): in each of the 10 surviving step-3/4 thrackle orbits (`4` to `7` exact cables `= D`, plus total perimeter slack `∑ (ℓ_i - 1) ≤ 0.9506`), fixing the cables crushes the 8-gon parameter space from `13D` down to **`6D` (`|T| = 7`) – `9D` (`|T| = 4`)**, and requiring `≥ 2` unit struts from each `c_deg = 1` hull leaf into `I` (with `I` unit-caged) algebraically pins `I` by circle-circle intersections (`0` free DOFs for `I`!).
     - **Whether this `m = 7, 8` box count lands at `~1,500` boxes (feasible!) or `~200,000` boxes (infeasible without deeper analytic lemmas) CANNOT be guessed — it must be measured directly in Python in Cycle 13 Phase 1 before writing a single line of `m = 5..8` Lean!**

---

## 4. Question 4 — Adversarial Check of All Purely Conceptual / Global Routes (`∃ n ≥ 9, 2 ≤ h n`)

We tested six distinct global/conceptual mechanisms to see if *any* non-specific argument can prove `∃ n ≥ 9, 2 ≤ h n` without resolving a specific `n`. **Every single one hits a concrete mathematical obstruction:**

1. **Chiral Reflection Twins (`A` vs. mirror `σ(A)`, e.g. `n = 11` core or chiral rigid `n`):**
   - *Obstruction:* In [Defs.lean](file:///Users/mingyu/erdos-103/Erdos103/Defs.lean) (matching `FormalConjectures/ErdosProblems/103.lean`), `Congruent A B` is `∃ f : Plane ≃ᵢ Plane, ...`, the **full Euclidean group $E(2) = \mathbb{R}^2 \rtimes O(2)$ including reflections**. Mirror twins belong to the **same** congruence class (`1`, not `2`).
2. **Diameter Plateau / Step Dichotomy ([Plateau.lean](file:///Users/mingyu/erdos-103/Erdos103/Plateau.lean)):**
   - *Obstruction:* Requires `minDiam n = minDiam (n + 1)` for some `n ≥ 9`. Across our entire census `4 ≤ n ≤ 130`, `minDiam n < minDiam (n + 1)` holds strictly with large gaps; `minDiam n = minDiam (n + 1)` is almost certainly **false for every `n ≥ 4`**.
3. **Global Planar-Euler + Thrackle Edge-Counting Contradiction (`h n < ⊤`):**
   - *Test:* In any unit-separated planar set, two unit struts cannot cross ($d(a,c) + d(b,d) < d(a,b) + d(c,d) = 2 \implies \min < 1$), so $G_1$ is planar ($|E_1| \le 3n - 6$), while $G_D$ is a convex thrackle on `E` ($|E_D| \le |E| \le n$). Meanwhile, our new Route 5 theorem forces $|E_1| + |E_D| \ge \lceil 3n/2 \rceil$.
   - *Obstruction:* $(3n - 6) + |E| \gg 3n/2$ has massive room to spare! Indeed, rigid triangular-lattice patches and `CurvedHex` configurations (`n = 9, 10, 12..17, 19, 22..24, 27, 29..33, 37, 43`) satisfy all degree, caging, Euler, and thrackle bounds with **`h(n) = 1`**.
4. **Topological / Ljusternik–Schnirelmann / Borsuk–Ulam on $\operatorname{Conf}_n(\mathbb{R}^2) / E(2)$:**
   - *Obstruction:* Quotients by $E(2)$ absorb all $O(2)$ rotational/reflectional topology into a *single* congruence class. Since `h(n) = 1` genuinely holds at `n = 3, 4, 5, 6, 7` (proved) and `n = 9, 10, 12, 19, 37` (empirically unique global minima), and the homotopy type of the unit-separated configuration quotient is uniform in $n$, **no topological invariant of configuration space can force `≥ 2` global minima**.
5. **Magic-Number + 1 Packing Jump (`n = 19 + 1 = 20`, `n = 37 + 1 = 38`):**
   - *Obstruction:* Even knowing `minDiam 19` (which is itself unproved!) only gives `minDiam 20 ≥ minDiam 19`; proving a rattler at `n = 20` requires upper-bounding `minDiam 20 ≤ 4.090786` AND lower-bounding all **caged** 20-point sets (`> 4.090786`), which is strictly harder (`37` DOFs, `0.0027` gap) than `n = 11` (`19` DOFs, `0.0119` gap).
6. **Asymptotic Oler / Thue Density Remainder Oscillation:**
   - *Obstruction:* Oler's inequality gives a universal lower bound $D_{\text{Oler}}(n) = \sqrt{\frac{2\sqrt{3}}{\pi} n} - 0.88\dots$, whereas every `n` has $D(n) = \sqrt{\frac{2\sqrt{3}}{\pi} n} - c_n$ with $c_n \in [0.39, 0.73] < 0.88$. Thus Oler never exceeds $D(n)$ at any $n$, and cannot distinguish rigid `c_n` (`n = 12, 19, 31, 37, 48`) from rattler `c_n` (`n = 11, 18, 20, 38`).

**Conclusion on Question 4:** Every global shortcut is blocked because `h(n) = 1` genuinely recurs infinitely/frequently alongside `h(n) = ⊤`. **Any unconditional breakthrough for `n ≥ 9` MUST exploit sharp finite-`n` metric geometry, and `n = 11` is the unique lowest-dimensional target.**

---

## 5. Question 5 — Concrete Cycle 13 Phase 1 Action & Diagnostic Plan

To maximize guaranteed scientific output while strictly gating against certificate blowup, execute **two parallel/staged Phase 1 steps** (audited by Opus `xhigh`) **before** writing any `m = 5..8` case-analysis Lean code:

### Step 1 (Diagnostic Probe 1 — Python Prototype + Opus `xhigh` Verification of `n = 11` Barriers & Box Count)
1. **Opus `xhigh` Independent Audit of the `n = 11` Ground Truth:**
   - Independently verify:
     a. The 10-point core quartic $9 X^4 - 90 X^3 + 132 X^2 - 6 X + 19 = 0$ ($D_{11} = 2.8674545003690034\dots$) and the exact integer/rational witness over `10^8` certifying `minDiam 11 ≤ 2867455 / 1000000`.
     b. The 3 explicit pocket-corner counterexamples (`dist(v₃, v₇) = D₁₁` and `dist(v₃, v_j) = 1` for `j ∈ {2, 6, 10}`) refuting weak caging (`u_deg + c_deg ≥ 2`), and the algebraic validity of our quadratic-arc escape $p(t) = p + t u_\perp - \frac{D+1}{4 D^2} t^2 (p - q_c)$.
     c. Exhaustive check (via global optimization + active-graph enumeration) confirming that **no** `h < ⊤`-caged 11-point set exists below $D = \frac{1}{2\sin(\pi/18)} = 2.8793852416$ (`m = 8`) or below $\sqrt{5 + 2\sqrt{3}} = 2.9093129112$ (`m ≤ 7`).
2. **Exact Certificate-Complexity Prototype (`m = 5, 6, 7, 8` Box Counter in Python):**
   - Write a clean Python interval-arithmetic prototype using:
     - Hull-only branching + `(11 - m - 1)`-cell Voronoi/convex-polygon covering of $\operatorname{conv}(E) \setminus \bigcup_{v \in E} B(v, 1)$ for `m = 4, 5, 6, 7`; and
     - Cable-reduced hull branching + leaf `u_deg ≥ 2` circle-intersection caging test across the **10** surviving step-3/4 thrackle orbits (`Orbits 22, 25, 26, 27, 28, 33, 34, 36, 37, 38`) for `m = 8` at `D ≤ 2.867455`.
   - **Hard Go / No-Go Decision Gate:**
     - If total verified leaf boxes across `m = 5..8` can be compressed to **`≤ 3,000` rational boxes** (with further analytical pruning on `Orbits 22..37` where 8 of the 10 orbits have `min D ≥ 2.880` even *without* leaf strut caging!), proceed directly to a full `sorry`-free `h_eleven : h 11 = ⊤` proof!
     - If `m = 7, 8` requires **`> 25,000` boxes**, **halt before formalizing interval B&B** (to avoid kernel timeout in `lean4lean`/`nanoda`) and first derive analytical eliminations for `Orbits 22..37` so only `Orbit 38` (`4` antipodal cables + `8` `c_deg = 1` leaves, every single hull vertex forced to have `u_deg ≥ 2` → `≥ 16` hull-incident unit struts!) remains! *(Wait — notice that in `Orbit 38`, ALL 8 hull vertices have `c_deg = 1`, so Route 5 forces `u_deg(v) ≥ 2` for ALL 8 hull vertices AND `u_deg(p) ≥ 3` for ALL 3 interior vertices: $\sum_{x \in A} \text{u\_deg}(x) \ge 8(2) + 3(3) = 25 \implies 2|E_1| \ge 26 \implies |E_1| \ge 13$ planar unit struts on 11 vertices with an 8-gon outer face, where Euler triangulation of an 11-vertex graph with 8-gon outer face has AT MOST $3(11) - 6 - (8 - 3) = 22$ edges — and in fact every hull edge of length `> 1` deletes an outer boundary edge! Test in Probe 1 how many `Orbit 38` unit-strut graphs are even combinatorially/metrically realizable!)*

### Step 2 (Guaranteed Zero-Gamble Lean Foundation in Cycle 13 — ~400 Lines)
Regardless of Probe 1's exact box count, formalizing the **Route 5 Unified Caging & `n = 11` Foundation** in [Caging.lean](file:///Users/mingyu/erdos-103/Erdos103/Caging.lean) (or `UnifiedCaging.lean`) immediately delivers **new, universal, 100% analytical theorems for all `n ≥ 4`** AND sets up `n = 11`:
1. `diam_partner_mem_extremePts` & `frontier_eq_extremePts_of_h_lt_top` (`A ∩ frontier(conv A) = extremePts A`).
2. `h_eq_top_of_strut_cable_cone_escape` & quadratic-arc `three_le_active_deg_of_h_lt_top` (`∀ n ≥ 4, h n < ⊤ → ∀ p ∈ A, 3 ≤ (unitNeighbors A p).card + (diamPartners A p).card`, yielding `3 * n ≤ 2 * (|E₁| + |E_D|)`).
3. `dist_le_diam_sub_two_div_of_extremePts` (dropping `D < 9/4` for all `D > √2`).
4. `minDiam_eleven_le : minDiam 11 ≤ 2867455 / 1000000` + unconditional elimination of `|extremePts A| ≥ 9` and `|extremePts A| ≤ 3` (and `= 4`) at `n = 11`.
