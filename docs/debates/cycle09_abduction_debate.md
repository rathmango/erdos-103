# Cycle 9 Abduction Debate — Unified Physics of `n = 51..62`, Infinite Norm-`(3a²+1)` `A₂`-Disk Theorem, Trap Alert on Multi-Rotation `DefectBridge`, and Cycle 9 Plan

- **Date:** 2026-11-30
- **Branch:** `research/cycle9` (branched from Cycle 8 verified commit `68d3a18`; `main` remains frozen at Palomar-verified SHA `151464d8b74e12284ff6d11a2a4de154be4bcd6c`)
- **Abduction Debate Partner:** `Gemini 4 Carbon (High)` (`dispatchId=ctx_d9bdebe12acd`)
- **Lead Researcher:** Coordinator (`run_a10bc22bedba`)

---

## 1. Unified Abductive Explanation of the Four Cycle 8 Phenomena & `n = 91` Prediction

All four audited observations across `n = 51..62` emerge from a **three-regime competition** in $c_n = \sqrt{\frac{2\sqrt{3}}{\pi} n} - D(n)$:

1. **Glassy Gardner-Like Baseline (`H12`):** Disordered Maxwell-isostatic packings provide a baseline $c_n \approx 0.49\text{--}0.51$ trapping $\sim 4.8\%$ bulk free points (`10/12 = 83.3%` in `51..62`, `24/29 = 82.8%` free-point / `21/29 = 72.4%` strict-rattler in `34..62`). Rare `rat = 0` amorphous packings (`n = 43, 56`) exhibit $10^{-6}$-scale near-degenerate splittings (`5.36e-6` at `56`) without exact algebraic ties.
2. **Eisenstein Split-Prime `A₂`-Disk Spikes (`n = 31` at $R^2=7$, `n = 55` at $R^2=13$):** Whenever $m = p \equiv 1 \pmod 3$ puts 12 points on the outer circle $\|x\|^2 = m$, the theta-shell spike pushes $c_{55} = 0.5765$ well above the $0.50$ baseline. At $m = 3a^2 + 1$ ($a = 1, 2, \dots$), $m - 1 = 3a^2 = \|(a, a)_{A_2}\|^2$ places 6 collinear degree-2 hull midpoints directly on the convex hull edges.
3. **Cyclotomic $6k$-Gon Polytype Explosion (`1, 1, 1, 3` for $k = 1..4$) & Falsifiable Prediction at `k = 5` (`n = 91`):**
   - Along $n_k = 1 + 3k(k+1)$, $c_{n_k}(6k\text{-gon})$ decays linearly: $0.778 \to 0.714 \to 0.629 \to 0.540 \to \mathbf{0.4502}$ at $k = 5$ (`n = 91`, $D = \csc(\pi/30) \approx 9.5668$).
   - **Falsifiable Prediction:** At $k = 5$ (`n = 91`), $c_{91}(30\text{-gon}) = 0.4502$ falls **below** the $\sim 0.49$ glassy baseline and nearby $A_2$ disks ($c_{85} = 0.5161$ at $R^2 = 21$), so a curved 28/29-gon or disordered packing should **beat $\csc(\pi/30)$ right at $k = 5$** (long before $k \approx 10$), while *within* fixed $D = \csc(\pi/30)$ the wider radial ring-decoupling slack predicts **$> 3$** cyclotomic polytypes!

---

## 2. Track Stress-Testing & Decisions

- **Rejected Trap (`Track 9B-i` — Unions of $M$ Rotated `A₂` Lattices / Rank $\ge 4$ Cyclotomic Modules):**
  - Rank $\ge 4$ cyclotomic modules have dense planar projections and infinite Dirichlet unit groups, breaking finite norm-shell counting.
  - Set unions $\bigcup_{j=1}^M f_j(A_2)$ have overlapping Voronoi cells (circumradius $1/\sqrt{3} > 1/2$), losing the $\frac{\pi}{2\sqrt{3}}$ packing constant without formalizing all of Oler (1961) (~2,000 lines).
- **Deferred (`Track 9D` — Unconditional `h 8 = ⊤` via Bezdek–Fodor 1999):**
  - Still costs ~1,500–2,000 lines of classical casework for a known 1999 theorem; defer to Cycle 10+.
- **Selected Cycle 9 Plan:**
  1. **`Erdos103/DiskRelease.lean` (Infinite Norm-`(3a²+1)` `A₂`-Disk Release Theorem + `n = 55` Corollary + `Caging.lean` Degree-Sum Corollary):**
     - For every $a \ge 1$, let $X_a = \{x \in A_2 : \|x\|^2 \le 3a^2 + 1\}$, $n_a = |X_a| \ge (a+1)^2 \to \infty$.
     - Prove exact diameter $2\sqrt{3a^2 + 1}$ via $\pm(a+1, a-1)_{A_2}$, and closed half-plane escape at $p_a = (a, a)_{A_2}$ via the 4-line parity identity $4(x^2 + xy + y^2) = 3(x+y)^2 + (x-y)^2$, invoking `Caging.h_eq_top_of_closed_halfplane_escape` to get `minDiam n_a ≤ 2√(3a²+1)` and `minDiam n_a = 2√(3a²+1) → h n_a = ⊤` for all $a \ge 1$!
     - Instantiate `a = 2` (`n₂ = 55`, $D = 2\sqrt{13}$) explicitly via kernel `decide`.
     - Add the interior-vertex unit-degree sum corollary to `Caging.lean`.
  2. **`Erdos103/Triplet61.lean` (Exact $\mathbb{Q}(\sqrt{2}, \sqrt{3})$ `n = 61` Cyclotomic Rigid Triplet):**
     - Represent all 3 polytypes `#0, #1, #2` exactly as `{-1, 0, +1}^8` tables over $e_j = (\cos\frac{(2j+1)\pi}{24}, \sin\frac{(2j+1)\pi}{24})$.
     - Certify all pairwise distances $\ge 1$ and $\le D_{61} = \csc(\pi/24)$ (`D_{61}^2 = 16 + 10√2 + 8√3 + 6√6`) via exact $\mathbb{Z}^4$ arithmetic over $(1, \sqrt{2}, \sqrt{3}, \sqrt{6})$ + kernel `decide`.
     - Prove $\mathbb{Q}$-linear independence of $(1, \sqrt{2}, \sqrt{3}, \sqrt{6})$, formal homometric identity `sqSum #0 = sqSum #2`, and pairwise `¬ Congruent` via `sqSum_congr` (`#1` vs `{#0, #2}`) and `pairCount_congr` at $d^2 = 3 + \sqrt{3}$ (`#0` has 0 ordered pairs vs `#2` has 24!).
     - Conclude unconditionally `minDiam 61 ≤ 1 / Real.sin (Real.pi / 24)` and conditionally `minDiam 61 = 1 / Real.sin (Real.pi / 24) → 3 ≤ h 61`.
  3. **Crucial Experiment at `n = 91` ($k = 5$ Crossover & Polytype Explosion Test) + `n = 51..62` 1,000-Trial Lock-In:**
     - Construct the $k = 5$ (`n = 91`, 30-gon) cyclotomic configurations, enumerate equal-$D$ polytypes at $D = \csc(\pi/30)$, and run curved 28/29-gon + $A_2$-seeded optimization to test whether `n = 91` breaks the $6k$-gon optimality law right at $k = 5$.
     - Run a deeper `n ± 1` cross-seeded hardening sweep on `n = 51..62` (especially verifying `n = 51..62` post-E2 stability).
  4. **Independent Verification Audit by Claude Code Opus `xhigh` (`ctx_63474c58166d`).**
