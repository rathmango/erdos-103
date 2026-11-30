# Cycle 11 Abduction Debate — Oler–Blaschke Asymptotics of `c_n` & `2R_enc - D`, Stress-Test of Tracks 11A–11D, and Unconditional `Erdos103.h 8 = ⊤` Blueprint

- **Date:** 2026-11-30
- **Debate Partner:** Gemini 4 Carbon (High) (`dispatch:ctx_218eafec2e53`, `task_27faeb6b4114`)
- **Mode:** Strictly Neutral Abductive Inference & Pre-Formalization Stress-Test (`PALOMAR-2026-11-30-000030` v1 published; branch `research/cycle11` from `cc56471`)

---

## 1. Exact Oler–Blaschke Asymptotic Envelope & `n = 127` (`TOP #0 → r1 → r2 → r3`) Anatomy

1. **Classical Informal Ceiling on $c_n = \sqrt{\frac{2\sqrt{3}}{\pi} n} - D(n)$ (`limsup c_n = +∞` Refuted; Informal — Not Yet Formalized in Lean 4):**
   Combining Oler's inequality (1961) $n \le \frac{2}{\sqrt{3}}\operatorname{Area}(K) + \frac{1}{2}\operatorname{Perim}(K) + 1$, Bieberbach's isodiametric inequality $\operatorname{Area}(K) \le \frac{\pi}{4} D^2$, and Barbier/Cauchy $\operatorname{Perim}(K) \le \pi D$ with our formally proved `Bridge.pi_div_four_mul_minDiam_sq_le` yields the informal classical envelope for all $n \ge 1$:
   $$0 \;\le\; c_n \;\le\; \frac{\sqrt{3}}{2} + O(n^{-1/2}) \;\approx\; 0.866025$$
   *(where the lower bound $0 \le c_n$ is formally proved in `Bridge.lean`, while the upper bound $c_n \le \sqrt{3}/2 + O(n^{-1/2})$ is an informal classical derivation).*
2. **Exact Hull/Oler Anatomy of Opus's `r3` Record at `n = 127` ($D^2 = 130.78550$, $c_{127} = 0.39760$):**
   - $\operatorname{Area}(\operatorname{conv} A) = 101.761$ vs. $\frac{\pi}{4}D^2 = 102.719$ (deficit $0.958$), $\operatorname{Perim}(\operatorname{conv} A) = 35.886$ vs. $\pi D = 35.928$ ($99.88\%$ of Barbier!).
   - Healing internal grain boundaries into a single rigid $A_2$ crystal (`0.5°` alignment `61.2% → 73.8%`, `over = 10 → 30`, cables `23 → 15`) expels topological mismatch into a thin semi-coherent outer dislocation skirt (`7/9` free points lie in $r/(D/2) \in [0.81, 1.03]$).
3. **Exact Blaschke–Fourier Perturbation Scaling:**
   For $h(\theta) = \frac{D}{2} + \varepsilon \cos(3\theta)$, $\operatorname{Perim} = \pi D$ identically, while area loss is $4\pi\varepsilon^2 = \Theta(\varepsilon^2)$ (independent of $D$), translating to $\Delta D_{\text{loss}} = \frac{4\varepsilon^2}{D} = \Theta(\varepsilon^2/D)$. Thus $2R_{\text{enc}} - D(n) = 2\varepsilon = O(1)$ (generically positive in $[0.05, 0.35]$ so $D(n) < D_{\text{cci}}(n)$ persists asymptotically).
4. **Competing $c_n$ Hypotheses:** Rigid shifted $A_2$ cuts alone give only $c_n = \Omega(n^{-1/4}) \to 0$ (Kendall/Hardy–Landau $L^2$ variance), whereas elastic dislocation-skirt relaxation (`H11-II`) predicts $\liminf c_n = c_\infty > 0$ (around $[0.35, 0.48]$).

---

## 2. Critical Attribution Catch & Track Stress-Test (`11A`, `11B`, `11C`, `11D`)

- **CRITICAL ATTRIBUTION CATCH:** The 1999 *J. Combin. Theory Ser. A* (85:105–111) paper *"Minimal diameter of certain sets in the plane"* is by **András Bezdek** and **Ferenc Fodor** — NOT Károly Bezdek (András's brother). Must fix the outreach draft to `kbezdek@ucalgary.ca` immediately before sending (or direct it to Ferenc Fodor / András Bezdek / fix the attribution accurately)!
- **Track 11A (SELECTED PRIMARY FLAGSHIP — Unconditional `minDiam 8 = 1/(2 sin(π/14))` & `Erdos103.h 8 = ⊤` in `Erdos103/BezdekFodor8.lean`):**
  - `SmallN.lean` ALREADY proves `minDiam_eight_le` and `h_eight_eq_top_of_minDiam_eq`. Proving the single lower bound `1 / (2 sin(π/14)) ≤ minDiam 8` immediately yields the repository's **first unconditional `h(n) = ⊤` theorem**!
  - Architecture: Define extreme subset `E := {p ∈ A | p ∉ convexHull ℝ (A.erase p)}` (`conv A = conv E`).
    1. `E.card = 8`: cyclic perimeter $\ge 8 > \pi D_8 \approx 7.059$ via Cauchy projection integral.
    2. `E.card = 7`: cyclic perimeter $\ge 7$, killed by **Reinhardt's $m$-gon bound** $\operatorname{Perim}(P) \le 2m D \sin(\frac{\pi}{2m})$ proved in ~250 lines via $2m$-arc difference-body support integration + strict concavity (Jensen) of `Real.sin` on $[0, \pi]$.
    3. `E.card ≤ 6` ($\ge 2$ non-extreme points $p_1, p_2 \in \operatorname{conv}(A \setminus \{p_1, p_2\})$; true min $D \approx 2.5731$, margin $+0.326$): eliminate via Bezdek–Fodor (1999)'s exact convex-hull sector/distance argument.
- **Track 11B-ii (SELECTED SURGICAL BONUS — 60-Line `8 ≤ k` Formal Refutation in `Erdos103/CurvedHex.lean`):**
  - Rational-center $A_2$ disks beat $\csc^2(\pi/(6k))$ at $k = 8$ (`n = 217`) and $k = 9$ (`n = 271`), upgrading `10 ≤ k` to **`8 ≤ k`** in ~60 lines (no $O(n^2)$ checks). Debate prototype centers were $(-1/2, -11/30)$ ($4R^2 = 232.457$) and $(-8/15, -1/3)$ ($4R^2 = 293.507$); the cleaner finalized Lean witnesses in `CurvedHex.lean` §8 are `rowsK8` (center $(1/4, 1/4)$, $d = 4$, $M = 931$, bound $4M/d^2 = 232.75$, exact max $d^2 = 229 < 233.778 = \csc^2(\pi/48)$) and `rowsK9` (center $(1/4, 1/3)$, $d = 12$, $M = 10609 = 103^2$, bound $4M/d^2 = 294.694$, exact max $d^2 = 292 < 295.786 = \csc^2(\pi/54)$). Skip `k = 6, 7` in Lean (no pure $A_2$ subset exists; both are numerically refuted — `k = 6` certified $D(127)^2 \le 130.7855$, `k = 7` audited $D(169)^2 \le 175.8139 < 179.0643$).
- **Deferred (`11B-i`, `11C`, `11D`):** Skip Kendall $O(n^{-1/4})$ variance (doesn't touch `h(n)`); skip `n = 5..7` (`h = 1`); hold `v1.2.0` merge to `main` until Cycle 11 lands unconditional `h 8 = ⊤` + `8 ≤ k` refutation and passes 6-kernel Comparator + Opus `xhigh` audit.

---

## 3. Decided Cycle 11 Plan (`research/cycle11`)

1. **Immediate Outreach Fix:** Fix András vs. Károly Bezdek attribution in `docs/OUTREACH_DRAFTS.md` and alert the user immediately before sending any email.
2. **Surgical Bonus (`Erdos103/CurvedHex.lean`):** Upgrade `minDiam_curvedHex_lt_of_ten_le` to **`minDiam_curvedHex_lt_of_eight_le` (`∀ k ≥ 8`)** via the two rational-center $A_2$ disk cuts (`k = 8, 9`).
3. **Flagship Formalization (`Erdos103/BezdekFodor8.lean`):** Prove unconditional **`minDiam_eight : minDiam 8 = 1 / (2 * Real.sin (Real.pi / 14))`** and **`h_eight : Erdos103.h 8 = ⊤`** (`sorry`-free, zero `native_decide`), combining:
   - `Reinhardt` $2m$-arc support-integral + Jensen perimeter bound (`Perim ≤ 2m D sin(π/(2m))`) for `|E| = 7, 8`,
   - Exact `|E| ≤ 6` ($\ge 2$ interior points in `conv`) elimination verified numerically first!
4. **Independent Verification (Opus `xhigh`):** Full build, axiom scan, 6-kernel official v1.0 + extended v1.2 comparator (now including unconditional `minDiam_eight` and `h_eight`!).


---

## Tactical Proof-Design Debate (`ctx_d10f6ec8cf3d`, `task_d214b1533d3f`) — `Erdos103/BezdekFodor8.lean`

### Observations Audited & Traps Eliminated
1. **Zero-Integral `2m`-Arc Reinhardt Proof (`Perim(E) ≤ 2m D sin(π/(2m))`):** Verified 100% sound across asymmetric and parallel-edge polygons (duplicates $\beta_r = \beta_{r+1}$ handled automatically since $t(\beta_r) - t(\beta_{r+1}) = 0$). Five Lean 4 guards adopted: exact $\Delta\phi_i = \pi$ collinearity guard, direct $\alpha_m := \alpha_0 + 2\pi$ wraparound, `2m + 1` grid endpoints, cyclic shift at $\beta_{r_\pi} = \alpha_0 + \pi$ to reuse $S_+$ telescoping for $-S_-$, and 8-line monotonicity of $2m\sin(\pi/(2m))$.
2. **Traps Falsified:**
   - Unconditional `Perim ≥ 7` via Oler + isoperimetric fails (`9.003 > 8` at $P = 7$).
   - 6-piece spatial/Borsuk cover of the $120^\circ$ wedge fails (6-disk covering radius `0.5206 > 0.500`; 6-Voronoi cell diameter `1.065 > 1.000`).
   - Do not use `frontier(convexHull)`; work purely with `extremePts A`.

### Final Converged Pure-Algebraic Architecture (Zero Integrals, Zero Topology, Zero Triangulations)
- **`m = 8, 7`:** Killed immediately by zero-integral Reinhardt (`m ≤ Perim(E) ≤ 2m D sin(π/(2m))`).
- **`m ≤ 4` (`≥ 4` inner points in `A \ E`):** Killed in ~45 lines via `dist_sq_le_diam_sq_sub_one` (`‖v - p‖² ≤ D² - 1`) + exact trapezoid inner-hull shrinking `dist_le_diam_sub_two_div` (`dist p₁ p₂ ≤ D - 2/D < 49/36 < √2 = SmallN.minDiam_four`).
- **`m = 6` (`2` inner points) & `m = 5` (`3` inner points):** Killed via finite algebraic `ray_exit_edge` (`Finset.min'` over `det(e_i, w) < 0` + `det(e_{i-1}, e_i) > 0`, zero topology) + exact **Stewart Opposite-Edge Identity**:
  $$1 + 2(1 + \tilde{d}_X)(1 + \tilde{d}_Y) \le D^2 < 5.049 \quad\Longrightarrow\quad \ell(e_X) + \ell(e_Y) > 2.986$$
  and **Two-Point-on-Edge Lemma** (`L ≥ √(1 - d₁²) + √(1 - d₂²) + √(1 - max(d₁, d₂)²)`):
  - `m = 6`: `Perim(E) ≥ 4 + 2.986 = 6.986 > 6.979 > 12 D_8 sin(π/12)`.
  - `m = 5`: 3 pairs on 5 edges split into Disjoint Pairs (`≥ 6.972 > 6.944`), Triangle (`≥ 6.985 > 6.944`), or Star (`T = 0.73`: every branch `≥ 6.950 > 6.944 > 10 D_8 sin(π/10)`).
- **Headline Theorems:** Unconditional `minDiam_eight : minDiam 8 = 1 / (2 * Real.sin (Real.pi / 14))` and `h_eight : Erdos103.h 8 = ⊤` via `SmallN.minDiam_eight_le` and `SmallN.h_eight_eq_top_of_minDiam_eq`.
