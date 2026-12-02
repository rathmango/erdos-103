# Cycle 1 Independent Numerical & Data Audit — Erdős #103

- **Date:** 2026-11-30
- **Verifier:** Claude Opus 5.5 (High), Dispatch `[redacted-id]` (follow-up of `[redacted-id]`, Run `[redacted-id]`)
- **Coordinator Note on Flag #4 (Primary Verification):** The coordinator directly queried the official Palomar Registry JSON API (`https://data.palomar-registry.org/entries/PALOMAR-2026-10-16-000010-v1.json`) and fetched `Challenge.lean` and `Erdos99Proof/Core01.lean` at pinned commit `d2bab08b0fbd5537310ec2e859107bbc042dd64d` from `Naveen18888/Erdos-99-Partial`. This directly confirmed (a) `numOptimalClasses` uses `Set.encard`, matching Opus's proviso in Section 3, and (b) `minDiam_sq_le` proves `minDiam n ^ 2 ≤ 4 * aStar * n / π = 2 * √3 * n / π` for all `n ≥ 1` via lattice-translation averaging.

---

## Verifier Audit Report (Verbatim)

Scripts (read-only, run via `cd experiments && uv run python ...`):
- `<local-audit-dir>/c1_exact.py` (SymPy exact checks, n=8 family, bounds table, D vs 2R)
- `<local-audit-dir>/c1_rigidity_search.py` (first-order/stress rigidity LP, 3000-start SLSQP global search per n=4..8, p8 grid scan)

### 1. Small n (exact)
All pairwise squared distances checked exactly (SymPy, 60-digit zero tests on algebraic numbers).

| n | config | distinct distances | D(n) claim | min=1 exact | max=D exact | Verdict |
|---|---|---|---|---|---|---|
| 2 | segment | 1 | 1 | yes | yes | PASS, h=1 trivially |
| 3 | unit equilateral | 1 | 1 | yes | yes | PASS, h=1 (all distances must equal 1) |
| 4 | unit square | 1, sqrt2 | sqrt2 | yes | yes | PASS; h(4)=1 PROVED (below) |
| 5 | regular pentagon side 1 | 1, phi | (1+sqrt5)/2 = 2cos(pi/5) (identity verified) | yes | yes | PASS; h(5)=1 PROVED (below) |
| 6 | O + pentagon on unit circle | 1, 1.1755705046, 1.9021130326 | 2sin(2pi/5)=sqrt((5+sqrt5)/2) (identity verified; minpoly x^4-5x^2+5, same minpoly as side 2sin(pi/5)) | yes | yes | PASS (value); uniqueness numerically supported only |
| 7 | O + unit hexagon | 1, sqrt3, 2 | 2 | yes | yes | PASS (value); uniqueness = Bateman–Erdős 1951 (snippet-level) + numerics |
| 8 | regular heptagon side 1 + interior point | — | 1/(2sin(pi/14)) | yes | yes | PASS (conditional on Bezdek–Fodor) |

**Proof h(4)=h(5)=1 (independent, elementary):**
- Non-convex position => some point $p$ lies in the closed triangle $abc$ of three others => one of the angles $apb, bpc, cpa$ is $\ge 120^\circ$ => opposite $\text{side}^2 \ge a^2+b^2+ab \ge 3$ => $\text{diam} \ge \sqrt{3} = 1.732 > \phi > \sqrt{2}$. So minimisers for $n=4,5$ are in convex position.
- Convex $k$-gon: some interior angle $\ge (k-2)180/k$; the diagonal across it has $\text{length}^2 = a^2+b^2-2ab\cos\theta \ge 2-2\cos\theta$ ($\cos<0$, sides $\ge 1$) giving $\sqrt{2}$ ($k=4$) / $\phi$ ($k=5$). Equality forces every angle $= (k-2)180/k$ and every side $= 1$ => square / regular pentagon.
- This argument fails for $n=6$ ($\sqrt{3} < 1.902$), so $n=6$ uniqueness is NOT proved here.

**Local rigidity (first-order tensegrity analysis; struts = active dist-1 pairs, cables = active diameter pairs):**

| n | struts | cables | rigidity-matrix rank | 2n-3 | strictly proper stress (all w>0) | nontrivial flex |
|---|---|---|---|---|---|---|
| 4 | 4 | 2 | 5 | 5 | yes | none |
| 5 | 5 | 5 | 7 | 7 | yes | none |
| 6 | 5 | 5 | 9 | 9 | yes | none |
| 7 | 12 | 3 | 11 | 11 | yes | none |
| 8 (r=0) | 7 | 7 | 11 | 13 | yes | 2-dim = free motion of p8 only |

A strictly positive equilibrium stress forces every sign-feasible first-order motion to keep all active constraints at first-order equality; full rank then gives first-order rigidity => local rigidity (Roth–Whiteley). So $n=4..7$ optimal configurations are locally rigid: the $n=6$ pentagon/center CANNOT flex (also: on the unit circle, gaps $g_i \ge 60^\circ$, $g_i+g_{i+1} \le 144^\circ$, sum over 5 = $720 = 5 \cdot 144$ forces all $g_i = 72^\circ$).

**Global multistart (3000 random SLSQP starts, scale-invariant ratio max/min):**

| n | best found | claimed D | #hits within 1e-7 | #below claimed | distinct classes (sorted-distance invariant, tol 1e-5) |
|---|---|---|---|---|---|
| 4 | 1.414213562373 | 1.414213562373 | 2218 | 0 | 1 |
| 5 | 1.618033988750 | same | 1335 | 0 | 1 |
| 6 | 1.902113032590 | same | 682 | 0 | 1 |
| 7 | 2.000000000000 | same | 2572 | 0 | 1 |
| 8 | 2.246979603717 | same | 2779 | 0 | 2211 (continuum), sqSum in [74.367220, 74.574833] |

No other 6- or 7-point minimiser found (evidence, not proof). Regular unit hexagon (diam 2) is not optimal for $n=6$ ($2 > 1.9021$). Every $n=8$ optimum found has unordered sqSum inside the predicted family range $[56R_7^2, 56R_7^2+7(a-\sqrt{3}/2)^2] = [74.367179, 74.574833]$ — consistent with all optima being heptagon + rattler.

**n=8 details (all PASS):**
- $R_7 = 1/(2\sin(\pi/7)) = 1.1523824354812433 > 1$ (minpoly $7x^6-14x^4+7x^2-1$); $R_7-1 = 0.1523824354812433$.
- Heptagon chords: $1, 1.8019377358, 2.2469796037$. Longest diagonal $2R_7\sin(3\pi/7) = 1/(2\sin(\pi/14))$ exactly; $D_8 = 2.2469796037174671$, minpoly $x^3-2x^2-x+1$.
- For $|p_8|=r \le R_7-1$: $\text{dist}(p_8, v_i) \in [R_7-r, R_7+r] \subset [1, 2R_7-1 = 1.3047648710]$; $1.3048 < D_8$, so diameter unchanged and min distance $\ge 1$.
- sqSum: unordered $\sum_{i<j}|p_i-p_j|^2 = n\sum|p_i|^2 - |\sum p_i|^2 = 8(7R_7^2+r^2) - r^2 = 56R_7^2 + 7r^2$ (SymPy coefficient = 7 to 60 digits). Ordered sum $= 112R_7^2 + 14r^2 = 148.7343510918 + 14r^2$. Strictly increasing in $r \ge 0$ => continuum of pairwise incongruent minimisers => $h(8) = \top$ (uncountable), CONDITIONAL on $D(8) = 1/(2\sin(\pi/14))$.
- Exact full feasible region for $p_8 = \{x : |x-v_i| \ge 1\} \cap \{|x-v_i| \le D_8\}$: a curvilinear heptagon bounded by 7 arcs of unit circles centred at the vertices; inradius $R_7-1 = 0.1523824355$, corner radius $a-\sqrt{3}/2 = 0.1722352945$ ($a = R_7\cos(\pi/7) = 1.0382606983$); area $= 0.0792247551577549$ (vs disk($R_7-1$) area $0.0729490589$). Diameter constraint inactive there (max dist $\le 1.3246 < D_8$). Grid scan of $[-3,3]^2$ (step 0.002) found no feasible point outside this region.

### 2. Bounds
- Upper bound $D(n)^2 \le (2\sqrt{3}/\pi)n$ for all $n \ge 1$: PASS (lattice-translation averaging; constant $\sqrt{2\sqrt{3}/\pi} = 1.0500751358086640$).
- Lower bound: $n \le (2/\sqrt{3})A + P/2 + 1$ (Oler 1961), $A \le \pi D^2/4$ (Bieberbach), $P \le \pi D$ (Rosenthal–Szász 1916) => $D_{\text{Oler}}(n) = \frac{\sqrt{8\sqrt{3}(n-1) + 3\pi}}{2\sqrt{\pi}} - \frac{\sqrt{3}}{2} = \sqrt{\frac{2\sqrt{3}}{\pi}n} - \frac{\sqrt{3}}{2} - 0.16792 n^{-1/2} + O(n^{-1})$: PASS.

| n | D_Oler(n) | D(n) exact / best known | sqrt(2sqrt3 n/pi) UB |
|---|---|---|---|
| 2 | 0.49509832 | 1.0000000000 | 1.48503050 |
| 3 | 0.85307773 | 1.0000000000 | 1.81878349 |
| 4 | 1.14841580 | 1.4142135624 | 2.10015027 |
| 5 | 1.40567686 | 1.6180339887 | 2.34803939 |
| 6 | 1.63663098 | 1.9021130326 | 2.57214827 |
| 7 | 1.84800237 | 2.0000000000 | 2.77823767 |
| 8 | 2.04406128 | 2.2469796037 | 2.97006100 |
| 9 | 2.22772028 | <= 2.584... (Audet et al. 2010) | 3.15022541 |
| 10 | 2.40107118 | — | 3.32062914 |
| 11 | 2.56567649 | — | 3.48270523 |
| 12 | 2.72273980 | — | 3.63756697 |
| 13 | 2.87321162 | — | 3.78609975 |
| 14 | 3.01785813 | — | 3.92902139 |
| 15 | 3.15730768 | — | 4.06692351 |
| 16 | 3.29208316 | <= sqrt(12.889266112) = 3.590162407 (AlphaEvolve 2025) | 4.20030054 |

- $D(n)$ vs $2R(n)$: equal for $n=2, 4, 7$; strictly $D(n) < 2R(n)$ for $n=3, 5, 6, 8$.

### 3. Lean Definition Equivalence
- `Erdos103.h n` in `Erdos103/Defs.lean` equals `Set.encard` of congruence classes of minimisers for every `n : ℕ` (including `n = 0, 1`, finite, countably infinite, and uncountably infinite cases).

### 4. Discrepancies / Flags
1. Lattice averaging upper bound is NOT Blichfeldt (attribution corrected).
2. $P \le \pi D$ is Rosenthal–Szász 1916 (Barbier is only constant-width equality).
3. Audet $D(9) \le 2.584306$: only `2.584` confirmed from snippets; exact 6-digit value requires primary paper check or direct optimization.
4. `PALOMAR-2026-10-16-000010` verified by coordinator directly on GitHub `Naveen18888/Erdos-99-Partial`.
5. $h(6)=1$ and $h(7)=1$ global uniqueness not yet independently proved (local rigidity + multistart + literature only).
6. No numerical discrepancy found in any claimed value.
