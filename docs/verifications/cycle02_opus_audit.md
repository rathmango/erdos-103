# Cycle 2 Independent Numerical & Data Audit — Erdős #103

- **Date:** 2026-11-30
- **Verifier:** Claude Opus 5.5 (High), Dispatch `ctx_ac2a3738ec94` (follow-up of `ctx_7f441a0c2075`, Run `run_a10bc22bedba`)
- **Input Audited:** [cycle02_refined_n9_20.json](../../experiments/results/cycle02_refined_n9_20.json)
- **Primary External Benchmark Fetched by Verifier:** `https://erich-friedman.github.io/packing/maxmin/`

---

## Verifier Audit Report (Verbatim)

Scripts (scratch dir `/Users/mingyu/.gemini/antigravity-cli/brain/4fbeb02f-81b0-491b-8c6d-7c55423b3487/scratch/`):
`c2_audit.py` (float64 + 50-digit mpmath + exact-rational audit, active sets, gaps, rigidity, stress LP, rattlers, symmetry, 45-digit Gauss–Newton), `c2_exact.py` (SymPy Fodor 1+6+12, exact n=12, exact symmetric stress, E(2) congruence, 110-digit PSLQ), `c2_search.py` (independent anti-local-minimum search).

### Overall verdict
- All 12 candidates are **exactly feasible** point sets: the float64 coordinates, read as exact binary rationals and rescaled exactly by 1/min d, give exact rational D² that matches the JSON to ≤ 4e-15 (relative), with no floating-point artifact.
- All active-set counts, ranks, unit-triangle counts and hull diametral-partner flags in the JSON are **reproduced exactly**.
- **CRITICAL CONTEXT (primary source fetched: https://erich-friedman.github.io/packing/maxmin/):** every candidate n=9..20 matches the best-known value already on Friedman's table (r² = 6.600+, 7.713+, 8.222+, 5+2√3, 9.930+, 10.994+, 12.038+, 12.889+, 14.090+, 14.725+, 8+4√3, 16.734+; Cantrell 2009 / Rechenberg 2006 / "Ryan Chi and d/dx, Sep 2026" for n=16). **None of these is a new record.** In particular, the n=16 value is below AlphaEvolve's 12.889266112 but equals the known post-AlphaEvolve value (≈12.8892299077, reported by CodeEvolve/Einstein-Arena-type sources and Friedman's n=16 entry). Audet et al. 2010 "2.584" for n=9 is superseded by Cantrell's 2009 value 2.5692 (= ours).

### 1. Per-n coordinate & distance audit (thresholds: strut d ≤ 1+1e-7, cable d ≥ D−1e-7)
| n | D (50-digit) | D² exact-rational | struts | cables | max active dev | gap_lo (next d − 1) | gap_hi (D − next d) | tri | hull | h_nol | rank / 2n−3 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| 9 | 2.5692369799514072841 | 6.600978659149828 | 11 | 5 | 9e-16 | 0.0912 | 0.1378 | 0 | 7 | [] | 15/15 |
| 10 | 2.7773107791812227154 | 7.71345516415621 | 13 | 5 | 9e-16 | 0.2478 | 0.0106 | 2 | 8 | [] | 17/17 |
| 11 | 2.8674545003690046613 | 8.222295311686459 | 12 | 6 | 9e-16 | 0.0210 | 0.0415 | 1 | 8 | [3] | 17/19 (rattler) |
| 12 | 2.9093129111764112857 | 8.464101615137766 | 21 | 6 | 1.6e-15 | 0.4142 | 0.1773 | 7 | 9 | [] | 21/21 |
| 13 | 3.1511959299245491055 | 9.930035788773043 | 19 | 6 | 1.1e-15 | 0.0687 | 0.1282 | 2 | 9 | [] | 23/23 |
| 14 | 3.3158283890565026552 | 10.994717905673042 | 19 | 7 | 1.1e-15 | 0.0274 | 0.1342 | 1 | 10 | [] | 25/25 |
| 15 | 3.469645266872205019 | 12.038438277928694 | 22 | 10 | 1.8e-15 | 0.0934 | 0.2882 | 2 | 10 | [] | 27/27 |
| 16 | 3.5901573653106102862 | 12.889229907694023 | 22 | 8 | 1.3e-15 | 0.0250 | 0.0402 | 1 | 11 | [] | 29/29 |
| 17 | 3.7537339683004389683 | 14.090518704772562 | 26 | 7 | 2.0e-15 | 0.0098 | 0.0267 | 5 | 10 | [] | 31/31 |
| 18 | 3.8373527452771257805 | 14.725276091685894 | 24 | 8 | 4.0e-15 | **0.000216** | 0.0261 | 3 | 11 | [] | 31/33 (rattler) |
| 19 | 3.8637033051562756308 | 14.928203230275528 | 36 | 6 | 1.3e-15 | 0.4142 | 0.1317 | 12 | 12 | [] | 35/35 |
| 20 | 4.0907854381428809405 | 16.734525500921844 | 28 | 8 | 1.8e-15 | 0.0222 | **0.00162** | 2 | 12 | [] | 35/37 (rattler) |

- No threshold ambiguity: every active deviation is ≤ 4e-15, and every non-active gap is ≥ 2.16e-4, more than $10^9$ times the 1e-7 threshold. Flags: n=18 has a **near-active pair** (d = 1.000216) and n=20 a near-cable (D − 0.00162).
- The rank gap is clean in every case: smallest nonzero singular value ≥ 0.148, every singular value counted as zero ≤ 7e-16.
- Symmetry ($E(2)$ self-maps, tol 1e-6): n=9, 13, 14 have a mirror (order 2); n=12 has $D_3$ (order 6); n=19 has $D_6$ (order 12); all others are trivial.

### 2. High-priority items
#### 2.1 n=16 vs AlphaEvolve
- Exact-rational check on the JSON floats: $D^2 = 12.889229907694023 < 12.889266112$ (exact `Fraction` comparison) ⇒ **TRUE with zero float artifact**.
- 45-digit Gauss–Newton on the active system (22 struts + 8 cables = 30 equations = 30 unknowns after gauge, square) converges quadratically (residual 1.2e-14 → 1.3e-29 → 4.3e-45). Root: $D^2 = 12.88922990769400631232343883434585530872$.
- Structure: no nontrivial symmetry; 1 unit triangle; rigid (rank 29 = 2n−3, strictly proper stress on all 30 members). PSLQ finds no integer polynomial of degree ≤ 12 with |coef| ≤ 1e7.
- **Not a record**: matches Friedman's Sep-2026 entry ("Ryan Chi and d/dx, Sep 2026", ≈12.8892299077).

#### 2.2 n=19 Fodor 1+6+12 (SymPy exact) — ALL PASS
- $R_{12} = 1/(2\sin(\pi/12)) = (\sqrt{6}+\sqrt{2})/2$ exactly. Inner–outer distance $d^2 = 1 + R_{12}^2 - 2R_{12}\cos 15^\circ = 1$ exactly.
- All 171 distances checked exactly: 36 have $d^2 = 1$, 6 have $d^2 = D^2 = 8 + 4\sqrt{3}$, remaining 129 satisfy $2 \le d^2 \le 13.928 < D^2$.
- Rigidity matrix rank $35 = 2\cdot 19 - 3$; self-stress space dimension 7. Strictly proper $D_6$-symmetric exact stress verified symbolically (all 42 weights > 0; NOTE the 12 outer edges split into 2 symmetry orbits). ⇒ **locally rigid (Roth–Whiteley). PASS.**
- JSON n=19 candidate congruent to exact Fodor (E(2) RMSD 9.9e-16).
- $n=37$: $R_{12}+1 = 2.93185165257814 > 1/(2\sin(\pi/18)) = 2.87938524157182$. **TRUE.** Note Friedman lists $n=37$ best $r^2 = \csc^2(\pi/18) = 33.1634$ ($r = 5.75877$, Jason Yang, Oct 2026).

#### 2.3 n=12 — EXACT realisation CONFIRMED: $D(12)^2 \le 5 + 2\sqrt{3}$
- Exact $D_3$ construction: unit equilateral triangle $A_k = (1/\sqrt{3}) u(90^\circ + 120^\circ k)$; radial extensions $B_k = (1/\sqrt{3}+1) u(90^\circ + 120^\circ k)$; caps $C_{k\pm}$ forming unit equilateral triangles on $A_k B_k$.
- All 66 distances checked exactly: 21 have $d^2 = 1$, 6 have $d^2 = 5 + 2\sqrt{3}$, remaining 39 satisfy $2 \le d^2 \le 7.464 < 5 + 2\sqrt{3}$.
- Rank $21 = 2n-3$; strictly proper stress on all 27 members ⇒ locally rigid. Matches Rechenberg 2006 per Friedman.

#### 2.4 n=9
- 50-digit $D = 2.5692369799514072841$, exact-rational $D^2 = 6.600978659149828$, **tri = 0 confirmed**, mirror symmetry (3 points on axis). Matches Cantrell 2009 per Friedman.

#### Bonus: 110-digit PSLQ algebraic identifications (numerical, not proofs)
- **n=11:** $D^2$ root of $9x^4 - 90x^3 + 132x^2 - 6x + 19$
- **n=15:** $D^2$ root of $x^5 - 15x^4 + 38x^3 - 29x^2 + 9x - 1$
- **n=12:** $x^2 - 10x + 13$; **n=19:** $x^2 - 16x + 16$

### 3. Rigidity, stress support, rattlers & independent search
- **Rigid candidates $n \in \{9, 10, 12, 13, 14, 15, 16, 17, 19\}$:** rank $= 2n-3$, strictly positive proper stress on **ALL** active members (no zero-stress active member!), first-order flex LP gain = 0 ⇒ locally rigid.
- **Rattler candidates $n \in \{11, 18, 20\}$:** single unstressed vertex with ZERO active members ($n=11$ $v=3$ on hull, $n=18$ $v=9$ interior, $n=20$ $v=17$ interior); remaining $(n-1)$-core has rank $2n-5$ with strictly positive proper stress on all members ⇒ locally rigid core + 2-DOF rattler!
  - Exact 50-digit clearance radii $\rho$: $n=11$: $0.0210067445687692$; $n=18$: $0.00901689076268115$; $n=20$: $0.0222500092273345$.
  - $\text{sqSum}(p_v) = (n-1)|p_v - c_v|^2 + \text{const}$ takes a continuum of values on the open disk of radius $\rho$ ⇒ continuum of pairwise incongruent configurations sharing exact $D$ (conditional on global optimality of $D$).
- **Independent anti-local-minimum check (5,000–8,000 random/structured SLSQP starts per $n$, 75,000 total starts):** **No start beat any candidate.** Best − candidate $\in [-5\times 10^{-14}, 0]$ for all $n$.

### 4. Discrepancies / flags
1. No new records (all 12 match Friedman's maxmin table).
2. Audet et al. 2010 "2.584" for n=9 is superseded by Cantrell 2009 (2.5692).
3. n=18 has a near-active strut (gap $2.16 \times 10^{-4}$) and n=20 a near-cable (gap $1.62 \times 10^{-3}$).
4. For n=19, exact stress splits the 12 outer edges into two $D_6$ orbits.
5. $h(n) = \infty$ for $n = 11, 18, 20$ is conditional on unproven global optimality of $D$.
6. Zero numerical discrepancies between JSON and independent 50-digit/exact-rational audit (all $\le 4 \times 10^{-15}$).
