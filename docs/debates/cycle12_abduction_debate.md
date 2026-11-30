# Cycle 12 Abduction Debate — Sharp Threshold (`n = 5, 6, 7`: `h = 1` + `h 8 = ⊤`) & `v1.2.0` / Palomar v2 Architecture

- **Date:** 2026-11-30
- **Debate Partner:** Gemini 4 Carbon High (`dispatch:ctx_0e7a61a0c901`, `task_1b90f3d9f777`)
- **Base Branch:** `research/cycle11` (`4c83874`, Opus `xhigh` PASS, 6/6 kernels) → branching `research/cycle12` (`main` stays frozen at `151464d` until `v1.2.0` merge approval)

---

## 1. Competing Cycle 12 Research Tracks Evaluated

| Track | Proposal | Abductive Stress-Test & Verdict |
| :--- | :--- | :--- |
| **12A (SELECTED)** | **Bateman–Erdős (1951) Exact Small-$n$ Classification (`n = 5, 6, 7`) & Sharp Threshold Theorem (`∀ n ≤ 7, h n = 1` + `h 8 = ⊤`, `IsLeast {n | 2 ≤ h n} 8`)** | **Clear Winner (10/10 leverage):** Completes 100% of all unconditionally proved exact values of $D(n)$ in published mathematics ($n \le 7$ Bateman–Erdős 1951; $n = 8$ Bezdek–Fodor 1999; $D(n)$ is open for every $n \ge 9$) and establishes that $n = 8$ is the exact minimal $n$ with $h(n) > 1$ (jumping directly $1 \to \infty$). Directly reuses `BezdekFodor8` infrastructure (`extremePts`, `CyclicPoly.perim_le`, `dist_sq_le_diam_sq_sub_one`, `dist_le_diam_sub_two_div`, `stewart_opposite_edges`, `edge_two_points_lb`). |
| **12B (Deferred)** | Formalize Oler–Bieberbach–Barbier ceiling $c_n \le \sqrt{3}/2 + O(n^{-1/2})$ | Heavy (~2,000–3,000 lines of planar simplicial complexes + Steiner symmetrization), proves zero new results about $h(n)$. Keep as informal classical remark. |
| **12C (Rejected)** | Unconditional `D(9)` or `D(11)` (`h 11 = ⊤`) | Exact $D(n)$ is **open** in published mathematics for every $n \ge 9$ (Fodor's $n = 12, 13, 19$ proofs are for enclosing circles `cci(n)`, not diameter $D(n)$). |
| **12D (Rejected)** | Formal `k = 6, 7` CurvedHex refutation in Lean | Explicitly tested $C_6$-symmetric 21-orbit (`n = 127`) and 28-orbit (`n = 169`) shortcuts: `min 2R = 11.4903 > 11.4737` and `13.4737 > 13.3815`, so symmetry-breaking is mandatory (requiring ~8,001 / 14,196 pair checks). Numerical refutations (`D(127)² ≤ 130.7855`, `D(169)² ≤ 175.8139`) are already documented (`C1`). |

---

## 2. Verified Zero-Trap Proof Blueprint for `Erdos103/BatemanErdos.lean`

1. **`n = 5` (`minDiam 5 = φ = (1 + √5)/2 = 1/(2 sin(π/10))`, `h 5 = 1`):**
   - 12-line Carathéodory lemma `diam_sq_ge_three_of_not_extreme`: $|E| < |A| \implies 3 \le \operatorname{diam}(A)^2$ (since $p \in \operatorname{conv}\{v_0, v_1, v_2\}$ forces one ray pair angle $\ge 2\pi/3 \implies d^2 \ge 3$). Since $\varphi^2 = (3 + \sqrt{5})/2 < 3$, any 5-set with $D \le \varphi$ has $|E| = 5$.
   - `CyclicPoly.perim_le` gives $5 \le \operatorname{Perim} \le 10 D \sin(\pi/10) = 5 D / \varphi \implies D \ge \varphi$. At $D = \varphi$, every side $= 1$ and every interior angle $\gamma_i \le 3\pi/5$ (from $\|v_{i+1} - v_{i-1}\|^2 \le \varphi^2$), forcing $\gamma_i = 3\pi/5$ for all $i$ and congruence via `orthoFrameIsometry` (`h 5 = 1`).
2. **`n = 6` (`minDiam 6 = 2 sin(2π/5) = √((5 + √5)/2) = √(2 + φ)`, `h 6 = 1`):**
   - `|E| = 6`: `CyclicPoly.perim_le` gives $D \ge 1/(2\sin(\pi/12)) \approx 1.9319 > 1.9021 = D_6$.
   - `|E| ≤ 4` ($\ge 2$ inner points): `dist_le_diam_sub_two_div` gives $1 \le d \le D_6 - 2/D_6 \approx 0.8507 < 1$ (contradiction in 3 lines!).
   - `|E| = 5` + 1 inner point $p_0$ *(Lead + Carbon High trap fix — 5-line pure-algebra kill)*:
     - By `dist_sq_le_diam_sq_sub_one`, every $r_i := \|v_i - p_0\| \in [1, \varphi]$.
     - **Strict $r_i < \varphi$:** If $r_k = \varphi$, then for all $j \neq k$, $\|v_k - v_j\|^2 \le 1 + \varphi^2 \implies \langle v_k - p_0, v_j - p_0\rangle \ge 0$. Since $p_0 \in \operatorname{conv} E$ and $\langle v_k - p_0, v_k - p_0\rangle = \varphi^2 > 0$, all vertices with positive convex weight lie on the perpendicular line through $p_0$, forcing two vertices at $180^\circ$ apart with distance $r_a + r_b \ge 2 > D_6$, contradiction!
     - **Strict $\Delta\phi_i > \pi/5$:** For $1 \le x \le y < \varphi$, convexity of $f(x, y) = x^2 + y^2 - 1 - \varphi x y$ gives $f(x, y) \le \max(f(1, y), f(y, y)) < 0$, so $\cos\Delta\phi_i < \varphi/2 = \cos(\pi/5) \implies \Delta\phi_i > \pi/5$ strictly!
     - **Every pairwise angle $\alpha(v_i, v_j) \le 4\pi/5$** (strict if $r_i > 1 \vee r_j > 1$, since $\cos\alpha \le 0 \implies 2 - 2\cos\alpha \le r_i^2 + r_j^2 - 2r_i r_j \cos\alpha \le D_6^2 = 2 + \varphi$).
     - **No $\theta_i = \Delta\phi_i + \Delta\phi_{i+1} \ge 6\pi/5$:** Otherwise $\Delta\phi_0 + \Delta\phi_1 + \Delta\phi_2 \le 4\pi/5$; the gap containing $-v_4$ has width $\ge 2(\pi - 4\pi/5) = 2\pi/5$, and the other two gaps are each $> \pi/5$, giving sum $> 4\pi/5$, contradiction!
     - Hence every $\theta_i \le 4\pi/5$ (strict if $D < D_6$), while $\sum_{i=0}^4 \theta_i = 4\pi$, proving both `minDiam 6 = D₆` and at $D = D_6$: $r_i = 1$ and $\theta_i = 4\pi/5 \implies \Delta\phi_i = 2\pi/5$ for all $i$ (`h 6 = 1`)!
3. **`n = 7` (`minDiam 7 = 2`, `h 7 = 1`):**
   - `|E| = 7`: `CyclicPoly.perim_le` gives $D \ge D_8 > 2$.
   - `|E| ≤ 3` ($\ge 4$ inner points): `dist_le_diam_sub_two_div` gives $d \le D - 2/D \le 1 < \sqrt{2} = \operatorname{minDiam} 4$.
   - `|E| = 5` ($\ge 2$ inner points): For $D < 2$, `dist_le_diam_sub_two_div` gives $1 \le d \le D - 2/D < 1$. For $D = 2$, `stewart_opposite_edges` gives $(1+a)(1+b) \le 3/2 \implies \ell_X + \ell_Y \ge 2 + \sqrt{3} > 3.73$, so $\operatorname{Perim} > 6.73 > 10 \cdot 2 \sin(\pi/10) \approx 6.1803$.
   - `|E| = 4` (3 inner points $p_1, p_2, p_3$): For $D < 2$, `dist_le_diam_sub_two_div` gives $1 \le d < 1$. For $D = 2$, `stewart_opposite_edges` on all 3 pairs gives $\ell_X + \ell_Y \ge 3.73$ and $a, b \le 1/2$: disjoint pairs ($\ge 7.46$), triangle ($\ge 5.595 + 1 = 6.595$), star with $\ge 2$ distinct opposite edges ($\ge 3.73 + 1.73 + 1 = 6.46$) all exceed $8 \cdot 2\sin(\pi/8) \approx 6.1229$, while a star with identical opposite edges forces $\ell(e_0) \ge 3\sqrt{3}/2 \approx 2.598 > 2$ via `edge_two_points_lb`!
   - `|E| = 6` + 1 inner point $p_0$: $r_0 := \max_i r_i \in [1, \sqrt{3}]$. If $r_0 > 1$, every $v_k$ ($k \ne 0$) satisfies $\cos\angle(v_k, v_0) \ge (r_0^2 - 3)/(2r_0)$, while adjacent rays satisfy $\cos\Delta\phi \le \max(r_0/2, 1 - 1/(2r_0^2))$. At least 3 of the 5 remaining rays lie on one side of line $p_0 v_0$, requiring $3g(r_0) \le \alpha_{\max}(r_0)$ — refuted on all $r_0 \in (1, \sqrt{3}]$ by the exact factorized polynomial $2 r_0 (\cos(3g) - \cos\alpha_{\max}) = (r_0^2 - 1)(r_0^2 - 3) < 0$ (checked for both branches of $\max$!). Hence $r_i = 1$ for all $i \implies \Delta\phi_i \ge \pi/3 \implies \Delta\phi_i = \pi/3$ (`h 7 = 1`).

---

## 3. `v1.2.0` / Palomar v2 Packaging Decision

1. **Bundle Track 12A into `v1.2.0`** (parallel preparation in Cycle 12; merge/tag only after Opus `xhigh` 6-kernel audit PASS + user approval).
2. **Official Single-File, Pure-`Mathlib` Curated `Challenge.lean` (~22–25 Flagship Theorems):**
   - Strictly includes all 4 v1.0 theorems + exact small-$n$ sharp threshold (`n = 4..8`, `h_eq_one_of_le_seven`, `h_eight`, `least_n_two_le_h`, `least_n_h_eq_top`) + asymptotic lattice/defect/caging headlines + discrete polytype/continuum headlines (`n = 55, 61, 91`, `CurvedHex` `k ≥ 8` refutation), all stated purely over the frozen `Defs.lean` vocabulary (+ `unitNeighbors` and `sqSum`) with ZERO `CurvedHex` internal construction bloat, avoiding Lean's per-module auxiliary-proof deduplication issue while staying crystal-clear for Palomar v2 human and 6-kernel review.
