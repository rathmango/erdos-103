# Audit 006: Independent L3 verification of Cycle 30 Option 1 (`n = 11` diagnostic kill-test, Spec 005 v1 & v2)

- **as_of:** 2026-12-06T15:50Z
- **Repository state:** `research/cycle30` at `6de5686` (the v2 seal commit).
- **Role:** independent `L3` Verifier for the Gate 1A / Gate 1B-v2 outcome of Spec 005.
- **Subject artifacts:**

  | Artifact | State | SHA-256 |
  |---|---|---|
  | `experiments/cycle30_h2_killtest.py` | untracked, 60,854 B | `0b8f0d5eb953e18d…` |
  | `experiments/results/cycle30_h2_killtest.json` | untracked | `865766f95f0b5c26…` |
  | `papers_local/huang_2026/zenodo_v1/ppl083_results.json` | gitignored input | `d4a1cf9ad9c1ffdc…` (matches spec) |
  | `Erdos103/Eleven.lean` | read-only, sealed | `f226bc82…` |

- **Regime:**
  - Read-only on every repository file except this report.
  - All execution ran in disposable copies outside the repository. The author script was copied with only its `OUT_JSON` line redirected.
  - Helper scripts are Tier-3 gitignored scratch and are not cited as evidence. Their hashes are in §9.
- **Not touched:** `experiments/results/cycle19_witnesses_and_coords.json.gz`. No unrestricted `git status` was run; every git command was path-limited.
- **Independence disclosure (`I2.b`, `I2.c`):**
  - The verifier took no part in the Cycle 30 `I3` debate or spec design.
  - The task brief, however, named a suspected failure: root 23909, a rattler-anchored placement, and an unresolved box at `d = 238`. Confirmation of that specific item (§5.2, "Budgets") is therefore **anchored**.
  - The geometry of the pocket and arc, the 7-root family, the descents and the lower bound in §5 were derived from scratch.
- **Toolchain:** CPython 3.13.15, sympy 1.14.0, mpmath 1.3.0, numpy 2.5.5, scipy 1.18.1 (HiGHS).
- **Tags:**
  - `[V]` means checked first-hand in this audit, at the as_of above, within the stated scope.
  - `[L]` means a claim by the lead or the author, not re-checked or not reproducible.
  - `[E]` means an estimate.
  - `[U]` means unknown.

---

## 0. Verdict summary

| Area | Result |
|---|---|
| **Seals and firewall** | **`[V]`.** Both seals pass `assay verify` (v1: 2/2 files; v2: 3/3 files) and are anchored in `3c19749` and `6de5686`. The script never references `N_CONFIRM` or the cycle-19 witness file, and `evaluated_confirm_sizes == []`. Zero `N_CONFIRM` exposure. |
| **Gate 1A (zero-import)** | **PASS `[V]`** on every sub-claim (§2). The auditor's clean-room code imports nothing from the kill-test script. It uses a Krawczyk box, its own lex Gröbner elimination with factor exclusion, its own 192 + 160 + 240 LPs with rigorous interval residuals, and a rigorous rattler disk. All author radii are ≤ the auditor's rigorous radii. |
| **Grid B / Grid A counts** | **`[V]`.** Clean-room enumeration reproduces both grids. Grid B: 28 cells / 54 incompatible pairs / 303,160 cliques / 151,580 with ≥ 5 upper / 75,790 canonical. Grid A: 42 / 130 / 20,487,434 / 10,243,717 / 5,126,956. The **ordered** Grid B root list is byte-identical to the author's (SHA-256 `fb41485f…`). |
| **Pipeline replay** | **`[V]` byte-for-byte on every count.** Full v2 replay took 2 min 10 s. The only differences are timings and three float-noise `spectral_gap` fields. |
| **Engine soundness (code audit)** | **No soundness defect found `[V]`.** This covers `narrow_axis`/`propagate_exact`, `farkas_prunable_exact` (signs, early returns, 0.25 scaling, exact integer check), `matches_rigidity_core` (margin argument closes; no 16Σw term needed), `solve_root_budgeted` and the Knuth walk. Across 41 deterministic descents through boxes containing a feasible configuration: 0 false exclusions. |
| **Engine completeness** | **FAILS `[V]`: a structural non-termination.** This is the central finding (§5). The rattler's pocket is bounded by an arc of vertex 4's **diameter circle** (angle 0.10675 rad). Every rattler position on that arc is an optimal configuration with a **rattler-anchored** diameter pair (p₁₁, v₄). In that frame the core rotates continuously about v₄. The engine's rigidity templates are all core-anchored, so these boxes can never close. **7 canonical Grid B roots** are affected: 23791, 23817, 23840, **23909**, 24347, 29776 and 34045. In all 41/41 sampled placements the matcher never fires, and the descents end in **unresolved `w ≤ 1` boxes at depth 253–298**. Root 23909 aborts on a unit box at `d = 238` under `B_cap = 5,000`. Lower bound: **≥ ≈ 3.3 × 10⁶ unresolved unit boxes `[E]`**. |
| **n = 9 calibration** | **The estimate (25,912.3) is reproduced `[V]`, but the target is wrong.** The engine's exact full n = 9 tree has **27,126** leaves, not the disclosed 27,005 (§4.1). The error against 27,126 is −4.47%, so the gate still passes. However, the **hard stratum is under-estimated by 57.8%** (887 vs 2,101) even with 1,000 walks per root. |
| **n = 11 Knuth on S_hard** | **5.7135e5, CI95 [3.33e5, 9.97e5], reproduced `[V]` as arithmetic.** It is **not valid as a certificate-size estimate.** The tree being estimated does not terminate on 7 roots. The estimate also exceeds the exact `B_cap = 5,000` lower bound for S_hard by only 14% while 37 roots remain open (§4.2). |
| **Spec compliance** | **Four defects.** (i) The pre-registered 1B-v2.4 "`n = 11` (figure)" audit was **silently skipped** by a key-nesting bug. (ii) The spec's premise about that figure is wrong: its rattler has 3 unit contacts and **no** diameter contact (§6). (iii) The v1 hull-filter diagnostics were dropped without disclosure (`I4.e`). (iv) The JSON's `n_unknown` counts depth-capped walks, not unknown roots (`I6.c`). |
| **Gate 1B-v2 verdict** | **`PASS_EXTERNAL_ONLY_KILL_LEAN` is NOT upheld as stated.** **KILL_LEAN is `[V]`** (deterministic: `EXACT_LB = 229,596 > 10⁵`). **The external route is `[U]`**: this engine cannot produce a finite certificate. No leaf count, finite or above 10⁷, is established for a corrected engine. |

---

## 1. Seals, timeline and firewall `[V]`

**Seals.**

- `assay verify research/seals/005-cycle30-h2-killtest.seal.json` → **VERIFIED: 2 checked, 0 failed**.
  - It covers the v1 spec (12,204 B, `3e51f0e4…`) and `Erdos103/Eleven.lean` (179,975 B, `f226bc82…`).
  - Anchor `3c19749`, 2026-12-06T14:55:25Z.
- `assay verify research/seals/005-cycle30-h2-killtest-v2.seal.json` → **VERIFIED: 3 checked, 0 failed**.
  - It covers the v2 spec (6,794 B, `529e12cc…`), the v1 spec and `Eleven.lean`.
  - Anchor `6de5686`, 2026-12-06T15:09:28Z.

**Timeline (path-limited git plus file mtimes).**

- The script was last modified at 15:12:21Z and the results JSON was written at 15:14:01Z. Both are **after** the v2 seal commit. Execution followed the seal.
- The script and results are **untracked and unsealed**. The engine code is therefore not pre-registered: its final form post-dates the seal by about 3 min. This is acceptable for an empirical kill-test but should be committed or vaulted before any decision cites it (`I7.a`, `I7.c`).

**Firewall (`I5.c`).**

- `grep -i "confirm|cycle19|N_CONFIRM|witnesses"` on the script matches only line 1538: `"evaluated_confirm_sizes": []`.
- The JSON field is `[]`.
- Only `n ∈ {9, 10, 11, 12}` (`N_DEV`) are evaluated.
- **Zero `N_CONFIRM` exposure `[V]`.**

**Re-spec discipline (`I4.b`).**

- v2 is a post-result re-spec. It is disclosed in the v2 header, which states that v1 Gate 1B calibration FAILED (−36%).
- Thresholds are unchanged (10⁵ / 10⁷) and calibration tightened from ±20% to ±10%, so nothing was loosened (`I4.d` OK).
- The v1 verdict ("calibration failed, Gate 1B unknown") stands.
- **However, the v1 Gate 1B execution is not preserved.** The script offers only `--phase 1a|v2`, and the v1 numbers (17,365.1; −36%) exist only as hard-coded strings. These are **`[L]`, not reproducible**.

---

## 2. Gate 1A — zero-import clean-room verification `[V]`

The auditor's script reads only `ppl083_results.json`, using the `forms`, `equations` and `edges` of the packings for n = 10, 11 and 12. Coordinates are Eisenstein (u, v) ↦ (u + v/2, v√3/2).

### 2.1 Algebra of z₁₁* and L₁₁

| Claim | Author (JSON) | Auditor | Tag |
|---|---|---|---|
| Exact solution of the 5×5 system (4 parameters + z) | Newton, 280 dps, residual 6.6e-280 | **Krawczyk** box of radius 1e-60: K(X) ⊂ int X with width ratio 1.5e-39, so there is a unique exact solution | `[V]` |
| P₁₁(z) = 9z⁴ − 90z³ + 132z² − 6z + 19 annihilates z₁₁* | sympy Gröbner; factor chosen by `abs(val) < 1e-80` at a point | Own lex Gröbner. The univariate generator has **degree 8** and equals (z−1)(z−7)(z²−4z+19)·P₁₁. On the Krawczyk z-interval, interval evaluation excludes 0 for the three other factors and contains 0 for P₁₁, so **P₁₁(z₁₁*) = 0 rigorously**. Note that P₁₁ alone is *not* in the ideal; the author's point-test factor selection is correct, but this exclusion step was missing from its rigor. | `[V]` |
| P₁₁ irreducible over ℚ | sympy `is_irreducible` | sympy agrees. Independently, P₁₁ mod p has no roots and no monic quadratic factor for p ∈ {5, 7, 13, 17, 29}, and the leading coefficient 9 ≢ 0. Hence P₁₁ is irreducible over ℚ. | `[V]` |
| Unique root in the C029 box | Sturm count 1 | P₁₁ has 2 real roots. Exactly **1** has √z ∈ [2.867454500369003359, 2.867454500369003360] (sympy `count_roots`), and it lies inside the Krawczyk z-interval. | `[V]` |
| z₁₁*, √z₁₁* | 8.22229531168645068726755967271433487039071787…; 2.86745450036900335944849276482… | Same digits, from a rational bisection bracket of width 1e-70: z = 8.22229531168645068726755967271433487039071787…, √z = **2.86745450036900335944849276483…** | `[V]` |
| L₁₁ = ⌊2⁵⁰/z₁₁*⌋ | 136,932,555,224,861 | Both bracket endpoints give **136,932,555,224,861**, with L·z_hi < 2⁵⁰ < (L+1)·z_lo exactly | `[V]` |

### 2.2 Geometry of B₁₀* and the rattler

| Claim | Author | Auditor | Tag |
|---|---|---|---|
| 12 unit + 6 diameter core edges, exact | 260-dps residual 5.6e-262 | All **18** edge polynomials reduce to **0 modulo the Gröbner basis** (exact). Vertex 2 is the only zero-degree vertex. | `[V]` |
| 27 inactive core pairs strictly inside (1, z) | min gaps 0.17057 / 0.77934 | 27 pairs. Rigorous interval lower bounds on the gaps: **0.170567907** (unit side) and **0.779341679** (diameter side). | `[V]` |
| Rattler open disk at p₁₁ᶜᵉʳᵗ = (451103/10⁶, 950717/10⁶) | ε_cert = 0.0523101874 | Interval clearances: **0.0523101875** (unit) and **0.0523102032** (diameter), so ε ≥ 0.052310187 ≥ 10⁻³ (52× margin). The tight constraints at the centre are unit(0), unit(10) and **diam(4)** (see §5). | `[V]` |
| D(11) = √z* ⇒ h(11) = ∞ | — | Every rattler position in the open disk gives a configuration with the same min-distance and diameter. Distinct positions are congruent only via the finite symmetry group of B₁₀*. **The implication is `[V]`.** The antecedent D(11) = √z* (global optimality) remains **`[U]`**; Huang claims no n ≥ 10 optimality (C029). | `[V]` (implication) / `[U]` (premise) |

### 2.3 Lemma 3.1 radii

**Method.** Each frame (a, b) uses the core diameter pair as anchors (0,0) and (1,0). The rows are the 2×8 free coordinates and the columns are the 17 non-anchor edges. Gradients are taken at the true algebraic point, as interval matrices. For every ±e_k (32 LPs per frame), HiGHS computes the weights `min Σw` with `A w = ±e_k`. These are rationalized to 1e-12, and E = ‖±e_k − A w‖₁ is evaluated in **interval arithmetic** on the Krawczyk coordinates. The rigorous radius is R_k = (1 − E_hi)/(8Σw).

| Frame | Author R_grid (U = 2²⁵) | Auditor rigorous ⌊R·U⌋ | max Σw | rank / rows | Self-stress min/max |
|---|---|---|---|---|---|
| (0,4) | 58,086 | 58,144 | 72.14 | 16/16 | 0.114734 |
| (0,7) | 61,482 | 61,544 | 68.15 | 16/16 | 0.114734 |
| (1,4) | 56,019 | 56,075 | 74.80 | 16/16 | 0.114734 |
| (1,5) | 57,745 | 57,803 | 72.56 | 16/16 | 0.114734 |
| (1,6) | **55,355** | **55,411** | 75.69 | 16/16 | 0.114734 |
| (3,5) | 55,646 | 55,702 | 75.30 | 16/16 | 0.114734 |

- In every frame the author radius is ≤ the auditor radius; the ratio is ≈ 0.999, matching the author's built-in factor.
- min R = 0.0016514 rigorous, against the author's 0.0016497. Both are ≥ 10⁻⁴ (16.5× margin).
- In each frame d_f = 0 and the positive self-stress is unique.
- The LP certificates themselves imply first-order rigidity in each frame.

**n = 10 (5 frames, 32 LPs each).** Author vs auditor radii:

| Frame | Author | Auditor |
|---|---|---|
| (0,2) | 80,979 | 81,061 |
| (1,6) | 85,560 | 85,646 |
| (1,8) | 63,937 | 64,001 |
| (3,4) | 102,088 | 102,190 |
| (4,9) | 84,335 | 84,419 |

- min R = 0.0019074 rigorous, against the author's 0.0019055.
- d_f = 0 in all frames; self-stress min/max = 0.049222.
- **`[V]`**

**n = 12 (6 frames, 40 LPs each).**

- All frames give 321,933 (author) vs **322,256** (auditor); min R = 0.0096040 against 0.0095944.
- Rank 20/20 in each frame (rows 20, columns 26), d_f = 0.
- **`[V]`**

**Gate 1A conclusion.** **PASS `[V]`** (as_of 2026-12-06T15:50Z). Scope: the algebraic and numeric facts of B₁₀* ∪ {rattler}, plus the local-rigidity radii for n = 10, 11 and 12. The remaining rigor gap in the author code was non-interval E at 80 dps. It is closed by the auditor's interval recomputation.

---

## 3. Gate 1B-v2 — grids, replay and engine code audit

### 3.1 Grid soundness and zero-loss symmetry `[V]` (exact Fractions)

- **Box bounds.** Grid B's y-range [−7/8, 7/8] covers |y| ≤ √3/2, because 49/64 > 3/4. Every free point lies within distance 1 of both anchors.
- **Distinct cells.** diag² = 1/16 + 49/1024 = **113/1024** = 0.11035 < L/U² = 0.121617… < 1/z₁₁* = 0.121620…, all exact. So two free points can never share a cell, and the 9 cells are distinct.
- **y-reflection rule (≥ 5 of 9 upper).** Rows are split at y = 0 (iy ≥ 4 is upper), so no cell straddles the axis. Since 9 is odd, either ≥ 5 points have y ≥ 0 (put points with y = 0 in upper cells), or ≥ 5 have y < 0 and reflection fixes it. The valid-cell set is closed under iy ↦ 7 − iy. **Zero-loss.**
- **x-mirror rule.** The mirror ix ↦ 3 − ix swaps the anchors and preserves the upper count. The valid-cell set is closed under it. Keeping S iff S ≤_lex sorted(mirror(S)) keeps exactly one representative per orbit, or S itself when S is mirror-fixed. **Zero-loss.**
- **Grid A.** Grid A ([−1, 1], dy = 1/5, diag² = 2/25 < L/U²) is likewise sound.

### 3.2 Clean-room enumeration `[V]` (auditor Fractions + own C k-clique counter)

| Grid | Valid cells | Incompatible pairs | 9-cliques | ≥ 5 upper | Canonical roots | Author |
|---|---|---|---|---|---|---|
| B (4×8, dx = 1/4, dy = 7/32) | 28 | 54 | 303,160 | 151,580 | **75,790** | identical |
| A (5×10, dx = dy = 1/5) | 42 | 130 | 20,487,434 | 10,243,717 | **5,126,956** | identical |

- The ordered Grid B list (lexicographic, which equals the author's DFS order) has SHA-256 `fb41485f4d7e7a4c…`. This is identical for the auditor's list and the author's `roots_list`.
- Root **23909** = pool positions (2, 3, 7, 9, 11, 16, 18, 20, 25), i.e. cells (ix, iy) = (0,2), (0,5), (1,1), (1,3), (1,5), (2,2), (2,4), (2,6), (3,5).
- The n = 9 grid gives 15,873 roots (24 valid cells), as in C029.

### 3.3 Full replay of the v2 pipeline `[V]`

Every count in `cycle30_h2_killtest.json` was reproduced, including the deterministic seeds:

- **n = 9 calibration.**
  - d0: 15,211 interval + 0 local + 122 dual.
  - S_split 540: 538 easy (9,692 leaves, max depth 48) and 2 hard (3727, 4127).
  - EXACT_LB 26,027; hard Knuth mean 443.661; estimate **25,912.3**, CI [25,656, 26,207].
- **n = 11 Grid B.**
  - d0: **71,841** interval + **689** dual + 0 local.
  - S_split **3,260**: **3,104** easy (**78,910** leaves, max depth 31, local 0) and **156** hard.
  - **EXACT_LB 229,596**.
  - Hard Knuth (4,000 walks): 2,825 interval / 1,175 dual / **0 local** / **0 capped**; depth median 5, max 22; mean 2,691.7055; **est 571,346**, CI95 [332,966, 997,431]; lb_hard_median 153,936.
- **B10_cheb rattler audit.** 5 roots hit, 0 false exclusions, 0 closed within 500.

The only differences are elapsed times and the three `spectral_gap` fields (n = 11: 7.1e14 vs 2.4e14), which are ratios involving float-noise singular values and carry no information.

### 3.4 Line-by-line soundness audit of the engine `[V]`

**`narrow_axis` / `propagate_exact`.**

- Upper reach: |Δ_axis| ≤ ⌈√(U² − gap_other²)⌉, rounded outward with `ceil_isqrt`. When `rem_hi < 0` the box is empty, which is correct.
- Lower separation: |Δ_axis| ≥ ⌊√(L − reach_other²)⌋, rounded inward with `isqrt`. The two one-sided cuts (`b − c < lower ⇒ x_i ≤ d − lower`, and its mirror) are each valid given the other side is impossible.
- Narrowing uses pre-update bounds, which is weaker but sound.
- Five sweeps without reaching a fixpoint does not affect soundness.
- The degenerate anchors are never moved.

**`farkas_prunable_exact`.**

- **Lower (min-distance) row.** It is the secant (d_x − a_x)(d_x − b_x) ≤ 0, so |d|² ≤ s_x d_x + s_y d_y − a_x b_x − a_y b_y. That gives −s_x(x_i − x_j) − s_y(y_i − y_j) ≤ −(L + a_x b_x + a_y b_y). The coefficients −s on i and +s on j are correct.
- **Upper (diameter) row.** It is the tangent at m = s/2: 4s_x(x_i − x_j) + 4s_y(y_i − y_j) ≤ 4U² + s_x² + s_y². Correct.
- **Local shift.** The shift t = x − x₀ ∈ [0, w] uses the bases `base_lo` / `base_hi` correctly. The early-return tests `min_u_lo > b_u_lo` and `min_u_hi > b_u_hi` are exact integer single-row infeasibility tests. Rows with `max_u < b_u` are redundant and skipped.
- **LP.** The LP divides lower rows by U² and upper rows by 4U², so multiplying the upper-row duals by **0.25** correctly converts back to unscaled rows. The weights `round(1e8·w)` are non-negative integers.
- **Final test.** The combined inequality's box minimum `minimum > rhs_tot` is evaluated **exactly** in integers. A non-negative combination of valid inequalities is valid, so this is **sound regardless of LP accuracy**. A failed LP or a near-zero optimum returns "not prunable", which is conservative.

**`matches_rigidity_core`.**

- Matching is a containment test (a box lies within ±(R_grid − 1) of the template centre), so it is **monotone**: a sub-box of a matched box also matches.
- Centres are `round(U·p*)`, which is within 0.5 of the true point. A matched box is therefore within R_grid − 0.5 < R·U of p* in ℓ∞.
- Gradients are evaluated at the **true** p*, not at the integer centre. Huang's verifier needs the 16Σw gradient-error term only because it linearizes at the integer centre (C029). Here no such term is needed and **none is missing**.
- The lemma's derivation in ℓ∞ is: for feasible p at least as good as p*, δ_k ≤ Σw·(−q_e(δ)) + E‖δ‖∞ ≤ 8Σw‖δ‖∞² + E‖δ‖∞. Hence δ = 0 whenever ‖δ‖∞ < (1 − E)/(8Σw).
- The unmatched ninth tree box (the rattler) is irrelevant to the lemma.
- **Minor gap.** E in the author code is a non-interval 80-dps number plus 1e-40. The auditor's interval recomputation (§2.3) closes this gap.
- **Scope limit (completeness, not soundness).** The tree anchors are implicitly identified with the template's core anchor pair. **No template exists for frames whose anchor pair contains the rattler** (§5).

**`solve_root_budgeted`.**

- Its DFS stops when `leaves + len(stack) > B_cap`. Each stacked node contributes ≥ 1 leaf, so this is a valid lower bound on a terminating tree and a valid node-count lower bound otherwise.
- A box with `w ≤ 1` returns "not closed". This is conservative and, as §5 shows, it is exactly what happens on the family roots.
- The leaf accounting matches the census formula.

**`knuth_random_walk_from_split_root`.**

- It uses the same order of checks as the solver (propagate → local → Farkas), a fair coin, and the weight 2^d on a binary tree.
- It is therefore **unbiased for finite trees**. Its limitations are statistical and structural (§4, §5), not coding errors.

---

## 4. Calibration and heavy-tail assessment

### 4.1 n = 9: the calibration target is wrong, and the hard stratum is under-estimated

- The author engine was run to completion on all 15,873 n = 9 roots, with no budget, in a disposable copy.
- **Total = 27,126 leaves `[V]`:**
  - 21,024 interval, 6,089 Farkas and 13 local leaves;
  - max depth 53;
  - hard roots 3727 → **656** and 4127 → **1,445**.
- The v2 spec and the JSON use **27,005** as "true_our_engine_leaves", with "exact 21,032 interval". That figure is **not reproducible** with the shipped engine and is **`[L]`, contradicted**. Its "21,032 interval" equals Huang's count (C029), not this engine's.
- The corrected calibration error is (25,912.3 − 27,126)/27,126 = **−4.47%**, still inside ±10%.
- **The hard stratum is badly under-estimated.**
  - The Knuth estimate for S_hard is 2 × 443.661 = **887.3**, against exact **2,101**: **−57.8%**, even with 1,000 walks per hard root.
  - The calibration passes only because 92.3% of the n = 9 total (25,025 / 27,126) is exact: depth-0 plus easy leaves.
- **So the n = 9 calibration does *not* validate the targeted-Knuth component that carries the n = 11 uncertainty.**

### 4.2 n = 11: the `B_cap = 5,000` diagnostic `[V]`, and the gap between estimate and lower bound

- This diagnostic re-ran the author solver at `B_cap = 5,000` on the 156 hard roots.
  - **119** close within (500, 5,000], using 182,574 leaves.
  - **37** remain open.
  - **EXACT_LB = 519,051**. This reproduces the lead's figures exactly.
- The spec allowed this diagnostic only if |S_hard| ≤ 100. Here |S_hard| = 156, so it is an **unregistered** diagnostic, as is this audit's. It does not alter any pre-registered decision.
- The 37 open roots are: 7943, 7948, 23742, 23766, 23785, 23791, 23792, 23815, 23817, 23837, 23840, 23909, 23932, 24163, 24262, 24263, 24344, 24347, 24348, 25107, 27726, 27732, 28220, 29161, 29547, 29552, 29586, 29776, 29778, 33913, 33960, 34045, 67152, 67155, 67178, 67181 and 68444.
- Only one open root, **23909**, aborts on a `w ≤ 1` box (at depth 238, after 3,272 splits). The other 36 hit the budget.
- The exact lower bound for S_hard alone is 182,574 + 37 × 5,001 = **367,611**. The Knuth estimate for S_hard is 156 × 2,691.7 = **419,906**, only **14%** above it, while 37 roots are still open. Like n = 9, this pattern indicates a heavy tail that the sample did not reach.
- **Assessment.**
  - The 5.71e5 estimate and its bootstrap CI are **`[E]`, biased low in practice**, even for the closable part of the tree.
  - The bootstrap resamples only the observed depths (max 22), so it cannot see the tail.
  - The criterion "0 / 4,000 depth-capped walks" cannot detect thin non-terminating regions. Reaching depth 60 inside a 1-dimensional tube of an 18-dimensional box needs a probability of roughly 2^(−17·60/18) ≈ 1e-17 per walk.

---

## 5. Central finding: the rattler-anchored family makes the tree non-terminating `[V]`

### 5.1 Geometry, zero-import

**The pocket of vertex 2.** The free region of vertex 2 given B₁₀* is {p : |p − c_i| ≥ 1 and |p − c_i| ≤ √z for every core i}. Scanning every core vertex's unit circle and diameter circle (40,000 samples each) shows its boundary is made of:

- an arc of unit circle 0;
- an arc of unit circle 10;
- **an arc of vertex 4's diameter circle**, with angle φ ∈ [2.476184, 2.582932] rad, i.e. **0.106748 rad**. Its length is **0.3061** in the scale where the minimum distance is 1.

No other diameter circle meets the pocket. The arc ends are:

- **end A**, the triple point unit(1) ∩ unit(10) ∩ diam(4);
- **end B**, unit(0) ∩ diam(4).

This is consistent with §2.2, where diam(4) is tight at the Chebyshev centre.

**Why this matters.**

- For every rattler position p₁₁ on that arc, the 11-point configuration is **optimal**: same min-distance, same diameter. Moreover **(p₁₁, v₄) is a diameter pair**.
- The B&B must cover every placement of every feasible configuration with **any** diameter pair at the anchors. It has no restriction that excludes the rattler.
- In the frame anchored at (p₁₁, v₄), rotating B₁₀* about v₄ moves the rattler along the same diameter circle. **The optimal set in that frame is a 1-parameter continuum**, so no Lemma 3.1 isolated-point leaf can exist there.
- The engine's 24 orientations are templates anchored on the 6 **core** diameter pairs. Matching such a template would force a core vertex to sit at the anchor occupied by p₁₁, which is impossible. This step is a structural argument; §5.2 verifies it computationally on 41 of 41 samples.
- Feasible boxes cannot be pruned by a sound test. **Every box containing a point of this family is therefore never closed.**

### 5.2 Engine behaviour (author engine, auditor-constructed configurations)

- **Placements.** 41 equally spaced arc points were normalized with p₁₁ → (0,0) and v₄ → (1,0), checked in 4 orientations and canonicalized. **Every** sample falls in exactly one canonical Grid B root, giving **7 distinct roots: {23791, 23817, 23840, 23909, 24347, 29776, 34045}**.
- **Feasibility.** Every sample is grid-feasible: min d²·U² − L = **+0.414**, and the max d² equals the diameter to 1e-80.
- **Matcher (monotonicity test).** `matches_rigidity_core` on the integer point-box [⌊X⌋, ⌈X⌉]¹⁸ around each configuration returns **False for 41/41**. By monotonicity, **no** box containing these points can ever be rigidity-closed.
- **Deterministic descents.** From the root, each descent applies propagate → match → Farkas and then splits exactly as the engine does, always following the child that contains the configuration.
  - **41/41 end in `UNIT_BOX_UNRESOLVED`** (`w ≤ 1`) at depths **253–298**.
  - **0** interval prunes, **0** Farkas prunes and **0** propagation losses of the feasible point occurred. This is a soundness stress test of roughly 11,000 node evaluations.
  - **0** local leaves occurred.
- **Budgets.** All 7 roots are in S_hard and stay open at both `B_cap = 500` and `5,000`. Under `5,000` the DFS on root **23909** aborts on a unit box at **d = 238**, which confirms the brief's statement (anchored, see header).

### 5.3 Size of the unresolved region `[E]`, lower bound

- Along the arc, the fastest-varying of the 18 frame coordinates has total variation **3.29 × 10⁶ grid units** (4,000-sample numerical integration).
- A terminal `w ≤ 1` box has every width ≤ 1, so it covers a sub-arc on which every coordinate varies by at most 1.
- Hence the family meets **at least about 3.3 × 10⁶ distinct unresolved terminal boxes**. This ignores the non-prunable tube around the curve, so it is a lower bound.
- These are **failures, not certificate leaves**. Even counted as leaves they make the tree's leaf count ≥ 3.8 × 10⁶.

### 5.4 Consequence for Gate 1B-v2

- The spec's PASS conditions presuppose that the B&B tree **terminates**, so that "N_leaves" is the size of a certificate. With the engine as implemented, **no finite certificate for n = 11 exists**.
- The pre-registered checks did not detect this. Gate arithmetic, `frac_depth_capped = 0`, and non-exclusion are all **satisfied** literally.
- The 1B-v2.4 item that was meant to probe "diameter-anchored frames" was skipped (§6). Its premise was also inaccurate.
- **Remedies that would require a new spec version (`I4.b`/`I4.c`, inheriting exposure):**
  - a rotation-invariant rigidity leaf for rattler-anchored frames, e.g. Lemma 3.1 in the core's own diameter frame with interval-valued similarity normalization; or
  - a *proved* WLOG anchor rule that never anchors at a zero-stress vertex; or
  - a dominance argument that closes boxes whose configurations have their core within the B₁₀* basin up to rotation.
- The resulting tree size is **`[U]`**.

---

## 6. Spec-compliance findings

1. **The 1B-v2.4 "`n = 11` (figure)" audit was silently skipped (`I4.e`).**
   - `audit_b10_rattler_roots` looks for `"forms" in row` at the top level of `data["illustrated"]` rows.
   - In `ppl083_results.json` the forms are nested under `row["packing"]`, so `pts11_fig = None` and the key `n11_figure_diam_touching` is absent from the JSON.
   - The verdict was issued without this pre-registered item, and its absence is not disclosed.
2. **The spec's premise about the figure is wrong `[V]`.**
   - The `n = 11` figure configuration has the same z (difference 1e-66).
   - Removing its vertex 9 leaves a configuration **congruent to B₁₀*** (identical sorted distance multisets).
   - Its rattler sits at **(1/2, √3/2)** in B₁₀* coordinates. It has **3 unit contacts (0, 9, 10) and no diameter contact**: a 60° corner of the same pocket, with 16.7% of a 1e-4 circle around it feasible.
   - Its diameter pairs are all core pairs, so running the item as written would not have exposed the defect. The genuine "diameter-touching" set is the diam(4) arc (§5).
3. **v1 items were dropped without disclosure (`I4.e`).** These are the `Eleven.lean` hull-cardinality root-pruning count and the 200-root hull-filter diagnostic (spec v1 §1B). Neither appears in the v2 spec's carry-over list or in the JSON.
4. **`n_unknown` is mislabelled (`I6.c`).** The JSON reports `{poly: 0, n9 depth-capped: 0, n11 hard depth-capped: 0}`. These are not unknown items; the unknowns are the roots without an exact leaf count (§7).
5. **The disclosed calibration constant is not reproducible.** 27,005 against the engine's 27,126 (§4.1).
6. **Unsealed code and results.** See §1. Commit or vault them with hashes before a decision cites them.

---

## 7. Final verdicts

All as_of 2026-12-06T15:50Z.

| Item | Verdict | Scope / notes |
|---|---|---|
| **Seals and firewall** | **`[V]`** | Both seals VERIFIED; `evaluated_confirm_sizes = []`; 0 `N_CONFIRM` exposure. |
| **Gate 1A** | **PASS `[V]`** | P₁₁ minimal (irreducible, the unique root in the C029 box, rigorous by Krawczyk plus factor exclusion); √z₁₁* digits; L₁₁; 18 exact edges; 27 strict inactive pairs; 192 LPs with rigorous radii (min 55,411 ≥ author 55,355); rattler ε ≥ 0.052310; n = 10 and n = 12 rigidity. h(11) = ∞ **conditional on** D(11) = √z*; that premise is `[U]`. |
| **Grid counts (A, B)** | **`[V]`** | Clean-room; ordered Grid B list identical. |
| **Engine soundness** | **`[V]`** | Code audit plus 0 false exclusions in 41 adversarial descents. Minor: author E not interval (closed by the auditor). |
| **Engine completeness at n = 11** | **FAIL `[V]`** | Rattler-anchored family on the diam(4) arc; 7 roots can never close; unit-box non-termination demonstrated. |
| **n = 9 calibration** | Estimate `[V]`; target 27,005 **`[L]`, contradicted** (true 27,126); PASS still holds (−4.47%) | The hard stratum is under-estimated by −57.8%, so the calibration does not validate the hard-root Knuth component. |
| **n = 11 tree-size estimate 5.71e5 (CI 3.33e5–9.97e5)** | **`[E]`, low-biased; not a certificate size** | The tree estimated is non-terminating. The "< 10⁷" conclusion is **unsupported** for any certificate. |
| **Gate 1B-v2 Lean route** | **KILL `[V]`** | Deterministic `EXACT_LB = 229,596 > 10⁵` (519,051 at `B_cap = 5,000`). Holds for this engine and Grid B. |
| **Gate 1B-v2 external route** | **`[U]` — `PASS_EXTERNAL_ONLY` NOT upheld** | Blocked by engine incompleteness. HARD_KILL is not established either. A corrected engine needs a new spec version. |
| **Overall `PASS_EXTERNAL_ONLY_KILL_LEAN`** | **Not upheld as stated** | Replace with: **"KILL_LEAN `[V]`; external route BLOCKED / `[U]` (engine non-terminating on the rattler-anchored family)."** |

**Exact `n_unknown` (`I6.c`).**

- **Gate 1A:** 0.
- **n = 11 Grid B tree (75,790 roots):**
  - **156 roots** (0.206%) have no exact leaf count at the pre-registered `B_cap = 500`;
  - **37 roots** still have none at the diagnostic `B_cap = 5,000`;
  - **7** of those are **proven unresolvable** by this engine (rattler-anchored family), with ≥ ≈ 3.3 × 10⁶ unresolved unit boxes `[E]`;
  - all other 75,634 roots are exact: 72,530 at depth 0 and 3,104 easy.
- **n = 9:** 0 unknown roots. The full tree is exact at 27,126.
- **Depth-capped Knuth walks:** 0 / 2,000 (n = 9) and 0 / 4,000 (n = 11). This statistic is **insensitive** to the failure mode found.

---

## 8. Recommendations to the Proposer (non-binding)

1. **Record the outcome.** Log Cycle 30 Option 1 as "KILL_LEAN `[V]`; external route blocked by engine incompleteness". This is a gate result plus a verifier disagreement, so it triggers `I3`. Run a 1-on-1 blind abduction before any re-spec.
2. **If the external route is pursued, write Spec 005 v3 (`I4.b`/`I4.c`).** It must:
   - add a rattler-aware closure rule (§5.4) and *prove* it sound;
   - pre-register tests that descend into rattler-anchored placements;
   - fix the 1B-v2.4 key-nesting bug;
   - use 27,126 as the n = 9 engine target;
   - report the hard-stratum calibration error separately;
   - define `n_unknown` as roots without an exact count.
3. **Preserve artifacts.** Commit or vault the engine script and its results with hashes before a decision cites them. Preserve v1 execution code or disclose that it was lost.

---

## 9. Reproduction notes

- **Replay.** The author script was copied with only its `OUT_JSON` path redirected outside the repository, then run as `--phase v2` from the repository root (the input JSON is read by relative path, SHA-checked).
- **Zero-import Gate 1A.** Auditor-written; it reads only the input JSON. It uses sympy (Gröbner, factorization, Sturm), mpmath `iv` (Krawczyk, interval E, clearances) and scipy HiGHS (weights only, never trusted).
- **Clean-room grids.** Exact `Fraction` compatibility, with the auditor's own C k-clique counter and canonicalizer.
- **Family and diagnostics.** These are auditor-constructed configurations fed to the author engine functions: the arc scan, the 41 descents, the point-box matcher tests, `B_cap = 500/5,000` on the family roots and the full S_hard, and the n = 9 full tree.
- **Helper scripts (Tier-3 scratch, not evidence), SHA-256 prefixes:**

  | Script | SHA-256 prefix |
  |---|---|
  | `g1a_zero_import.py` | `690f97c2` |
  | `cr_grids.py` | `69728c64` |
  | `rattler_region_scan.py` | `8e945e9d` |
  | `rattler_anchor_witness.py` | `623986f7` |
  | `fig_map.py` | `7936c18b` |
  | `family_tv.py` | `0e3241b2` |
  | `diag5000.py` | `80733769` |
  | redirected author copy | `ef34a6dc` |
  | replay output | `08a733eb` |
