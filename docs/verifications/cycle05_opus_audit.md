# Cycle 5 Independent Audit: Claude Code Opus 5.5 (fallback verifier)

**Task:** `task_439064f20c92` → `task_c010777a1b27`. **Date:** 2026-11-30.
**Repository:** not modified. `git status` is identical before and after; the ephemeral `uv run --with pillow/matplotlib` did not touch `pyproject.toml` or `uv.lock`.
**Scripts and evidence:** `/Users/mingyu/.gemini/antigravity-cli/brain/650225bf-f616-4c63-a573-d42aa4b9dc26/scratch/c5_claude_audit/`

| File | Purpose |
|---|---|
| `a0_raw.py` | raw float64 distances |
| `a1_audit.py` → `a1_out.json` | 90-digit polish, KKT/LP, rattlers, triangles, \|Aut\| |
| `a2_exact_rational.py` | exact rational r² |
| `a3_image_match.py`, `a4_render.py`, `cmp_n33/34/40.png` | Friedman image registration |
| `a5_krawczyk.py` | interval certification |
| `a6_details.py` | core symmetry, rattler clearances, n = 28 passenger release |
| `a7_n27_pslq.py` | algebraic identification for n = 27 |
| `a8_basin.py`, `basin.log` | basin-hopping searches |
| `a9_from_image.py` | re-optimisation from Friedman image positions |
| `b1_constants.py`, `b2_enum*.py`, `b3_rcount.py` | Part B constants and enumeration |
| `friedman/` | `maxmin.html` and `mmN.gif` |

Input: sha256 of `cycle05_probe_n21_40.json` = `6697b591…f678d`.

---

## Executive summary

| Item | Verdict |
|---|---|
| A1 feasibility, all 14 n | **PASS**. Exact-rational r² gives a rigorous upper bound. All 14 stressed cores pass the **Krawczyk certificate at radius 1e-60**. |
| A1 n = 33 / n = 40 "beat Gomes?" | **NOT a genuine beat (FLAG on Friedman's notation).** Our n = 33 and n = 40 are the **same configurations as Gomes's**: identical contact graphs, image positions agree to 0.004 / 0.03 units, and SLSQP started from his image converges to our exact value. The +"29.80601+" / "37.08127+" are rounded, not truncated, values (or Gomes's values were unpolished). |
| A2 tensegrity/KKT, all 14 n | **PASS**. Every stressed core is a first-order-sufficient strict isolated local minimiser: the augmented Jacobian has full rank and a strictly positive LP stress exists. |
| Producer diagnostics | **FLAG** on 3 counts: borderline pairs at n = 26, 34, 39 are inactive at the exact root. Also the n = 28 "rattlers" are passengers, not free points. |
| n = 27 (Rechenberg) | D is the largest root of **x³ − 3x² − 12x + 16 = 0**, so D² is a root of **x³ − 33x² + 240x − 256 = 0**. It is not 277/12 (difference 1.84e-6). Symmetry group is C₃. |
| n = 36 (H10) | **H10 rejected.** The 1.70e-5 pair (20,35) is genuinely inactive at the exact root: d − 1 = 1.698233126e-5. The core is overdetermined by one equation but consistent. Both rattlers are certified free. No deeper basin was found, and the configuration equals Gomes's. |
| n = 34, 35, 39, 40 rattlers | **PASS**. All rattlers are certified free (1 < d < D strictly). Two are nearly jammed: n = 39 v3 has clearance 1.11e-10 and n = 34 v17 has cable clearance 3.13e-7. |
| n = 34 / 39 basin check | No better basin in 480 SLSQP restarts each (also 480 for n = 36). Van Horn's n = 34 image converges to our exact value. |
| B: bridge proof | **Logic PASS with 9 FLAGs.** Every lemma is mathematically correct. However, three stated numeric constants are wrong, there is one false "for all M ≥ 10⁴" sentence, and the headline N₀ values contradict the doc's own table unless the computer enumeration is cited. Several Lean-feasibility claims are over-optimistic. |

---

## PART A: The 14 Cycle-5 configurations

### A1. Feasibility, exact values and certification — PASS

Method:
- Rescale so that min dist = 1.
- Active set = pairs with |d − 1| or |D − d| < 1e-11.
- 90-digit Gauss–Newton polish (min-norm or least-squares steps). Every n converged quadratically to a residual of 1e-86 to 1e-89.
- **Exact rational check:** treat the polished coordinates as exact dyadic rationals and compute r² = max d² / min d² exactly in Python `Fraction`. This is a rigorous upper bound on D(n)², since r² is scale-invariant.
- **Krawczyk** test, in `mpmath.iv` at 90 digits on the gauge-fixed stressed-core system:
  - square systems are certified directly;
  - overdetermined systems use a QR-pivoted square subsystem, and the remaining equations' residual is enclosed.

| n | D² (30 digits; Krawczyk-certified) | Friedman | s | c | core | s+c vs 2core−2 | rank / 2core−3 | stress dim | t* (LP min mult.) | rat | tri | \|Aut\| | c_n | nearest inactive strut | nearest inactive cable |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 21 | 17.7749805542395022536345763984 | 17.774+ | 28 | 10 | 20 | 38 = 38 | 37/37 | 1 | 0.01546 | 1 | 1 | 1 | 0.596010 | 1.577e-2 | 2.923e-2 |
| 22 | 19.0539845098478207958409123278 | 19.053+ | 32 | 10 | 22 | 42 = 42 | 41/41 | 1 | 0.01799 | 0 | 2 | 1 | 0.560202 | 1.204e-2 | 4.785e-2 |
| 23 | 20.0396123120504666303094029698 | 20.039+ | 34 | 10 | 23 | 44 = 44 | 43/43 | 1 | 0.00971 | 0 | 2 | 1 | 0.559421 | 3.066e-3 | 2.504e-3 |
| 25 | 22.121568202848818029563104207 | 22.121+ | 40 | 8 | 24 | **48 > 46** | 45/45 | 3 | 0.05671 | 1 | 8 | 1 | 0.547019 | 6.34e-4 (rattler) | 2.20e-4 |
| 26 | 22.8105498976632350858813468886 | 22.810+ | **40** | 8 | 25 | 48 = 48 | 47/47 | 1 | 0.05687 | 1 | 6 | 1 | 0.578314 | **4.654e-9** (rattler v0) | 5.78e-3 |
| 27 | 23.0833314962998269685598191857 | 23.083+ | 51 | 9 | 27 | **60 > 52** | 51/51 | 9 | 0.09978 | 0 | 13 | **3 (C₃)** | 0.651839 | 2.585e-1 | 1.052e-1 |
| 28 | 24.9814388612825646706713601532 | 24.981+ | 41+2 | 9 | 26 (+2 pass.) | 50 = 50 | 49/49 | 1 | 0.02820 (core) | 0 (2 passengers) | 5 | 1 | 0.558332 | 1.67e-3 | 1.47e-2 |
| 29 | 25.9246039940631545856280464552 | 25.924+ | 46 | 10 | 29 | 56 = 56 | 55/55 | 1 | 0.01038 | 0 | 3 | 1 | 0.563207 | 2.141e-2 | 3.259e-2 |
| 33 | 29.8060084505496788352448924965 | 29.80601+ | 53 | 11 | 33 | 64 = 64 | 63/63 | 1 | 0.01396 | 0 | 4 | 1 | 0.572734 | 7.546e-3 | 9.07e-4 |
| 34 | 30.9047084380318343066186942653 | 30.90470 | 53 | **9** | 32 | 62 = 62 | 61/61 | 1 | 0.00280 | 2 | 7 | 1 | 0.563737 | 3.09e-4 | **3.134e-7** (rattler v17) |
| 35 | 32.077691908083430098691464399 | 32.07769+ | 61 | 9 | 34 | **70 > 66** | 65/65 | 5 | 0.04384 | 1 | 13 | 1 | 0.548611 | 2.240e-2 | 4.83e-3 |
| 36 | 32.833850400132614825759641712 | 32.83385+ | 54 | 13 | 34 | **67 > 66** | 65/65 | 2 | 0.00618 | 2 | 8 | 1 | 0.570368 | **1.698e-5** (core) | 2.929e-2 |
| 39 | 36.2837837307075322470750637087 | 36.28378+ | **54** | 14 | 35 | 68 = 68 | 67/67 | 1 | 0.00709 | 4 | 6 | 1 | 0.534115 | **1.110e-10** (rattler v3) | 1.24e-3 |
| 40 | 37.0812675176869273447725731641 | 37.08127+ | 63 | 13 | 39 | 76 = 76 | 75/75 | 1 | 0.00827 | 1 | 4 | 1 | 0.551819 | 1.488e-2 | 3.67e-3 |

Further results:
- **Krawczyk:** PASS at radius 1e-60 for all 14. For the overdetermined systems (n = 25, 27, 35, 36), the extra active equations hold to |residual| ≤ 2e-89 on the certified box. This is consistent, but it does not prove exact equality symbolically. The upper bound on D(n)² from the exact rational r² is rigorous regardless.
- **Exact rational r²** agrees with the polished D² to ~1e-79. For example, n = 33 gives 29.806008450549678835244892496455161…, and n = 40 gives 37.081267517686927344772573164102252….
- **|Aut|** is the same with or without rattlers. The core group is trivial except at n = 27 (C₃, chiral, no reflections).

### A1'. Friedman notation and n = 33 / n = 40 — critical check

1. **Friedman's "+" is truncation in general.** The proved entry n = 8 shows r² = 1/(2 − 2cos(π/7)) = 5.0489173… as "5.048+", which is truncated (rounding would give 5.049). In addition, I registered our configurations for n = 21, 22, 23, 25, 29 against Friedman's GIFs; the contact graphs are identical, with RMS position error 0.008–0.03 units at about 40 px per unit, so these are the same configurations. Their exact values (e.g., 17.77498, 19.05398, 20.03961, 22.12157, 25.92460) are **consistent only with truncation** (17.774+, 19.053+, …) and not with rounding (17.775, 19.054, …).
2. **n = 33 and n = 40 are the same configurations as Gomes's:**
   - n = 33: all 53 struts match; all 11 cables appear red in `mm33.gif`; positions agree with RMS 0.0043 and max 0.0079 units (≈ 0.3 px).
   - n = 40: all 63 struts match; all 13 cables are red; the core matches to ≤ 0.011 units; only the free central rattler differs (0.18 units).
   - Independent check: SLSQP started from the dot positions extracted from Gomes's images converges to 29.806008450550 (n = 33) and 37.081267517687 (n = 40), within 1e-13 of our values.
   - Each core system is square, nonsingular and Krawczyk-certified, so the root is locally unique. Gomes's configuration therefore has **exactly** our D².
   - Conclusion: "29.80601+" and "37.08127+" are **rounded displays**, either by Friedman or because Gomes submitted unconverged or rounded numbers. **They are not record-breaking configurations.** At most, our 50-digit values are a polishing correction of the listed digits (they are 1.55e-6 and 2.48e-6 below the displayed values).
   - 50-digit values:
     - n = 33: D² = 29.806008450549678835244892496455161751415077612533, D = 5.4594879293345524197176924626…
     - n = 40: D² = 37.081267517686927344772573164102252364574529535706, D = 6.0894390150232170089129330196…
3. **n = 34 (Van Horn, "30.90470" with no "+"):** Van Horn's image shows extra contacts that our config doesn't have — (0,2), (0,3), (5,6), (13,20), (16,19), (21,23) — and a cable at our v17. These coincide with our near-active pairs (gaps 3.1e-4 to 1.6e-3, and 3.13e-7). However, SLSQP from Van Horn's image positions converges to **our value 30.9047084380318**. So it is the same basin; his picture probably reflects unpolished coordinates or a drawing tolerance. Our value truncates to 30.90470, which is consistent with Friedman's entry.
4. n = 27 (Rechenberg), 35, 36, 39 (Gomes): the contact graphs match the images, differing only at rattler contacts.

**Verdict:** Every audited value equals the corresponding Friedman record configuration. **There is no beat** at n = 33 or n = 40.

### A2. Tensegrity / KKT / rattlers: details

**Strict isolated local minimiser (n = 22, 23, 29, 33)** — **PASS**:
- rat = 0, s + c = 2n − 2, rank R = 2n − 3, one-dimensional self-stress, strictly positive LP stress (t* = 0.0180, 0.0097, 0.0104, 0.0140), |Aut| = 1;
- the augmented (coordinates, s) Jacobian has full rank, so the first-order sufficient condition holds and each is a strict isolated local minimum modulo isometries;
- Krawczyk-certified;
- **Species A** (glassy and KKT-minimal).

**Producer active-set errors (FLAG):** three "struts/cables" are inactive at the exact root.
- n = 26: (0,22) has d − 1 = **4.6544029e-9 > 0**, so v0 is a free rattler. The producer's 41 struts should be 40.
- n = 34: (17,32) has D − d = **3.134046e-7 > 0**, so v17 is free. The producer's 10 cables should be 9.
- n = 39: (3,14) has d − 1 = **1.110191e-10 > 0**, so v3 is free. The producer's 55 struts should be 54.

These clearances are rigorous, since each is far larger than the 1e-60 certification box. The conclusions (free rattler) do not change.

**n = 28:** v0 and v7 are **passengers**, not rattlers. They have unit contacts (0,7) and (7,13) carrying zero stress; t* = 0 on the full active set, and the core with passenger edges removed is square with positive stress. They can be **released sequentially**: move v0 away from v7 by 1e-4, then v7 away from v13 by 1e-4. Afterwards both are free, with clearances 1.34e-5 and ≥ 0.91, so the `h_eq_top_of_free_point` route still applies (conditional on the configuration being a global minimiser).

**Rattler clearances at the certified root** (min over q of d − 1, and D − max d). All are strictly positive, so every rattler is a certified continuum free point. This gives h(n) = ⊤ for n ∈ {21, 25, 26, 28*, 34, 35, 36, 39, 40}, **conditional on global optimality** (*via release).
- n = 21 v0: (1.58e-2, 1.94)
- n = 25 v13: (6.34e-4, 1.03)
- n = 26 v0: (**4.65e-9**, 5.78e-3)
- n = 34 v17: (5.69e-3, **3.13e-7**); v23: (1.90e-2, 7.70e-2)
- n = 35 v12: (2.24e-2, 1.00)
- n = 36 v13: (5.29e-5, 1.02); v17: (3.84e-4, 0.994)
- n = 39 v2: (7.95e-4, 0.997); v3: (**1.11e-10**, 1.005); v23: (3.80e-2, 2.87); v27: (6.78e-3, 1.04). Rattler–rattler distances are ≥ 1.83.
- n = 40 v0: (2.70e-2, 2.85)

**n = 36 (H10):**
- The 34-point core has 54 struts and 13 cables, i.e. 67 equations against 66 unknowns: overdetermined by one, with a two-dimensional self-stress space.
- The system is consistent: Newton converges to 2e-89 and Krawczyk's extra-equation residual is ≤ 2e-89.
- LP stress t* = 0.00618 > 0 and the augmented rank is full, so this is a strict isolated local minimiser of the core.
- Near-active core pairs at the exact root: (20,35) **+1.69823e-5**, (27,29) +4.0039e-5. Both are genuinely inactive (no closure, no sign change). (12,13) at +5.29e-5 is the rattler v13's contact.
- Basin search: 480 restarts gave **no lower value**; there are nearby distinct KKT points at +3e-7 and +3e-6, so the landscape is near-degenerate but the audited point is the lowest found.
- The configuration is identical to Gomes's.
- **H10 ("suboptimal-basin artefact") is not supported.** The two rattlers are certified free.

**n = 27:**
- 80+ digit value: D² = 23.083331496299826968559819185728734284421549918068877…
- Integer-relation search finds **D² root of x³ − 33x² + 240x − 256** (residual 1e-81, coefficients ≤ 256), equivalently **D root of x³ − 3x² − 12x + 16** (irreducible over ℚ; three real roots). Closed form: D = 1 + 2√5·cos(⅓·arccos(−1/(5√5))).
- 277/12 − D² = 1.837e-6, so the value is **not 277/12**.
- Structure: C₃ chiral, 13 unit triangles, overdetermined by 8 (a crystalline patch) → Species B.
- (No integer relation of degree ≤ 8 with |coefficients| ≤ 1e7 exists for any other n; the degree-9 hits are precision artefacts.)

**Species classification:**

| Species | n |
|---|---|
| **A** (glassy, square, rat = 0) | 22, 23, 29, 33 |
| **A + r** (glassy square core plus rattler or passengers) | 21, 26, 28 (2 passengers), 40 |
| **B** (crystalline, overdetermined, symmetric, or multi-rattler) | 25 (overdetermined +2, tri 8), 27 (C₃, +8, tri 13), 34 (2 rattlers), 35 (+4, tri 13), 36 (+1, 2 rattlers), 39 (4 rattlers) |

**Anti-local-minimum check:** 480 SLSQP perturbation and rattler-relocation restarts each for n = 34, 39 and 36 found **no value below the audited D²**:
- n = 34: best 30.904708438032; next distinct values 30.90514, 30.90553.
- n = 39: best 36.283783730708; next distinct value 36.28429.

---

## PART B: `docs/BRIDGE_THEOREM_PROOF.md` and `experiments/scan_a2_bridge.py`

**Overall:** the chain Lemma 1 → 2b/2c → 3a → 3b → 4 → Step 5 → `exists_diam_partner_of_frontier` is **logically correct**, and I found **no mathematical gap** in any lemma. The FLAGs are about constants, wording and Lean feasibility.

### Lemma 1 — PASS
- Injectivity proof is correct. It needs only X ⊆ A₂ (after the isometry WLOG), all four points in X, and M > 0.
- Edge cases are fine: y₂ = x₁ is allowed, and the norm-zero case is excluded since D > 0.
- In Lean, the WLOG step needs a small lemma that `IsMinimiser` is isometry-invariant (card, separation and diameter are preserved).

### Lemma 2a — PASS
- N(r) ≤ (¼ + ¼ + ¼) N(w), since s² − st + t² ≤ s² + |s||t| + t² ≤ ¾.
- The 6 units are exactly (a, b) ∈ {(±1,0), (0,±1), ±(1,1)}, from (2a − b)² + 3b² = 4.

### Lemma 2b — PASS
- (1 − ω)² = −3ω, so −ω²(1 − ω)² = 3. N(1 − ω) = 3.
- The mod-3 argument for p ≡ 2 is correct.
- For p ≡ 1 the "inert or split, ≤ e + 1 choices" bound is valid without quadratic reciprocity: as an upper bound it does not need to know which case occurs, and associate π, π̄ would only reduce the count.
- Implicit step (fine): every irreducible π divides the rational prime(s) dividing N(π).

### Lemma 2c — conclusion PASS, arithmetic **FLAG**
- Per-prime maxima are correct: 729/49 at p = 7 (e = 2) and 64/p at e = 1 for 13…61. The primes ≡ 1 mod 3 below 64 are exactly {7, 13, 19, 31, 37, 43, 61}.
- **The stated fraction is wrong in both numerator and denominator:**
  - 729·64⁶ = **50 096 498 540 544** (doc: 50 096 766 484 480);
  - 49·13·19·31·37·43·61 = **36 412 855 843** (doc: 36 186 079 057);
  - so the true product is **1375.7915**, not 1384.42096.
- The claim "< 1385" still holds, and 6⁶·1385 = 64 618 560 < 85 766 121 = 21⁶ is correct.
- **The Remark is wrong:**
  - (6⁶·1385)^{1/6} = **20.0321**, not 20.0149;
  - "20.01⁶ > 6⁶·1384.421" is **false** (64.19e6 < 64.59e6);
  - with the corrected product, 20.01⁶ = 64 192 240 > 6⁶·1375.79 = 64 188 929 does hold, by a 0.005 % margin;
  - the exact supremum of r/M^{1/6} is **20.009828…**, attained at M* = 36 412 855 843 (brute force gives r(M*) = 1152).
- The bound r ≤ 21·M^{1/6} is verified by brute force at extremal smooth M and on 3000 random M ≤ 1e9 (no violations).
- In the table, "20.015" should read 20.0098 (exact supremum) or 20.0321 (from the 1385 bound). The effect on M₀ is < 1 %.

### Lemma 3a — PASS
The averaging argument is rigorous. Measurability is fine: the count is a countable sum of indicator functions.

### Route 3b-I (Pick + Rosenthal–Szász) — PASS
- B_lat ≤ L holds: on each edge the lattice points are equally spaced with step ≥ 1, and the vertices are lattice points.
- Constants: π√3/4 = 1.36035, √3/2 = 0.86603, √3 = 1.73205.

### Route 3b-II — PASS
- F₀ ⊆ B̄(0, √3/2) since s² + st + t² ≤ ¾.
- L ≤ 4D holds (unimodality of each coordinate along a convex polygon).
- Steiner gives 2√3·D + 3π/4 = 3.4641·D + 2.3562.

### Route 3b-II' (ball cover) — PASS
- A point z of the collar has its nearest point q of P on ∂P with |z − q| ≤ √3/2.
- Net points at arc positions 0, δ, 2δ, …, ⌊L/δ⌋·δ give all gaps ≤ δ (the closing gap L − ⌊L/δ⌋δ is < δ, or = 0). Hence every boundary point is within arc distance ≤ δ/2, so within Euclidean distance ≤ √3/2.
- **⌊L/√3⌋ + 1 points suffice. There is no off-by-one error**; when L is a multiple of δ the last point duplicates the first, so the count is still an upper bound.
- Constants: 4π√3 = 21.7656 and 3π = 9.4248 are correct.

### Lemma 4 — mathematically gap-free; constants **FLAG**
1. K ⊆ B̄(0, D/2): gap-free. It uses diam(conv X) = diam X, which is Mathlib's `convexHull_diam`.
2. 0 ∈ int K: correct.
3. Cavalieri/AM–HM (Knothe) proof of Area(K) ≥ Area(P): rigorous.
   - L_P > 0 on (y_min, y_max): join an interior ball to an extreme-height point.
   - L_P is concave, hence continuous on the open interval, so A(y) = ∫L_P is C¹ and strictly increasing, and y₊ = A⁻¹(t·Area) is C¹ with y₊' = Area/L_P(y₊).
   - z' > 0, z is monotone, and its range is the full height interval of K.
   - The 1D interval sum is correct, and AM–HM (a + b)(1/a + 1/b) ≥ 4 finishes it.
   - The endpoint improper integrals are handled by monotone convergence.
4. |ext K| ≤ |E| ≤ 2k: gap-free.
   - Parallel opposite edges only shrink E (N_P ∩ −N_P ≠ ∅), which is harmless.
   - E ≠ ∅, and S¹ minus |E| points has exactly |E| arcs.
   - Each U_w is open and nonempty, so it meets S¹ \ E.
   - The maximiser of K is unique and equals (x* − y*)/2 for u ∉ E.
5. Fan triangulation: θ_j ∈ (0, π). θ_j > 0 because two vertices on one ray from an interior point would make the nearer one interior; θ_j < π because 0 is interior. Jensen on sin over [0, π] and the monotonicity of sin(u)/u are both correct.
6. **Constants FLAG:**
   - g(π/3) = **0.157763** (doc: 0.157528).
   - **c_sin = 9π/4 − 27√3/8 = 1.2229120** (doc's numeric value: 1.2210919). The closed form is right; the decimal is wrong, in the conservative direction.
   - g is decreasing on (0, π/3] (alternating series, and checked on a grid). The doc's inequality "g ≥ 1/6 − x²/120" doesn't prove monotonicity, but the series argument does.

### Step 5 — logic PASS; **FLAGs on wording and headline**
- **"For all M ≥ 10⁴, (π/4)M + C₁√M + C₂ ≤ M" is FALSE for Route 3b-II'.** At M = 10⁴ the left side is 10 039.97; the true threshold is M* = 10 374.3. Thresholds for the other routes: 3b-I 47.9, 3b-I' 73.0, 3b-II 282.1.
  - This is **harmless**, because the parenthetical argument is the correct one. G(M) = (π/4)M + C₁√M + C₂ is increasing, and G(M₀) < M₀ holds for all four routes at the safe M₀ (e.g., 1.92e23 < 2.44e23). So M ≤ M₀ gives (√3/2)n ≤ G(M₀) < M₀, a contradiction.
  - **Small M (< 10⁴) is impossible once n ≥ N₀**, since it would force n ≤ (2/√3)·G(10⁴) ≈ 1.2e4.
  - Fix: replace the "for all M ≥ 10⁴" sentence with the monotone-G argument.
- **c_k table vs text:** the text says "M ≥ 100" with c_k = √(c_sin/(C₁ + C₂/10)), but the table uses M ≥ 10⁴ (C₂/100). My recomputation (doc's c_sin / true c_sin) reproduces the table:

  | Route | c_k (doc c_sin) | c_k (true c_sin) | M₀ (with 21) | N₀ needed (sharp) |
  |---|---|---|---|---|
  | 3b-I | 0.9444 | 0.9451 | 1.44e16 | 1.31e16 |
  | 3b-I' | 0.8376 | 0.8382 | 6.12e16 | 5.55e16 |
  | 3b-II | 0.5917 | 0.5921 | 3.96e18 | 3.59e18 |
  | 3b-II' | 0.2363 | 0.2365 | 2.40e23 | 2.18e23 |

  Since M > M₀ ≫ 10⁴ in the end, either convention works.
- **Headline vs table: FLAG.** §1 claims N₀ = 10¹⁶ (Pick + RS) and N₀ = 10¹⁸ (elementary). The doc's own analytic table requires **≥ 1.31e16** and **≥ 3.59e18** respectively, so the headline values are **not justified by the analytic proof**. They are justified **only** by the computer enumeration:
  - **I independently re-ran the enumeration and confirm it.** My search also allows the extra factors q = 3^a·m² with m built from primes ≡ 2 mod 3; `scan_a2_bridge.py` only tries powers of 3, a harmless omission.
  - Route 3b-I: max bad M = **2 505 532 197 700 987** = 7²·13²·19·31·37·43·61·67·79, r = 6912, k_req = 6895, so n ≲ 2.27e15 (✓ < 10¹⁶).
  - Route 3b-I': 4.076e15.
  - Route 3b-II: 2.581e17, so n ≲ 2.34e17 (✓ < 10¹⁸).
  - Route 3b-II': I stopped this run at the coordinator's request; the analytic 7-prime threshold above is sufficient for it.
  - If the headline numbers are kept, cite the enumeration as part of the proof. Otherwise state N₀ = 2×10¹⁶ / 4×10¹⁸ / 3×10²³.
- The text's sufficient condition "n ≥ (2/√3)·M₀" is cruder than the table's. The table's N₀ for 3b-I' (7e16) and 3b-II (4e18) satisfy only the sharp form (π/(2√3))·M₀ + O(√M₀), not the crude one; state the sharp form.
- "M ≥ 100 for all n ≥ 100": unproven and borderline (D(100)² ≈ 99). It is not needed.

### Section 3 corollary — PASS
- Minkowski reduction gives det ≥ √3/2, with equality iff Λ ≅ A₂.
- The F_Λ radius bound and the δ·n ≤ O(√n) argument are correct. Bieberbach is implied by Lemma 4.3 plus K ⊆ B̄(0, D/2).
- No hidden assumption. Note: the "minimum length ≥ 1" hypothesis is used only for the det dichotomy.

### Non-vacuity (FLAG, informational)
- The theorem is a valid dichotomy, but its hypothesis (an A₂-lattice minimiser for some n ≥ 10¹⁶) has no known instance.
- All records for n ≤ 50 are non-lattice (curved shells).
- The useful reading is the contrapositive: **h(n) < ⊤ for some n ≥ N₀ ⇒ no minimiser for that n is an A₂-subset.**

### Lean feasibility claims (§4) — FLAG (over-optimistic)
Local Mathlib is at rev `0df444a` (2026-08-21). By grep:
- **no `EisensteinInt`**;
- **no Brunn–Minkowski, Prékopa–Leindler, isodiametric, Pick or Steiner**;
- **no convex-polygon vertex-order, perimeter or arc-length API**;
- available: `IsCyclotomicExtension.Rat.three_pid`, `IsCyclotomicExtension.Rat.Three.Units.mem` (6 units), `convexHull_diam`, `integral_comp_polarCoord_symm`, `IsAddFundamentalDomain`/`ZSpan` fundamental domains, `extremePoints_convexHull_subset`, `Nat.card_divisors_le_self`.

So the estimate "Steps 1, 2a–2c, 5: ~250–350 lines" is optimistic. Realistic estimates:
- Lemma 2b counting: 600–1000 lines (a hand-rolled Euclidean-domain instance plus valuation counting);
- Routes 3b-II/II' and Lemma 4 parts 4–5 need a convex-polygon infrastructure that Mathlib lacks;
- Lemma 4.3 (Brunn–Minkowski) is the single heaviest item.

### Recommended lowest-friction Cycle-6 Lean path ("Route Ω": polygon-free, collar-free)
Target statement: `∀ᶠ n in atTop, (∃ X, IsMinimiser n X ∧ IsTriangularLatticeSubset X) → h n = ⊤`. Explicit N₀ then lives in the docs only.

1. **Lemma 1 + Step 5 + pigeonhole.** About 150 lines: reuse `exists_diam_partner_of_frontier`, `extremePoints_convexHull_subset` and `mem_frontier_of_mem_extremePoints`; add isometry-invariance of `IsMinimiser`.
2. **Arithmetic.** Hand-roll `EisensteinInt` from the `GaussianInt` template (Euclidean domain, hence UFD).
   - Prove **r(M) ≤ 6·τ(M)**. This is uniform in p and needs no mod-3 case split: each rational p^e ∥ M allows ≤ e + 1 associate choices, because p has ≤ 2 prime factors up to association since N(p) = p².
   - Then prove **τ(M)⁹ ≤ C·M** using `Nat.factorization` and a finite product over primes < 512 (log₁₀C = 62.6).
   - The doc's sharper 6·∏_{p≡1}(e+1) bound is optional.
3. **Geometry**, replacing Steps 3–4. Let U := ⋃_{x∈X}(x + F₀), so |U| = (√3/2)·n because these are disjoint translates of a fundamental domain (`IsAddFundamentalDomain`).
   - (Ω1) Lemma 3a via `IsAddFundamentalDomain.lintegral_eq_tsum`: (π/4)·D(n)² ≤ (√3/2)·n.
   - (Ω2) Brunn–Minkowski for U and −U: |(U − U)/2| ≥ |U|. After the linear map T⁻¹, U is a finite union of unit squares, so the **Hadwiger–Ohmann box induction** proves it (no Knothe map, no C¹ inverse functions). This is the one heavy lemma.
   - (Ω3) Polar support bound for **any** bounded measurable S: |S| ≤ ½∫₀^{2π} h_S(θ)₊² dθ. Proof: S ⊆ {r·u_θ : r ≤ h_S(θ)}, then use `integral_comp_polarCoord_symm`. No convexity needed.
   - (Ω4) h_{(U−U)/2}(θ) ≤ ½(D·cos δ(θ) + √3), where δ(θ) is the angular distance to the set Φ of directions of ext(P) − ext(P), with N := |Φ| ≤ k².
   - (Ω5) ∫cos²δ ≤ 2π − π/N², using Jordan's inequality (`Real.mul_le_sin`) and a union bound on arcs. No sorting or Jensen needed.
   - (Ω6) Combining: πD²/(8N²) ≤ (√3π/2)·D + 3π/4, so N ≥ √(D/10), so **k ≥ (M/100)^{1/8}**.
   - (Ω7) Since 6·τ(M) < (M/100)^{1/8} for M > 10^575 (explicit but irrelevant under `∀ᶠ`), the conclusion k > r(M) ≥ |S_diam| follows. Also n large ⇒ M large, because (√3/2)·n ≤ (π/4)(D + √3)².

   Route Ω avoids Pick, Rosenthal–Szász, Steiner, perimeter, arc-length nets, polygon vertex ordering, fan triangulation, the |ext K| ≤ 2k lemma and Jensen. The cost is a weaker exponent (M^{1/8} instead of M^{1/4}), which is irrelevant under `∀ᶠ`. To get exponent 1/4 back, optionally prove N ≤ 2k with the doc's arc argument (Lemma 4.4) applied to conv(X − X).

   Compared with the doc's Route 3b-II' plus Lemma 4, Route Ω needs one heavy measure-theoretic lemma (box Brunn–Minkowski) instead of three (polygon collar, Knothe Brunn–Minkowski, fan-triangulation area).

**Remaining open items:**
- global optimality of all 14 configurations, which every conditional h(n) = ⊤ above relies on;
- a symbolic proof of the extra-equation identities for n = 25, 27, 35, 36 and of the n = 27 cubic (strong numerical evidence only).
