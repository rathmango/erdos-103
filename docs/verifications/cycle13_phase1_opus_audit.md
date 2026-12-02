# Cycle 13 Phase 1: Independent Verification and Go/No-Go Audit for `n = 11` (`h 11 = ⊤`)

**Role:** Verifier (independent audit), read-only except for this report.
**Branch:** `research/cycle13`, on top of `86b1e4d` (v1.2.0).
**Audited material:**
- `docs/debates/cycle13_abduction_debate.md` (the debate)
- `experiments/probe_n11_caged.py` (the probe)
- `experiments/results/cycle13_n11_diagnostics.json` (the probe JSON)
- the Phase 1 brief

**Audit scripts:** kept outside the repo under `<local-audit-dir>/c13_phase1_audit/` (`s1`–`s9`); they are referenced by name below.
**as_of for every `[V]`:** 2026-11-30 UTC (runs between 09:30Z and 12:00Z).

---

## 0. Verdict

**The ground truth holds. The Route 5 algebra holds. The caged minimum `1/(2 sin(π/18))` is reproduced numerically, with margin +0.01193 and nothing caged below `D₁₁`. One case is decisive, `m = 8` with the antipodal matching `T03`. Uncaged, that case is tight exactly at `D₁₁` (zero margin). It can be closed only through caging. Its certificate size has not been measured.**

**Recommendation:**
- **GO** on the analytic Route 5 Lean foundation (all `n ≥ 4`).
- **GO** on the analytic eliminations for `m ≤ 4` and `m ≥ 9`.
- **NO-GO for now** on committing to a full `n = 11` formalization (`m = 5..8`). The 3,000-box gate has not been measured by anyone, me included.
- My estimate `[E]` is that `T03` would exceed 3,000 boxes under a naive interval branch-and-bound. A separate local certificate around the `D₁₁` configuration would be needed, plus first-order (LP/Farkas) box exclusion. `m = 7` has about half the margin the debate claims.

| # | Item | Result |
|---|---|---|
| 1a | `D₁₁`, quartic `9X⁴ − 90X³ + 132X² − 6X + 19`, irreducibility, largest root | **PASS** `[V]` (independent core, 90-digit Krawczyk, blind PSLQ) |
| 1b | Rational witness `minDiam 11 ≤ 2867455/10⁶` | **Claim true, but the stored witness is INVALID AS SERIALISED** `[V]`. A serialisation bug in `probe_n11_caged.py` writes reduced numerators over a fixed `rat_Q`, which produces duplicate points and `min d² = 0`. I built independent valid witnesses at `Q = 10⁷` and `Q = 10⁸`. |
| 1c | Nothing beats `D₁₁` | **PASS** `[V]`. 4,000 starts found 1,198 basins; the best is `D = 2.8674545004`. |
| 2a | Pocket corners of the rattler | **Conclusion PASS, details corrected** `[V]`. There are 3 distinct corners and **all escape**. The triple corner's gap is **199.958°, not 183.255°**. The probe's 3 listed corners contain only 2 distinct points. A third corner (three struts, no cable) is missing from the debate. |
| 2b | Quadratic-arc escape and `u_deg + c_deg ≥ 3` (`n ≥ 4`) | **PASS** `[V]` (symbolic identities plus case analysis) |
| 2c | Any Route-5-caged 11-point set with `D ≤ 2.867455`? Is the caged minimum `1/(2 sin(π/18))`? | **None found; minimum confirmed numerically** `[V]` (evidence, not proof). 336 solves of a weak-caging MPCC search (a relaxation of Route 5) gave 46 LP-verified caged sets. The best is **strictly caged at `D = 2.8793852415718…`** (`D²` a root of `X³ − 9X² + 6X − 1`), margin +0.01193. |
| 3a | Exactly 4 minimal spanning step-{3,4} thrackle orbits `T00..T03` | **PASS** `[V]`. The debate's "39 orbits / 10 survivors" is **not reproduced** under any symmetry convention. |
| 3b | Crossing-chord angle `θ ≥ 4 arcsin(1/(2D))`; Lens-Jensen `12 D sin(π/18) = 5.9751 < 6` | **PASS, both tight** `[V]` |
| 3c | Orbit minima | `T00` 2.949269 ✔; `T01` hull-only 2.879385 ✔; `T02` + 3 interior 2.879385 ✔; **`T03` + 3 interior = `D₁₁` exactly (zero uncaged margin)**. The probe JSON orbit minima are wrong (under-optimised). |
| 3d | Leaf deduction "all 8 hull vertices of `T03` have `c_deg = 1`" | **LOGIC GAP** `[V]`. It holds only if the actual cable graph *equals* the minimal sub-thrackle. The `D₁₁` basin itself has a 7-cable graph containing `T03` in which 4 vertices have `c_deg ≥ 2`. |
| 4a | Hull-size table, `m = 4..7` | The **"true unconstrained" values are NOT minima** `[V]`: explicit configurations beat each one. **The caged `m = 7` value `√(5+2√3)` is not the minimum either**: a strictly caged hull-7 set has `D = 2.89952449` (`D²` a root of `9X⁴ − 90X³ + 123X² − 21X + 1`). Every value is still above `D₁₁`, but the `m = 7` margins are **+0.0238 uncaged and ≤ +0.0321 caged**, not +0.0419. |
| 4b | 3,000-box gate | **`[U]` (unmeasured)**. `[E]` high explosion risk for `T03`; moderate-to-high for `m = 7`. See §7. |

**Independence (I2.c):** **L2-reduced.**
- The proposer is a different model family, so this would otherwise approach L3.
- But the brief stated the expected answers, and I read the debate and probe before running my checks. That violates I2.b and is why the level is reduced.
- Several checks were made blind to the proposer's numbers:
  - the core was re-derived from my own multi-start, without project coordinates;
  - PSLQ was run blind (no target polynomial supplied);
  - the thrackle enumeration and every optimiser are my own code.

  These items are marked *(blind)*.

---

## 1. Ground truth for `n = 11`

**[V1] Core and quartic (blind).**
- **Source.** `s1_n11_search.py` (4,000 SLSQP starts; no project coordinates) produced a `D₁₁` basin. I fed its 10-point rattler-free core to my own polish, Krawczyk and LP pipeline (re-used Cycle 6 audit tools).
- **Structure:**
  - 12 struts + 6 cables = 18 edges = `2·10 − 2`;
  - rank 17/17 (augmented 18/18);
  - exactly one self-stress, with the correct signs (struts in `[−1.341, −0.168]`, cables in `[0.154, 0.182]`);
  - LP margin `t* = 0.15386`;
  - one rattler, no passengers.
- **Polish and enclosure.** Newton residual `7.1e−89`. Square subsystem Krawczyk **PASS** at `r = 1e−60`.
  - `X = D₁₁² = 8.222295311686450687267559672714334870390717870834…`
  - `D₁₁ = 2.867454500369003359448492764825049763784…`
- **Blind `mpmath.findpoly` (degree 4)** returns `[9, −90, 132, −6, 19]`, exactly the claimed quartic. The residual at my 90-digit `X` is `1.5e−81`.
- **sympy:** the quartic is irreducible over ℚ and stays irreducible over ℚ(√3). Its real roots are `1.82732` and `8.22230`, so `X` is the largest real root.

**[V2] Adversarial search.**
- 4,000 starts (uniform, disc and Gaussian seeds) found 1,198 distinct basins, distinguished by `D²` and distance spectrum.
- **No basin lies below `D₁₁`.** The best is `D = 2.86745450037` (relative error `3e−16`).
- 1,072 basins (1,301 hits, all hull 8) lie in `[D₁₁, D₁₁ + 6.6·10⁻⁷]`. These are `D₁₁` variants that differ in the rattler's position, which is why they count as distinct spectra; the upper end is a run that did not fully converge.
- The next distinct value is **`2.879385241571818 = 1/(2 sin(π/18))`** to 15 digits.
- Scope: one optimiser family (SLSQP), 4,000 starts. This is evidence, not a proof.

**[V3] Rational witness.**
- **The claim `minDiam 11 ≤ 2867455/10⁶` is TRUE.** Independent exact `Fraction` witnesses (uniform scale `λ` slightly above 1, then rounding to the grid):

  | Grid | `λ` | `min d² − 1` | `cap² − max d²` |
  |---|---|---|---|
  | `Q = 10⁸` | `1 + 2·10⁻⁸` | `+2.468e−8` | `+2.531e−6` |
  | `Q = 10⁷` | `1 + 1.2·10⁻⁷` | `+1.199e−7` | `+6.109e−7` |

  Both are written as explicit `(num, den)` pairs to `n11_rational_witness_Q1e8.json`.
- **The stored witness in `cycle13_n11_diagnostics.json` is invalid as serialised.**
  - Reading `rat_pts_num[k] / rat_Q` literally gives **duplicate points** (`[10000001, 0]` appears at indices 1 and 9), with `min d² = 0` and `max d² = 5.670`.
  - Cause: lines 138–141 and 199 of the probe. The probe builds `Fraction(round(x·Q), Q)`; Python reduces the fraction to lowest terms; the probe then stores only `.numerator` and drops the reduced denominator.
  - The in-memory assertions at lines 148–149 passed, because they act on the unreduced `Fraction` values, so the probe's printed check is genuine. Only the artifact is broken.
  - **Fix:** store `[[num, den], …]`, or store `int(p * Q)` (exact, since `p·Q` is an integer).
  - The Lean file must take its witness from a corrected artifact, not from this JSON.

---

## 2. Rattler pocket and Route 5

**[V4] Pocket.**
- In the `D₁₁` basin the rattler's free region is a small curvilinear polygon with Chebyshev radius **`0.0523104`** (this matches the probe's `0.05231036`).
- Dense sampling found the constraints on its boundary to be one cable circle and four strut circles.
- Intersecting the active pairs (and triples) gives **three distinct corners**:

  | Corner | Active contacts | Max angular gap of blocking vectors (struts `q − p`, cable `p − q`) | Escape? |
  |---|---|---|---|
  | triple (`v₂`, `v₆` struts + `v₇` cable in the debate's labels) | `u = 2, c = 1` | **199.958°** (residual `1.2e−81`) | yes (open cone) |
  | strut `v₁₀` + cable `v₇` | `u = 1, c = 1` | 259.958° | yes |
  | **three struts, no cable** (not on `∂B(v₇, D)`) | `u = 3, c = 0` | 240.000° | yes |

- In the probe JSON, the corners for `(2, 7)` and `(6, 7)` are **the same point** `(1.45015, 1.17782)`, which is the triple corner. So "three corners on the cable circle" is really two points.
- The strut-only corner is missing from the debate.
- The 183.255° figure is not reproduced. Flipping the sign convention gives 199.958° again, and an all-`q − p` convention gives 280.04°.
- **Every corner escapes.** No position of the rattler in its pocket cages it, so this basin gives no counterexample to Route 5.

**[V5] Route 5 algebra (sympy, symbolic).**
- **Quadratic arc.** Let `u = (p − q_c)/D`, with the strut partner `q_s = p − u` collinear, and `α = (D+1)/(4D²)`. Then:
  - `‖p(t) − q_c‖² = D² + t²(1 − D)/2 + α²D²t⁴`, so the cable shrinks strictly for small `t ≠ 0` whenever `D > 1`.
  - `‖p(t) − q_s‖² = 1 + t²(D − 1)/(2D) + α²D²t⁴`, so the strut grows strictly.
- The linear-cone identities hold.
- The case analysis showing that `u + c ≤ 2` always leaves a strict or quadratic escape is complete for `n ≥ 4` (`D > 1`).
- This sharpens the debate's counterexample: the pocket corners have `u + c ≤ 2`, or `u + c = 3` with a gap above 180°.

**[V6] Rattler-free `D₁₁` variants.** Every rattler-free `D₁₁` basin from `s1` (`s2_cage_check.py`) has at least one vertex with an open escape: a `c = 0` vertex with gap 240° or 360°, or a `u = 0, c = 1` vertex. **None is weakly caged.**

---

## 3. Thrackles and lemmas

**[V7] Thrackle enumeration (blind; `s4_thrackles.py`, `s4b_counts.py`).**
- Definitions: chords on 8 convex points; compatible means sharing an endpoint or interleaving; spanning means covering `ℤ/8ℤ`; minimal means every chord has an endpoint of degree 1.

| Allowed steps | Labelled spanning / minimal | D8 orbits spanning / minimal | Rotation orbits spanning / minimal |
|---|---|---|---|
| all `{1,2,3,4}` | 569 / 65 | 50 / 8 | 72 / 9 |
| `{2,3,4}` | 481 / 57 | 43 / 7 | 61 / 8 |
| **`{3,4}`** | 193 / 25 | **20 / 4** | 25 / 4 |

- The 4 minimal step-{3,4} D8 orbits are **exactly `T00, T01, T02, T03`** as stated in the brief ✔.
- **The debate's "39 dihedral orbits of minimal spanning thrackles, 10 surviving (22, 25, 26, 27, 28, 33, 34, 36, 37, 38)" does not match any convention above.** The nearest counts are 43 (spanning, steps ≥ 2) and 20 (spanning, steps {3,4}).
- The discrepancy does not hurt the proof plan: every spanning thrackle contains a minimal one, so lower bounds on the 4 minimal orbits cover all 20.
- It does matter for item 3d.

**[V8] 3d: leaf-deduction logic gap.**
- The debate says that in `T03`/"Orbit 38", *all 8 hull vertices have `c_deg = 1`*. It then infers `u_deg ≥ 2` at every hull vertex and `|E₁| ≥ 13`.
- That inference is valid only if the actual cable graph *equals* `T03`. When the actual graph strictly contains `T03`, the leaves of `T03` can have `c_deg ≥ 2`.
- Concrete instance: one `D₁₁` basin from `s1` has a 7-cable hull graph `[(0,3),(0,4),(2,6),(3,6),(1,6),(3,7),(1,5)]`. It contains `T03` and has hull `c_deg = (2,2,1,3,1,1,3,1)`.
- Caging deductions must therefore use the **actual** cable graph (20 step-{3,4} orbits) or only use constraints that are monotone under adding cables. Pure distance lower bounds do reduce correctly to the 4 minimal orbits.

**[V9] Lemmas (`s5_lemmas.py`, `s5b_lens.py`).**
- **Crossing chords.** Two crossing diametral chords between unit-separated endpoints in a set of diameter `D` subtend angle `≥ 4 arcsin(1/(2D)) = 40.16814°` at `D = 2.867455`. The numerical minimum is 40.16814°, so the bound is **tight**.
- **Lens-Jensen.** The maximum length of a convex 6-edge chain from `v_a` to `v_b` inside one half-lens (two 60° arcs of radius `D`) is **5.975140 = 12 D sin(π/18) < 6**. The bound is tight, attained by equal turning. For 7 edges the maximum is 5.9818 < 7.
- So every diametral chord on an 8-gon hull has cyclic step 3 or 4 ✔.
- *Note:* a first version of my test let chains spiral and self-intersect and reported 17.2. I fixed the parametrisation (monotone edge directions, total turn ≤ π) before quoting these numbers.

**[V10] Orbit minima (`s6_orbits.py`).**
- Setup: hull 8-gon in CCW order with convexity margin `1e−4`; cables of the orbit equal to `D`; every other pair in `[1, D]`; `k` interior points kept strictly inside. 300 starts per row, 257–288 feasible.

| Orbit | `k = 0` (hull only) | `k = 3` (no caging) | Brief | Probe JSON |
|---|---|---|---|---|
| `T00` | 2.94926877 | 2.94926877 | ≈ 2.9493 ✔ | 2.9604 ✘ |
| `T01` | **2.87938524** | 2.94758377 | 2.879385 ✔ | 2.9753 ✘ |
| `T02` | 2.68033769 | **2.87938524** | ≈ 2.8794 ✔ | 2.9138 ✘ |
| `T03` | 2.58430544 | **2.86745450 = `D₁₁`** | — | 2.8701 ✘ |

- `T01` hull-only equals `1/(2 sin(π/18))` to 8 digits, which is consistent with an analytic 9-gon-chain proof (not proved here).
- **`T03` + 3 interior points has uncaged minimum exactly `D₁₁`.** The `D₁₁` configurations realise `T03`, so **`T03` can be eliminated only through caging.**
- The probe JSON's orbit minima are all too high and therefore unreliable as lower-bound evidence (20–25 starts per orbit).

---

## 4. Minima by hull size (`s7_hull.py`, `s7_check.py`, `s7_cage.py`)

**[V11]** Minimum `D` of 11-point unit-separated sets with **exactly `m` extreme points** (CCW `m`-gon, the other `11 − m` points strictly inside with margin `1e−4`). 250 starts per `m`; minimisers re-validated with `ConvexHull`, exact normalisation and the minimum turn angle.

| `m` | Debate "true unconstrained" | **This audit (explicit feasible config)** | Margin over 2.867455 | Debate "caged" |
|---|---|---|---|---|
| 3 | > 3.50 | 3.63304324 | +0.766 | > 3.50 |
| 4 | 3.38313225 | **3.30951455** | +0.442 | infeasible < 3.5 |
| 5 | 3.07768354 (`√(5+2√5)`) | **3.06244741** | +0.195 | 3.09110021 |
| 6 | 3.01006687 | **2.95782413** | +0.090 | 3.06604411 |
| 7 | 2.90931291 (`√(5+2√3)`) | **2.89121370** | **+0.0238** | 2.90931291 ✘ (strictly caged 2.89952449 found, §5) |
| 8 | — | 2.86745450 (`D₁₁`) | 0 | 2.87938524 ✔ (§5) |
| ≥ 9 | 2.87938524 | Reinhardt lower bound `1/(2 sin(π/18)) = 2.879385`; analytic | +0.01193 | — |

- **Every debate "unconstrained" value for `m = 4..7` is beaten by an explicit configuration**, so none of them is the minimum.
- The conclusions survive: every `m ≤ 7` minimum stays above `D₁₁` without caging. But the margins are smaller: `m = 7` has **+0.0238 (0.83%)** instead of +0.0419, and `m = 6` has +0.090 instead of +0.143.
- The debate's `m = 7` "unconstrained" value `√(5+2√3)` equals the *caged* hull-7 minimum (see §5). The column appears to have been filled from caged runs.
- **Degeneracy.** For `m = 5, 6, 7` the minimiser has 1–2 interior points pressed against a hull edge (clearance `5e−5`, which is the imposed margin). These values are infima over the closed polygon and are not attained with strictly interior points. A branch-and-bound must work on the closed region. Under `h < ⊤`, the frontier-equals-extreme-points lemma excludes edge points, but it does not raise the infimum.
- **Not caged.** The `m = 6` and `m = 7` minimisers are not weakly caged: the edge-pressed interior point has `u = 3, c = 0` and a gap of about 235°.

**[V12] Arithmetic of the analytic eliminations.**
- **`m ≥ 9`:** `18 D sin(π/18) = 8.96271 < 9` ✔. For `m = 10` and `m = 11` the Reinhardt bounds are 3.196 and 3.513.
- **`m = 4`:** with Oler, `A ≤ D²/2`, and `P ≤ πD` (or the sharper `P ≤ (2 + 4 sin 15°)D`), the right-hand side is 10.25 (10.10) < 11 ✔. The debate's figure is 10.136; the conclusion is the same.
- **`m ≤ 3`:** `D − 2/D = 2.16997 < minDiam 8 = 1/(2 sin(π/14)) = 2.24698` ✔. This is arithmetic only; the generalized `dist_le_diam_sub_two_div` lemma itself is `[L]`.

---

## 5. Caged minimum (weak-caging MPCC; `s3_caged_min.py`)

**Method.**
- *Weak caging* at `p` means `0 ∈ conv({q − p : strut} ∪ {p − q : cable})`.
- A Route-5-caged vertex (no strict escape) is weakly caged, by Gordan's alternative. So the weakly caged minimum is **at most** the truly caged minimum, which makes this search conservative for the plan.
- It is formulated as complementarity-constrained minimisation: multipliers `a_ij, c_ij ≥ 0` with `a·(d² − 1) ≤ ε` and `c·(D² − d²) ≤ ε`, per-vertex balance `Σ a(x_j − x_i) − c(x_j − x_i) = 0`, normalisation `Σ(a + c) = 1`, and `ε` continuation `10⁻² → 10⁻⁸`.
- Every result is re-verified by an independent LP at contact tolerance `10⁻⁶`.
- Seeds: uniform, Gaussian, and the `D₁₁` basin perturbed by `σ = 0.05` and `σ = 0.15`. The perturbed seeds test whether deforming the `D₁₁` core can cage the rattler.

**[V13] Results.**
- 336 solves; half of them were seeded near `D₁₁`. **46 ended weakly caged at all 11 vertices** (LP-verified).
- The **best weakly caged `D` by hull size**:

  | Hull | 5 | 6 | 7 | 8 | 9 |
  |---|---|---|---|---|---|
  | Best `D` | 3.458614 | 3.314875 | 2.899524 | **2.879385** | 2.995016 |

- **No weakly caged configuration has `D ≤ 2.867455`, or even `D < 2.879385`.** The `D₁₁`-perturbed seeds never produced a caged set below `1/(2 sin(π/18))`.

**Best configurations** (polished in `s11_polish7.py` by Gauss–Newton at 50 digits on the active contact system; strictness re-checked in `s10_caged_detail.py`):

| `D` (50-digit polish) | Hull | Struts / cables | Worst per-vertex gap | Exact `D²` | Contains |
|---|---|---|---|---|---|
| **2.8793852415718167681** = `1/(2 sin(π/18))` | 8 (turns 40°: a regular 9-gon minus one vertex) | 16 / 7 | **140.000°: strictly caged** | root of `X³ − 9X² + 6X − 1` (irreducible) | `T01`, `T02`, `T03` |
| 2.89578703 | 8 | 13 / 6 | 180.000° (boundary, not strict) | — | `T03` |
| 2.8995245 | 8 | 17 / 5 | 164.36°: strictly caged | as below | `T02` |
| **2.8995244889600786484** | **7** (minimum turn 24.29°, interior clearance 0.0996) | 17 / 5 | **168.57°: strictly caged** | largest root of **`9X⁴ − 90X³ + 123X² − 21X + 1`** (irreducible); polish residual `8.6e−50` | — |
| 2.9093129 = `√(5+2√3)` | 7 | 19 / 4 | 159.90°: strictly caged | — | — |

**Findings:**
- **Brief item 2 is confirmed numerically.** The smallest weakly caged 11-point set found is strictly caged at `D = 1/(2 sin(π/18)) = 2.87938524157`, with margin **+0.011930 over the cap 2.867455**, which matches the debate.
  - This is evidence (a multi-start MPCC search), not a proof.
  - Weak caging is a relaxation of Route 5 caging, so if anything the search is biased towards *lower* values. That strengthens the negative finding.
- **The debate's caged `m = 7` value `√(5+2√3) = 2.90931` is not the minimum.** An exactly polished, **strictly caged** configuration with exactly 7 extreme points has `D = 2.89952448896` (`D²` is quartic, see the table).
  - The `m = 7` caged margin is therefore **≤ +0.0321**, not +0.0419.
  - The uncaged `m = 7` infimum 2.89121 (§4) is a lower bound for it.
- **The near-minimal caged configurations at hull 8 contain `T03`** (2.879385, 2.895787, 2.899937). So `T03`-with-caging is exactly where the 0.4% margin is attained: the hardest region of the certificate.

**Coverage `n_unknown`:** 290 of 336 solves did not end weakly caged (they converged to non-caged points or failed). They are reported here, not dropped. The caged minima for `m = 5, 6` are poorly sampled (my best values, 3.459 and 3.315, sit above the debate's 3.091 and 3.066), so those are `[U]` for me.

---

## 6. Abduction on the anomalies (I3)

| Anomaly (neutral fact) | Hypotheses | Discriminating evidence | Status |
|---|---|---|---|
| A1: the stored witness has duplicate points | (a) arithmetic bug in the witness construction; (b) serialisation bug (reduced fraction, fixed denominator); (c) null: the JSON was hand-edited or truncated | The probe source (lines 138–141 vs 199) and the in-memory asserts (lines 148–149) | **(b) confirmed**: `Fraction` auto-reduction plus storing only `.numerator`. (a) killed (the asserts pass in memory; my independent witnesses are valid). (c) killed (the JSON matches the code path). |
| A2: triple-corner gap 183.255° vs 199.958° | (a) different vector sign convention; (b) gap measured at a nearby non-exact point; (c) different corner; (d) null: transcription slip | Recomputed under both conventions (199.958° both times); 90-digit corner (residual `1.2e−81`); all three corners enumerated | (a) killed; (c) killed (no corner has 183.255°); (b)/(d) open `[U]`. Harmless: every reading is above 180°. |
| A3: "39 / 10 orbits" vs 4 minimal | (a) different symmetry group; (b) counted non-minimal or including other steps; (c) enumeration bug on one side; (d) different compatibility definition | Counts under D8, rotation and labelled conventions; steps {1..4}, {2..4}, {3,4} | (a) killed (no convention gives 39 or 10); (b) partly (43 and 20 are the nearest); (c)/(d) `[U]`, since no proposer code is in the repo (the probe enumerates steps ≥ 3 and finds 4). The plan should use **4 minimal / 20 spanning**. |
| A4: probe orbit minima 2.96 / 2.98 / 2.91 / 2.87 vs mine | (a) under-optimisation (20–25 starts); (b) different constraint set; (c) mine are infeasible | My minimisers re-checked (all constraints to `1e−8`, ≥ 257 feasible of 300 starts) | (a) most likely. (c) killed (explicit feasible configs). |
| A6: the weakly caged minimum (2.879385) sits only 0.4% above `D₁₁`, and every near-minimal caged hull-8 set contains `T03` | (a) structural: `T03` is the natural cable pattern of near-optimal 8-gons; (b) selection: the seeds near `D₁₁` bias the search towards `T03`; (c) artifact: the MPCC prefers configurations rich in contacts | An earlier smoke run that used only uniform and Gaussian seeds also reached 2.879385 (hull 8); the 9-gon-minus-vertex structure is exact (turns 40°, cubic `D²`) | (a) supported; (b) and (c) not excluded for the ordering of runner-up configurations. The minimum value itself is reproduced from unbiased seeds and by the independent `s1` basin at 2.879385241571818. |
| A5: debate `m = 4..7` "unconstrained" minima beaten | (a) the column was filled from caged or symmetric ansatz runs; (b) too few starts; (c) my "hull = m" constraint is weaker than intended | My configs have exactly `m` extreme points (`ConvexHull`, minimum turn 22–120°); edge-pressed points are strictly interior by `5e−5` | (c) killed. (a) supported for `m = 7` (equals the caged value). (b) plausible for `m = 4..6`. |

---

## 7. Go/No-Go: what closes analytically and what needs a certificate

**[V] facts behind the assessment:**
- **`m ≤ 3`, `m = 4`, `m ≥ 9`:** analytic with the stated inequalities (§4, V12). Low risk. *GO.*
- **`m = 8`, `T00`:** the hull-only minimum 2.949269 has margin +0.082 with no interior points, so it is a hull-only problem in 9 dimensions (`2·8 − 3 = 13` coordinates, minus 5 cable equations, plus `D`). *Likely a small certificate.*
- **`m = 8`, `T01`:** the hull-only minimum is exactly `1/(2 sin(π/18))`, margin +0.01193. It probably has an analytic proof by the 9-gon/Reinhardt chain argument, since the value is reproduced to 8 digits. **Not proved here** `[U]`.
- **`m = 8`, `T02`:** needs the 3 interior points (hull-only 2.680 < `D₁₁`). Uncaged margin +0.01193.
- **`m = 8`, `T03`:** **uncaged margin 0.** It must use caging. Hull parameter space: 13 − 4 cable equations + `D` = **10 dimensions**.
- **`m = 7`:** uncaged margin +0.0238 (0.83%); caged margin ≤ +0.0321. Hull space: 11 − (≥ 4 cables) + `D` ≈ **8 dimensions**, plus a packing-exclusion test for 4 interior points.
- **`m = 5, 6`:** uncaged margins +0.195 and +0.090; hull space ≈ 5 dimensions (`m = 5`: 7 − 3 cables + `D`) and ≈ 7 dimensions (`m = 6`: 9 − 3 + `D`), with coarse margins. *Plausible within budget, provided the interior-cell cover works.*

**[E] Certificate-size estimate.**

*Drivers:*
- the dimension of the box space;
- the margin, relative to the Lipschitz constant of the exclusion test;
- whether the margin is zero anywhere.

*Estimate:*
- **`T03`:** the packing-exclusion margin is **zero at the `D₁₁` hull**. Moreover the witness cap 2.867455 exceeds `D₁₁` by only `5.0e−7`, so the `D₁₁` configuration lies inside the region that must be refuted.
- A naive rational-interval branch-and-bound in 10 dimensions around such a point does not terminate with a fixed box budget. Boxes near the `D₁₁` hull never become excludable by packing; they need contact-topology (caging) reasoning.
- **Prediction:** `T03` exceeds 3,000 boxes (I would expect 10⁵ or more) **unless** the work is split into:
  1. a separate local certificate. By Krawczyk/LP stress uniqueness, every configuration with `D ≤ 2.867455` near the `D₁₁` hull is the `D₁₁` core up to `O(10⁻⁶)`, and in it the rattler escapes from every corner of its pocket (gaps of 199.96°, 259.96° and 240°, each a robust angular margin of about 20° or more).
  2. a global search away from that neighbourhood, using first-order (LP/Farkas-certificate) box exclusion rather than plain interval evaluation.

  Even with that split, staying within 3,000 boxes in 10 dimensions is uncertain.
- **`m = 7`:** a positive 0.83% margin in about 8 dimensions is finite but tight. **Moderate-to-high risk** of going over 3,000 boxes with interval evaluation alone.
- **`T02` + 3 interior** (margin 0.4%, interior points coupled): **moderate-to-high risk**.

**Flags (as the brief requested):**
- **`T03` is likely to explode** as specified.
- **`m = 7` is at risk**, with a margin 43% smaller than the debate assumed.
- **The actual box count is `[U]`.** Neither the probe nor this audit implements a sound box-exclusion test. I recommend a Phase 1b box counter (Python, sound rational exclusion, `T03` and `m = 7` first) **before** any `m = 5..8` Lean work.

---

## 8. Open unknowns (`n_unknown = 6`)

1. The 3,000-box gate: never measured.
2. The source of the 183.255° gap figure.
3. The source of the "39 / 10 orbits" count.
4. An analytic proof that the `T01` hull-only minimum is `1/(2 sin(π/18))`.
5. A proof (rather than search evidence) that the caged minimum is `1/(2 sin(π/18))`; also the caged minima for `m = 5, 6`, which my search sampled poorly.
6. The generalized `dist_le_diam_sub_two_div` lemma used for `m ≤ 3` (`[L]`).

**Next step.**
1. Fix the witness serialisation.
2. Formalize the Route 5 foundation (GO).
3. Build the sound `T03` and `m = 7` box counter.
4. Re-gate on the measured count.

**Hygiene note (I7.d).** This report passes `assay lint`. A tree-wide `assay lint` (2026-11-30) reports 111 **pre-existing** hits in other files, among them a home path at line 9 of `docs/verifications/cycle12_opus_audit.md` and in two `experiments/*.py` scripts. They are outside this audit's write scope and were left untouched; they should be cleaned before any visibility change.
