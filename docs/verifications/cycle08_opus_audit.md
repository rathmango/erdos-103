# Cycle 8 Independent Verification Audit — Claude Code Opus 5.5 (fallback verifier)

**Task:** `task_835708046fb7` (dispatch `ctx_63474c58166d`). **Date:** 2026-11-30.

**Scope:** branch `research/cycle8`, working tree on top of `151464d`. `main` stays frozen at `151464d8b74e12284ff6d11a2a4de154be4bcd6c`.

**Repository changes:** this report is the only file I wrote. No Lean, Python, JSON or metadata file in the repo was modified. All scratch checks ran in an isolated copy outside the repo.

**Evidence and scripts:** `/Users/mingyu/.gemini/antigravity-cli/brain/650225bf-f616-4c63-a573-d42aa4b9dc26/scratch/c8_claude_audit/`

| Path | Contents |
|---|---|
| `lean/` | `AxiomEnv.lean`/`.out` (environment-wide axiom scan), `AxiomNew.*`, `Challenge8.lean` and `comparator8.json` (extended comparator), `cmp8_comparator.log`, `comparator.log`, `build.log`, `compile_summary.txt` |
| `a1_c8*.json`, `a5_c8.txt`, `b6_c8.txt`, `b7_c8.txt` | 90-digit polish, Krawczyk, core LP/rank, passenger release and pocket match for n = 51..62 |
| `c8_pockets.py`, `c8_pocket_ub.py` | true Chebyshev inradius brackets and independent `rho_joint_independent` |
| `n61_exact.py`, `n61_moments.py`, `n61_kswap.py`, `n61_mix.py`, `n61_rings.py`, `n61_relocate.py`, `n61_cong.py` | exact Q(√2,√3) audit of the n = 61 polytypes and the search for other polytypes |
| `n55_a2.py` | A₂-disk audit for n = 55 |
| `basin/`, `basin2/` | adversarial SLSQP basins (`a8_basin_c8.py`) and best configurations |
| `imp*_fixed.json`, `a1_improved_fixed.json`, `new62_pockets.json`, `newpk_*.json` | **improved n = 51, 56, 59, 62 configurations**: 80-digit coordinates, active sets and certificates |

---

## Executive summary

| Item | Verdict |
|---|---|
| A1 `lake build` and fresh per-file `lake env lean` (15 files) | **PASS**: 0 errors, 0 warnings, apart from Challenge's 4 intentional `sorry`s (lines 139/157/166/176). |
| A2 Axioms on **all** public declarations | **PASS**: a Lean meta-scan of the environment covers **434/434** public, non-internal `Erdos103.*` constants in 12 modules (Caging 8, DefectBridge 4, Eisenstein 85, …). All use only a subset of `[propext, Classical.choice, Quot.sound]`; there is no `sorryAx`, `ofReduceBool` or `trustCompiler`. No forbidden tokens appear in the new files. |
| A3 Official `lake comparator --paranoid --inadvisably-no-sandbox` | **PASS — all 6 kernels accept**, 48,064 declarations. This is identical to the Cycle-7 delta run on `main`, so the v1.0 challenge closure is unchanged. `Challenge.lean`, `Solution.lean`, `comparator.json`, `Defs.lean`, the toolchain, manifest and lakefile are byte-identical to `main`. |
| A3+ **Extended comparator (scratch)**: the 8 new main theorems restated over Mathlib-only definitions | **PASS — all 6 kernels accept**, 47,980 declarations. This independently kernel-checks Caging, DefectBridge and the new Eisenstein lemmas. |
| A4 Statement faithfulness, quantifier order and non-vacuity | **PASS**, with caveats C1–C2. |
| A5 Docstrings | **4 nits** (N1–N4): the Eisenstein module docstring is stale, there is minor wording in DefectBridge and Caging, and the promotional labels should be toned down. |
| B1 Certification of all 12 configurations (n = 51..62) at 90 digits | **PASS**: Newton to ≤ 1e-85, Krawczyk r = 1e-60 on every stressed core, extra residuals ≤ 1.6e-88, core LP t* > 0 everywhere, inactive core gaps > 0. |
| B1 Pockets and `rho_joint_independent` (10 rattler configurations) | **PASS**: all **37** pockets have a certified Chebyshev inradius bracket that contains the file value. Both the ≥ 1 and the ≤ D conditions were checked. **Minor FLAG F1**: the stored doubles are binding at equality (slack −1e-14 at 90 digits). |
| B1 Incidence 10/12 and 24/29; c_n | **PASS**, but this counts passengers as free points. **FLAG F2**: counting strict rattlers only gives 21/29 = 72.4%. |
| B2 n = 61: exact tables, 120/12, quartic, rank, t* | **PASS**, exact in Q(√2,√3). |
| B2 Incongruence of #0/#1/#2, symmetry and chirality | **PASS**, with **CORRECTION E1**: #0 and #2 have **identical** pairwise Σd⁶ (and Σd⁸, Σd¹⁰). They differ in the 6th *harmonic* moment \|Σ(z−c)⁶\|, from Σd¹² onwards, and in the exact distance spectrum. |
| B2 Other equal-diameter polytypes / beating csc²(π/24) | **None found**: exact k ≤ 3 swap BFS, all shell rotations and reflections, mixtures, single-point relocation, and 192 SLSQP basins. |
| B3 n = 55 (exact A₂, D² = 52, 6 rattlers) | **PASS**, exact. |
| B4 **Adversarial optimisation** | **ERROR E2 — 4 of the 12 claimed best values are beaten.** The improvements are **n = 62 (ΔD² = −0.2318)**, **n = 59 (−9.83e-3)**, **n = 51 (−2.71e-4)** and **n = 56 (−5.36e-6)**. Each new configuration is Krawczyk-certified with t* > 0 and positive pockets. The other 8 n, including n = 55 and n = 61, survive 192 trials each. A second round from the new n = 56/62 optima found nothing lower. |

---

## Part A — Lean

### A1–A3 Build, axioms and comparator

- **Build:** `lake build` completes (7230 jobs). Fresh `lake env lean` succeeds on `Challenge.lean`, `Solution.lean`, `Erdos103.lean` and all 12 `Erdos103/*.lean` files. Each prints 0 messages, except Challenge's 4 `sorry` warnings.
- **Axioms:** `lean/AxiomEnv.lean` iterates over `env.constants` and keeps every non-internal constant whose module starts with `Erdos103`, then runs `Lean.collectAxioms`. Result: 434 public constants, `BAD count = 0`. Private declarations are not exported under the module system, but they are covered transitively.
  - Explicit `#print axioms` was also run on the 12 new Caging/DefectBridge declarations, on `EisensteinInt.exists_card_divisors_pow_le`, `EisensteinInt.exists_card_normFinset_pow_le` and on the now-public `exists_extreme_inner_ge`. All give `[propext, Classical.choice, Quot.sound]`.
- **Official comparator:** all six kernels accept: Lean paranoid, lean4lean, nanoda, con-leche, con-ron and Lean default. The export count of 48,064 equals the Cycle-7 delta run, so the Cycle-8 additions do not touch the v1.0 closure.
- **Extended comparator (my addition, scratch copy only):**
  - `Challenge8.lean` contains the v1.0 definitions, a verbatim `unitNeighbors`, and the 8 statements with `sorry`. They are `dist_lt_diam_of_mem_interior`, `h_eq_top_of_closed_halfplane_escape`, `no_closed_halfplane_escape_of_interior`, `three_le_unitNeighbor_card_of_interior`, `h_eq_top_of_interior_deg_le_two`, `eventually_lattice_defect_linear_of_covolume_gt`, `eventually_a2_defect_gt_pow` and `eventually_lattice_defect_gt_pow`. The defect statements sit under `open scoped Classical`, as in the source.
  - The unmodified `Solution.lean` passes all 6 kernels against it (47,980 declarations).
  - So the statements elaborate identically from Mathlib-only definitions, and the full proof closure is accepted by the five kernels besides Lean's own. That closure includes `card_a2_on_sphere_le` and the two Eisenstein lemmas.
  - **Recommendation:** adopt this as the v1.1 challenge once the v1.0 freeze ends.

### A4 Faithfulness and non-vacuity

- **Caging.lean** (all proofs read):
  - `dist_lt_diam_of_mem_interior`: sound. It pushes p by r/2 away from q inside the interior ball, which lies in conv A ⊆ closedBall(q, diam).
  - `h_eq_top_of_closed_halfplane_escape`: sound. For t ∈ (0, δ), unit neighbours satisfy ‖p+tu−q‖² = 1 + 2t⟨p−q,u⟩ + t² > 1. That covers the collinear degree-2 bridges seen at n = 55. The margin δ handles all other pairs and the diameter. sqSum is quadratic in t, so it is strictly monotone on a subinterval, and `h_eq_top_of_release` applies.
  - Items 3–4 follow by the 0/1/2-neighbour half-plane construction (antipodal case → perpendicular w).
  - The 8th public declaration, `mem_interior_convexHull_iff_not_mem_frontier`, requires `p ∈ A`; that is correct.
- **DefectBridge.lean** (statements and proof skeletons read; the kernel checks the rest):
  - *Linear defect:* unconditional. It is **non-vacuous** because `exists_isMinimiser` (Minimiser.lean:97) gives minimisers for every n, and e.g. ℤ² (Δ = 1) gives a coefficient 1 − √3/2 − ε ≈ 0.134 − ε > 0. The constant 1 − √3/(2Δ) matches the isodiametric heuristic #(Λ ∩ X) ≲ πD²/(4Δ) with D² ≈ (2√3/π)n.
  - *`card_a2_on_sphere_le`:* I re-derived the bound independently. Put three concyclic A₂ points at u₁, u₁+a, u₁+b. Then the circumcentre times (1+2ω)·k lies in ℤ[ω], where a×b = (√3/2)k and |k| ≤ 2D²/√3. So u ↦ (u − y)(1+2ω)k injects C into `normFinset(3k²D²)` with 3k²D² ≤ 4D⁶ ≤ 12D⁶. The stated bound holds with slack.
  - *`eventually_a2_defect_gt_pow`:* the quantifier order is `∀ᶠ n, h n < ⊤ → ∀ A, IsMinimiser n A → ∀ f, n < (#off-lattice)^m`, as documented. The `∀ m ≥ 9` form follows trivially from m = 9, because a defect count k = 0 fails at m = 9 and k ≥ 1 is monotone in m.
  - *`eventually_lattice_defect_gt_pow`:* it uses Hermite (covol ≥ √3/2 under `hsep`) and splits into the equality case (isometric to A₂) and the strict case (linear defect, with `h n < ⊤` unused). Correct.
- **C1 (vacuity caveat):** `eventually_a2_defect_gt_pow`, `eventually_lattice_defect_gt_pow`, and Caging items 3–4 are implications from `h n < ⊤`. They would be vacuous if h(n) = ⊤ for all large n. That is open, exactly as for v1.0 items 3–4, so public summaries should keep the "if h n < ⊤" wording. The docstrings already do.
- **C2:** the defect theorems are stated for every isometry `f`, i.e. for "every isometric copy of Λ". That is the right reading, not a sup over f.

### A5 Docstring nits

- **N1** `Eisenstein.lean` module docstring: "Main results 1–4" ends at the r = 9 bound. It does not mention the new `exists_card_divisors_pow_le` / `exists_card_normFinset_pow_le` (arbitrary r), which DefectBridge uses with r = 250.
- **N2** `DefectBridge.lean` module docstring, item 2, says "any **off-lattice** center y". The theorem holds for arbitrary y, and its own docstring correctly says "ANY planar point (possibly off-lattice)".
- **N3** `Caging.lean` module docstring: "an **unconditional** structural obstruction … **whenever** `h n < ⊤`" contradicts itself. Suggested wording: "a structural obstruction valid for every n ≥ 2, conditional on `h n < ⊤`".
- **N4** Tone: labels such as "Breakthrough D-1/D-2" and bold "Unconditional & Non-Vacuous" should be toned down before any Palomar or editorial use (cf. the Cycle-7 editorial notes).

---

## Part B — numerics, n = 51..62

### B1 Certification of the 12 configurations (independent 90-digit pipeline)

The pipeline is the Cycle-5/6 code, with passengers set by the edge criterion. The probe's 40-digit D² values agree with mine to about 1e-39 for every n.

| n | D² (90-digit polish) | stressed core | s / c (core) | rank | over | t* (Σcables = 1) | Krawczyk | min core gap d−1 / D−d | free points (rattlers + passengers) | min ρ_core / min ρ_joint |
|---|---|---|---|---|---|---|---|---|---|---|
| 51 | 48.94322117476238573752 | 49 | 81/15 | 95/95 | 0 | 0.00527 | PASS | 7.72e-3 / 2.43e-3 | 13, 45 | 1.370e-3 / 1.370e-3 |
| 52 | 49.89930911679407248082 | 46 | 102/6 | 89/89 | 18 | 0.1314 | PASS | 0.515 / 0.124 | 35–40 | 2.284e-2 / 3.566e-3 |
| 53 | 51.26260792892823726464 | 50 | 84/14 | 97/97 | 0 | 0.00063 | PASS | 1.41e-3 / 2.43e-3 | 17, 23, 35 | 1.408e-2 / 1.408e-2 |
| 54 | 51.77814570926136671837 | 50 | 96/8 | 97/97 | 6 | 0.0230 | PASS | 7.90e-3 / 8.71e-3 | 37, 38, 41, 42 | 2.564e-3 / 2.564e-3 |
| 55 | 52 (exact) | 49 | 114/6 | 95/95 | 24 | 1/6 | PASS | 0.732 / 0.211 | 37–42 | 1.871e-2 / 4.362e-3 |
| 56 | 54.14064670794531829120 | 56 | 96/14 | 109/109 | 0 | 0.00432 | PASS | 7.95e-3 / 5.23e-4 | — | — |
| 57 | 54.95379148743155028737 | 54 | 93/14 | 105/105 | 1 | 0.00383 | PASS | 1.32e-3 / 2.84e-2 | 9, 21, 46 | 6.633e-3 / 6.633e-3 |
| 58 | 55.90120185685832619669 | 55 | 91/17 | 107/107 | 0 | 0.00017 | PASS | 6.84e-4 / 2.27e-3 | 7, 12, 36 | 3.110e-3 / 3.110e-3 |
| 59 | 57.35689054985684713392 | 56 | 98/13 | 109/109 | 1 | 0.0141 | PASS | 1.25e-4 / 1.69e-3 | 35 + passengers 30, 44 | 2.414e-3 / 2.414e-3 |
| 60 | 58.25141315293895279008 | 58 | 102/13 | 113/113 | 1 | 0.0129 | PASS | 6.52e-3 / 6.75e-3 | 11, 41 | 5.724e-3 / 5.724e-3 |
| 61 | 58.69548054098103742542 | 61 | 120/12 | 119/119 | 12 | 1/12 | PASS | 0.2175 / 0.0655 | — | — |
| 62 | 60.98910825719916002171 | 58 | 101/15 | 113/113 | 2 | 0.00243 | PASS | 1.29e-2 / 1.13e-3 | 5, 17 + passengers 40, 50 | 4.77e-4 / 4.77e-4 |

- **Krawczyk:** square or QR-pivoted gauge-fixed subsystem, radius 1e-60. The D² enclosures have width < 1e-48. On the certified box, the extra residuals of the overdetermined cores are ≤ 1.6e-88, which is consistency, not proof of exact equality.
- **t\* normalisation:** the probe's `t_star_core` uses a different normalisation. Dividing by its `cable_stress_sum` reproduces mine, e.g. n = 55: 0.0031447/0.018868 = 1/6; n = 61: 0.0013960/0.016752 = 1/12.
- **Passengers:**
  - At n = 59 and n = 62, the LP on the full active set gives t* = 0. The cause is the unstressable degree-1 edges (30,36), (44,46) and (35,40), (46,50). Removing those passengers gives the stressed cores above.
  - The probe lists them as "rattlers" with raw clearance 0, and its free-point sets match mine exactly.
  - Sequential release works for all four passengers.
- **Pockets, "true Chebyshev inradius":**
  - For each of the 37 free points I maximised f(x) = min_q min(|x−q|−1, D−|x−q|) over the core (SLSQP, 42 starts), giving a 90-digit lower bound.
  - For the upper bound I took the grid maximum plus h/√2 on the connected component of {f ≥ −h}. f is 1-Lipschitz, and the box was enlarged until f < 0 on its border.
  - Every file `rho_core_max` equals my lower bound to ≥ 10 digits and lies inside the bracket. Each pocket is a single enclosed component.
- **`rho_joint_independent`:**
  - Recomputed from the file's recentred centres as min(ρ_core, ½(d_ij−1), ½(D−d_ij)), with the 90-digit core. It matches the file to 8 digits for all 37.
  - Both conditions were checked, ≥ 1 and ≤ D, over core–rattler and rattler–rattler pairs.
  - The closest rattler–rattler pair is n = 58 (7, 36) with d − 1 = 0.904. The binding constraints are core contacts or near-diametral rattler pairs (n = 52/54/55).
  - **F1:** the stored doubles are binding *at equality*: the 90-digit slack is −8e-14 … −1e-14. For a strict certificate, store the radii rounded down, e.g. ×(1 − 1e-9).
- **Small consistency nit:** the probe's `pocket_audit` block and its `krawczyk_90dp` block use different active-set tolerances. At n = 51 the near-contact (35,45) at 7.5e-8 counts as a strut in one and not the other (82 vs 81). n = 62 has the same issue with (0,17) at 9.9e-7. No conclusion depends on it.
- **Incidence and c_n:**
  - c_n = √(2√3n/π) − D matches all 12 probe values to 6 decimals.
  - Configurations with free points: 10/12 = 83.3% for n = 51..62 (all except 56 and 61), and 24/29 = 82.8% for n = 34..62 (free-point-free: 37, 43, 48, 56, 61). Both reproduced.
  - **F2:** this counts passenger-only configurations. n = 44, 45 and 50 have passengers but no strict rattler, so the strict-rattler incidence is **21/29 = 72.4%**. Please state the convention.

### B2 n = 61 cyclotomic polytypes (exact arithmetic)

- **Exact arithmetic:**
  - Squared distances are aᵀGa with G_jk = cos((j−k)π/12), computed exactly as integer 4-tuples over (1, √2, √3, √6).
  - The exact form agrees with 120-digit coordinates to 1.9e-119.
  - D² = csc²(π/24) = **16 + 10√2 + 8√3 + 6√6**.
- **Struts, cables and gaps:** for all three tables there are exactly **120** pairs with d² = 1 and exactly **12** with d² = D². No pair lies below 1 or above D. The exact inactive gaps are d² − 1 ≥ 0.482362 and D² − d² ≥ 1.000000.
- **The quartic:**
  - x⁴ − 64x³ + 320x² − 512x + 256 is `sympy.minimal_polynomial(D²)` and is irreducible over Q.
  - Independent argument: D²'s four conjugates under √2 → ±√2, √3 → ±√3 are distinct, so its degree is 4.
  - The roots are 1.01733, 1.58879, 2.69840 and **58.69548**, so D² is the unique largest root.
- **Rigidity:** all three have rank 119/119, over = 12, rattlers 0 and **t\* = 1/12** (uniform cable stress).
- **sqSum (exact):** #0 = #2 = 10980 + 5673√2 + 4026√3 + 3111√6 (≈ 33596.43268041334); #1 = 10980 + 5124√2 + 4758√3 + 2928√6 (≈ 33639.63400288160).
- **Incongruence:** the exact distance multisets differ pairwise. #0 vs #1 differ in 79 distinct d² values, #0 vs #2 in 23 (e.g. d² = 2+√3: 12 vs 30; 3+√3: 0 vs 12), #1 vs #2 in 84. The multiset is an E(2) invariant that includes reflections, so the three are **pairwise incongruent rigorously**.
- **CORRECTION E1:**
  - #0 and #2 have *identical* shell structure (1, 6, 6, 6, 12, 6, 24 at the same radii), identical radial moments of every order, and **identical pairwise Σd², Σd⁴, Σd⁶, Σd⁸, Σd¹⁰**. The exact m6 is 9501930 + 6692469√2 + 5433912√3 + 3851343√6 for both.
  - They first separate at **Σd¹²** (Δ = −8687.44) and in the 6th harmonic centroid moment |Σ(z−c)⁶| = 818.5221 vs 823.8118.
  - Reason: for C₆-symmetric sets, the pairwise power sums up to degree 10 see only radial moments.
  - So "differ in m6" is true only if m6 means the harmonic moment. Please fix the wording.
- **Symmetry and chirality (exact up to 1e-9 tolerance):**
  - Each of #0, #1 and #2 has automorphism group **C₆**: rotations by 60°k, no reflections. All three are chiral.
  - #0 → #2 replaces only the 6-point inner ring R1 (r = 1), rotated by 15°. No isometry maps #0 to #2, so they are **diastereomers**.
  - #1's inner ring can be rotated by 30°. The result is exactly **mirror(#1)** (reflections at 45° + 60°k), i.e. its enantiomer, in the same E(2) class.
  - Hence 3 E(2) classes, 6 E⁺(2) classes. This confirms the "chiral diastereomer" description.
- **Search for other equal-diameter polytypes and attempts to beat D² = csc²(π/24):**
  1. **Exact k-swap BFS**, k ≤ 3:
     - Candidate set: the 6141 points Σc_je_j with c ∈ {−1,0,1}⁸ inside the closed disk of radius D/2. All 85,896 near-unit pairs were resolved exactly.
     - Every 61-subset of this set automatically has diameter ≤ D.
     - Every candidate conflicts with ≥ 2 points of each polytype. No valid 1-, 2- or 3-swap exists from any polytype, no unit-separated 62-subset was reached, and no 61-subset with diameter < D was found.
  2. **Shell-union rotations and reflections:** all 2^s − 1 shell unions, 96 angles on a 3.75° grid, ± reflection; i.e. "Ring-3 flips" and C₆ breaking. There are 2112, 1728 and 2304 valid moves, and every one reproduces one of the three known spectra. No new polytype.
  3. **Mixtures:** each of the inter-table moves #0↔#1 (36↔36), #0↔#2 (6↔6) and #1↔#2 (30↔30) is a single conflict-connected unit. With k ≤ 3 swaps excluded, no partial (C₆-breaking) mixture is valid. The combined 2×2 mixtures give only #0, #1 and #2.
  4. **Single-point relocation** (grid h = 0.01 plus SLSQP): the best clearance at any alternative position is −0.031 (≤ −0.024 after the Lipschitz correction), so no point can jump.
  5. **192 SLSQP basins** around #0 (noise 0.03/0.08/0.15 plus relocations): the best is 58.69548054 (142 hits), and none is lower.

  The search is limited to that candidate set and these move classes. Within that scope the claim "exactly 3 E(2)-classes at D = 1/sin(π/24)" holds, and nothing beats csc²(π/24).

### B3 n = 55

- The polished D² equals 52 to 90 digits.
- In A₂ coordinates (basis from a core strut), the 49 core points are integral to 1.8e-79. Centred at the lattice point (0, 0), they are exactly **A₂ ∩ disk(√13) minus its 6 norm-12 points**. The shell counts are {0:1, 1:6, 3:6, 4:6, 7:12, 9:6, 13:12}, against the full disk's 1+6+6+6+12+6+**6**+12 = 55.
- The 6 rattlers sit 0.109–0.133 outward from those norm-12 points, at radial norm 12.76–12.94. Each norm-12 point is the midpoint of a hull edge between two norm-13 points: a collinear degree-2 bridge, which is exactly the Caging item-2 mechanism.
- The exact 55-point A₂ disk is itself valid: min d² = 1, max d² = 52, 138 unit pairs and 6 diametral pairs.
- Cables: 6 antipodal norm-13 pairs, D = 2√13.
- Pockets: ρ_core = 0.018708 for all six; ρ_joint = 0.004362–0.004599 > 0. Both are verified above.
- **Adversarial:** 192 basins give best = 52.000000000000 (113 hits) and nothing lower.

### B4 Adversarial optimisation — ERROR E2

The spot-checks at n = 56 and 62 improved, so I ran `a8_basin` on **all 12 n**: 192 trials each, with perturbations of 0.03/0.08/0.15 plus random relocation of rattlers and 2 extra points. The 2-round results:

| n | claimed D² | best of 192 (round 1) | trials below claim | round 2 (192 trials from the new best) | verdict |
|---|---|---|---|---|---|
| 51 | 48.943221174762 | **48.942949699857** | 22 | — | **improved** |
| 52 | 49.899309116794 | 49.899309116794 | 0 (117 hits) | — | holds |
| 53 | 51.262607928928 | 51.262607928928 | 0 (110) | — | holds |
| 54 | 51.778145709261 | 51.778145709262 | 0 (76) | — | holds |
| 55 | 52 | 52.000000000000 | 0 (113) | — | holds |
| 56 | 54.140646707945 | **54.140641343994** | 27 | 0 below, 29 hits | **improved** |
| 57 | 54.953791487432 | 54.953791487432 | 0 (54) | — | holds |
| 58 | 55.901201856858 | 55.901201856859 | 0 (20) | — | holds |
| 59 | 57.356890549857 | **57.347059299069** | 1 | — | **improved** |
| 60 | 58.251413152939 | 58.251413152939 | 0 (69) | — | holds |
| 61 | 58.695480540981 | 58.695480540981 | 0 (142) | — | holds |
| 62 | 60.989108257199 | **60.757360216910** | 25 | 0 below, 107 hits | **improved** |

"holds" means only that this search did not beat the value. It is not a proof of global optimality.

Certification of the improved configurations uses the same 90-digit pipeline: active set at 1e-11, Newton, Krawczyk r = 1e-60, stressed-core LP, and pocket brackets.

| n | new D² (Krawczyk enclosure; first 22 digits) | ΔD² | new c_n (old) | stressed core | s/c | rank | over | t* | Krawczyk | min core gap d−1 / D−d | free points | min ρ_joint |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| 51 | 48.94294969985726802034 | −2.7147e-4 | 0.503113 (0.503093) | 49 | 80/16 | 95/95 | 0 | 0.00232 | PASS | 6.25e-3 / 1.04e-2 | rattler 13, passenger 45 (released) | 5.72e-6 (v45), 1.25e-2 (v13) |
| 56 | 54.14064134399385945254 | −5.3640e-6 | 0.500010 (0.500010) | 56 | 96/14 | 109/109 | 0 | 0.00473 | PASS | 1.38e-2 / 4.75e-3 | none | — |
| 59 | 57.34705929906924700378 | −9.8313e-3 | 0.492996 (0.492347) | 57 | 102/14 | 111/111 | 4 | 0.01273 | PASS (extra residual ≤ 1.5e-89) | 2.83e-4 / 5.22e-2 | rattlers 22, 35 | 2.47e-2 |
| 62 | 60.75736021690933013542 | **−0.23175** | 0.473599 (0.458748) | 56 | 101/12 | 109/109 | 3 | 0.00310 | PASS (extra residual ≤ 1.8e-89) | 2.52e-3 / 2.72e-3 | rattlers 5, 25, 38, 40, 44, 48 | 2.84e-3 |

For all four, the 90-digit polish (Newton residual ≤ 1e-85) leaves no pair with d < 1 or d > D beyond 1e-79 rounding. All pockets are single enclosed components with a certified Chebyshev bracket. Their |Aut| is 1.

- These are **valid unit-separated configurations with smaller diameter** than the Cycle-8 tables. The claimed n = 51, 56, 59 and 62 values are therefore **not** the best known, and the census, c_n, rattler and any n ≥ 51 statements must be updated. The 80-digit coordinates are in `imp51_fixed.json`, `a1_improved_fixed.json` (n = 56, 62) and `imp59_fixed.json`.
- The new n = 56 optimum has the same combinatorial counts as the old one (96 struts, 14 cables, 7 unit triangles, no rattlers), but it is a different rigid tensegrity, ΔD² = −5.36e-6. The old one is a strict local minimum (t* > 0) that is not the best.
- The new n = 62 configuration still has rattlers: a 56-point stressed core plus 6 free points (5, 25, 38, 40, 44, 48), with ρ_joint ≥ 2.84e-3. The new n = 51 and n = 59 configurations also still have free points, so the 10/12 incidence is unchanged.
- The probe's search clearly did not converge for these n. I recommend at least 1000 basin trials per n, seeded from the best n ± 1 configurations (add/delete point), before any census claim for n ≥ 51.

---

## Recommendations

1. **E2 (must fix):** replace the n = 51, 56, 59 and 62 records with the certified improved configurations, or better ones after a longer search. Re-derive c_n and the incidence statistics.
2. **E1 (wording):** for #0 vs #2, say "equal sqSum and pairwise power sums through Σd¹⁰; distinguished by the 6th harmonic moment |Σ(z−c)⁶|, Σd¹² and the exact distance spectrum".
3. **F1/F2:** store `rho_joint_independent` rounded down, and state the rattler-versus-passenger convention for the incidence figures.
4. **N1–N4:** refresh the Eisenstein, DefectBridge and Caging module docstrings, and tone down the promotional labels.
5. Consider a v1.1 comparator challenge containing the 8 Cycle-8 theorems; the scratch `Challenge8.lean` already passes all 6 kernels.
