# Cycle 9 Independent Verification Audit — Claude Code Opus 5.5 (fallback verifier)

**Task:** `task_e60711ce8634` (dispatch `ctx_a9be145dd419`). **Date:** 2026-11-30.

**Scope:** branch `research/cycle9`, uncommitted working tree on top of `68d3a18`. `main` stays frozen at `151464d8`.

**Repository changes:** this report is the only file I wrote. All scratch work (the comparator project copy, scripts and data) is outside the repo.

**Evidence:** `/Users/mingyu/.gemini/antigravity-cli/brain/650225bf-f616-4c63-a573-d42aa4b9dc26/scratch/c9_claude_audit/`

| Path | Contents |
|---|---|
| `lean/` | `AxiomEnv.lean`/`.out`, `build.log`, `compile_summary.txt`, `comparator.log` (official), and `Challenge9.lean`, `comparator9.json`, `mk_challenge9.py`, `cmp9_comparator.log` (extended v1.1). Also `lean_tables61.json`, the tables parsed from the Lean source. |
| `n53/` | `seeded_basin.py`, three basin rounds, and the certified configurations `n53_fixed.json` (the Cycle 9 record), `n53b_fixed.json` and `n53c_fixed.json` (**my new record**) |
| `n91/` | `n91_adv.py` (independent adversarial search), `adv_run1.*` (1200 trials) |
| `cone/` | `cone_check*.py`, `cone_arc.py` (exact stress test of the 120° cone construction), and `n91_twelve.py`/`_out.json` (exact audit of the 12 LG polytypes) |
| `n109/` | counterexample to A₂-disk optimality at a = 3 |

---

## Verdict: **CONDITIONAL PASS**

- The Lean work, the n = 91 claims and the cone proof **pass**.
- The headline n = 53 record is certified but **superseded (E1)**.
- **C1:** the DiskRelease "infinite family" is in practice non-vacuous only at a = 2.
- Terminology fixes are needed (W1–W4).

| Item | Verdict |
|---|---|
| A1 `lake build` (7234 jobs) and fresh `lake env lean` of all 17 files | **PASS**: 0 errors and 0 warnings outside Challenge's 4 intentional `sorry`s. |
| A2 Environment-wide axiom scan | **PASS**: 584/584 public non-internal `Erdos103.*` constants (DiskRelease 17, Triplet61 132, Caging 9, …) use only a subset of `[propext, Classical.choice, Quot.sound]`. There is 0 `sorryAx`, 0 `Lean.ofReduceBool`, 0 `native_decide`. Triplet61's kernel `decide` certificates (e.g. `table61B_pairs_ok`) are axiom-free. |
| A3 Official `comparator.json` | **PASS — 6/6 kernels**, 48,064 declarations; v1.0 is unchanged. |
| A3+ **Extended v1.1 comparator** (scratch) | **PASS — 6/6 kernels**, 48,368 declarations. It covers **22 theorems**: the 8 from Cycle 8, the 11 new Cycle 9 headlines, and `a2DiskCard_one/two/three`. |
| A4 Faithfulness of DiskRelease and Triplet61 | **PASS** (proofs re-derived; tables verified). Caveat **C1** and wording issues **W1–W4**. |
| B1 n = 53 lock-in record (51.2602259528027) | **Certified** (Krawczyk, t* > 0, all 5 joint pockets). **E1:** I found and certified **D² = 51.22424119102396** (ΔD² = −0.0360). |
| B2 n = 91 adversarial: can D² < csc²(π/30) be achieved? | **Not beaten**: 0/1143 independent trials. 28 trials converged *exactly* to csc²(π/30), several from non-30-gon starts; the best non-30-gon basin is 92.108. |
| B2 The 12 dihedral S₅ LG polytypes | **PASS** (exact in ℤ[ζ₃₀]): 180/15, rank 179/179, t* > 0, pairwise E(2)-separated, sqSum clusters 4+4+2+2. Caveat **W1**: the clusters are **not** homometric. |
| B3 120° cone proof (i)–(iv) | **PASS**: analytic re-derivation plus an exact exhaustive check for k = 1..6 (all k! permutations). Class counts are 1, 1, 1, 3, 12, 60 = max(1, (k−1)!/2). The arc bound is tight, so "closed arc" is essential (**N3**). |

---

## Part A — Lean 4

### A1–A3 Build, axioms and comparators

- **Build and compiles:** `lake build` finishes in 7234 jobs. Fresh per-file compiles of `Challenge`, `Solution`, `Erdos103` and the 14 modules print 0 messages, apart from Challenge's 4 `sorry` warnings.
- **Axioms:** `AxiomEnv.lean` scans the whole environment with `Lean.collectAxioms`: 584 public constants, `BAD count = 0`. A forbidden-token scan of the new and modified files finds only the docstring text "`sorry`-free".
- **Official comparator:** all 6 kernels accept (Lean paranoid, lean4lean, nanoda, con-leche, con-ron, Lean default), with 48,064 declarations. That count is identical to `main` and to Cycle 8.
- **Extended v1.1 comparator (scratch copy outside the repo):**
  - `Challenge9.lean` builds on the v1.0 definitions plus verbatim copies of `unitNeighbors`, `sqSum`, `a2DiskCoords`, `a2DiskCard` and `a2Disk`. Each copy is elaborated under the same `open scoped …` as in its source; note that Caging now opens `Classical`.
  - It restates 22 theorems with `sorry`, and the unmodified `Solution.lean` passes all 6 kernels against it (48,368 declarations).
  - So the lean4lean, nanoda, con-leche and con-ron kernels independently check the heavy kernel-`decide` tables of Triplet61 and the A₂-disk counts.
  - **Recommendation:** adopt this as the v1.1 challenge after the Palomar freeze.

### A4 DiskRelease.lean (read in full)

- **Diameter:**
  - The pair ±(a+1, a−1) has norm (a+1)² + (a+1)(a−1) + (a−1)² = 3a²+1. With ‖u‖ ≤ R for all points, this gives diam = 2√(3a²+1) exactly.
  - `isSeparated'_a2Disk` holds: N(dx, dy) ≥ 1 for (dx, dy) ≠ 0.
- **Escape vector:** ⟨p_a − q, p_a⟩ = 3a² − (3a/2)(x+y) = (3a/2)(2a − x − y). I re-derived this independently, so w = p_a is a closed-half-plane escape iff x + y ≤ 2a.
- **The x + y ≤ 2a bound:** use 4N = 3s² + t² with s = x+y, t = x−y.
  - If s = 2a+1, then 12a + t² ≤ 1, which is impossible for a ≥ 1.
  - If s ≥ 2a+2, the left side is already too large.
  - The bound *fails at a = 0* (e.g. (1, 0)), so the hypothesis `1 ≤ a` is necessary and used.
  - Nit **N1:** the "parity" step t ≠ 0 is not needed; the bound holds for every t.
- **No diametral partner:** ‖p_a‖ = √(3a²) < √(3a²+1).
- **Collinear bridges:** the points with x + y = 2a give ⟨·⟩ = 0. These are the collinear degree-2 bridges of Cycle-8 n = 55, handled by Caging's second-order term.
- **Counts:** `a2DiskCard_one/two/three` = 19/55/109 match my independent enumeration, and `sq_le_a2DiskCard` is correct (the [0,a]² box).
- **Caveat C1 (non-vacuity of `h_eq_top_of_minDiam_a2DiskCard_eq`):** the theorem is a valid implication for every a ≥ 1, but its hypothesis minDiam n_a = 2√(3a²+1) is known or strongly expected to be **false** except possibly at a = 2.
  - *a = 1 (n = 19):* false rigorously. P₂ has diameter csc(π/12) = 3.8637 < 4.
  - *a = 3 (n = 109):* false numerically. A quick run found a valid unit-separated set with D² = **111.41076** < 112 (checked at 50 digits; `n109/`). 9 of 48 trials beat 112.
  - *a ≥ 3 in general:* c_{n_a} = 0.380, 0.360, 0.229, 0.042, 0.228, 0.057 for a = 3..8, far below the c ≈ 0.45–0.58 of nearby best-known values.
  - So "infinite family" should be worded as a family of *conditional* statements. The only plausibly non-vacuous instance is n = 55.
- **Docstrings:** accurate apart from C1 and N1. `minDiam_55_le` and `h_55_eq_top_of_minDiam_eq` are faithful.

### A4 Triplet61.lean (read in full)

- **Tables:** `table61A/B/C` parsed from the source equal the JSON polytypes #0/#1/#2 *as sets* (61 distinct vectors each, entries in {−1, 0, 1}). I audited those polytypes in exact arithmetic in Cycle 8.
- **Exact arithmetic:**
  - `D61 = 1/sin(π/24)`, and `csc_pi_div_24_sq` proves D61² = 16 + 10√2 + 8√3 + 6√6.
  - `gram4Step` gives the exact 4cos(mπ/12), m = 0..7. `norm4` is the correct expansion of 4‖Σc_je_j‖², with a = 4s₀+4s₄, b = 2s₁+4s₃−2s₅+2s₇, c = 4s₂, d = 2s₁+2s₅−2s₇; I re-derived it and it is also proven in Lean.
- **Certificates:** `checkStrut` and `checkCable` accept only exact equality or a strictly positive *sound* lower bound (`lo1000_le`). `checkAllPairs` covers all 1830 pairs.
- **Linear independence:** `q4_toReal_injective` is a correct ℤ-linear-independence proof of (1, √2, √3, √6) by mod-3 descent.
- **Polarisation:** `sqSum` is the *ordered* double sum, and the identity Σ_{u,v}‖u−v‖² = 2nΣ‖u‖² − 2‖Σu‖² is proven. So `sumQ4` = 4·sqSum = 8 × the unordered sums of Cycle 8. That matches: 87840 + 45384√2 + 32208√3 + 24888√6 = 8 × (10980, 5673, 4026, 3111).
- **Separating invariant:** `pairCountSq` (ordered pairs at d² = r) is proven E(2)-invariant. At d² = 3+√3 it gives 0/72/24, which equals 2 × my Cycle-8 exact unordered multiplicities 0/36/12.
- **Headline theorems:** `minDiam_61_le` and `exists_three_noncongruent_61_equal_diam` are unconditional and non-vacuous. `three_le_h_61_of_minDiam_eq` is conditional; the hypothesis is open, and no better configuration was found in Cycle 8.
- **W1 ("homometric"):**
  - The module docstring, the `exists_three…` docstring and the n = 91 notes call `config61A`/`config61C` "homometric diastereomers" or "homometric in sqSum".
  - *Homometric* means equal multisets of pairwise distances. This very file proves A and C are *not* homometric: `pairCountSq` at 3+√3 is 0 vs 24. They only share sqSum; in fact they share Σd^{2k} for k ≤ 5 (Cycle 8).
  - Suggested wording: "sqSum-degenerate" or "isospectral in Σd² (through Σd¹⁰)".
- **W2:** "8 consecutive 48th roots of unity" is inaccurate. e_j = ζ₄₈^{2j+1} are the 8 consecutive *odd* 48th roots, i.e. ζ₄₈·ζ₂₄^j.

### A4 Caging.lean addition

- `three_mul_interior_card_le_sum_unitNeighbors` is correct: it sums `three_le_unitNeighbor_card_of_interior` over the interior vertices, and the degree sum is nonnegative elsewhere. It holds under `h n < ⊤`.
- **W3:** the parenthetical "(equivalently, at least (3/2) times the interior vertex count of unordered unit struts)" is garbled. Intended: "equivalently, #unit struts ≥ (3/2)·#interior vertices", because Σ_p deg(p) = 2·#struts.
- The file now opens `Classical`. That is harmless for the existing statements, and the v1.1 comparator confirms identical elaboration.

---

## Part B — numerics and mathematics

### B1 n = 53 lock-in record and further improvement

| | D² | stressed core | s/c | over | rank | t* (Σcables = 1) | Krawczyk r = 1e-60 | free points | min ρ_joint |
|---|---|---|---|---|---|---|---|---|---|
| Cycle 9 claim (`cycle09_lockin`) | **51.26022595280269748934** | 48 | 89/9 | 4 | 93/93 | 0.01023 | PASS (extra residual ≤ 8.8e-90) | rattlers 18, 40; passengers 35, 36, 37 (all released) | 1.194e-3 (v18) |
| my round 1 | 51.23927916706510536105 | 52 | 90/13 | 1 | 101/101 | 0.00492 | PASS | rattler 27 | 9.19e-4 |
| **my round 2 (new best)** | **51.22424119102396190703** | 52 | 89/13 | 0 | 101/101 | 0.00054 | PASS (square system) | rattler 27 | **1.356e-2** |

- **The claim is confirmed exactly:**
  - n_core = 48, 5 free points, s_core = 89, c_core = 9, over = 4.
  - t* > 0. My normalisation differs from the probe's; theirs = mine × the cable-stress sum.
  - The 90-digit polish agrees with `51.2602259528027`.
  - The lock-in sweep did keep all four Cycle-8 E2 records: its `old_D2` values equal my certified values.
- **Joint pockets of the claimed record:**
  - I re-verified the file's recentred centres and `rho_joint_independent` at 90 digits, covering all core–free and free–free pairs for both ≥ 1 and ≤ D. The worst slack is −5.4e-14, i.e. **binding at equality in double precision**; Cycle-8 F1 is still open.
  - There is **no** `rho_joint_independent_safe` field in the JSON, so the rounded-down "safe" radius was not stored.
  - The free pairs (35, 36) and (37, 40) are near-diametral. At their individual Chebyshev centres, 35 and 36 would violate the diameter by 0.103. Only the *joint* radii (0.00435 and 0.0200) are valid; my bracket check on individual pockets confirms this.
- **E1 — n = 53 is improvable:**
  - `seeded_basin.py` was given 240 trials per round: perturbation with relocation, deletions from n = 54, and insertions into n = 52.
  - Round 1 found 51.2392792. Round 2 from that found **51.2242412** (c₅₃ = 0.48755). Round 3 found nothing lower.
  - Both are certified as in the table, with pocket brackets: Chebyshev inradius of v27 ∈ [0.013561, 0.013659].
  - Neighbours n = 52 and 54 (seeded with the new n = 53) did not improve in 270 trials each.
  - **Action:** replace the n = 53 record. Coordinates are in `n53/n53c_fixed.json`. The landscape at n = 53 is clearly not converged, and only 1–2 of 240 trials find each new basin.

### B2 n = 91 (k = 5)

- **Independent adversarial search** (`n91_adv.py`): 1200 trials, 1143 completed, over 6 seed families.
  - Families: random disk; Reuleaux triangle of width 10.4; shifted A₂ cut; 27/28/29/31-gon outer ring with A₂ interior; LG vacancy/interstitial defects (1–4 outer points moved inside); elliptic or rounded-hexagon random.
  - Each trial ran a progressive-diameter "billiard" compression (penalty + L-BFGS, D from 10.6 → 9.35), a pruned SLSQP polish verified over all 4095 pairs, re-polishing until stationary, and 5 monotone basin-hopping kicks.
  - Results by family:

    | seed family | best D² |
    |---|---|
    | random disk | **91.5231309678** |
    | shifted A₂ | **91.5231309678** |
    | defects | **91.5231309678** |
    | elliptic random | **91.5231309678** |
    | Reuleaux | 92.3368 |
    | 27–31-gon | 92.5558 |

  - **0 trials beat D₃₀² = 91.52313096777**, and 28 hit it to 1e-7.
  - The hits are genuine LG polytypes (ids 0, 1, 2, 4, 5, 7, 9 by distance spectrum), reached from non-30-gon starts.
  - The best non-30-gon basin is 92.1081 (c = 0.420).
- **Conclusion:** no evidence for D(91)² < csc²(π/30). That agrees with the project's 0/32, with Lubachevsky–Graham (1997) and with Packomania. Carbon High's k = 5 crossover prediction is not supported.
- **The 12 dihedral S₅ polytypes** (`n91_twelve.py`, exact in ℤ[ζ₃₀]/Φ₃₀):
  - Each file configuration equals my construction P₅(perm) up to E(2), with registration error 2e-15.
  - For all 12: exactly **180** pairs with d² = 1 and **15** with d² = csc²(π/30) (exact equality of the reduced elements). No pair lies below 1 or above D. **rank 179/179**, over = 15, **t\* = 1/15 > 0** (uniform cable stress; the file's 0.000721 is another normalisation).
  - The exact distance multisets are **pairwise distinct**: no two are homometric, and the minimum L1 difference of multiplicity vectors is 192. So all 12 are pairwise E(2)-incongruent.
  - The exact sqSum clusters are {0,1,4,5}, {8,9,10,11}, {2,3}, {6,7}, i.e. **4+4+2+2**.
  - With W1 applied: these clusters are sqSum-degenerate, not homometric.

### B3 120° cone proof (Cycle-10 CurvedHex)

I re-derived every step analytically and then tested it exhaustively in exact arithmetic (ℤ[ζ₆ₖ]/Φ₆ₖ) for **k = 1..6 and all k! permutations** (1 + 2 + 6 + 24 + 120 + 720 configurations).

- **(i) |P_k(π)| = 1 + 3k(k+1):**
  - The ring-r selection changes exactly when m ≡ s (mod k) for s ∈ S_r, so it changes 6r times per cycle, and the 6r selections are distinct.
  - Cross-ring distinctness follows from (ii).
  - Exact check: every reduced point vector is distinct. **Holds.**
- **(ii) Unit separation:**
  - Set m₁ = 0 and Δ = m₂ = qk + ρ. Matched residues have b − a = c_t·k with c_t ∈ {q, q+1}: c_t = q iff α_t ≥ ρ. The difference |u_b − u_a| = 2 sin(πc/6) ≥ 1, and it vanishes for c ∈ {0, 6}.
  - In units h = 60°/k, the nonzero terms lie at positions p (angle = h·(3k/2 + qk/2 + p)):
    - matched terms: p ∈ [ρ, k−1] ∪ [k/2, ρ−1+k/2];
    - pure terms (residues in S_{r₂} \ S_{r₁}, never negative because the S_r are nested): p = (q−3)k/2 + ρ + β.
  - For every q = 0..5 the spread is ≤ 2k−1 steps, i.e. the arc is ≤ 120° − 60°/k. The bound is attained at q = 0 and q = 5.
  - Exact check: all |w_t| ≥ 1. The maximal arc width observed equals the bound exactly: 90°, 100°, 105°, 108° for k = 2..5. Every pair with ≥ 2 nonzero terms has |y − x| > 1 strictly, and every unit pair has exactly 1 nonzero term.
  - Edge cases: **r₁ = 0** gives one window, so the arc is ≤ (k−1)h. **k = 1** has ≤ 1 term per pair. **c_t = ±3** gives w = −2u_a, which is covered. **Δ ≥ 3k** (q ≥ 3) is covered by q = 3..5.
  - **Holds.**
- **(iii) Diameter:**
  - All vectors in a window lie within an arc of < 60°. So adding any window vector strictly increases the norm (2⟨s, u⟩ + 1 > 0), and |x| ≤ |Σ_window| = R_k with equality **iff** x is a full window, i.e. ring k.
  - Exact check: the points of norm R_k are exactly the 6k ring-k points (a regular unit-side 6k-gon). There are exactly 3k diametral pairs, all antipodal with midpoint 0.
  - **Holds.**
- **(iv) Classification:**
  - Congruences fix 0, the common midpoint of all diametral pairs, and preserve the π-independent outer 6k-gon, so g ∈ D₆ₖ.
  - Unit edges change the ring index by ≤ 1, by (ii). Every ring-r point has a ring-(r−1) unit neighbour: drop the residue-π_r term. So graph distance from 0 equals r.
  - An inter-ring unit edge has exactly one nonzero term, the pure +u_b with b ≡ π_r (mod k). So **no unit edge between rings r−1 and r has a direction outside {u_{ck+π_r}}**; this was checked exactly for all edges.
  - D₆ₖ acts on residues by t ↦ s ± t. Exact check: classes, computed by testing all 12k elements of D₆ₖ, coincide with the D_k orbits. The counts are **1, 1, 1, 3, 12, 60**: max(1, (k−1)!/2), where D_k acts freely for k ≥ 3, and for k = 2 the action on ℤ/2 has order 2.
  - **Holds.**
- **N2 (formalisation notes):**
  - The proof needs nested S_r, which rules out pure negative terms. It also needs the window representation of each point to be unique, which follows from (i)–(ii).
  - For k = 2 the "dihedral group of ℤ/2ℤ" acts as a group of order 2, not 4.
- **N3:** because the arc bound is attained, the formal statement must use a *closed* arc of width 120° − 60°/k < 120°; strictness comes from 60/k > 0.

---

## Findings and recommendations

1. **E1 (records):** replace n = 53 with D² = **51.22424119102396** (`n53c_fixed.json`; certified). Run more than 500 seeded trials per n before declaring a "lock-in"; the 52-seed sweep missed this basin.
2. **C1:** reword the DiskRelease docstrings. The family is conditional. Its hypothesis is false at a = 1 (P₂, csc(π/12) < 4) and numerically false at a = 3 (D² ≤ 111.41 < 112), and only a = 2 (n = 55) is plausibly non-vacuous.
3. **W1:** replace "homometric" with "sqSum-degenerate" (or "Σd²-isospectral") in Triplet61 and in the n = 91 cluster notes. Neither the n = 61 nor the n = 91 configurations are homometric.
4. **W2/W3/N1:** fix the "consecutive 48th roots" wording, the Caging degree-sum parenthetical, and the unnecessary parity step.
5. **F1 (carried over):** store rounded-down `rho_joint_independent` values. They are binding at equality, and the slack at 90 digits is −5.4e-14 at n = 53.
6. Adopt the scratch `Challenge9.lean` (22 theorems; passes all 6 kernels) as the v1.1 comparator challenge after the freeze.
