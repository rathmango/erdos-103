# Cycle 10 Independent Verification Audit — Claude Code Opus 5.5 (fallback verifier)

**Task:** `task_d2ef94765c6c` (dispatch `ctx_3f24cba4faac`). **Date:** 2026-11-30.

**Scope:** branch `research/cycle10`, uncommitted working tree on top of `1724388`. `main` stays frozen at `151464d8`.

**Repository changes:** this report is the only file I wrote. All scratch work (the comparator project copy, scripts and data) is outside the repo.

**Evidence:** `/Users/mingyu/.gemini/antigravity-cli/brain/650225bf-f616-4c63-a573-d42aa4b9dc26/scratch/c10_claude_audit/`

| Path | Contents |
|---|---|
| `lean/` | `build.log`, `compile_summary.txt`, `AxiomEnv.*`, `comparator.log` (official), and the extended v1.2 challenge: `C10Base.lean`, `C10Hex.lean`, `Challenge10.lean`, `comparator10.json`, `cmp10_comparator.log`, plus `PS.out`/`PC.out` (term-level diff of the CurvedHex definitions) |
| `n127/` | 90-digit polish, Krawczyk and core LP for TOP #0/#1/#2 and the LG 36-gon control (`*_fixed.json`, `*_kraw.txt`, `*_core.txt`), plus `verify127.py` (joint pockets over all 8001 pairs, Welzl enclosing circle, E(2) spectra) |
| `adv/` | `n127_adv.py` (independent adversarial sweep) and its results |

---

## Verdict: **PASS with findings**

- The Lean work (CurvedHex and the Lattice upgrade), both comparators, and the numerical certification of TOP #0/#1/#2 and the LG control all **pass**.
- **E1:** my independent sweep **beats TOP #0**. The new certified record is **D² = 130.785497361590597991** (ΔD² = −0.2459), with **9 free points**.
- **V1:** `curvedHex_h_lower_bound` is vacuous for k = 6 and *provably* vacuous for k ≥ 10.
- **F1:** the stored "safe" pocket radii fail at the 1e-14 level.
- **F2:** the "~85% A₂-aligned" figure is not reproduced.
- Docstring nits N1–N4.

| Item | Verdict |
|---|---|
| A1 `lake build` (7236 jobs) and fresh `lake env lean` of all 18 files | **PASS**: 0 errors and 0 warnings outside Challenge's 4 intentional `sorry`s. |
| A2 Environment-wide axiom scan | **PASS**: 663/663 public non-internal `Erdos103.*` constants (CurvedHex 78, Lattice 6, …) use only a subset of `[propext, Classical.choice, Quot.sound]`. There is 0 `sorryAx`, 0 `ofReduceBool`, 0 `native_decide`. |
| A3 Official v1.0 `comparator.json` | **PASS — 6/6 kernels**, 48,066 declarations. That is +2 versus Cycle 9 (48,064): the refactored Lattice proof of `eventually_not_isMinimiser_of_covolume_gt` now goes through two new private helpers. The v1.0 signatures are unchanged. |
| A3+ **Extended v1.2 comparator (scratch)** | **PASS — 6/6 kernels**, 49,204 declarations. It covers **38 theorems**: 4 from v1.0, 8 from Cycle 8, 14 from Cycle 9, and 12 from Cycle 10 (6 `CurvedHex.*`, 5 top-level CurvedHex headlines, `eventually_uniform_not_isMinimiser_of_covolume_ge`). |
| A4 CurvedHex faithfulness | **PASS**: the definitions match P_k(π), the q = 0..5 cone bounds are re-derived, and the statements match my Cycle-9 exhaustive k ≤ 6 checks. **V1 (vacuity):** `curvedHex_h_lower_bound` is vacuous for k = 6 (numerically certified) and *provably* vacuous for every k ≥ 10. Docstring nits N1–N4. |
| A4 Lattice uniform theorem | **PASS**: the quantifier order is genuinely uniform, and both regimes were re-derived. |
| B1 TOP #0/#1/#2 and the LG control (all 8001 pairs, 90-digit Krawczyk, LP, E(2)) | **PASS**: every claimed D², core size, rattler set, strut/cable count and 2R_enc is reproduced. Krawczyk r = 1e-60 passes for all four, t* > 0, and all four are pairwise E(2)-distinct. |
| B2 Rattler pockets and enclosing circle | Pockets are **PASS**, with **FLAG F1**: the "safe" radii are not strictly safe; the worst-case margin is −6.8e-14 (TOP #1) and −2.1e-14 (TOP #2). The 2R_enc − D gaps of +0.2592/+0.2548/+0.2501 are **PASS**. The "~85% A₂-aligned struts" figure is **not reproduced** (**F2**). |
| B3 Adversarial sweep at n = 127 | **E1 — beaten.** 3 rounds, 1692 completed trials. The certified records are 130.8808265 → 130.7964086 → **130.7854974**, each with Krawczyk r = 1e-60, t* > 0, and 7, 7 and 9 free points with strictly safe joint pockets. The productive seed family was shifted off-grid A₂ cuts, refined by seeded basin hopping. |

---

## Part A — Lean 4

### A1–A3 Build, axioms and comparators

- **Build and compiles:** `lake build` finishes in 7236 jobs. Fresh per-file compiles of `Challenge`, `Solution`, `Erdos103` and the 15 modules print 0 messages, apart from Challenge's 4 `sorry` warnings (lines 139/157/166/176).
- **Axioms:** an environment scan with `Lean.collectAxioms` over 663 public constants gives `BAD = 0`. The forbidden-token scan of `CurvedHex.lean` and `Lattice.lean` is clean.
- **Official comparator:** all 6 kernels accept (Lean paranoid, lean4lean, nanoda, con-leche, con-ron, Lean default).
- **Extended comparator (my scratch "v1.2"):**
  - The single-file approach first failed with `Const does not match … CurvedHex.step`, later `… diamK`. This was a **harness artifact**, not a statement problem. Lean deduplicates auxiliary proofs (here `Nat.AtLeastTwo 3/6`) *within a module*. So in a single-file challenge `step` reused `a2Vec._proof_2`, and `diamK` must reuse `radiusK._proof_1` exactly as in `CurvedHex.lean`.
  - I split the challenge into three modules: `C10Base` (the v1.0 definitions), `C10Hex` (verbatim `unitDir`, `step`, `uVec`, `radiusK`, `diamK`, `winPt`, `layer`, `curvedHex`, `DihedralEquiv`, in source order) and `Challenge10` (the 38 statements).
  - A `pp.all` diff showed all 9 definitions **identical** to the solution's. The comparator then passed on all 6 kernels.
  - **Recommendation:** if the project adopts a v1.1/v1.2 challenge, use this module split. In particular, `radiusK` must precede `diamK`.

### A4 `CurvedHex.lean` (2198 lines; definitions, cone lemma, headline statements and docstrings read)

- **Definitions:**
  - `uVec k m` = unitDir(m·π/(3k)), i.e. the 6k-th roots.
  - `winPt π r m` sums `uVec k (m+j)` over j < k with π⁻¹(m+j mod k) < r, i.e. S_r = {π 0, …, π (r−1)}.
  - `layer` takes m ∈ [0, 6k), and `curvedHex` is the union over r = 0..k.
  - This is exactly the P_k(π) I tested exhaustively in exact arithmetic in Cycle 9.
- **`winPt_cone_zero` (q = 0..5):** I re-derived the positions in units of `step`.
  - Matched terms sit at t + (c+3)k/2, by `uVec_add_ck_sub`; pure terms at c·k + t; with c = q if t ≥ ρ and c = q+1 otherwise.
  - The `p₀` choices are ρ, k+ρ, 2k+ρ, 3k, then (7k/2 + ρ if 2ρ ≤ k, else 4k), then 4k+ρ.
  - All nonzero terms lie in [p₀, p₀ + 2k − 1]. The window is attained exactly at q = 0 and q = 5. The c ∈ {0, 6} terms are excluded by the filter `uVec … ≠ uVec t`, and `cOf ≤ 5` is enforced. The q = 4 split at ρ ≤ k/2 is necessary and correct.
  - With δ = (2k−1)/2·step < π/3, `norm_sum_cone_bounds` applies. This matches my Cycle-9 analysis: closed arc, tight bound.
- **Headline statements:**
  - `curvedHex_card`, `curvedHex_isSeparated` and `curvedHex_diam` (stated as `= diamK k`, which unfolds to 1/sin(π/(6k))) are faithful.
  - `curvedHex_congruent_iff` holds as Congruent ↔ ∃ s, ε with π′ = ±π + s.
  - `exists_dihedral_reps` is correct. Fibres have ≤ 2k elements, so |classes| ≥ k!/(2k). It only proves a *lower* bound on the number of classes, which is all that is used. Exactness (= (k−1)!/2 for k ≥ 3) is true (my Cycle-9 check, k ≤ 6) but not formalised.
  - `exists_curvedHex_family` is unconditional and non-vacuous for every k.
- **V1 — vacuity and sharpness of `curvedHex_h_lower_bound` / "factorial h lower bound for all k":** the hypothesis minDiam(n_k) = csc(π/(6k)) is
  - **false at k = 6:** TOP #0 is a certified valid 127-point set with D² = 131.0314 < 131.6461. Rescaling by (1 + 1e-12) leaves a 0.027 margin in D, so this is rigorous.
  - **provably false for every k ≥ 10 inside the project's own library.** `Bridge.pi_div_four_mul_minDiam_sq_le` gives minDiam(n)² ≤ (2√3/π)·n. At k = 10 that is 364.980 < csc²(π/60) = 365.090, and the gap grows: 437.76 < 441.69 at k = 11, and so on. Asymptotically csc² ≈ 3.648k² versus 3.308k².
  - **expected false for k = 7..9:** the LG c_n = 0.269, 0.179, 0.088 is far below the c ≈ 0.39 achieved at n = 127.
  - So the "∀ k ≥ 1" conditional is plausibly non-vacuous only for k ≤ 5, and non-trivial (> 1) only at k = 4 (3 ≤ h(61)) and k = 5 (12 ≤ h(91)). The docstrings should say so.
  - Suggestion: add a Lean lemma `curvedHex_not_minimiser_of_ten_le` from `pi_div_four_mul_minDiam_sq_le`; it is cheap and makes the caveat formal.
- **Docstring nits:**
  - **N1:** the module docstring claims "zero kernel `decide`". Trivial arithmetic `decide`s are used: `interval_cases k <;> decide` in `exists_dihedral_reps`, and `1 + 3*5*6 = 91` and `max 1 (4!/2) = 12` in the n = 91 corollaries. Say "no coordinate-level `decide`".
  - **N2:** the `curvedHex_isSeparated` docstring lists three claims, but the theorem states only item 1. Items 2–3 are `dist_gt_one_of_layer_gap` and `sub_eq_uVec_of_unit_interlayer`.
  - **N3:** the section header "Public Headline Theorems (`∀ k ≥ 1`, `n = 91`, and `n = 61`)" mentions n = 61, but the file has no n = 61 theorem.
  - **N4:** `curvedHex_diam`'s docstring says `= 1 / sin(π/(6k))`, while the statement says `= diamK k`. Consider stating the closed form directly, for challenge readability.

### A4 `Lattice.lean` — `eventually_uniform_not_isMinimiser_of_covolume_ge`

- **Quantifier order:** `∀ᶠ n, ∀ v₁ v₂, hsep → √3/2 + η ≤ covol → ¬∃ minimiser ⊆ Λ`. The threshold N₀ = max 200 (⌈B²⌉+1), with B = (5π√2 + 25π/4 + 1)/η, depends only on η, so the statement is **genuinely uniform**.
- **Covolume ≤ 2:** the Gauss-reduced basis has sinθ ≥ √3/2. So ‖b₁‖‖b₂‖ ≤ 2/(√3/2) ≈ 2.31, and with ‖b₁‖ ≥ 1 this gives ‖b₁‖ + ‖b₂‖ ≤ 3.83 ≤ 5. The existing BoxBM area bound with C = 5 applies uniformly.
- **Covolume > 2:** the strip count gives n ≤ (D‖b₁‖/Δ + 1)(D/‖b₁‖ + 1) ≤ D²/2 + 3D + 1, using ‖b₁‖ ≤ 2Δ and ‖b₁‖ ≥ 1. Together with D² ≤ (4/3)n (weaker than 2√3/π) and D ≤ √(2n), this gives (n−3)² ≤ 162n, hence n ≤ 167 < 200. Correct.
- **Non-vacuity:** the theorem is unconditional; minimisers exist by `exists_isMinimiser`. The v1.0 theorem `eventually_not_isMinimiser_of_covolume_gt` keeps its signature, and the official comparator accepts it.

---

## Part B — n = 127 (k = 6)

### B1 Independent 90-digit certification (all 8001 pairs)

| | D² (90-digit polish; agrees with the file to ≥ 18 digits) | stressed core | s/c | over | rank | t* (Σcables = 1) | Krawczyk r = 1e-60 (extra residual) | inactive gaps d−1 / D−d | free points | c₁₂₇ |
|---|---|---|---|---|---|---|---|---|---|---|
| TOP #0 `hop_b0_5` | **131.031380787858806377** | 121 | 227/23 | 10 | 239/239 | 3.7e-4 | PASS (≤ 7.3e-89) | 1.32e-6 / 1.14e-5 | 39, 41, 67, 73, 75, 110 | 0.386852 |
| TOP #1 `hop_b0_2` | 131.031732641973074283 | 122 | 225/23 | 6 | 241/241 | 3.7e-3 | PASS (≤ 5.8e-89) | 7.11e-7 / 7.48e-3 | 7, 39, 67, 73, 75 | 0.386836 |
| TOP #2 `hop_b0_0` | 131.035050172709180933 | 122 | 224/23 | 5 | 241/241 | 1.5e-3 | PASS (≤ 1.3e-88) | 2.16e-4 / 4.34e-4 | 7, 67, 68, 73, 75 | 0.386692 |
| LG 36-gon control P₆(id) | 131.646095643859881361 = csc²(π/36) | 127 | 252/18 | 18 | 251/251 | 1/18 | PASS (≤ 8.7e-89) | 0.147 / 0.0437 | — | 0.360033 |

- **Distances:** across all 8001 pairs at 90 digits, min d − 1 and max d − D are ≈ 0 (≤ 1e-79, the rounding of 80-digit storage). No pair violates either constraint.
- **Agreement with the file:** the active sets are unambiguous at my 1e-11 tolerance (the next gaps are ≥ 7e-7), and they agree with the file's 1e-6-tolerance sets (250/248/247 core equations). The probe's `t_star_core` equals mine × its `cable_stress_sum`.
- **The `ok: False` flags** in the JSON are the final SLSQP `success` flags, *not* certificate failures. Every Krawczyk certificate passes.
- **E(2)-distinctness:** the sorted 8001-distance spectra differ pairwise by ≥ 0.027 (TOP #1 vs #2) and ≥ 0.39 (any top vs LG), so all four are pairwise incongruent. All three tops have |Aut| = 1; LG has the 6 rotations (chiral).

### B2 Rattler pockets and the enclosing circle

- **True Chebyshev pockets:** these are my own SLSQP maximisation (90-digit lower bound) plus an adaptive-grid upper bound, for each free point against the stressed core.
  - TOP #0: [5.1426e-3, 5.27e-3], [3.2379e-4, 4.47e-4], [1.8123e-2, …], [6.3088e-3, …], [1.6938e-2, …], [4.6431e-4, 5.93e-4]
  - TOP #1: min 1.1973e-3
  - TOP #2: min 4.8151e-3
  - These equal the file's `rho_core_max`, and every pocket is a single enclosed component.
  - The free points are mutually far apart, so the joint radius equals the individual radius. The rattler counts 6/5/5 are **confirmed**, and all are free.
- **F1 — "safe" radii are not strictly safe:**
  - I placed simultaneous balls of radius `rho_joint_independent_safe` at the file's `recentered_xy` and checked every core–free and free–free pair at 90 digits against my polished core.
  - The worst-case margins are **TOP #0 +5.0e-14, TOP #1 −6.8e-14 (v67–v91), TOP #2 −2.1e-14 (v75–v111)**.
  - The radii are binding at equality by definition. Flooring at 1e-12 can remove essentially nothing, while the double-precision core carries ~1e-14 error.
  - **Fix:** store ρ·(1 − 1e-9) or ρ − 1e-9. Then all margins are ≥ 1e-10 and the claim "strictly preserve d ≥ 1 and d ≤ D" holds. The *existence* of free pockets is unaffected.
- **Enclosing circle:** I computed an exact Welzl minimal enclosing circle at 60 digits.
  - 2R_enc = **11.7060502123917 / 11.7016676653428 / 11.6971138552149**, with 3 support points each.
  - 2R − D = **+0.2591563 / +0.2547584 / +0.2500596**, as claimed. For LG, 2R = D exactly, with 36 support points.
- **Why minDiam(127) < D_cci127 without contradicting Packomania:**
  - Packomania minimises the *enclosing radius*. Its optimum gives a 127-point unit-separated set inside a disk of diameter D_cci = 11.46154951, so minDiam(127) ≤ D_cci.
  - The new sets have diameter D = 11.44689 < D_cci, but enclosing diameter 11.697–11.706 > D_cci. They are non-circular, constant-width-like (Reuleaux-flattened) shapes, which no enclosing-circle packing can represent.
  - Hence minDiam(127) ≤ 11.446894 < D_cci < D₃₆ rigorously, given the certified configuration.
  - There is no conflict with Packomania, since diameter ≤ 2R_enc always, and the two optima differ.
- **F2 — "~85% A₂-aligned struts" not reproduced:** with alignment defined as a strut direction within 0.5° of a single 60°-family, I get 61.2% / 53.8% / 50.4% (LG: 16.7%). No definition of the 85% figure appears in `probe_n127_crossover.py` or the debate notes. Please state the tolerance or the definition used, or drop the figure. Hull = 29 vertices and 23 cables are confirmed.

### B3 Adversarial sweep at n = 127 — **E1: TOP #0 is beaten**

**Method.** `adv/n127_adv.py` is an independent re-implementation, not the project's probe.
- Six seed families:
  - perturbations of TOP #0/#1/#2 with rattler and random relocations;
  - **Reuleaux-flattened A₂ clusters**, i.e. A₂ points ranked by a blend of the Euclidean and Reuleaux-triangle gauges, centred at a lattice point (D₃) or at a triangle centroid (C₃);
  - **shifted off-grid A₂ cuts**;
  - 29/32–35-gon rings over an A₂ interior;
  - LG 36-gon vacancy/interstitial defects;
  - elliptic random starts.
- Each seed then goes through progressive-diameter "billiard" compression (penalty + L-BFGS), a pruned SLSQP polish verified over all 8001 pairs, re-polishing until stationary, and 5 monotone basin-hopping kicks.

| round | trials | best D² | #trials below TOP #0 (131.0313808) | best seed family |
|---|---|---|---|---|
| 1 | 675/720 | **130.8808264513** | 12 | shifted off-grid A₂ cut (also found by 2 independent trials) |
| 2 (seeded from round 1) | 571/600 | **130.7964086272** | 87 | perturbation of the round-1 best |
| 3 (seeded from round 2) | 446/480 | **130.7854973616** | 64 | perturbation of the round-2 best |

Per family in round 1, the best values were:

| family | best D² |
|---|---|
| A₂ off-grid cut | 130.8808 |
| TOP-perturbation | 131.0290 (also below TOP #0) |
| LG defect | 131.0481 |
| Reuleaux A₂ | 131.1028 |
| 29–35-gon | 131.4110 |
| elliptic random | 131.4008 |

**Certified new records** use the same 90-digit pipeline as B1: polish, Krawczyk r = 1e-60, stressed-core LP, true pockets, and *strictly* safe joint radii checked over all 8001 pairs.

| | D² (Krawczyk enclosure, first 21 digits) | D | c₁₂₇ | stressed core | s/c | over | rank | t* | free points | joint pocket certificate | 2R_enc − D | hull |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| round-1 record | 130.880826451288219468 | 11.4403158370 | 0.39343 | 120 | 234/21 | 17 | 237/237 | 1.46e-3 | 7: rattlers 61, 68, 69, 102, 107, 118 and passenger 70 (released) | individual radii 1.69e-3 … 2.86e-2; with ρ − 1e-9 the worst margin is **+1.0e-9** | +0.23199 | 30 |
| round-2 record | 130.796408627187965526 | 11.4366257536 | 0.39712 | 120 | 236/18 | 16 | 237/237 | 6.6e-4 | 7: rattlers 61, 70, 108, 111, 122 and passengers 84, 100 | uniform joint radius ρ* = 1.0240e-3 from a joint optimisation (108 and 122 are a near-diametral free pair, so individual centres conflict); with ρ* − 1e-9 the worst margin is **+1.0e-9** | — | — |
| **round-3 record (best)** | **130.785497361590597991** | **11.4361487119** | **0.39760** | 118 | 249/15 | 30 | 233/233 | 8.4e-4 | **9**: rattlers 34, 70, 100, 108, 113, 122 and passengers 23, 102, 120 | uniform joint radius ρ* = 1.173e-6 (vertex 23's pocket is ≈ 1e-6); with ρ* − 1e-9 the worst margin is **+1.0e-9**. Individual pockets reach 0.14 (passengers 102 and 120). | — | 30 |

- **Margins:**
  - The round-3 record beats TOP #0 by ΔD² = **−0.24588** (ΔD = −0.01075).
  - It beats D₃₆² by −0.86060 and cci127's D² by −0.58162.
  - All three records are rigorous upper bounds on minDiam(127), since a 1e-12 rescale leaves margins ≫ 1e-9.
- **Rattlers persist and grow:** the records have 7, 7 and **9** free points. The Carbon prediction (rattlers reappear once the 36-gon shell breaks) is *strengthened*.
- **Not converged:** each round lowered the record (−0.150, −0.084, −0.011), and 64–87 trials per round already beat TOP #0. The landscape at n = 127 is far from converged, and claims about "the" n = 127 optimum are premature.
- **Coordinates** (80-digit, with active sets, joint centres and safe radii) are saved in brain scratch `c10_claude_audit/adv/`: `n127_record_r3.json` with `r3best_fixed.json` (best), `n127_record_r2.json` with `r2best_fixed.json`, and `n127_new_record.json` (round 1).

---

## Findings and recommendations

1. **V1:** reword `curvedHex_h_lower_bound` and the module docstring. The conditional is vacuous at k = 6 (numerically certified) and provably vacuous for every k ≥ 10, so it is plausibly live only for k ≤ 5. Optionally formalise the k ≥ 10 refutation via `pi_div_four_mul_minDiam_sq_le`.
2. **F1:** store strictly safe pocket radii (ρ − 1e-9). The present floor-to-1e-12 values fail by ~7e-14 at 90 digits.
3. **F2:** define or remove the "~85% A₂-aligned" claim.
4. **N1–N4:** fix the CurvedHex docstrings ("zero kernel decide"; the `curvedHex_isSeparated` item list; the n = 61 header; `diamK` versus the closed form).
5. **Comparator:** adopt the three-module v1.2 challenge (`C10Base`/`C10Hex`/`Challenge10`, with `radiusK` before `diamK`). It passes all 6 kernels over 38 theorems.
6. **E1 (records):**
   - Replace the n = 127 headline with **D² = 130.785497361590597991** (`c10_claude_audit/adv/n127_record_r3.json`; certified).
   - The n = 127 search is not converged, so run more than 1000 seeded trials per round (off-grid A₂ cuts plus basin hopping) before claiming a record.
   - The qualitative Cycle-10 conclusions still hold and are strengthened: D(127) < cci127 < D₃₆, non-circular shape with 2R_enc − D ≈ +0.23, and rattlers present.
