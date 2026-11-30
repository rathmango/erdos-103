# Cycle 11 Independent Verification Audit — Claude Code Opus 5.5 (fallback verifier)

**Task:** `task_803aed836021` (dispatch `ctx_3d5390cb0509`). **Date:** 2026-11-30.

**Scope:** branch `research/cycle11`, uncommitted working tree on top of `cc56471`. `main` stays frozen at `151464d8`.

**Repository changes:** this report is the only file I wrote. The scratch comparator project was built outside the repo. After its results were recorded, the 115 MB copy was deleted; only its challenge sources, config and logs are kept.

**Evidence:** `/Users/mingyu/.gemini/antigravity-cli/brain/650225bf-f616-4c63-a573-d42aa4b9dc26/scratch/c11_claude_audit/`

| Path | Contents |
|---|---|
| `lean/` | `build.log`, `compile_summary.txt`, `AxiomEnv.lean`/`.out`, `comparator.log` (official v1.0), and the v1.3 scratch challenge: `C10Base.lean`, `C10Hex.lean`, `Challenge10.lean` (44 statements), `comparator11.json`, `cmp11_comparator.log` |
| `n169/` | `n169_adv.py` and `n169_run.*`: a numerical refutation of 42-gon optimality at k = 7 (see C1) |

---

## Verdict: **PASS**

- The first unconditional `h n = ⊤` theorem of the repository, **`h_eight : h 8 = ⊤`**, together with **`minDiam_eight`**, is genuine.
- It is sorry-free and axiom-clean, its statement is faithful to the frozen v1.0 definitions, and it is accepted by all 6 kernels (lean4lean, nanoda, con-leche, con-ron, Lean paranoid, Lean default).
- The `k ≥ 8` CurvedHex refutation is correct, and its witnesses are verified independently.
- No errors (E) or vacuity defects (V) were found in the Lean code.
- Findings: one documentation caveat (**C1**: k = 7 is not covered; I supply a numerical refutation), a witness mismatch in the debate note (**W2**), and minor wording/polish items (W1, N1–N3).

| Check | Result |
|---|---|
| 1. `lake build` (7240 jobs) and fresh `lake env lean` of all 19 files | **PASS**: 0 errors. All 16 `Erdos103/*` modules plus `Erdos103.lean` and `Solution.lean` print **0 messages**. Only `Challenge.lean` shows its 4 intentional `sorry` warnings. There is no `sorry` in `Erdos103/` (only "sorry-free" in docstrings). |
| 2. Environment-wide axiom scan | **PASS**: **669/669** public non-internal `Erdos103.*` constants (BezdekFodor8 2, CurvedHex 82, …) use only a subset of `{propext, Classical.choice, Quot.sound}`. `BAD = 0`, so there is no `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler` or `native_decide`. `#print axioms` on `minDiam_eight`, `h_eight`, `minDiam_curvedHex_lt_of_eight_le` and `not_isMinimiser_curvedHex_of_eight_le` gives exactly `[propext, Classical.choice, Quot.sound]`. |
| 3a. Official v1.0 `comparator.json` | **PASS — 6/6 kernels**, 48,066 declarations, unchanged from Cycle 10. `Challenge.lean`, `Solution.lean`, `comparator.json`, `Defs.lean`, `lean-toolchain`, `lake-manifest.json` and `lakefile.toml` are **byte-identical to `main` (151464d)**. |
| 3b. Scratch v1.3 comparator (3-module, **44 theorems**) | **PASS — 6/6 kernels**, 49,845 declarations: v1.0 (4), Cycle 8 (8), Cycle 9 (14), Cycle 10 (12), and **Cycle 11 (6)** = `minDiam_eight`, `h_eight`, `minDiam_curvedHex_lt_of_ten_le`, `not_isMinimiser_curvedHex_of_ten_le`, `minDiam_curvedHex_lt_of_eight_le`, `not_isMinimiser_curvedHex_of_eight_le`. The whole 4008-line Bezdek–Fodor proof closure is therefore checked by four independent external kernels. |
| 4a. `rowsK8` / `rowsK9` witnesses | **PASS** (independent enumeration; see §B) |
| 4b. BezdekFodor8 §1–§6 | **PASS** (statements, constants and edge cases; see §A) |
| 4c. Docs | **PASS** with **W2**/**W3**. The András Bezdek / Ferenc Fodor attribution fix is correct. |

---

## A. `Erdos103/BezdekFodor8.lean` (4008 lines)

### A0. Public statements: no hidden assumptions

- **`minDiam_eight : minDiam 8 = 1 / (2 * Real.sin (Real.pi / 14))`:**
  - It has no hypotheses. `minDiam`, `separatedSets` and `h` are the frozen `Defs.lean` definitions; `Defs.lean` is unchanged since v1.0.
  - Proof: `le_antisymm minDiam_eight_le (…)`. The upper bound is the v1.0 `SmallN.minDiam_eight_le` (the heptagon plus centre, unchanged since `151464d`). The lower bound comes from `exists_isMinimiser 8` and the private master lemma `diam_ge_heptagonDiam : A ∈ separatedSets 8 → 1/(2 sin(π/14)) ≤ diam A`.
  - There is no defeq or namespace trick. The extended comparator confirms that the statement, elaborated from Mathlib-only definitions, is identical.
- **`h_eight : h 8 = ⊤`:** this is `SmallN.h_eight_eq_top_of_minDiam_eq minDiam_eight`. That v1.0 conditional was audited in Cycles 4–7: the heptagon centre is a free rattler with R₇ = 1.15238 > 1, so the release argument gives `h = ⊤`.
- **Mathematical cross-check:**
  - 1/(2 sin(π/14)) = sin(3π/7)/sin(π/7) = 2.246979603717467, the longest diagonal of the unit-side heptagon.
  - In an independent n = 8 SLSQP run (600 random starts), **564 converge exactly to D² = 5.048917339522**, all with 7 hull vertices, and **none lie below it**.
  - The best local minima with 6 or 8 hull vertices have D² = 6.5998 and 6.6786, consistent with the |E| = 6 and |E| = 8 branches.

### A1. §1 Helpers and constants (all re-evaluated)

| Lemma | Claimed | True value | Status |
|---|---|---|---|
| `sin_pi_div_14_gt` (7th-order Taylor) | sin(π/14) > 0.2225208 | 0.2225209340 | ✓ (margin 1.3e-7) |
| `heptagonDiam_lt_tight` / `_lt` | D₈ < 2.24699 / < 2.247 | 2.2469796 | ✓ |
| `heptagonDiam_sq_lt` | D₈² < 5.049 | 5.0489173 | ✓ |
| `reinhardt_m6_cap_lt` (5th-order Taylor) | 12 D₈ sin(π/12) < 6.979 | 6.9787334 | ✓ (tight: 2.7e-4) |
| `reinhardt_m5_cap_lt` | 10 D₈ sin(π/10) < 6.944 | 6.9435488 | ✓ (tight: 4.5e-4) |

The Taylor bounds `sin_le_taylor5` and `taylor7_le_sin` are proved by monotonicity (derivative sign) arguments, and `concaveOn_sin_Icc` by the second derivative.

### A2. §2 Extreme points (finite Krein–Milman)

- `extremePts A = {v ∈ A | v ∉ conv(A \ {v})}`, i.e. the strictly extreme points.
- `convexHull_extremePts` (conv A = conv E) is proved by induction on the number of removable points.
- Collinear or degenerate sets need no special treatment: they have ≤ 2 extreme points and fall into the |E| ≤ 4 branch, which needs no convex position.
- `exists_mem_le_linear` and `sum_nonneg_of_mem_convexHull` are the standard finite convex-combination arguments.

### A3. §3 Reinhardt perimeter bound

- **`CyclicPoly.perim_le`** is Reinhardt's inequality Perim ≤ 2m·D·sin(π/(2m)). It is valid for every m ≥ 3, and tight for odd m by the regular m-gon.
- **`reinhardt_of_edge_angles`** takes CCW edge directions α strictly increasing over one full turn (`α_m = α_0 + 2π`), with edges = length·t(α_i).
  - This is the right hypothesis set. Parallel or collinear edges cannot occur, because `det_edge_pos` gives strict left turns.
  - Duplicate subdivision angles contribute 0 in `sum_subdivision_eq_perim`.
- **|E| = 7:** Perim ≥ 7 (sides ≥ 1, by unit separation of the vertices) and Perim ≤ 14 D sin(π/14), so D ≥ D₈ exactly. This is the sharp case.
- **|E| = 8:** this gives D ≥ 1/(2 sin(π/16)) = 2.5629 > D₈.
- **`exists_cyclicOrder` / `exists_edge_angles`:** CCW order around the centroid with Δφ ∈ (0, π), strictly positive ray and edge determinants, and the support half-plane property.

### A4. §4 Inner-hull shrinking

- **`dist_sq_le_diam_sq_sub_one`:** for p ∈ conv E with 1 ≤ |p − v| for all v ∈ E, |w − p|² ≤ D² − 1. This follows by polarisation over the convex weights, and is correct.
- **`dist_le_diam_sub_two_div`:** for √2 ≤ D < 9/4, two such interior points satisfy d ≤ D − 2/D. Its hypotheses match the docstring.
- **`not_card_extreme_le_four`:** D < 9/4 forces D − 2/D < 9/4 − 8/9 = **49/36 = 1.3611 < √2**. So ≥ 4 interior points would beat `SmallN.minDiam_four = √2`, which is a contradiction. D ≥ √2 itself comes from any 4-subset. Correct; this is the only use of the hypothesis D < 9/4, and D₈ < 2.247 < 9/4.

### A5. §5 Ray exit, Stewart and the |E| = 5, 6 eliminations

- **`ray_exit_edge`:**
  - A ray from p ∈ conv E in direction w ≠ 0 meets some edge i at s ∈ [0, 1], t ≥ 0, with det(e_i, w) < 0.
  - The construction is finite: Σ det(e_i, w) = 0, so a strictly negative edge exists, then `Finset.min'`.
  - Edge cases: p on the boundary (t = 0) and rays through a vertex (either incident edge) are covered by the closed parameter ranges.
- **`stewart_opposite_edges`:**
  - Opposite rays from two interior points p, q with |pq| ≥ 1 hit **distinct** edges iX ≠ iY.
  - The capped exit distances a, b ∈ [0, 1] satisfy 1 + 2(1+a)(1+b) ≤ D² and ℓ ≥ 2√(1−a²), ℓ ≥ 2√(1−b²). The cap at 1 is handled by the `a < 1 → …` guards in `RayPair`.
- **`stewart_pair_sum_gt`:** with D² < 5.049, so (1+a)(1+b) ≤ 2.0245, I minimised lX + lY numerically. The minimum is **2.99278** (near a ≈ 0.866), so the claimed 2.986 holds with margin 6.8e-3.
- **`not_card_extreme_six`:** Perim > 2.986 + 4 = 6.986 > 6.979 > 12 D sin(π/12). Correct.
- **`edge_two_points_lb`:** ℓ ≥ √(1−a²) + √(1−b²) + √(1−max(a,b)²) for two points on the same closed side within a, b < 1 of the edge. The hypotheses include unit separation from both endpoints and from each other. This is the right set.
- **`not_card_extreme_five`:** the three Stewart pairs among the 3 interior points form disjoint pairs, a triangle or a star. The star case uses the height threshold T = 0.73, where √(1 − 0.73²) = 0.68345 > 0.683. Every branch exceeds 6.944 > 10 D sin(π/10). The margins are tight but kernel-checked.
- **Dispatcher `diam_ge_heptagonDiam`:** |E| ≤ 4, 5, 6 and 7–8 are exhaustive, since |E| ≤ 8 = |A|.

### A6. Wording and polish

- **W1:** the `h_eight` docstring says "There are **uncountably many** pairwise incongruent diameter minimisers". The formal content is `h 8 = ⊤` (infinitely many). The underlying release argument does give a continuum, but uncountability is not stated formally. Suggested: "infinitely many (indeed a continuum)".
- **N1:** the names "Zero-Integral 2m-Arc Reinhardt …" (section header, `CyclicPoly` docstring, `reinhardt_of_edge_angles`) are meant as "integral-free", but read as "the integral equals zero". Suggested: "Integral-free".
- **N2:** debate jargon appears in docstrings and comments, e.g. "(Guard 4)" at lines 723 and 994. Drop it or explain it.
- **N3:** all 4000+ lines are private except the 2 headlines. That is fine for the kernel, but exposing `diam_ge_heptagonDiam` publicly would help downstream reuse, for example for n = 9.

---

## B. `Erdos103/CurvedHex.lean` §8 (k ≥ 8 refutation)

| Witness | Rows → points | Equals the full rational-centre disk {Q ≤ M}? | Min d² (exact A₂) | Max d² (exact) | Lean bound 4M/d² | csc²(π/(6k)) | Margin in D |
|---|---|---|---|---|---|---|---|
| `rowsK8` (d = 4, centre (1/4, 1/4), M = 931) | 18 rows, sorted, **217** distinct = n₈ | yes, exactly the 217 lattice points | 1 | **229** | 232.75 | 233.7776 | 0.0336 (bound) / 0.157 (actual) |
| `rowsK9` (d = 12, centre (1/4, 1/3), M = 10609 = 103²) | 20 rows, sorted, **271** = n₉ | yes, exactly the 271 lattice points | 1 | **292** | 294.6944 | 295.7861 | 0.0318 / 0.110 |

- **`minDiam_le_of_a2Rows`:** a row's quadratic Q is checked at its two endpoints. Row-interior points are covered by convexity of a ↦ Q(a, b), proven exactly by the identity `hconv`. The cardinality uses sorted, disjoint rows, and unit separation follows from `one_le_dist_a2Vec`. Sound.
- **Final inequalities:** the bound uses sin x < x and π < 3.1416. At k = 8 this needs 2√931/4 · 3.1416/48 = 0.99854 < 1 ✓; at k = 9, (103/6) · 3.1416/54 = 0.99872 < 1 ✓.
- **`not_isMinimiser_curvedHex_of_eight_le`** is the correct corollary, via `curvedHex_diam`.

**C1 (caveat) — k = 7 is uncovered:**
- The updated module docstring says the conditional factorial bound is "plausibly non-vacuous only for k ≤ 5". The refutations cited cover k = 6 (numerical) and k ≥ 8 (formal), but **not k = 7** (n = 169, LG 42-gon, c_n = 0.269).
- I checked k = 7 independently (`n169/`): 48 trials of the Cycle 10 sweep adapted to n = 169.
- **33/44 beat csc²(π/42) = 179.06427**. The best has **D² = 175.81389**, computed at 50 digits from the stored coordinates (14,196 pairs), with ΔD = 0.122.
- So the docstring's conclusion is right, but its justification should add "k = 7 numerically: D(169)² ≤ 175.814". That makes the full status: k = 6, 7 numerically refuted; k ≥ 8 formally refuted.
- A formal k = 7 witness is possible in principle. The debate note says no pure A₂ cut exists at k = 6, 7, so it would need a rounded rational configuration with ~14k pair checks.

---

## C. Documentation

- **`docs/OUTREACH_DRAFTS.md`:**
  - The attribution fix is **correct**: the 1999 JCTA 85:105–111 paper is by **András Bezdek and Ferenc Fodor**, and the draft is now addressed to Prof. Fodor.
  - The wording "unconditionally formalized" is now accurate.
- **`docs/RESEARCH_PROTOCOL.md`:** the status-table updates are consistent with this cycle; the arXiv/outreach entries are on HOLD until v1.2.0.
- **`docs/debates/cycle11_abduction_debate.md`:**
  - **W2:** the k = 8/9 witnesses recorded there do not match the formalised ones. The note has centres (−1/2, −11/30) and (−8/15, −1/3) with 4R² = 232.457 and 293.507; the Lean code uses (1/4, 1/4) and (1/4, 1/3) with 4R² = 232.75 and 294.69. Both beat csc², but the record should match the formalisation.
  - **W3:** the "Oler–Blaschke ceiling c_n ≤ √3/2 + O(n^{-1/2})" is a correct informal derivation. Oler, isodiametric and Barbier give D ≥ −√3/2 + √(3/4 + (2√3/π)(n − 1)). It is *not* formalised, and should be labelled as such wherever it is cited as "unconditional".
  - The "first unconditional `h n = ⊤` theorem" claim is accurate for this repository: all earlier `h = ⊤` results (SmallN, DiskRelease, Caging, Bridge) are conditional.

---

## Summary of findings

| Code | Finding |
|---|---|
| — | **No E or V findings.** `minDiam_eight` and `h_eight` are unconditional, faithful, axiom-clean and 6-kernel verified. The k ≥ 8 refutation is correct. |
| **C1** | The CurvedHex docstring leaves k = 7 unaddressed. Add the numerical refutation D(169)² ≤ 175.814 < csc²(π/42) (scratch `n169/`). |
| **W1** | `h_eight` docstring: "uncountably many" versus the formal "infinitely many" (`⊤`). |
| **W2** | The debate note's k = 8/9 disk centres and radii differ from the formalised `rowsK8`/`rowsK9`. |
| **W3** | The Oler c_n ceiling is an informal derivation; label it so. |
| **N1–N3** | "Zero-Integral" naming, "Guard 4" jargon, and consider exposing `diam_ge_heptagonDiam`. |
