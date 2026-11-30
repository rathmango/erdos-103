# Cycle 12 + `v1.2.0` Release-Candidate Independent Verification Audit — Claude Code Opus 5.5

**Task:** `task_27fc47a7d228` (dispatch `ctx_9cb462f8ec99`). **Date:** 2026-11-30.

**Scope:** branch `research/cycle12`, uncommitted working tree on top of `4c83874`. `main` stays frozen at `151464d8`.

**Repository changes:** this report is the only file I wrote. The scratch comparator copies were built outside the repo and deleted after their results were recorded.

**Evidence and scripts:** `/Users/mingyu/.gemini/antigravity-cli/brain/650225bf-f616-4c63-a573-d42aa4b9dc26/scratch/c12_claude_audit/`

| File | Contents |
|---|---|
| `build.log`, `compile_summary.txt` | build and fresh compiles |
| `AxiomEnv.lean` / `.out` | axiom scan |
| `comparator.log` | official v1.2.0 run |
| `v10_comparator.log` | `main`'s v1.0 challenge against the current Solution |
| `Challenge_main.lean` | v1.0 baseline |
| `c12_numeric_checks.py` | symbolic identities, lemma sampling, SLSQP at n = 5, 6, 7 |
| `formalization_patched.yaml` | demonstrates the E1 fix |

---

## Verdict: **PASS for the Lean / comparator release; CONDITIONAL for the Palomar v2 package (one metadata blocker, E1)**

| Check | Result |
|---|---|
| 1. `lake build` (7242 jobs) and fresh `lake env lean` of all 20 files | **PASS**: 0 errors. All 17 `Erdos103/*` modules plus `Erdos103.lean` and `Solution.lean` print **0 messages**. `Challenge.lean` prints exactly its **25** intentional `sorry` warnings. `Erdos103/` has no `sorry`, `native_decide`, `ofReduceBool`, `trustCompiler`, `implemented_by`, `extern` or `axiom`; the only textual hit is a Twins48 docstring saying "zero `native_decide`". |
| 2. Environment-wide axiom scan (`Lean.collectAxioms`) | **PASS**: **813/813** public non-internal `Erdos103.*` constants (BatemanErdos 11, BezdekFodor8 135 after the de-privatisation, …). `BAD = 0`. All 14 small-n headlines (`minDiam_four` … `least_n_h_eq_top`, `minDiam_eight`, `h_eight`) depend on exactly `[propext, Classical.choice, Quot.sound]`. |
| 3a. Official v1.2.0 `lake comparator --paranoid` | **PASS — 6/6 kernels** (Lean paranoid, lean4lean, nanoda, con-leche, con-ron, Lean default), 50,073 declarations, **all 25 theorems** exported. |
| 3b. `Challenge.lean` imports | **PASS**: 12 `public import Mathlib.*` lines and **zero `Erdos103.*` imports**. |
| 3c. Backward compatibility with v1.0 | **PASS**: the 14 core definitions and the 4 v1.0 theorem statements are **textually verbatim** to `main`. `Defs.lean`, `lean-toolchain`, `lake-manifest.json` and `lakefile.toml` are **byte-identical** to `151464d`. **Also, `main`'s untouched v1.0 `Challenge.lean` + `comparator.json` still pass 6/6 kernels against the current Solution** (48,066 declarations). The new header adds `open scoped BigOperators … Classical` where v1.0 had only `ENNReal`, but the comparator's definition-level match confirms it changes no elaborated term. |
| 4. `BatemanErdos.lean` (2735 lines) | **PASS** (see §A) |
| 5. Release documents | **E1** (Palomar metadata blocker), **W1–W4**, **N1–N4** (see §B) |

---

## A. `Erdos103/BatemanErdos.lean`

### A1. The 11 public statements

- **The statements:**
  - `minDiam_five = (1+√5)/2`, `minDiam_five_eq_sin = 1/(2 sin(π/10))`, `h_five = 1`;
  - `minDiam_six = √((5+√5)/2)`, `minDiam_six_eq_sin = 2 sin(2π/5)`, `h_six = 1`;
  - `minDiam_seven = 2`, `h_seven = 1`;
  - `h_eq_one_of_le_seven`, `least_n_two_le_h`, `least_n_h_eq_top`.
- **No hidden hypotheses:** none takes any, and all use only frozen `Defs` notions (`minDiam`, `h`, `IsLeast`). `SmallN.lean` is unchanged since v1.0. It supplies `h_zero`…`h_four`, `minDiam_four`, `minDiam_eight_le`, and `h_eq_one_of_forall_congruent`, which shows h n = 1 from "every minimiser is congruent to A₀".
- **Structure of each diameter theorem:** `le_antisymm` of an explicit witness bound and `exists_isMinimiser` + `{five,six,seven}_diam_ge_and_unique`.
  - Each of those private lemmas concludes `diam A = D(n) ∧ Congruent A <witness>`.
  - The witnesses are the unit-side regular pentagon (partial sums of edge vectors), the unit-circumradius pentagon + centre, and the unit hexagon + centre.
  - So `h n = 1` is genuine uniqueness, not a defeq trick.
- **`least_n_*`:** these follow from `h_eq_one_of_le_seven` (h n = 1 < 2 and ≠ ⊤ for n ≤ 7) and `h_eight` (`BezdekFodor8`, audited unconditional in Cycle 11).
- **Docstrings:** the regular / centred pentagon and hexagon descriptions are accurate.

### A2. Constants and key lemmas (independent symbolic and numerical checks)

| Item | Independent result |
|---|---|
| `sin_pi_div_ten_eq`, `cos_two_pi_div_five`, `cos_four_pi_div_five`, `two_sin_two_pi_div_five_eq`, `sin_pi_div_twelve_sq`, `inv_two_sin_pi_div_ten = φ` | all **exact** (sympy residual 0 at 160–190 digits) |
| `sin_pi_div_eight_bound` | 16 sin(π/8) = 6.12293 < 6.2 ✓ |
| `eight_div_three_le_diam_sq_of_card_le_four` (n = 5, \|E\| ≤ 4) | 8/3 = 2.667 > φ² = 2.618 ✓. Random p-in-hull quadrilaterals and triangles with vertices ≥ 1 from p never fall below D² = 3.12 ≥ 8/3. |
| `pent6_gap_poly_lt` (x² + y² − 1 < φxy on [1, φ)²) | ✓: a convex quadratic whose maximum on the closed box is 0, attained only at the excluded corners; 10⁶ samples give max −7.2e-4 |
| `stewart_pair_sum_D2` | ✓: (1+a)(1+b) ≤ 3/2 ⇒ a, b ≤ 1/2. The bound 1 − (4/7)x² ≤ √(1−x²) is exact on [0, 1/2], since it is equivalent to x² ≤ 7/16. The minimum sum is 3.7328 > 37/10. |
| `four_corner_gap_cos` | ✓: no violation over R ∈ [1, 1.8] (equality only at x = y = R = 1) |
| `cheb3_lt_ca` and the degree-7 factorisation | ✓: **the identity holds exactly with u = r − 1**, and −r⁷ + 2r⁶ + 3r⁵ − 9r⁴ + 6r² − 1 = −(r−1)(r⁶ − r⁵ − 4r⁴ + 5r³ + 5r² − r − 1). The bracket is a sum of positive terms for u > 0, so the expression is < 0 on (1, √3). The numerical gap is > 0 throughout, tending to 0 only as r → 1⁺. |
| `r3_quadrant_contradiction` (n = 7, r₀ = √3) | ✓: 4 × 10⁶ random (β₁, β₂, r₁, r₂) never satisfy all hypotheses simultaneously |
| **SLSQP at n = 5, 6, 7** (300–500 random starts each) | the best values are exactly φ² = 2.618033988750, (5+√5)/2 = 3.618033988750 and 4. **0 runs below**, and all hits have identical distance spectra (spread ≤ 1e-8), consistent with h = 1. |

### A3. `BezdekFodor8.lean` de-privatisation

All 59 changed lines are `private` → public, or `import` → `public import` (Complex.Arg, Convex.Hull). **No proof text changed.** The Cycle-11 audit therefore carries over unchanged.

---

## B. Release documents (`v1.2.0`)

### E1 — Palomar v2 blocker: `formalization.yaml` source relationships

- `sources` lists the companion manuscript as `type: "original-proof"` and *also* marks Bateman–Erdős (1951) and Bezdek–Fodor (1999) with `relationship: "formalizes"`.
- Palomar's mechanical validator (`scripts/submission_contract.py::load_formalization_metadata`, from the PalomarSubmission source pinned in my Cycle-7 audit) **rejects** this:
  > *formalization.yaml declares an original-proof, so every source must use relationship background or other; formalizes, adapts, and independently-proves declare a source-based result. Remove type: original-proof when the named source is a prior presentation of the result*
- v1.0 used `background` for Bezdek–Fodor.
- **Fix:** change those two `relationship` values to `background`. In `formalization_patched.yaml`, only those two values were changed, and `load_formalization_metadata` then **passes**.
- The other mechanical checks already pass: `load_comparator_config`, `inspect_lean_sources` (20 files, 0 errors), `supported_toolchain` (v4.36.0) and `manifest_packages`.

### Other checks

- **YAML / list consistency:** `formalization.yaml` parses. `status.main_results` lists **exactly the 25 declarations of `comparator.json`, in the same order**, and each `file:` contains its `theorem`.
- **CITATION.cff** parses as v1.2.0, dated 2026-11-30.
- **Tarball:** `paper/erdos103_arxiv.tar.gz` holds `erdos103_paper.tex` plus `fig_twinA.tex` and `fig_twinB.tex`, all **byte-identical** to `paper/`.
- **LaTeX:** `\begin`/`\end` and braces are balanced, the 9 `\cite` keys match the 9 `\bibitem`s, and there are no undefined `\ref`s. No LaTeX engine is installed here, so the PDF build itself was not checked (N4).
- **Bibliography:** correct, including "**A.** Bezdek and F. Fodor, JCTA 85 (1999) 105–111", Bateman–Erdős (Amer. Math. Monthly 58, 1951) and Reinhardt (1922).
- **Paper numbers checked:**
  - D(4..8) and the small-n theorem (body uses min{…} = 8 ✓);
  - n = 53 record 51.22424119102396 ✓;
  - n = 91 "1,143 trials" ✓;
  - n = 127 record D² = 130.78549736159060 ✓, csc²(π/36) ≈ 131.646 ✓;
  - "≈ 21,000 lines" (actual 20,966) ✓, 17 modules ✓, `Challenge.lean` 368 lines ✓.
- **Vacuity honesty:** conditional items (h(48), h(55), h(61), h(91), the lattice-minimiser bridges) are labelled conditional in the paper, the README, `formalization.yaml` and the outreach drafts. The "k ≥ 8 vacuous; k = 6, 7 numerically falsified" caveat is present.
- **Outreach drafts:** **no misattribution**. The only mention of Károly Bezdek is the explicit "do not email `kbezdek@ucalgary.ca`" note, and the endorsement request goes to Prof. Ferenc Fodor with the correct co-author. There is no claim to solve Problem #103, and everything awaits the user's approval with DOI/URL placeholders.

### Wording and factual items

- **W1 (factual):** paper line 263 states csc²(π/42) ≈ **179.055**. The correct value is **179.0643** (csc²(π/42) = 179.064274…). The record 175.8139 still beats it, so only the printed constant is wrong.
- **W2:** `related_formalizations[0].relationship: "extends"` is not one of the schema's enumerated values (builds-on, adapts, independent, supersedes, other). The mechanical validator accepts free text here, but `builds-on` or `supersedes` would conform.
- **W3:** README line 26, "Completes **100% of all unconditionally known exact values** of D(n) and h(n) in published mathematics", is a literature-completeness claim the repository cannot certify. Suggested wording: "covers all exact values of D(n) known to us (Bateman–Erdős n ≤ 7; Bezdek–Fodor n = 8)".
- **W4:** the notation "IsLeast{n | 2 ≤ h n} 8 **=** IsLeast{n | h n = ⊤} 8" (abstract, `formalization.yaml` description, outreach §3) equates two propositions. Use "min{n : h(n) ≥ 2} = min{n : h(n) = ∞} = 8", as the paper body already does.

### Nits

- **N1:** "six independent Lean kernels": two of the six are Lean's own kernel in paranoid and default mode. Suggested: "Lean's kernel plus four independent re-implementations (lean4lean, nanoda, con-leche, con-ron)".
- **N2:** naming is inconsistent: README §81 says "Zero-Integral 2m-Arc", while the paper and abstract say "integral-free" (cf. Cycle-11 N1).
- **N3:** BezdekFodor8 now exposes 135 public helpers (`Erdos103.BezdekFodor8.uVec`, `det2`, …). That is fine and namespaced, but it enlarges the public API. Consider a `BezdekFodor8.Internal` namespace or a docstring note.
- **N4:** the PDF was not compiled in this environment (no TeX engine); the structural checks above pass.

---

## Summary

- The Lean side of `v1.2.0` is **release-ready**: build clean, 813/813 constants axiom-clean, 25/25 theorems accepted by 6/6 kernels, v1.0 backward compatibility verified both textually and by re-running `main`'s challenge, and BatemanErdos faithful and independently corroborated.
- **E1** must be fixed before the Palomar v2 submission: change two source relationships to `background`.
- Fix **W1** (179.055 → 179.064) before the arXiv upload, and soften **W3**/**W4**.
