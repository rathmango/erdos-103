# Cycle 4 Independent Formalization & Numerical Audit — Erdős #103

- **Date:** 2026-11-30
- **Verifier:** Claude Code Opus (`xhigh` effort, quota-fallback persistent verifier), Dispatch `ctx_0caff376d9b8` (Task `task_439064f20c92`, Terminal `structworker_bf1e6bf7-95f2-42b5-b4bd-50fb754b89cc`, Run `run_a10bc22bedba`)
- **Scope:** Full Lean 4 Foundations Pack (`Erdos103.lean`, `Defs`, `Minimiser`, `Release`, `Plateau`, `SmallN` — 53 public theorems) + 80-digit Krawczyk & tensegrity audit of `n = 32` (`c3_n32_opus_best.json`).
- **Post-Audit Coordinator Note:** All 5 minor docstring nits (A3g, plus A3c/A3d "100% Non-Vacuous" wording and `heptagonDiam` BF99 attribution nit in A3f) were corrected immediately after this audit without modifying any theorem statement or proof term, followed by a clean `lake build` re-check.

---

## Verifier Audit Report (Verbatim)

# Cycle 4 Independent Audit — Claude Code Opus 5.5 (fallback verifier)

Task `task_439064f20c92`, run on 2026-11-30. No repository files were modified (`git status` is identical before and after). Evidence and scripts are in
`/Users/mingyu/.gemini/antigravity-cli/brain/650225bf-f616-4c63-a573-d42aa4b9dc26/scratch/c4_claude_audit/`.

## Verdict summary

| Item | Verdict |
|---|---|
| A1 Clean build | **PASS** |
| A2 Forgery scan + `#print axioms` (53/53) | **PASS** |
| A3a Defs vs formal-conjectures | **PASS** |
| A3b Soundness/faithfulness of every theorem statement | **PASS** |
| A3c Non-vacuity of `step_saturation_or_multiplicity` | **FLAG** (informative only for n ≳ 2640) |
| A3d Non-vacuity of `eventually_strict_step_and_saturated_of_bounded_h` | **FLAG** (non-vacuous iff `erdos_103` is false) |
| A3e Threshold `max 4 (400(2M+1)²)` | **PASS** (valid, about 1.37–1.39× the tight value) |
| A3f `h_eight_eq_top_of_minDiam_eq` encodes BF99 faithfully | **PASS** (citation not re-read from the primary source this cycle) |
| A3g Docstring hygiene | **FLAG** (5 minor mismatches, none affect a statement) |
| B1 Raw feasibility n=32 | **PASS** |
| B2 Active sets / gaps | **PASS** (51 struts + 11 cables, gaps 2.02e-2 and 2.83e-2) |
| B3 High-precision polish (+ rigorous Krawczyk) | **PASS** |
| B3' D² vs Friedman 29.2237548656 | **MATCH/TIE** (does not beat it) |
| B4 Tensegrity / rigidity / stress | **PASS**: Species A, strict isolated local minimum, no hidden flex |

---

## Part A — Lean 4 audit

### A1 Clean build — PASS
- `lake build` printed `Build completed successfully (2406 jobs).`, `EXIT=0`, with 0 lines matching `warning|error`.
- That build was cached, so I also ran a fresh `lake env lean <file>` on all 6 files (`Erdos103.lean`, `Defs`, `Minimiser`, `Release`, `Plateau`, `SmallN`). Every one had `EXIT=0` and **empty output**: zero errors, zero warnings, zero linter messages.

### A2 Axiom & forgery audit — PASS
- I grepped for `sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|opaque|set_option|macro|elab|syntax|notation|csimp|skipKernel|ofReduceBool|run_cmd|#eval|#exit|attribute [|instance|partial|decreasing_by|import Lean`. The only hits were docstring prose ("sorry-free", "admits") and the `choose` tactic. There were no code hits.
- I generated `#print axioms` for **all 53 public `theorem`/`lemma` declarations** across the 5 modules. Every declaration depends on exactly `[propext, Classical.choice, Quot.sound]` (Counter: 53/53). No `sorryAx` and no custom axioms.
- This covers every requested name: `exists_isMinimiser`, `one_le_h`, `minDiam_mono`, `minDiam_le_sqrt_two_mul`, `h_eq_top_of_release`, `plateau_h_eq_top_of_deg_le_one`, `h_eq_top_of_free_point`, `minDiam_lt_succ_iff`, `card_frontier_le`, `card_isometries_preserving_le`, `plateau_card_interior_le`, `step_saturation_or_multiplicity`, `eventually_strict_step_and_saturated_of_bounded_h`, `minDiam_zero..four`, `h_zero..four`, `minDiam_eight_le`, `h_eight_eq_top_of_minDiam_eq`. Private lemmas are covered transitively.

### A3a Definitions vs upstream — PASS
I fetched upstream `FormalConjectures/ErdosProblems/103.lean` with `gh api`; the last commit is `7db2ea3`, dated 2026-10-14. Upstream `lean-toolchain` is `v4.33.1`, which equals the local toolchain.
- `separatedSets`, `IsMinimiser`, `Congruent` and `h` match verbatim. The only difference is `ℝ²` → `Plane`, and upstream `ℝ²` is `scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)` in `FormalConjecturesForMathlib/Geometry/2d.lean`, opened by `open ... EuclideanGeometry`. So `ℝ²` ≡ `Plane`.
- `IsSeparated'` has the body `s.Pairwise (ε ≤ edist · ·)` over `[PseudoEMetricSpace X]`, identical to upstream `Metric.IsSeparated'`. The only difference is its namespace (`Erdos103` instead of `Metric`), which is harmless.
- The `h` supremum ranges over finite families of pairwise-incongruent minimisers. This matches upstream, including the `⊤` semantics.

### A3b Statement soundness and faithfulness — PASS
I reviewed each statement and its proof idea by hand; all are kernel-checked.
- **Minimiser:** `exists_isMinimiser` uses compactness after translating to a basepoint. `minDiam = sInf diamImage` is the correct D(n). `IsMinimiser.diam_eq`, `isMinimiser_iff_diam_eq`, `one_le_h`, `minDiam_mono` (subset of a larger minimiser) and `minDiam_le_sqrt_two_mul` (grid) are all correct and hold for every n, including 0.
- **Release:**
  - `h_eq_top_of_sqSum_infinite` and `h_eq_top_of_release` hold because `sqSum` is a congruence invariant.
  - `exists_diam_partner_of_frontier`: push x along the outer normal; distances to all other points are non-decreasing; for small t the diameter stays ≤ D; `sqSum` is strictly increasing.
  - `diam_ge_sub_one_of_collinear`, `not_collinear_of_isMinimiser` (n≥4, two-row grid has diameter < n−1) and `plateau_h_eq_top_of_deg_le_one` are correct. `hplat` encodes D(n+1) ≤ D(n); together with monotonicity this gives D(n) = D(n+1), which is faithful.
- **Plateau:**
  - `h_eq_top_of_free_point`: the direction is chosen so that Σ⟨p−q,u⟩ ≥ 0, and the t²|S| term then makes `sqSum` strictly increasing.
  - `minDiam_lt_succ_iff`: both directions are correct.
  - `card_frontier_le`: the 8-sector support-normal argument gives 4(D+1) + 4(2D+1) = 12D+8.
  - `card_isometries_preserving_le`: injection f ↦ (f a, sign det(f a−c, f b−c)) using the fixed centroid c.
  - `plateau_card_interior_le`: deleting an interior point keeps the hull; congruences then preserve H; each fiber is ≤ 2|H|; there are ≤ M classes.
  - The `step_saturation_or_multiplicity` derivation is correct.
- **SmallN:**
  - n = 0..4: exact values, and `h = 1` via `h_eq_one_of_forall_congruent` plus explicit `orthoFrameIsometry`.
  - `minDiam_four = √2` via the 4-point affine-dependence identity.
  - Heptagon: R₇ = 1.15238243548124…, D₈ = 2.24697960371746… = sin(3π/7)/sin(π/7) (checked numerically to 20 digits). So 1 < R₇ < D₈, and the center is genuinely free.

### A3c Non-vacuity of `step_saturation_or_multiplicity` — FLAG (medium)
- The statement is true and non-trivial, and both disjunct hypotheses are logically satisfiable. Branch 1 holds, for example, at n = 4 given the literature value D(5) = φ > √2 (D(5) is not formalized).
- **However, branch 2's ∀M clause is automatically true for every M ≥ 1 whenever n+1 ≤ 2640.** The reason: for M ≥ 1, (2M+1) ≥ 3, and N ≤ 3(12√(2N)+8) holds for all N ≤ 2640. M = 0 is excluded by `one_le_h`.
- So for **4 ≤ n ≤ 2639 the multiplicity branch carries no information**. There the theorem reduces to "strict step with saturation, or plateau", i.e. trichotomy plus `minDiam_lt_succ_iff`. That range includes every n tested numerically so far (≤ 42). It is also vacuous whenever `h n = ⊤`.
- Clearer equivalent form to cite: **plateau at n ≥ 4 ⇒ h n ≥ ⌈((n+1)/(12√(2(n+1))+8) − 1)/2⌉.** This gives 1 up to n ≈ 2639, ≥ 3 at n = 10⁴, and ≥ 29 at n = 10⁶.
- No plateau D(n) = D(n+1) with n ≥ 4 is currently known, so branch 2's hypothesis has no known instance.

### A3d Non-vacuity of `eventually_strict_step_and_saturated_of_bounded_h` — FLAG (medium)
- The statement is valid. But its hypothesis "n ≥ N(M) ∧ h n ≤ M" has an instance for some M **iff liminf h < ∞, i.e. iff upstream `erdos_103 : Tendsto h atTop (nhds ⊤)` is false**.
- If `erdos_103` is true, the corollary follows trivially by taking N past the last n with h n ≤ M.
- So the module-docstring claim "100% Non-Vacuous" (Plateau.lean l.30) is **overstated**. The correct reading is a conditional reduction: ¬`erdos_103` ⇒ there are infinitely many n with bounded h, strict steps and universal diametral-hull saturation. That reduction is genuinely useful, but it is not unconditional content about any specific n.

### A3e Threshold — PASS
- The Lean proof is kernel-checked: N ≥ 400K², R = √(2N) ≥ 8, so 12R+8 ≤ 13R, so N ≤ 338K² < 400K².
- The tight crossing is N* = ((12√2K + √(288K²+32K))/2)², asymptotically 288K².

| M | Tight n | Lean N(M) | Ratio |
|---|---|---|---|
| 1 | ≈2639 | 3600 | 1.36 |
| 10 | ≈127343 | 176400 | 1.39 |

The threshold is valid, not tight, and the gap is harmless.

### A3f `h_eight_eq_top_of_minDiam_eq` — PASS
- The only hypothesis is `minDiam 8 = 1/(2 sin(π/14))`, which is exactly the value statement of Bezdek–Fodor (1999, JCTA 85). There is no hidden uniqueness or structural assumption.
- The configuration, its separation, and diam = D₈ are proved unconditionally (`minDiam_eight_le`). The center is then used as a free point.
- Caveat: I took the citation from memory; I did not re-read the primary source this cycle.
- Nit: the `heptagonDiam` docstring credits the heptagon diameter itself to Bezdek–Fodor 1999. That value is elementary; BF99 is about its optimality.

### A3g Docstring hygiene — FLAG (low, none affect statements)
1. `Minimiser.lean` l.18–19: the docstring says `m = Nat.sqrt n + 1`, but the code (l.234) uses `Nat.sqrt (n - 1) + 1`; the phrase "or `k ↦ (k / m, k % m)`" is garbled.
2. `Minimiser.lean` l.224–225: says "for all `n ≥ 1` (actually `≤ √2 * √n`!)". The theorem holds for all n, including 0, and √(2n) = √2·√n, so the "actually" remark adds nothing.
3. `Release.lean` l.24–26 (module item 3): lists "(and `Y.erase v` is non-collinear)" as a hypothesis, but it is not one (it is derived internally from `4 ≤ n`). It also omits `4 ≤ n`. The theorem-level docstring is correct.
4. `Plateau.lean` l.30: "100% Non-Vacuous" is overclaimed (see A3c/A3d). l.26 and l.875 "(Proof 2.2)" point to an external document that isn't named.
5. `minDiam_lt_succ_iff`: the hypothesis `1 ≤ n` is unnecessary (at n = 0 both sides are False). Harmless.

---

## Part B — n = 32 candidate (`c3_n32_opus_best.json`, sha256 `1a567e98…1c3b77`)

I wrote my own scripts (`raw.py`, `exact.py`, `krawczyk.py`, `stress.py`, `sym.py`, `extra.py`, `partial.py`), run with `uv run python`. I did not read or reuse the previous verifier's scripts.

### B1 Raw feasibility — PASS
- Input (float64): min_dist = 1 (smallest pair minus 1 is 0, no negatives), max_dist = 5.4059000051416914, D² = 29.223754865590941.

### B2 Active sets — PASS
- 51 struts (d = 1) and 11 cables (d = D). The counts are **stable across tolerances 1e-12 through 1e-2**.
- Active residuals in the input are ≤ 3.8e-15.
- Gaps at the polished point:
  - nearest inactive strut: (6,22), d−1 = **2.02315253335e-2**;
  - nearest inactive cable: (8,14), D−d = **2.83425699027e-2**.

### B3 High-precision polish — PASS
- Gauge: point 0 fixed at the origin, and the y-coordinate of point 16 fixed, giving a square system of 62 equations in 61 coordinates plus s = D².
- Newton at 80 digits: residuals 1.1e-28 → 2.9e-58 → 1.3e-79, i.e. quadratic convergence. Jacobian σ_min = 0.1707, cond = 118, det = 7.08e25.
- Maximum coordinate shift from the input: 7.6e-15.
- **D² = 29.2237548655908259922165666429** (30 digits; 50 digits: 29.223754865590825992216566642851784829275736891977)
- **D = 5.40590000514168093802879111474** (50 digits: 5.4059000051416809380287911147415930310932193155846)
- At the polished point, min_dist − 1 = −3e-81 and max_dist − D = 8e-81, i.e. both are zero to 80 digits.
- **Rigorous certification:** an interval Krawczyk test on a box of radius 1e-40 gives K(Y) ⊂ int(Y), with max width 2.6e-69. This proves a unique exact root of the active system inside the box. Since the inactive gaps are about 1e-2 ≫ 1e-40, the exact configuration is a valid unit-separated 32-point set.
- Rigorous enclosure: D(32)² ≤ 29.2237548655908259922165666428517848292757369…

### B3' vs Friedman benchmark — MATCH/TIE (not a beat)
- D² − 29.2237548656 = −9.17e-12. The published value is rounded to 10 decimals (half-width 5e-11), so the candidate rounds to exactly 29.2237548656.
- This is consistent with being the same record configuration up to congruence; no improvement can be claimed.
- I did not re-fetch Friedman's live page; the benchmark value is as supplied by the coordinator.

### B4 Tensegrity / rigidity / stress — PASS
- s = 51, c = 11, s + c = **62 = 2n−2**.
- Rigidity matrix 62×64: **rank 61 = 2n−3**. In 70-digit arithmetic the smallest singular value is 1.4e-71 and the next is 0.1407. The flex space has dimension **3, i.e. trivial motions only, so there is no hidden flex**.
- Self-stress space has dimension exactly 1 (left nullspace of R; equilibrium residual 3.7e-70). With the KKT normalization Σw_cable = 1:
  - struts: w ∈ [−1.607277813, −0.077335203], **all < 0** (compression);
  - cables: w ∈ [0.018169953, 0.167403145], **all > 0** (tension).
  - **min/max KKT multiplier = 0.0181700 / 1.6072778 (ratio 0.011305).** None of the 62 multipliers is ≤ 0.
  - An LP that maximizes the minimum multiplier (HiGHS, optimal) returns the same vector, with t* = 0.0181699532.
- Consequence: all multipliers are strictly positive and the gauge-fixed active Jacobian is square and nonsingular. The first-order sufficient condition therefore holds, so this is a **strict isolated local minimiser modulo isometries**. It does not prove global optimality.
- **rat = 0**: minimum degree is 3; degree sequence is 10×3, 16×4, 6×5; no zero-stress vertex.
- **tri = 4** unit triangles, with only 1 pair sharing an edge.
- **|Aut| = 1** (identity only).
- The largest partial self-congruence matches 6 of 32 points (a local mirror motif). There is no crystal patch.
- Convex hull has 16 vertices, and all 16 cable endpoints lie on the hull.
- 13 extra distance coincidences exist at the 1e-9 level. They come from these local motifs and are not a global symmetry.
- **Species: A** (glassy, KKT-minimal, rattler-free, asymmetric). Near-active constraints: none (closest at 2.0e-2).

**Remaining open items:**
- The global optimality of the n = 32 configuration is unproven.
- The BF99 citation should be re-read from the primary source.
- Docstring items F3.1–F3.5 and the "100% Non-Vacuous" wording should be corrected by the Lean maintainer.
