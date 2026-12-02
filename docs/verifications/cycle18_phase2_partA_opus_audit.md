# Cycle 18 — Phase 2 Part A: Independent Lean 4 Audit (commit `f970933`)

- **Role:** Independent Verifier, read-only.
  - No repository file was modified. `git status` shows only the untracked `experiments/results/cycle18_h5_h4_audit.json`, which I ignored as instructed.
  - All local audit files (axiom-audit harness, logs, an extracted script copy) live outside the repo.
- **Target:** `research/cycle18` @ `f970933403ad5bb5cbb2e9c445a1023dfe3349e5`, toolchain `leanprover/lean4:v4.36.0`.
- **as_of:** 2026-12-02 (UTC).
- **Independence:** fresh-context Claude Opus. I am also the Phase 1 auditor, so this is a different model family from the proposer, with the same verifier.

## Verdict Summary

| # | Check | Verdict |
|---|---|---|
| 1 | Build & fresh elaboration | **PASS** |
| 2 | Axioms & forbidden keywords | **PASS** |
| 3 | Frozen-file & diff hygiene | **PASS** (Lean); non-Lean hygiene notes in §3 |
| 4 | `Tensegrity2Local` faithfulness / non-vacuity / Phase 1 notes | **PASS WITH NOTES** (docstring wording only) |
| 5 | `SharpOler` faithfulness / non-vacuity / Phase 1 notes | **PASS WITH NOTES** (documentation cross-references only) |
| 6 | Pre-seal hygiene (spec v2.1 + script before results) | **PASS WITH NOTES** |

**No blockers. Nothing needs to change in the Lean code.** All notes concern prose or hygiene.

---

## 1. Build & Fresh Elaboration — PASS `[V]`

| Command | Exit | Errors | Warnings | Wall time |
|---|---|---|---|---|
| `lake build Erdos103 Solution` | 0 | 0 | 0 | 4.5 s ("Build completed successfully (7335 jobs)", cached replay) |
| `lake env lean Erdos103/Tensegrity2Local.lean` | 0 | 0 | 0 (empty output) | 9.4 s |
| `lake env lean Erdos103/SharpOler.lean` | 0 | 0 | 0 (empty output) | 29.0 s (128 s CPU) |

The two `lake env lean` runs re-elaborate each module from source against the built imports.

---

## 2. Axioms & Forbidden Keywords — PASS `[V]`

**Keyword scan.** I searched both files for `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `set_option`, `opaque`, `implemented_by`, `extern`, `elab`, `macro`, `@[csimp]` and `debug`.
- **Zero occurrences in code.**
- The only hits are the docstring phrase "`sorry`-free" (Tensegrity2Local line 16; SharpOler lines 22 and 6405).

**Exhaustive axiom audit.** A scratch Lean file enumerates every constant whose defining module is the target, skipping private and internal names, and calls `Lean.collectAxioms` on each.
- **`Erdos103.Tensegrity2Local`:** 22 public non-internal constants (44 private). Every one depends only on **`[propext, Classical.choice, Quot.sound]`**.
  - These are the 11 user-facing declarations: `exists_localized_second_order_obstruction_of_h_lt_top`, `exists_supp_cable_blocking_stress_of_h_lt_top`, `no_single_vertex_unilateral_escape_of_h_lt_top`, `exists_pos_local_stress_every_vertex_of_h_lt_top`, `IsRattlerPeelingSequence`, `IsRattlerPeelingSequence.subset_core`, `exists_rattler_lifted_velocities`, `lift_rattlers_quadratic_release`, `lift_rattlers_h_eq_top`, `lift_rattlers_strict_diam_decrease`, `not_isMinimiser_of_lift_rattlers_strict_diam_decrease`.
  - Plus the auto-generated `IsRattlerPeelingSequence.{nil, cons, rec, recOn, casesOn, brecOn, below, below.*}`.
- **`Erdos103.SharpOler`:** exactly 3 public constants (463 private), each depending only on **`[propext, Classical.choice, Quot.sound]`**: `card_le_sharp_oler`, `secondOrderDefect_le_sqrt3_div_two_add_inv`, `eventually_secondOrderDefect_lt_sqrt3_div_two_add`.
- `#print axioms` spot checks agree.

---

## 3. Frozen-File & Diff Hygiene — PASS `[V]`

`git diff research/cycle17..f970933 --stat` touches 9 files:
- **Lean:** `Erdos103/SharpOler.lean` (new, 6680 lines), `Erdos103/Tensegrity2Local.lean` (new, 2197 lines), and `Erdos103.lean`. The only change to `Erdos103.lean` is two added `public import` lines.
- **Docs and experiment:** `docs/RESEARCH_PROTOCOL.md`, the Cycle 18 debate, the spec, two Phase 1 verification reports, and `experiments/audit_c18_rattler_lifted_and_crossover.py`.

**Zero modifications** to `Challenge.lean`, `Solution.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `comparator.json`, or any prior `Erdos103/*.lean` module. That includes `VoronoiPacking`, `SecondOrderBounds`, `Tensegrity2`, `UnifiedCaging`, `HullDefectScaling` and `BezdekFodor8`.

SharpOler keeps its own private copies of the helpers it needs (e.g. `planeToProd` and the `_r` cap lemmas). It does **not** redefine `polyArea`, `polyPerim` or `secondOrderDefect`. With full names printed, the public statement resolves to `Erdos103.VoronoiPacking.polyArea`/`polyPerim`, `Erdos103.BezdekFodor8.CyclicPoly`/`extremePts`, and `Erdos103.secondOrderDefect`/`minDiam`.

**Non-Lean hygiene notes (I7.d; not blocking for Lean):**
- (h1) The committed `docs/RESEARCH_PROTOCOL.md` now carries dispatch IDs and terminal/session-style IDs.
- (h2) The committed superseding note in `docs/debates/cycle18_abduction_debate.md` uses absolute `<local-path> links. Earlier debate logs do the same.
- Run `assay lint` and consider relative links.

---

## 4. `Tensegrity2Local.lean` — PASS WITH NOTES `[V]`

| Phase 1 requirement | Where | Status |
|---|---|---|
| **2A:** `IsMinimiser`; generators restricted to edges **incident to S** (`p ∈ S ∨ q ∈ S`, T1); disjoint strut/cable index `(S₁ ⊕ S_D) ⊕ Unit` for `D = 1` (T2); symmetric `s, c` (T3); no virial claim (T4); dichotomy (i) `∑c = 2` or (ii) `c ≡ 0`, `∑s = 1`, `v p = v q` on `supp s` | `exists_localized_second_order_obstruction_of_h_lt_top` (l.178) | ✓ |
| **2A-Supp:** `S := A.filter (v · ≠ 0)`; **`∑c = 2` unconditional** (no disjunction in the conclusion); case (ii) killed by the virial | `exists_supp_cable_blocking_stress_of_h_lt_top` (l.686) | ✓ |
| **2B.1** for all n ≥ 3, weak inequalities on both struts and cables. n = 3 via `minDiam_three` (equilateral, each neighbour is both strut and cable); n ≥ 4 via `minDiam_four`, D ≥ √2 > 1, and 2A-Supp (`D ≤ ∑ s ≤ 1`) | l.852 | ✓ |
| **2B.2:** `(unitNeighbors A p₀).Nonempty` ∧ strictly positive `s` on unit neighbours and `c` on diametral partners, in exact equilibrium (Stiemke by summing per-generator witnesses) | l.1106 | ✓ |
| **N4.1 attribution:** "clean formal strengthening of `UnifiedCaging` (`h_eq_top_of_strut_cable_cone_escape`, `h_eq_top_of_quadratic_arc_escape`)"; local jamming (Torquato–Stillinger 2001; Donev–Torquato–Stillinger–Connelly 2004); Connelly–Whiteley 1996 | module doc + 2B docstrings | ✓ |
| **N5.2 same-round mutual escapes:** `IsRattlerPeelingSequence.cons` requires a strict escape against **`S_below ∪ R`** | l.1341 | ✓ |
| **N5.1 hierarchical per-round `M_r`:** the induction in `exists_rattler_lifted_velocities` picks one `M > 0` per attached round, dominating `|⟨p − q, v_b q⟩| + 1` over cross edges R × S_below. Within a round the escapes are mutual, so a shared `M` works there. | l.1366 | ✓ |
| **N5.3 S₁-internal struts with Δv = Δa = 0:** `hstrut_S1` in 2C.2 keeps the "first order = 0 ∧ second order = 0 ∧ third order ≥ 0" branch, which (0, 0) satisfies. The docstring says this explicitly. S₁-internal cables must shrink strictly (correct for a strict decrease). | `lift_rattlers_strict_diam_decrease` (l.1901) | ✓ |
| **2C.2 corollary** `¬ IsMinimiser A.card A` | l.2175 | ✓ |

### Non-vacuity `[V]`
- `BatemanErdos.h_eq_one_of_le_seven` gives `h n = 1` for n ≤ 7. So 2A, 2A-Supp, 2B.1 and 2B.2 are **unconditional theorems for n ∈ {3, …, 7}**, and minimisers exist by `exists_isMinimiser`.
- For larger n the hypothesis `h n < ⊤` is the expected (conjectural) regime, which matches the project's conventions.
- `IsRattlerPeelingSequence` is satisfiable (`nil`, or any round of rattlers with no active edges), so the 2C hypotheses are consistent.

### Notes
- **n4.1 (docstring over-claim, I5.b).**
  - The module doc says 2C.1 is "yielding a continuum of pairwise-incongruent equal-diameter unit-separated configurations". The `lift_rattlers_quadratic_release` docstring says "produces a continuum of … sets".
  - The formal conclusion only gives lifted fields satisfying every release condition, plus ∃ δ > 0 such that for all t ∈ (0, δ), `A.image γ_t ∈ separatedSets A.card` and `diam ≤ diam A`.
  - It does **not** assert distinctness, incongruence, a non-constant quartic `sqSum`, or equal diameter. For an arbitrary A the diameter may drop. Incongruence (and h = ⊤) is formal only in `lift_rattlers_h_eq_top`, for minimisers, through `collective_quadratic_release_h_eq_top`.
  - Suggested rewording: "…for all t ∈ (0, δ), `A.image γ_t` is unit-separated with `diam ≤ diam A`; on minimisers this yields `h n = ⊤` (`lift_rattlers_h_eq_top`)".
- **n4.2 (sharpness).**
  - The 2B.1 claim "sharp at n = 2" is unformalized prose, but it is true (Phase 1: v₀ ⊥ (p₀ − q) is allowed).
  - 2B.2 is **not** sharp at n = 2: its conclusion holds trivially there (`U = C = {q}`, s = c = 1). The `n ≥ 3` hypothesis in 2B.2 is an artefact of deriving it from 2B.1. The current docstrings make no such claim for 2B.2, so nothing needs to change; just don't add one.

---

## 5. `SharpOler.lean` — PASS WITH NOTES `[V]`

### Public statements (checked with full names printed)
- **`card_le_sharp_oler`:** for all A : Finset Plane and m : ℕ, if `IsSeparated' 1 ↑A`, then for every `P : CyclicPoly (extremePts A) m`, `↑A.card ≤ 2/√3 * VoronoiPacking.polyArea P + 1/2 * VoronoiPacking.polyPerim P + 1`.
  - These are exactly Oler's constants **2/√3, 1/2, 1**, with no extra hypotheses.
  - `CyclicPoly` carries `hm : 3 ≤ m`.
  - The theorem is non-vacuous: `exists_cyclicPoly` builds such a P for any non-collinear A, and the defect theorem uses it.
  - It strictly strengthens `VoronoiPacking.card_le_voronoi_packing` (perimeter coefficient 1/√3 → 1/2).
- **`secondOrderDefect_le_sqrt3_div_two_add_inv`:** for all n ≥ 3, `secondOrderDefect n ≤ √3/2 + 3/(16 * minDiam n)`. This is the **C = 3/16** recommended in Phase 1, obtained from `hconst_lt : 2√3/π − 3/4 < 3/8`.
- **`eventually_secondOrderDefect_lt_sqrt3_div_two_add`:** for all ε > 0, eventually `secondOrderDefect n < √3/2 + ε`.

### Phase 1 notes, located in the code
- **N1.0:** `tangent_gt_inv_sqrt3_r` (h < 1/(4√3) gives s > 1/√3 via 47/48 > 1/3); `cos_pos_of_caps_inter_r` (intersecting depth-√3/4 caps give cos(φ₁ − φ₂) > 0); `edge_caps_maximal_disjoint_r`; `edge_cap_subset_{ccw,cw}_r`. ✓
- **N1.1:** `straddle_or_adjacent_dominates_r`. If edge j fails to straddle on one side (threshold 1/√3, which exceeds the needed (1 − h)/2), the adjacent edge strictly dominates it. This is used to show that Jmax edges straddle. `R_ear_subset_W_closed` then requires straddle > 1/2 on both sides. ✓
- **Interior Subcases I.1/I.2/I.3:** `cell_volume_interior_subcase_I2`, `two_triangle_quad_vol` and `cell_volume_interior_sharp`. ✓
- **Vertex Regime E.1 (Opus G-region):** `corner_Core_G_props` and `cell_volume_extreme_regime_E1`, whose closing identity reproduces f(β) exactly. ✓
- **Vertex Regime E.2 (N2.1):** `quad_area_ge_sqrt3_E2` and `cell_volume_extreme_regime_E2`.
  - E.2 applies when an effective opposite edge in `J_mid` has h < thr and straddles.
  - The repair proves `vol(W_closed) ≥ √3/2 ≥ f(β)` through the 4-corner quad conv{C₁, C₂, T_R, T_L}.
  - This is a stronger repair than the one I proposed in Phase 1, and it is kernel-checked.
- **Measure-zero bisectors:** `convex_W_closed_and_volume_eq` converts the closed cells to open cells.
- **Attribution:** "Oler 1961 (Zassenhaus conjecture); Folkman–Graham 1969; cf. Groemer 1960". The exact form is not credited to Groemer alone, and the module claims a self-contained formal proof of a classical inequality, not a new theorem. ✓

### Notes
- **n5.1.** The frozen `SecondOrderBounds.lean` (lines 60 and 2040) still says "formalizing the sharp classical constant √3/2 is deferred". That is now superseded by `SharpOler`. The file is frozen, so add a cross-reference in the project docs, status file or paper instead.
- **n5.2.** "Zero triangulation" in the module doc means no triangulation of the point set. Subcase I.3 and Regime E.2 do use two-triangle *area* decompositions of an explicit quadrilateral. This is consistent, but one clarifying clause would help readers.

---

## 6. Pre-Seal Hygiene — PASS WITH NOTES `[V]`

- **Commit contents.** `f970933` contains `docs/specs/cycle18_h5_h4_spec.md` (Spec ID `cycle18-h5-h4-v2.1`) and `experiments/audit_c18_rattler_lifted_and_crossover.py`.
- **No results committed yet.** No Cycle 18 results JSON is tracked (`git ls-files experiments/results | grep cycle18` is empty). The results file exists only untracked, so sealing came before any results commit. Part B should also compare the results file's creation time with the commit time (2026-12-02 07:23:55 +0900).
- **Spec v2.1 fixes:**
  - **NB1(a):** `N_gate = {97, 103, 115, 121}`. 109 moved to `N_exp` with the Cycle 9 audit disclosure. The n = 85 seed-baseline exposure is disclosed. The Death threshold is now k ≥ 3 of 4. ✓
  - **NB2:** `Inconclusive` fires "otherwise", with `n_jammed_but_beaten` reported. The outcomes are exclusive and exhaustive. ✓
  - **C1:** certificate uses qualifying consecutive pairs (t_k, t_{k+1}), reports the pair with the largest t_k, and `certificate_not_found` covers |Δ| < 1e-12, κ* ≤ 1e-7, and no qualifying pair. ✓
  - **C2:** w-tight rows = (E(S₁) ∖ E⁺) ∪ {e ∈ E⁺ : |(Gw)_e| ≤ 1e-8}. ✓
  - **C3:** a discrepancy counts as "explained" only via a logged status-2 retry; otherwise `oracle_regression_certified = False` and the Part 3A numbers drop to `[E]`. ✓
  - **C4:** the < 10 min figure is a planning target and **not** a stopping or truncation rule; per-LP `time_limit = 10.0`. ✓
  - **C5:** a superseding note is appended to the debate log. ✓
- **Script matches the spec on every point I spot-checked:**
  - `N_GATE`, `N_DESC`, `N_EXP`, `N_BRIDGE_UNEXP` constants;
  - `solve_lp_fallback`: 3-step chain, `time_limit`, and `infeasible_all_solvers` vs `solver_unknown`;
  - the §1.3 3-DOF gauge: `A_eq` rows a_a = 0 and −dp_y·a_{b,x} + dp_x·a_{b,y} = 0, with no length pin;
  - C2 rows;
  - the C1 certificate logic: pairs scanned from the largest t, then `certificate_found` → `sub_kkt` → `not_found`;
  - `evaluate_n_gate`: Null, else Death (`n_jam_all == 0 and k_eval >= 3`), else Inconclusive; `assert n_tot == 4`.
- **n6.1 (minor, conservative).** `solve_lp_fallback` sets `status2_retry = True` only when the **first** solver returns status 2. A status-2 result from the second solver is not logged as a retry event, so C3 could classify such a discrepancy as *unexplained*. That errs on the safe side (oracle marked uncertified), so it is acceptable; document it in Part B if it occurs.
- **n6.2:** see (h1) and (h2) in §3 (IDs and absolute paths in committed docs).

---

## Still `[U]` / Deferred to Part B
- The seal-versus-results ordering (results file creation time vs commit time), and how the results JSON conforms to the spec.
- Whether the C3 regression oracle passes on the actual run.

---

## Addendum (written after the report was sent)

While I was finishing, `research/cycle18` advanced past `f970933`:
- `dbd0855`: "pre-seal bugfix: read c17['tier_a_runs'] key in regression oracle (zero results written prior)".
- `f3f46cb`: "record sealed H5+H4 audit results JSON (from dbd0855)", committed 07:28:06 +0900.

**Neither commit touches any `*.lean` file** (`git diff --stat f970933..f3f46cb -- '*.lean'` is empty), so Part A items 1–5 still hold at the current HEAD.

For Part B, item 6 needs a follow-up. The sealed script was changed after the seal commit and before the results were generated: the results come from `dbd0855`, not `f970933`. Part B should:
- confirm that the `dbd0855` diff contains only the stated key fix;
- confirm that no results were written before it (I4.b disclosure);
- treat `dbd0855` as the effective seal.
