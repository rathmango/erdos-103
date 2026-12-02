# Cycle 21 Phase 2A — Independent Lean 4 Audit (Tracks 1A, 1B, 1C)

- **Targets:**
  - Pre-seal baseline: `af9301e2`.
  - Seal commit: `72d95098` (Lean Tracks 1A–1C plus the Track 2 v2 spec and script).
  - HEAD: `be9fccba`, which adds only the two Track 2 result files. It contains no `.lean` changes (verified).
- **Toolchain:** Lean v4.36.0 + Mathlib, as pinned in the repo.
- **Role:** independent, read-only verifier.
  - No repository file was modified, and `git status` is clean.
  - Probe files and logs are in `scratch/c21_phase2a_opus_scripts/`.

## Verdict: **PASS**

- The diff touches only the files it should.
- The build and fresh elaboration are clean.
- No forbidden constructs appear in code.
- All 27 exported declarations rest on the standard axioms only.
- Every public statement matches the Phase 1-audited blueprint and is proved without vacuous or trivialised hypotheses.
- All four Phase 1 nits are resolved.
- One docstring overclaim (D1) and two cosmetic notes (D2, D3) are non-blocking.

---

## 1. Diff scope ✅

`git diff --stat af9301e 72d9509` lists exactly 7 files:

| File | Change |
|---|---|
| `Erdos103.lean` | **+3** `public import` lines: `UnitContactAndDegreeBounds`, `UnconditionalCablesAndHullConstants`, `WeylEquidistributionAndCavities` |
| `Erdos103/UnitContactAndDegreeBounds.lean` | new, 1359 lines (Track 1A) |
| `Erdos103/UnconditionalCablesAndHullConstants.lean` | new, 721 lines (Track 1B) |
| `Erdos103/WeylEquidistributionAndCavities.lean` | new, 688 lines (Track 1C) |
| `docs/specs/cycle21_u8_697_exact_stage2_spec.md` | +3 / −3 lines: exactly the two optional wording nits (Outcome 2 scope tag; "non-trivial (non-se(2))" wording) |
| `docs/verifications/cycle21_phase1_opus_spec_v2_reaudit.md` | **byte-identical** to my re-audit note (checked with `diff`) |
| `experiments/audit_c21_u8_697_exact_stage2.py` | new (Track 2; audited in Phase 2B) |

- No frozen Lean module and no Paper 1 file is touched.
- `72d9509..be9fccb` contains no `.lean` changes.

## 2. Build and fresh elaboration ✅

| Check | Result |
|---|---|
| `lake build Erdos103 Solution` | `Build completed successfully (7573 jobs)`, exit 0, 0 warnings |
| `lake env lean …/UnitContactAndDegreeBounds.lean` | exit 0, empty output, 10.6 s |
| `lake env lean …/UnconditionalCablesAndHullConstants.lean` | exit 0, empty output, 7.2 s |
| `lake env lean …/WeylEquidistributionAndCavities.lean` | exit 0, empty output, 3.3 s |

## 3. Forbidden-construct scan ✅

I stripped comments, docstrings and strings, then searched for: `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `maxHeartbeats`, `maxRecDepth`, `unsafe`, `implemented_by`, `partial`, `extern`, `opaque`, `Lean.ofReduceBool`, `open Classical`, `noncomputable section`.

- **0 hits** for all of these.
- The only `decide` uses are 12 tiny `(by decide)` proofs of `Fin.val` literal inequalities, inside the bucket proofs of `UnitContactAndDegreeBounds`.
- `open scoped Classical` appears in each module header. This matches the repo-wide convention (the Cycle 19 and 20 modules do the same) and is not a leak, since `Classical.choice` is one of the standard axioms.

## 4. Axiom audit ✅

I enumerated every non-private, non-internal constant whose defining module is one of the three new modules, then ran `Lean.collectAxioms` on each.

| Module | Exported | Private |
|---|---|---|
| UnitContactAndDegreeBounds | 13 | 94 |
| UnconditionalCablesAndHullConstants | 7 | 30 |
| WeylEquidistributionAndCavities | 7 | 30 |

All 27 depend only on `[propext, Classical.choice, Quot.sound]`; the list of non-standard dependencies is **empty**.

- **1A (13):**
  - `disjoint_openSegment_of_unitEdges`
  - `disjoint_segment_of_disjoint_unitEdges`
  - `card_unitNeighbors_le_three_of_mem_extremePts`
  - `card_unitNeighbors_le_four_of_mem_frontier`
  - `two_mul_card_unitEdges_le_six_mul_sub_three_mul_extremePts`
  - `diam_degFive_le_sub_one`
  - `diam_degSix_le_sub_sqrt_three`
  - `card_le_sharp_oler_of_diam_le`
  - `card_lt_sharp_oler_of_diam_le`
  - `card_degSix_le_of_isMinimiser`
  - `card_degLeFour_ge_of_isMinimiser`
  - `card_unitEdges_lt_three_mul_sub_diam_of_isMinimiser`
  - `card_unitEdges_sandwich_of_h_lt_top`
- **1B (6 + 1):**
  - `not_parallel_of_ne_diamEdges`
  - `diamEdges_span_plane_of_isMinimiser`
  - `two_le_card_diamEdges_of_isMinimiser`
  - `card_extremePts_gt_of_h_lt_top`
  - `card_diamEdges_gt_of_h_lt_top`
  - `isMinimiser_curvedHex_one`
  - plus the auto-generated equation lemma `CurvedHex.diamK.eq_1` (see D3)
- **1C (7):**
  - `convexHull_subset_diamHull`
  - `exists_a2_subset_closedBall_card_ge`
  - `card_inter_closedBall_le_of_isSeparated`
  - `card_inter_ball_gt_of_isMinimiser`
  - `exists_mem_dist_lt_of_closedBall_subset_diamHull`
  - `exists_mem_dist_lt_of_mem_diamHull_of_isMinimiser`
  - `exists_mem_dist_lt_sharp_of_mem_diamHull_of_isMinimiser`

## 5. Statement and proof faithfulness

### Track 1A ✅

**Non-crossing**
- `disjoint_openSegment_of_unitEdges` is stated for distinct Sym2 unit edges (`hne : e₁ ≠ e₂`).
- `disjoint_segment_of_disjoint_unitEdges` is stated for vertex-disjoint edges, via a `Finset` intersection equal to ∅.
- Both match the blueprint signatures.

**Bucket lemmas**
- `s_lower_dot_gt_half` proves the exact `ring` identity 3/4 − u₁² − u₂² + u₁u₂ = (1 − u₁)(u₁ − ½) + (1 − u₂)(u₂ − ½) + (3/2)(1 − u₁)(1 − u₂) + ½(½ − u₁u₂). It gets strictness from u₁, u₂ < 1 in the case u₁u₂ ≤ ½.
- `bucket3Upper` uses the thresholds ½ and −½ with the R₋₆₀ and R₋₁₂₀ maps. The key identities (2(1 − x)(1 + 2x), 2(1 + x)(1 − 2x), 1/4 − x², x² − 1/4) are proved with `linear_combination`. Every boundary point is covered by the `≤` / `<` split.

**Degree bounds**
- **Extreme vertex, ≤ 3 neighbours:**
  - `support_nonneg` is applied through A ⊆ conv(extremePts).
  - The (−1, 0) direction is excluded by building P.vᵢ = (L/(L+1))q + (1/(L+1))v_next inside conv(A.erase P.vᵢ), which contradicts the `extremePts` filter.
  - An injection into `Fin 3` finishes the bound.
- **Frontier vertex, ≤ 4 neighbours:** uses the public `Release.exists_support_vector` with inward normal −ν/‖ν‖, `Fin 4` buckets, and bucket 3 for the antipodal direction.
- **Degree-deficit lemmas:** both `diam_degFive_le_sub_one` and `diam_degSix_le_sub_sqrt_three` **handle p₁ = p₂ explicitly** (fixed u = (1, 0)) as well as p₁ ≠ p₂ (u = (p₂ − p₁)/d), with a two-sided projection of q₂ − q₁ onto u (Phase 1 nit resolved).

**Oler helpers and degree counts**
- `card_le/lt_sharp_oler_of_diam_le` split into collinear (|S| ≤ D + 1) and non-collinear cases, using `SharpOler.card_le_sharp_oler`, `polyArea_le_isodiametric_deficit` and `polyPerim_le_pi_mul_diam`. The strict variant gets strictness from the positive π³/(32m²)·D² term.
- `card_degSix_le_of_isMinimiser`:
  - for D ≥ √3, the Oler bound at D − √3 gives slack exactly (π/(2√3))c² ≥ 0 (`field_simp; ring`);
  - for D < √3, A₆ = ∅, and the completed square (π/(2√3))(D − √3/2)² + (1 − π√3/8) + (π/(2√3))c² > 0 holds, using π < 3.15 and √3 < 1.74.
  - The hypothesis `_hn : 3 ≤ n` is unused, which is harmless (the result holds for every n).
- `card_degLeFour_ge_of_isMinimiser`: |A≥5| ≤ n − π(1/√3 − ½ + c/√3)D + (1 + π/(2√3) − π/2), and the constant is < 1 strictly.

**Edge counts**
- `card_unitEdges_lt_three_mul_sub_diam_of_isMinimiser`: the handshake inequality 2|E| ≤ 4n + |A≥5| + |A₆| (via `two_mul_card_unitEdges_eq_sum_deg`) uses **`unitNeighbor_card_le_six` from `PlateauCollapse`** (Phase 1 nit resolved).
- `two_mul_card_unitEdges_le_six_mul_sub_three_mul_extremePts`: ℕ subtraction is safe here, since 3|ext| ≤ 3n ≤ 6n.
- `card_unitEdges_sandwich_of_h_lt_top` is the pair `⟨two_mul_card_sub_two_pi_diam_le_unitEdges_of_h_lt_top hn hh hA, card_unitEdges_lt_three_mul_sub_diam_of_isMinimiser hn hA⟩`. It **cites the Cycle 20 Maxwell lower bound directly** (Phase 1 nit resolved).

### Track 1B ✅

**Parallel diameters**
- `not_parallel_of_ne_diamEdges` holds for any finite A and has no hidden hypotheses.

**Unique-diameter contradiction (`false_of_unique_diam_and_equalY`)**
- It applies `exists_second_order_blocking_stress_of_isMinimiser` with exactly its signature `(hn : 2 ≤ n)`.
- Both hypotheses hold for the chosen field v (zero on equal-Y unit pairs; zero on the unique cable because v p₀ = v q₀ = 0).
- c(p₀, q₀) = 1 follows from Σc = 2 and symmetry. Equilibrium at p₀ along e gives −D, and the second-order inequality gives Σ s‖Δv‖² ≤ 0.
- A neighbour b with s(p₀, b) > 0 and ⟪p₀ − b, e⟫ < 0 forces Y(b) = 0 and X(b) = 1, hence ‖Δv‖² = (D − 1)² > 0, a contradiction.

**The stretch (`stretch_preserves_minimiser`)**
- η = `inf'` over `P_other` of (D² − dist²) > 0. `P_other` is non-empty because it contains the pair (p₀, p₀).
- ε is taken in (0, min(1, η/(6D²))].
- dist(fx, fy)² = dist² + (2ε + ε²)(ΔY)². This preserves the minimiser, the diameter and the uniqueness of the cable, and forces unit struts to have equal Y.

**Span and cable count**
- `diamEdges_span_plane_of_isMinimiser`:
  - n = 3 is handled directly: `minDiam_three` makes all three pairs diametral, and three unit e-coordinates with ±1 differences give a contradiction.
  - n ≥ 4 has D ≥ √2 > 1 via `minDiam_four` and `minDiam_mono`.
  - There is **no `h n < ⊤` hypothesis**.
- `two_le_card_diamEdges_of_isMinimiser` uses two applications of span with orthogonal test vectors.

**Constants**
- `card_extremePts_gt_of_h_lt_top` (3 ≤ n, `h n < ⊤`): the Cycle 20 Barbier bound plus `Finset.sum_lt_sum_of_nonempty` over the Cycle 20 sagitta edge bound. The hypothesis `3 ≤ n` is weaker than the blueprint's `4 ≤ n` and still valid.
- `card_diamEdges_gt_of_h_lt_top` (4 ≤ n): adds `card_diamEdges_ge_half_extremePts`.

**`isMinimiser_curvedHex_one`**
- Uses `isMinimiser_iff_diam_eq`, `curvedHex_mem_separatedSets`, `curvedHex_diam`, `minDiam_seven` and `Real.sin_pi_div_six`.

### Track 1C ✅

**`exists_a2_subset_closedBall_card_ge`**
- This is a genuine translation-averaging proof:
  - E = a2Map⁻¹(disk) has volume (2π/√3)R², from `Measure.addHaar_preimage_linearMap`, `det_a2Map` and `volume_disk_eq`.
  - Integer translates of the unit square cover E.
  - An lintegral pigeonhole step gives a translate x₀ with count ≥ ⌈target⌉.
- S is unit-separated (`one_le_dist_a2Vec`), A₂-congruent (`vaddConst`) and inside the ball.
- R = 0 is handled.

**Local counts**
- `card_inter_closedBall_le_of_isSeparated`: the Oler helper at D = 2r.
- `card_inter_ball_gt_of_isMinimiser`:
  - 2(r − 1) ≤ D is proved via the far endpoint and the point w.
  - A′ = A_out ∪ S is disjoint, unit-separated and has diameter ≤ D.
  - The strict helper and n ≥ (π/(2√3))D² + (π/√3)cD complete the bound.

**Cavity bound**
- `exists_mem_dist_lt_of_closedBall_subset_diamHull` proves **`X ≤ (√X)²` by cases** (Phase 1 nit resolved), so it holds even for a negative radicand.

**Global covering radius**
- `exists_mem_dist_lt_of_mem_diamHull_of_isMinimiser` has two branches:
  - **D ≤ 64:** any point of A works, since D ≤ 8√D.
  - **D > 64:** Cycle 20 public Part 3, closedBall z₀ (D/2 − 3√D) ⊆ conv A. Then:
    - `dist_le_diam_sub_inradius_of_mem_diamHull` gives dist(z, z₀) ≤ D/2 + 3√D;
    - ρ < √D, using c ≥ 0 and √3/(2π) < 0.3;
    - the radial pull-back to R_pull = D/2 − 4√D gives dist(z, z′) ≤ 7√D;
    - closedBall z′ ρ ⊆ conv A ⊆ diamHull A.
  - Result: dist < 8√D + 1. There is no `h n < ⊤` and no D₀ threshold.
- The sharp variant uses Part 2 with R_pull = D/2 − E_w − E_out − ρ ≥ 0, taken from the explicit `hfit` hypothesis (which is not vacuous: it is satisfiable for large D).

## 6. Docstring and cosmetic notes (non-blocking)

- **D1 — docstring overclaim.** `isMinimiser_curvedHex_one` says it "pins the exact survival window of the `CurvedHex` family". In fact it establishes k = 1 as optimal and k ≥ 6 as refuted; **k = 2–5 remain open** (k = 5 is conditional in `CurvedHex.lean`). Suggested rewording: "brackets the survival window: optimal at k = 1, refuted for all k ≥ 6; k ∈ {2, …, 5} open".
- **D2 — unused hypothesis.** `card_degSix_le_of_isMinimiser` carries an unused `_hn : 3 ≤ n`. It is harmless and keeps the API uniform.
- **D3 — exported equation lemma.** The equation lemma `CurvedHex.diamK.eq_1` is generated and exported from module 1B because `isMinimiser_curvedHex_one` unfolds `CurvedHex.diamK`. It is standard-axiom and harmless, but it means the module exports one constant outside its own conceptual namespace.

## 7. Reproduction (read-only)

```
git diff --stat af9301e 72d9509 ; git diff --quiet 72d9509 be9fccb -- '*.lean'
lake build Erdos103 Solution
lake env lean Erdos103/{UnitContactAndDegreeBounds,UnconditionalCablesAndHullConstants,WeylEquidistributionAndCavities}.lean
lake env lean Axioms21.lean     # environment enumeration + collectAxioms (scratch/c21_phase2a_opus_scripts/)
python3 scan.py <3 modules>     # comment-stripped forbidden-token scan
```
