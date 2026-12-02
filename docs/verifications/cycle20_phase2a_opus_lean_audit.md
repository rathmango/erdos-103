# Cycle 20 Phase 2A — Independent Lean 4 Audit (Tracks 1A, 1B, 1C)

- **Target:** `research/cycle20` @ `5ca39d99` (HEAD).
  - The Lean code was sealed at `868294c9`; `5ca39d9` adds only the Track 2 JSON results.
  - Base for the diff: `b3d4a884`.
- **Toolchain:** Lean v4.36.0 + Mathlib, as pinned in the repo.
- **Role:** independent, read-only verifier.
  - No tracked file was modified.
  - My probe files and scripts live in `<local-audit-dir>/c20_phase2a_opus_scripts/`, outside the repo.
- **Disclosure:** to reproduce the provenance of the k = 7 witness, I re-ran the sealed C19 seed generator and SLTP once on the already-exposed n = 169. This is not an `N_confirm` integer.

## Verdict: **PASS**

All checks pass:
- The diff touches only the files it should.
- The build and fresh elaboration are clean.
- No forbidden constructs appear in code.
- All 23 exported declarations rest on the standard axioms only.
- Every Phase 1 fix (F1A-1..3, F1C-1..2) is implemented correctly.
- Every public statement is faithful, has no hidden hypotheses, and has an honest docstring.
- I reproduced both curved-hex integer witnesses bit-for-bit from their stated sources.

Two housekeeping notes (H1, H2) do not affect the verdict.

---

## 1. Frozen-file boundary ✅

`git diff --stat b3d4a88 868294c -- '*.lean' lakefile.toml lean-toolchain lake-manifest.json` gives:

```
Erdos103.lean                              |    3 +
Erdos103/CircularityAndWidthStability.lean | 1644 +
Erdos103/CurvedHexComplete.lean            |  840 +
Erdos103/GlobalRigidityAndHullSharp.lean   |  656 +
```

- `Erdos103.lean` gains exactly three `public import` lines: `CircularityAndWidthStability`, `GlobalRigidityAndHullSharp` and `CurvedHexComplete`.
- No frozen module is touched, and nothing changed in `lakefile`, `lean-toolchain` or `lake-manifest`.
- `868294c..5ca39d9` contains no `.lean` changes.

## 2. Build and fresh elaboration ✅

| Check | Result |
|---|---|
| `lake build Erdos103 Solution` | `Build completed successfully (7567 jobs)`, exit 0, 0 warnings |
| `lake env lean …/CircularityAndWidthStability.lean` | exit 0, empty output, 11.9 s |
| `lake env lean …/GlobalRigidityAndHullSharp.lean` | exit 0, empty output, 4.1 s |
| `lake env lean …/CurvedHexComplete.lean` | exit 0, empty output, 3.7 s (all kernel `decide` witnesses) |

## 3. Forbidden-construct scan ✅

I stripped comments, docstrings and strings from all three modules, then searched the remaining code for: `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `maxHeartbeats`, `maxRecDepth`, `unsafe`, `implemented_by`, `partial`, `extern`, `opaque`, `Lean.ofReduceBool`.

- **0 hits** for every one of these.
- The only `decide` occurrences are in `CurvedHexComplete`:
  - Bool-valued `decide` inside the checker functions;
  - plain kernel `by decide` for the witness checks.

## 4. Axiom audit ✅

I enumerated every non-private, non-internal constant whose defining module is one of the three new modules, then ran `Lean.collectAxioms` on each.

| Module | Exported | Private |
|---|---|---|
| CircularityAndWidthStability | 11 | 132 |
| GlobalRigidityAndHullSharp | 8 | 60 |
| CurvedHexComplete | 4 | 206 |

All 23 depend only on `[propext, Classical.choice, Quot.sound]`; the list of non-standard dependencies is **empty**.

- **1A (9 theorems + 2 definitions):**
  - `sum_widthPartition_eq_polyPerim`
  - `four_mul_polyArea_le_diam_mul_polyPerim`
  - `barbier_perim_deficit_le_const`
  - `widthFun_lipschitz_diam`
  - `directional_width_ge_diam_sub_sqrt`
  - `directional_width_ge_of_isMinimiser`
  - `exists_antiperiodic_eq_zero`
  - `steiner_annular_circularity_of_isMinimiser`
  - `steinerCentroid.eq_1` (the auto-generated equation lemma)
  - definitions `steinerCentroid` and `centeredOdd`
- **1B (7 theorems + 1 definition):**
  - `hull_max_edge_lt_two_mul_sqrt_two_diam_sub_one_of_h_lt_top`
  - `card_diamEdges_le_card_extremePts`
  - `card_diamEdges_le_pi_mul_minDiam`
  - `card_diamEdges_sandwich_of_h_lt_top`
  - `finrank_bilateralFlex_le_card_diamEdges_add_two_of_h_lt_top`
  - `two_mul_card_le_unitEdges_add_two_mul_diamEdges_add_two_of_h_lt_top`
  - `two_mul_card_sub_two_pi_diam_le_unitEdges_of_h_lt_top`
  - definition `bilateralFlexSubspace`
- **1C (4 theorems):**
  - `minDiam_127_lt_curvedHex_six`
  - `minDiam_169_lt_curvedHex_seven`
  - `minDiam_curvedHex_lt_of_six_le`
  - `not_isMinimiser_curvedHex_of_six_le`

## 5. Mathematical and blueprint soundness

### Track 1A — `CircularityAndWidthStability` ✅

**Perimeter identity and 4A ≤ DL**
- `sum_widthPartition_eq_polyPerim` telescopes ∫⟨v, u⟩ = ⟨v, t(a)⟩ − ⟨v, t(b)⟩ over the m edge arcs, using `ht_edge`. It then folds onto the half-period using `supportFun(θ + π)` and `widthFun_eq_on_widthPartition`. Correct.
- `four_mul_polyArea_le_diam_mul_polyPerim`: on each arc 0 ≤ w ≤ ‖d‖ ≤ D, so w² − w′² ≤ D·w. This feeds `two_mul_polyArea_le_half_sum_width_integral` and gives 4A ≤ DL. Exact.
- The hypothesis `_hD : 0 ≤ D` is unused but harmless.

**Barbier deficit**
- `barbier_perim_deficit_le_const`:
  - the lower bound 0 ≤ πD − L is `polyPerim_le_pi_mul_diam`;
  - the upper bound comes from D(πD − L) ≤ 4(πD²/4 − A) and Cycle 19's `linear_isodiametric_area_stability`;
  - result: **πD − L ≤ 2π(√3/2 − c_n) + 2√3/D**, with the exact constant.
- No `h n < ⊤` is assumed; only `3 ≤ n` and `IsMinimiser`.

**F1A-1 — D-Lipschitz width ✅**
- `widthFun_lipschitz_diam` is proved directly from `widthFun_eq_sup_pair`: w(θ) = max over i, j of ⟨vᵢ − vⱼ, u(θ)⟩, each term ‖vᵢ − vⱼ‖ ≤ D Lipschitz.
- It does not use `supportFun_lipschitz`.

**Tent argument**
- `directional_width_ge_diam_sub_sqrt` lays a D-Lipschitz tent of half-width δ = M/D ≤ 1 < π/2 inside the window [θ − π/2, θ + π/2]. That window integrates to πD − L by π-periodicity (`Function.Periodic.intervalIntegral_add_eq`). The result is M²/D ≤ πD − L, hence **D − √((πD − L)D) ≤ w(θ)**.
- `directional_width_ge_of_isMinimiser` substitutes the Barbier bound to get D − √(2π(√3/2 − c)D + 2√3).

**Steiner centroid and the deficit**
- `steinerCentroid P = (2/π)∫₀^π g·(cos, sin)` is intrinsic: it does not depend on the width partition W.
- `centeredOdd = g − ⟨z₀, u⟩`.
- The factor-1 deficit is S_g′ − S_g ≤ πD²/4 − A. It follows from `sum_widthPartition_centered_odd_deficit_eq` (translation invariance) and `sum_widthPartition_odd_deficit_le`.

**Parseval step**
- The derivative g̃′ is the right-continuous step function given by a sum of `Ico` indicators over the doubled 2r-arc partition of [a, a + 2π]. `HasDerivWithinAt (Ioi x)` holds on all of `Ioo a b`.
- **`fourierCoeffOn_of_hasDeriv_right`** with `g̃(b) = g̃(a)` gives ĝ′(n) = i·n·ĝ(n).
- Even modes vanish by π-antiperiodicity. The ±1 modes vanish by the choice of Steiner centroid (`integral_centeredOdd_mul_cos/sin`).
- The termwise comparison 9‖ĝ(n)‖² ≤ ‖ĝ′(n)‖² uses |n| ≥ 3 ⇒ n² ≥ 9, plus `hasSum_sq_fourierCoeffOn` and `tsum_sq_fourierCoeffOn`. Converting back from the full period to the half period gives **9·S_g ≤ S_g′**, hence S_g′ ≤ (9/8)(πD²/4 − A).

**F1A-2 — zero of the translated odd part ✅**
- `exists_antiperiodic_eq_zero` is applied to **`centeredOdd P`**, i.e. the translated odd part, not to g.
- θ is shifted by kπ into [θ₀, θ₀ + π]; this preserves |g̃|.
- The right-derivative FTC (`integral_eq_sub_of_hasDeriv_right_of_le`) on both sides gives 2|g̃| ≤ ∫|g̃′|.
- Cauchy–Schwarz on a window of length π gives |g̃|² ≤ (π/4)·S_g′ ≤ (9π/32)(πD²/4 − A).

**Outer radius**
- (9π/32)·[(π/2)(√3/2 − c)D + √3/2] = (3π/8)²·[(√3/2 − c)D + √3/π] (checked with `field_simp`).
- Together with h − ⟨z₀, u⟩ = w/2 + g̃ ≤ D/2 + |g̃|, this gives **dist(x, z₀) ≤ D/2 + (3π/8)√((√3/2 − c)D + √3/π)** for every x ∈ A.
- A negative radicand cannot make the statement false. Mathlib's `Real.sqrt_le_sqrt` and `Real.sqrt_mul` are applied with their side conditions satisfied, so the chain is valid unconditionally.

**F1A-3 — inner radius ✅**
- **Sharp form:** `closedBall z₀ (D/2 − ½√(2π(√3/2 − c)D + 2√3) − (3π/8)√((√3/2 − c)D + √3/π)) ⊆ convexHull ℝ A`.
  - Proved through `geometric_hahn_banach_closed_point`: a continuous functional is represented as ⟨·, w⟩, normalised to some u(θ) via `Complex.arg`, and compared with `supportFun`.
- **Absolute form, C_in = 3:**
  - It is derived from the sharp form using c ≥ 0 and D ≥ 1.
  - The width term satisfies E_w ≤ 1.5√D, because π√3 + 2√3 < 9.
  - The odd-part term satisfies E_out ≤ 1.18 × 1.2√D ≈ 1.416√D, because √3/2 + √3/π < 1.43, √1.43 < 1.2 and 3π/8 < 1.18.
  - So 1.5 + 1.416 < 3, consistent with the Phase 1 constant C_in* = 2.8947.
- The docstring discloses that the bound is vacuous when D ≤ 36 (n ≲ 1200).

### Track 1B — `GlobalRigidityAndHullSharp` ✅

**Sagitta** (`3 ≤ n`, `h n < ⊤`, `IsMinimiser` all explicit)
- **Parallelogram law:** `dist_sq_midpoint_plane` gives ‖x − mᵢ‖² ≤ D² − L²/4, so z\* = mᵢ + s·n_out ∈ `diamHull A`, with s = D − √(D² − L²/4) ≥ 0 because L ≤ D.
- **Orientation:** n_out = (u₁, −u₀); `inner_rotNeg90_eq_neg_det2` and `support_nonneg` give ⟨q − mᵢ, n_out⟩ ≤ 0. The sign is correct.
- **Distance bound:** s ≤ ⟨z\* − q, n_out⟩ ≤ dist(z\*, q).
- **Saturation:** `isUnitSaturated_of_isMinimiser_of_h_lt_top` gives s < 1.
- **Conclusion:** (D − 1)² < D² − L²/4, so **L < 2√(2D − 1)**.
- **Edge cases:** at n = 3, D = 1 and the claim reduces to L < 2.

**Hopf–Pannwitz**
- `card_diamEdges_le_card_extremePts` uses the frozen lemma `UnifiedCaging.mem_extremePts_of_diamPartner_nonempty` for the step "a diametral endpoint is an extreme point".
- The minimal-step partner φ (`Finset.exists_min_image` on `step`) feeds `Eleven.diam_chords_alternate_of_disjoint` with arguments in the exact signature order: (u, u′, v, v′) and the six distinctness hypotheses.
- The strict chain 0 < step(u, u′) < step(u, v) < step(u, v′) < m contradicts both disjuncts via `omega`.
- This yields `diamEdges A ⊆ active.image phi` and card ≤ m.
- **Edge cases:** collinear A is excluded by `not_collinear_of_isMinimiser_three`; m = 3, stars and shared endpoints need no special case.
- `card_diamEdges_le_pi_mul_minDiam`: each hull edge is ≥ 1, the perimeter is ≤ πD, so |ext| ≤ πD.
- The sandwich theorem pairs this with the frozen `card_diamEdges_ge_half_extremePts` (4 ≤ n, `h n < ⊤`).

**Nullity and Maxwell bounds** (`1 ≤ n`, `h n < ⊤`, `IsMinimiser` explicit)
- `bilateralFlexSubspace A` is the subspace of v : A → Plane with ⟨p − q, v_p − v_q⟩ = 0 on **all** ordered unit pairs and all ordered diameter pairs. It is a faithful definition.
- Ψ(v)(e) = det2(p_e − q_e, v_{p_e} − v_{q_e}). On ker Ψ, `eq_zero_of_inner_eq_zero_of_det2_eq_zero` forces v_p = v_q on every cable.
- `collective_linear_release_h_eq_top` (strut ≥ 0, cable `Or.inr`) contradicts `h n < ⊤` unless v is constant. So ker Ψ embeds into `Plane` (dimension ≤ 2), and finrank ≤ |diamEdges| + 2.
- **Maxwell bound:** R : (A → Plane) → (Es → ℝ) × (Ec → ℝ) satisfies ker R ≤ bilateralFlexSubspace, and finrank(A → Plane) = 2n. Hence **2n ≤ |unitEdges| + 2|diamEdges| + 2**, and with Hopf–Pannwitz, **2n − 2πD − 2 ≤ |unitEdges|**.
- **No Sym2 factor of 2:**
  - Es = `incidentUnitEdges A A` and Ec = `diamEdges A` are images of filtered A ×ˢ A into `Sym2`, so (p, q) and (q, p) collapse to one element.
  - Each edge gets one chosen ordered representative.
  - The constraint is symmetric under swapping p and q (the code proves `hsym`).

### Track 1C — `CurvedHexComplete` ✅

**Soundness bridges, all proved**
- `checkXSorted_pairwise` → `Pairwise LtLex` → `Nodup` and monotone x.
- `checkSepFrom_sound` cuts the window at p.x + Q ≤ q.x, which is valid because later points have x ≥ q.x by the lexicographic order.
- `checkAllSep_sound` gives pairwise d² ≥ Q².
- `checkAllDiam_sound` covers every hull pair, including (a, a) via `distSqZ_self` and D2 ≥ 0.
- `checkTriChunk` checks, for every row:
  - the row is aligned with its point (p = r.p);
  - vb and vc are in the hull (`memPtZ_sound`);
  - Δ > 0 and w₀, w_b, w_c ≥ 0.
- v0 ∈ hull is checked separately.
- **Cramer barycentric inclusion:** `mem_convexHull_of_cramer` verifies w₀ + w_b + w_c = 1 and Σ wᵢvᵢ = p by `ring`, then nests the convex combination. The degenerate case w_b + w_c = 0 is handled.
- **Diameter transfer:** a double `convexHull_min` on closed balls carries the bound from hull pairs to all point pairs.
- **Assembly:** `minDiam_le_of_certified_witness` uses `ptOfZ_inj` for card = n, gets `IsSeparated' 1` from d² ≥ Q², and concludes minDiam n ≤ √D2/Q.

**Independent recomputation of the integer witnesses**

I parsed the data straight from the Lean source and checked it with exact integer arithmetic:

| | k = 6 (n = 127) | k = 7 (n = 169) |
|---|---|---|
| Q | 1000 | 500 |
| Points sorted, rows | yes, 127 | yes, 169 |
| Every triangle row valid | yes | yes |
| min d² (all pairs) | **1,001,450** ≥ 10⁶ | **250,466** ≥ 250,000 |
| max d² (all pairs) = max d² (hull pairs) | **131,214,989** = D2 (slack 0) | **44,383,265** = D2 (slack 0) |
| Hull list = true convex hull ⊆ points | 30 = 30 ✓ | 33 = 33 ✓ |
| √D2 / Q | 11.454911 | 13.324153 |
| 6k / 3.1416 | 11.459129 (margin 4.2e-3) | 13.368984 (margin 4.5e-2) |
| 1 / sin(π/6k) | 11.473713 | 13.381490 |

- **Zero-Taylor closure ✅.** The Lean proof uses √D2 < 11455 (k = 6) and < 6663 (k = 7), then `Real.sin_lt` and `Real.pi_lt_d4`.
  - k = 6: 11.455 × 3.1416/36 = 0.99964 < 1.
  - k = 7: 13.326 × 3.1416/42 = 0.99677 < 1.
  - This resolves F1C-1: the witness actually used passes the `6k/3.1416` shortcut.
- **Combined theorem ✅.** `minDiam_curvedHex_lt_of_six_le` splits into k ≥ 8 (frozen `minDiam_curvedHex_lt_of_eight_le`) and k ∈ {6, 7}, with 1 + 3·6·7 = 127, 1 + 3·7·8 = 169 and 6·6 = 36, 6·7 = 42 checked.
- **Non-minimiser theorem ✅.** `not_isMinimiser_curvedHex_of_six_le` uses `CurvedHex.curvedHex_diam = diamK k = 1/sin(π/(6k))` together with `IsMinimiser.diam_eq`.

**Provenance, reproduced bit-for-bit (I4/I5 hygiene) ✅**
- **k = 6:** take Cycle 15 `cycle15_sltp_pilot.json` `r3_ctrl_0` (ratio D = 11.436149), normalise to unit minimum distance, scale by **1.0016**, round at Q = 1000. This reproduces all 127 Lean points exactly. `r3_ctrl_1` is identical.
- **k = 7:** take the sealed C19 pipeline `SEED_TABLE[6]` (`t2_belt_hole_h48`) + SLTP at the exposed n = 169 (ratio 13.282965), normalise, scale by **1.003**, round at Q = 500. This reproduces all 169 Lean points exactly.
- Zero `N_confirm` touch: neither 127 nor 169 is in N_confirm.
- **Minor:** the docstring does not state the scale factors (1.0016 and 1.003). Adding them would make the provenance fully self-documenting.
- **F1C-2:** the benchmark now runs inside the real `module` file (`@[expose] public section`, Mathlib imports): 3.7 s, exit 0.

## 6. Housekeeping (non-blocking)

- **H1 — stray empty file.** An untracked empty file `2.89466` sits in the repo root. Its timestamp is just after the Lean seal commit, which suggests an accidental shell redirect, e.g. an unquoted `… > 2.89466`. I did not create it and left it untouched. Delete it before the next commit, since it currently makes `git status` non-clean.
- **H2 — unused hypothesis.** `four_mul_polyArea_le_diam_mul_polyPerim` carries an unused hypothesis `_hD : 0 ≤ D`. It is harmless and could be dropped in a future cleanup. Frozen-module discipline means no change is needed now.

## 7. Reproduction (read-only)

```
git diff --stat b3d4a88 868294c -- '*.lean' lakefile.toml lean-toolchain lake-manifest.json
lake build Erdos103 Solution
lake env lean Erdos103/{CircularityAndWidthStability,GlobalRigidityAndHullSharp,CurvedHexComplete}.lean
lake env lean Axioms20.lean                 # environment enumeration + collectAxioms
python3 scan.py <3 modules>                 # comment-stripped forbidden-token scan
python3 witness_check.py CurvedHexComplete.lean
python3 prov127.py <repo>; python3 prov169.py <repo>   # provenance reproduction
```
