# Cycle 22 Phase 2A: Independent Lean 4 Audit (Tracks 1A, 1B, 1C)

- **Target:** branch `research/cycle22` at HEAD `1bd0590`.
  - Lean seal commit: `e772ada`.
  - Pre-seal base: `e441398`.
  - Cycle 21 base: `4441964`.
- **Toolchain:** Lean v4.36.0 with the repo-pinned Mathlib.
- **Role:** independent, read-only verifier.
  - No repository file was modified; `git status --short` is empty.
  - `experiments/results/cycle19_witnesses_and_coords.json.gz` was not opened, so `confirm_peeks = 1` is preserved.
  - Helper files are in `<local-audit-dir>/c22_phase2a_opus_scripts/`: `Axioms22.lean`, `stmts.py`, `scan.py`, and the build, elaboration and axiom logs.

## Verdict: **PASS**

- The diff stays inside the sanctioned files.
- The build and fresh elaboration of all three modules are clean.
- The forbidden-construct scan finds nothing.
- All 35 exported constants depend on exactly `[propext, Classical.choice, Quot.sound]`.
- Every public statement matches the Phase 1-approved blueprint, and its hypotheses are satisfiable.
- All Phase 1 notes are resolved: 1A-N1–N5, 1B-N1–N5 and 1C-N1–N2.
- Two cosmetic nits remain (C1, C2). Neither affects correctness.

---

## 1. Diff and boundary hygiene ✅

`git diff --name-status e441398 e772ada` lists exactly the 7 sanctioned paths:

| Path | Change |
|---|---|
| `Erdos103.lean` | **+3 `public import` lines only**: `K3DomainsAndCrystallinity`, `UnitGraphConnectivityAndRotation`, `InfinitesimalRigidityAndSharpMaxwell` |
| `Erdos103/K3DomainsAndCrystallinity.lean` | added, 2141 lines |
| `Erdos103/UnitGraphConnectivityAndRotation.lean` | added, 1546 lines |
| `Erdos103/InfinitesimalRigidityAndSharpMaxwell.lean` | added, 379 lines |
| `docs/specs/cycle22_vacancy_d6_cliff_spec.md` | modified |
| `docs/verifications/cycle22_phase1_opus_spec_v2_reaudit.md` | added; byte-identical to my re-audit note |
| `experiments/audit_c22_vacancy_d6_cliff.py` | added |

- **Frozen paths:** the diff over all **37** pre-Cycle-22 `Erdos103/*.lean` modules, plus `Challenge.lean`, `Solution.lean`, `comparator.json` and `paper/`, is **0 lines**.
- **Post-seal commit:** `e772ada..1bd0590` adds only `experiments/results/cycle22_vacancy_d6_cliff.json` and `…_coords.json.gz`. It touches **zero `.lean` files**.

## 2. Compilation ✅

| Check | Result |
|---|---|
| `lake build Erdos103 Solution` | `Build completed successfully (7579 jobs)`, exit 0, **0 warnings / 0 errors** |
| `lake env lean Erdos103/K3DomainsAndCrystallinity.lean` | exit 0, empty output (14.5 s) |
| `lake env lean Erdos103/UnitGraphConnectivityAndRotation.lean` | exit 0, empty output (5.2 s) |
| `lake env lean Erdos103/InfinitesimalRigidityAndSharpMaxwell.lean` | exit 0, empty output (2.6 s) |

## 3. Forbidden constructs and axioms ✅

**Scan** (comments, docstrings and strings stripped). Tokens searched:
- `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `maxHeartbeats`;
- `unsafe`, `implemented_by`, `extern`, `opaque`, `partial`, `decide`.

**0 hits in all three modules.** The only match is one `open scoped … Classical` per module, which is standard repository practice.

**Axioms.** An environment-level enumeration (`Axioms22.lean`) runs `Lean.collectAxioms` on every non-private, non-internal constant whose defining module is one of the three new modules.

| Module | Exported | Private |
|---|---|---|
| K3DomainsAndCrystallinity | 17 | 176 |
| UnitGraphConnectivityAndRotation | 9 | 125 |
| InfinitesimalRigidityAndSharpMaxwell | 9 | 31 |

- **All 35 exported constants depend on exactly `[propext, Classical.choice, Quot.sound]`.** The non-standard list is empty for each module.
- The 35 break down as:
  - 8 definitions: `rot60Vec`, `unitTriangles`, `K3Adj`, `k3Component`, `k3Domain`, `UnitAdj`, `IsUnitGraphConnected`, `cayleyRot`;
  - **23 theorems**: 9 in 1A, 5 in 1B, 9 in 1C, matching the seal commit;
  - 4 auto-generated equation lemmas: `rot60Vec.eq_1`, `unitTriangles.eq_1`, `k3Domain.eq_1`, `cayleyRot.eq_1`.

## 4. Statement faithfulness and Phase 1 note resolution

### Track 1A: `K3DomainsAndCrystallinity.lean` ✅

**Definitions are exact:**
- `rot60Vec u = (u₀/2 − (√3/2)u₁, (√3/2)u₀ + u₁/2)`, the CCW 60° rotation;
- `unitTriangles A = (A.powersetCard 3).filter (all distinct pairs at dist 1)`;
- `K3Adj` = both triangles in `unitTriangles A` and `2 ≤ |T₁ ∩ T₂|`;
- `k3Component` = `(unitTriangles A).filter (ReflTransGen (K3Adj A) T₀)`;
- `k3Domain` = `biUnion id` of the component.

**Theorem statements:**

| Theorem | Hypotheses | Conclusion / notes |
|---|---|---|
| `unitNeighbors_degSix_eq_rot60_orbit` | `hsep`, `6 ≤ |N₁(p)|`, `q₀ ∈ N₁(p)` | card = 6; N₁(p) = image of `Fin 6` under p + rot60Vec^[j](q₀ − p); all 6 consecutive distances = 1. Does not require p ∈ A, so it is slightly stronger than the blueprint. |
| `isTriangularLatticeSubset_insert_degSix` | same, without `p ∈ A` | conclusion as blueprint |
| `eq_add_sub_of_shared_unitEdge_triangles` | `T₁ ≠ T₂` in `unitTriangles A`, `T₁ = {p, q, r₁}`, `T₂ = {p, q, r₂}` | `r₁ + r₂ = p + q ∧ dist r₁ r₂ = √3` |
| `isTriangularLatticeSubset_of_k3Domain` | `T₀ ∈ unitTriangles A` | — |
| `eventually_card_sdiff_k3Domain_ge_three_div_500_sqrt` | `∀ᶠ n, ∀ A, IsMinimiser n A → ∀ T₀` | `(3/500)√n ≤ |A \ k3Domain A T₀|`. Holds for every `T₀`; the `T₀ ∉ unitTriangles A` case is proved via `ReflTransGen.cases_head`, giving `k3Component = ∅`, then `√n ≤ n` for n ≥ 1. |
| `eventually_k3Domain_ne_self_of_isMinimiser` | — | — |
| `convexHull_unitTriangle_inter_eq` | — | — |
| `disjoint_interior_convexHull_of_ne_unitTriangles` | — | — |
| `sqrt_three_div_four_mul_card_unitTriangles_le_polyArea` | `hsep`, `A ⊆ conv E`, `P : CyclicPoly E m` | `(√3/4)|unitTriangles A| ≤ polyArea P` |

**Phase 1 notes:**
- **1A-N1:** `a2Lattice_isSeparated` proves `(4 : ℤ) ≤ (2dx + dy)² + 3dy²`, the corrected bound of 4 (l. 991).
- **1A-N2:** the single name `unitNeighbors_degSix_eq_rot60_orbit` is used.
- **1A-N3:** affinity is proved via the forward `orthoFrameIsometry_apply` plus `Φ.injective` and `Φ.apply_symm_apply` (l. 643–668). The `symm` is never unfolded.
- **1A-N4:** `ReflTransGen.cases_head` is used for T₀ ∉ unitTriangles (l. 1064).
- **1A-N5:** only the lower bound `volume_interior_unitTriangle_ge_k3` (≥ √3/4, via `interior_maximal` plus `addHaar_image_linearMap`) is used. A self-contained `volume_convexHull_le_polyArea_k3` reuses the public `Eleven.cyclicPoly_support_pos`. No frozen private lemma is accessed.

**Off-lattice chain.** The off-lattice result chains onto the public `SixSectorBounds.eventually_uniform_offLattice_ge_three_div_500_sqrt`:
- f is `orthoFrameIsometry.symm`;
- `a2Lattice = planarLattice (a2Vec (1, 0)) (a2Vec (0, 1))`;
- the filtered image is contained in `(A \ k3Domain).image f`.

**Non-vacuity:** a regular hexagon with its centre satisfies the degree-6 hypotheses, and any unit triangle satisfies `T₀ ∈ unitTriangles A`.

### Track 1B: `UnitGraphConnectivityAndRotation.lean` ✅

**Definitions are exact:**
- `UnitAdj A p q := p ∈ A ∧ q ∈ A ∧ dist p q = 1`. This is symmetric; a private `reflTransGen_unitAdj_symm` lemma is provided.
- `IsUnitGraphConnected A := ∀ p ∈ A, ∀ q ∈ A, ReflTransGen (UnitAdj A) p q`.
- `cayleyRot t u = (((1 − t²)u₀ − 2tu₁)/(1 + t²), (2tu₀ + (1 − t²)u₁)/(1 + t²))`, the CCW rotation by 2·arctan t. This equals the Phase 1 form (1 − t²)/(1 + t²)·u + 2t/(1 + t²)·perp2 u.

**Theorem statements:**
- `h_eq_top_of_pair_dist_injOn`: δ > 0; minimisers `B t` for t ∈ (0, δ); `p t, q t ∈ B t`; `InjOn dist` on (0, δ). Exactly as blueprinted.
- `h_eq_top_of_cayley_rotation_release`:
  - non-degeneracy: `∃ p₀ ∈ S, p₀ ≠ c` and `∃ q₀ ∈ A, q₀ ∉ S ∧ q₀ ≠ c`;
  - strut condition: `0 < det2 (q−c) (p−c) ∨ (= 0 ∧ 0 ≤ ⟪p−c, q−c⟫)`;
  - cable condition: `det2 < 0 ∨ (= 0 ∧ ⟪⟫ ≤ 0)`, quantified over cross pairs at `Metric.diam A`;
  - this matches the sign-verified identity ‖R_t u − w‖² − ‖u − w‖² = (4t/(1 + t²))(det2 w u + t⟪u, w⟫) **(1B-N5 ✓)**.
- `not_disjoint_continuous_paths_alternating_on_cyclicPoly`:
  - `P : CyclicPoly (extremePts A) m` and `0 < a < b < c < m`;
  - `ContinuousOn` on `Icc 0 1` with the four endpoint equalities;
  - `Set.MapsTo` into `convexHull (A.erase q₁).erase q₂` and `convexHull (A.erase p₁).erase p₂`;
  - conclusion: `∃ s t ∈ Icc 0 1, γ₁ s = γ₂ t`. Exactly the form recommended in **1B-N4 ✓**.
- `h_eq_top_of_not_isUnitGraphConnected` and `isConnected_unitGraph_of_h_lt_top` hold **for all n**.

**Edge cases:**
- n < 3 is handled up front. Two distinct points force n = 2, then `minDiam_two` gives diam = 1, and unit separation makes them adjacent. For n ≤ 1, every pair is equal, so the graph is connected.
- A purely interior component is translated by e₀. Its cables are vacuous, because every cable endpoint is extreme by `mem_extremePts_of_diamPartner_nonempty`.
- The extreme-vertex case uses the private machinery:
  - `exists_unitWalk_path` and `continuousOn_concat_paths` **(1B-N1 ✓)**;
  - `cyclicArc` and `exists_cyclicArc_separator` **(1B-N2 ✓)**;
  - `stepAngle_eq_sub_of_pos_halfplane`, `stepAngle_antisymm` and `arctan_diff_neg_of_det2_neg` for the grid telescope **(1B-N3 ✓)**;
  - `exists_strict_support_normal_of_mem_extremePts` for strict Hahn–Banach normals.

### Track 1C: `InfinitesimalRigidityAndSharpMaxwell.lean` ✅

**Theorem statements:**
- `three_le_finrank_bilateralFlex` needs only `2 ≤ A.card` (no collinearity hypothesis). It uses a private `perp2IR` with an injectivity proof.
- `finrank_bilateralFlex_sandwich_of_h_lt_top` (2 ≤ n, h n < ⊤) combines the new lower bound with the existing `≤ |E_diam| + 2`.
- `one_le_card_diamEdges_of_h_lt_top` (2 ≤ n) is the corollary requested in **1C-N2 ✓**.
- `two_mul_card_le_activeEdges_add_three_of_finrank_bilateralFlex_le_three` holds for any A, and the ℕ form `2·|A| − 3 ≤ …` is also provided.
  - For |A| ≤ 1 the hypothesis holds trivially (finrank = 2|A| ≤ 3), and the conclusion 2|A| ≤ 3 is true. So there is no vacuity concern.
- `card_extremePts_le_pi_mul_minDiam` (3 ≤ n, unconditional) is now public. This closes Paper 2 note O1.
- `two_mul_card_sub_two_mul_extremePts_add_one_le_unitEdges_of_h_lt_top` (3 ≤ n, h n < ⊤):
  - ℕ subtraction never truncates, because `extremePts A ⊆ A` gives |ext| ≤ n, and both are proved in the source.
  - Interior case: |I| ≥ 1 and |ext| ≥ 3 force n ≥ 4, so `pinned_interior_maxwell_bound` applies. Monotonicity `incidentUnitEdges A I ⊆ incidentUnitEdges A A` finishes it.
  - Case A = ext (covers n = 3): `exists_pos_local_stress_every_vertex_of_h_lt_top` (3 ≤ n) gives at least one unit strut.
  - `SmallN.minDiam_three` is not used **(1C-N1 ✓)**.
- `two_mul_card_sub_two_pi_diam_add_one_le_unitEdges_of_h_lt_top` follows by casting plus |ext| ≤ πD.
- `card_unitEdges_sharp_sandwich_of_h_lt_top` pairs that bound with Cycle 21's `card_unitEdges_lt_three_mul_sub_diam_of_isMinimiser`.

## 5. Caveats (cosmetic, non-blocking)

- **C1 — docstring wording.** The 1A module header says the fracture theorem proves "mandatory *polycrystalline* fracture". The theorem shows that at least (3/500)√n points lie outside **every single** K₃ domain. Those points need not form further crystalline domains: they could be amorphous or triangle-free. "Mandatory fracture / non-single-domain structure" would be more precise.
- **C2 — redundant hypothesis.** `one_le_card_diamEdges_of_h_lt_top` carries `h n < ⊤`, but its conclusion holds for every minimiser with n ≥ 2: any finite set with at least two points has a diametral pair. It is correct, just weaker than necessary.

## 6. Reproduction (read-only)

```
git diff --name-status e441398 e772ada ; git diff --name-status e772ada 1bd0590
git diff e441398 e772ada -- Challenge.lean Solution.lean comparator.json paper/ <37 frozen Erdos103 modules> | wc -l   # 0
lake build Erdos103 Solution
lake env lean Erdos103/{K3DomainsAndCrystallinity,UnitGraphConnectivityAndRotation,InfinitesimalRigidityAndSharpMaxwell}.lean
lake env lean Axioms22.lean     # collectAxioms over every exported constant of the 3 modules
python3 scan.py <module>        # comment/string-stripped forbidden-token scan
python3 stmts.py <module>       # public statement extraction for faithfulness review
```
