# Cycle 24 Phase 2A independent Lean formalization audit

**Verdict — PASS WITH NON-BLOCKING NITS.** Tracks 1A–1C at **4f9cb68a792299c7362239d33a9defe18e89dfd1** match the locked blueprint. A fresh project build and all three direct module checks passed with zero warnings or errors. Every new public declaration has exactly the three allowed axioms. The only finding concerns an asymptotic claim in a module comment.

**Evidence scope [V], as of 2026-12-02 17:45 UTC.** Audited the committed Lean sources on **research/cycle24**, §4 of the locked blueprint, the Phase 1 Part A hull fix, and the build of an isolated archive of the committed Lean sources. The archive had no project build artifacts at start and used a private copy of the installed dependency checkout and its cache. No holdout artifact or data was accessed. The Git worktree remained clean.

## Git and frozen boundary

- Comparing Git trees at **d7ea7c8** and **cca4815** against the audited commit shows **43 of 43** existing module blobs and modes unchanged in both cases. The only changes under Erdos103/ are the three new modules.
- **71e6677** contains 34 module files, all unchanged at the audited commit. The nine other frozen modules were added before d7ea7c8. From d7ea7c8 the root Erdos103.lean changed by **+3/−0**, exactly the public imports at lines 46–48. The toolchain, Lake configuration, and Paper 1/2 files remain unchanged.
- The local heads and live origin heads match. **main** is at **86b1e4d3**, **release/paper2-c18** at **7ffafa06**, and **release/paper2-c20** at **e293d70e**. Their local reflogs show no Cycle 24 update.

## Build, declarations and trust boundary

| Verification | Result |
| --- | --- |
| Lean toolchain | 4.36.0 |
| lake build Erdos103 Solution | Exit 0, 7,591 jobs, zero warnings and errors |
| lake env lean on each of the three individual module files | Three exits 0, all three logs empty |
| Temporary probe importing Erdos103 | Exit 0, zero warnings and errors |
| Public inventory | Track 1A 3 definitions and 10 theorems, Track 1B 4 and 12, Track 1C 2 and 7 |
| Blueprint comparison | All 9 definitions matched by definitional equality, all 29 propositions accepted directly from their corresponding imported constants |
| Axioms | All 38 declarations, including all 29 theorems, depend exactly on [propext, Classical.choice, Quot.sound] |
| Forbidden tokens | Zero hits in all three modules after stripping nested comments and strings |

The source scan covered sorry, admit, custom axiom declarations, unsafe, implemented_by, native_decide, extern, partial def, lcProof, Quot lift/induction shortcuts, decide, set_option, and maxHeartbeats. The independent probe imported declarations through the public umbrella module and printed every axiom set. Public source signatures match §4 modulo whitespace and qualification. The probe checked each imported theorem against the exact blueprint proposition without adding premises or adapting the conclusion.

## Mathematical checks

### Track 1A · NearPlanarityAndHarborthStability.lean

- Lines 52–61 define distinct endpoint near edges and complementary degree filters. The zero-radius reductions at 309 and 322 use separation at distinct sites and preserve the locked center-membership premise.
- Lines 360–401 verify the exact bilinear identity at the common point. The four weights are (1−s)(1−t), st, (1−s)t, and s(1−t). They are nonnegative and sum to one. The proof bounds each crossing chord variance coefficient by one after multiplying by four. Lines 403–507 separately handle shared-endpoint open segments. Lines 511 and 531 apply the strict (1+η)²<2 threshold. The unit-square diagonals have squared lengths two and cross at their common midpoint [V, exact fixture], so the threshold and sum-of-squares constant are sharp.
- Lines 647–781 give the frontier degree bound over 0≤η≤1/7, with both collinear and noncollinear support directions. A center point on the diameter side of a semicircular hull with four unit-radius neighbors at angles 0, π/3, 2π/3 and π attains degree four at η=0 [V, exact squared distances].
- Lines 937–967 derive the cyclic gap estimate and the projection bound 1/2−2η with the numerator 2η²+12η³+13η⁴+4η⁵. Lines 1008–1057 cover equal and distinct high-degree centers and combine the two signed outward projections to give D−1+4η. Lines 1059–1136 apply Oler at D−(1−4η) and use a strictly positive residual. Lines 1141–1181 combine the degree-five and degree-six counts through the handshake. Their 4π/√3 and 10π/√3 allowances give 7π/√3 after halving, over 0≤η≤1/10.

### Track 1B · TriangleConservationAndStraightChains.lean

- Lines 57–72 define the exact unit-triangle vertex set, multiplicity-one edges, multiplicity-zero edges, and degree-four vertices outside the extreme set. Lines 263–335 bound edge multiplicity by two using shared-edge reflection. Lines 336–515 count the six distinct adjacent triangles at degree six and one incidence for any other triangle vertex.
- Lines 519–623 count each triangle's three edges and complete the edge incidences to two per strut. Lines 627–642 cancel the degree sum against the natural deficit after proving every local degree is at most six. No natural truncation changes the equation. Lines 647–663 derive the strict triangle bound with coefficient π/(3√3) and additive 2/3.
- Lines 670–710 use a velocity supported at one non-extreme vertex. The direction q−p is consistent with the sign of the active lower-distance constraint. Lines 729–805 exclude a collinear pair at interior degree three under finite h and derive the h=⊤ contrapositive. Lines 810–851 take both signs of a perpendicular to obtain strict opposite determinant signs at degree four. The four-neighbor membership and degree condition supply the intended geometry without adding hypotheses.
- Lines 856–907 give the diametral-partner equivalence at the locked n≥2 boundary. The separating functional has the outward sign, including on the two-point case. The probe checked an actual n=2 minimiser with finite h and a nonempty point set. Lines 914–1011 count each cable twice and count degree-one leaves an additional time only after proving they are extreme vertices with at least two partners.

### Track 1C · PocketSwitchMultiplicity.lean

- Lines 48–65 implement the chosen disjoint union and the exact family predicate. **B is contained in conv(E)** at line 57 and **each alternative is contained in conv(E)** at line 63. Both are needed. Lines 71–130 use the affine map of an isometry and transport each erase-hull condition.
- Lines 243–307 prove the full conjunction. Separation and size follow from the disjointness clauses, the shared hull sets give equal diameter, and the extreme sets agree. The result is a genuine IsMinimiser n for every valid choice. Lines 312–349 recover the choices from the union by excluding cross-pocket or shell coincidence. The probe checked a realizable one-pocket family with a zero-size option and an actual minimiser.
- Lines 379–499 count finite choice tuples, pick pairwise incongruent representatives and bound each fiber by the noncollinear shell stabilizer. Casts preserve the natural inequality in ℕ∞, including empty factors and possible h=⊤. Lines 502–534 derive the binary and finite-h real bounds in the specified types.
- Lines 540–569 again require shell containment at line 543 and pocket containment at line 549. The one-pocket construction selects 2|E|(h n).toNat+1 alternatives to contradict finite h. Nontrivial realizability is supplied by the centered heptagon minimiser at n=8. A sufficiently small disk about the center stays inside the heptagonal shell and preserves separation from all seven vertices, giving infinitely many distinct singleton options. The frozen minimiser and free-center facts appear at SmallN.lean lines 1218–1235 and BezdekFodor8.lean lines 3997–4007.

## Non-blocking nit

**NearPlanarityAndHarborthStability.lean line 36.** The module overview calls the low-degree defect bound a strict Ω(√n) layer throughout 0≤η≤1/7. The numerical inequality at lines 1112–1116 is correct, but its coefficient is positive only when c_n>√3/2−1+4η. At η=1/7 this requires c_n>√3/2−3/7. An Ω(√n) conclusion through that formula further requires a uniform positive margin. Limit the overview to the proved strict inequality or qualify the asymptotic statement. No theorem or proof change is required.

## Public inventory checked by the kernel probe

All names below are in namespace Erdos103. Every entry has the same allowed axiom set listed above.

### NearPlanarityAndHarborthStability.lean

| Line | Kind | Declaration |
| ---: | --- | --- |
| 52 | def | `nearUnitEdges` |
| 56 | def | `nearDegGeFive` |
| 60 | def | `nearDegLeFour` |
| 309 | theorem | `nearNeighbors_zero_eq_unitNeighbors` |
| 322 | theorem | `nearUnitEdges_zero_eq_incidentUnitEdges` |
| 341 | theorem | `four_le_dist_sq_add_dist_sq_of_disjoint_segment_inter` |
| 472 | theorem | `four_le_dist_sq_add_dist_sq_of_openSegment_inter` |
| 511 | theorem | `disjoint_openSegment_of_nearUnitEdges` |
| 531 | theorem | `disjoint_segment_of_disjoint_nearUnitEdges` |
| 647 | theorem | `card_nearNeighbors_le_four_of_mem_frontier` |
| 1008 | theorem | `dist_nearDegGeFive_le_sub_one_add` |
| 1112 | theorem | `card_nearDegLeFour_ge_of_isMinimiser` |
| 1141 | theorem | `card_nearUnitEdges_lt_three_mul_sub_diam_of_isMinimiser` |

### TriangleConservationAndStraightChains.lean

| Line | Kind | Declaration |
| ---: | --- | --- |
| 57 | def | `triangleVertices` |
| 61 | def | `boundaryTriangleEdges` |
| 66 | def | `nonTriangleUnitEdges` |
| 71 | def | `interiorDegFour` |
| 263 | theorem | `card_unitTriangles_containing_edge_le_two` |
| 336 | theorem | `six_mul_degSix_add_sdiff_le_three_mul_unitTriangles` |
| 511 | theorem | `two_mul_card_degSix_le_card_unitTriangles` |
| 519 | theorem | `three_mul_card_unitTriangles_eq_two_mul_unitEdges` |
| 627 | theorem | `unitTriangle_degree_conservation` |
| 647 | theorem | `card_unitTriangles_lt_two_mul_sub_diam_of_isMinimiser` |
| 670 | theorem | `exists_pos_inner_unitNeighbor_of_not_mem_extremePts_of_h_lt_top` |
| 729 | theorem | `no_collinear_unitNeighbors_of_mem_interiorDegThree_of_h_lt_top` |
| 797 | theorem | `h_eq_top_of_interiorDegThree_collinear_pair` |
| 810 | theorem | `opposite_sides_of_mem_interiorDegFour_antipodal_of_h_lt_top` |
| 856 | theorem | `mem_extremePts_iff_diamPartners_nonempty_of_h_lt_top` |
| 914 | theorem | `card_extremePts_add_degOne_le_two_mul_diamEdges_of_h_lt_top` |

### PocketSwitchMultiplicity.lean

| Line | Kind | Declaration |
| ---: | --- | --- |
| 48 | def | `pocketConfig` |
| 54 | def | `IsPocketSwitchFamily` |
| 71 | theorem | `image_extremePts_of_isometry_image_eq` |
| 243 | theorem | `isMinimiser_and_extremePts_pocketConfig` |
| 312 | theorem | `pocketConfig_injective` |
| 379 | theorem | `prod_card_le_two_mul_extremePts_mul_h_of_pocketSwitchFamily` |
| 502 | theorem | `two_pow_le_two_mul_extremePts_mul_h_of_pocketSwitchFamily` |
| 517 | theorem | `two_pow_le_two_pi_minDiam_mul_h_of_pocketSwitchFamily` |
| 540 | theorem | `h_eq_top_of_infinite_interior_pocket` |
