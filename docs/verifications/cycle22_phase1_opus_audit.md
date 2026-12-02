# Cycle 22 Phase 1: Independent Pre-Implementation and Pre-Seal Audit

- **Target:** branch `research/cycle22` at HEAD `20a4510` (base `4441964`).
- **Documents audited:**
  - `docs/debates/cycle22_abduction_debate.md`;
  - `docs/specs/cycle22_vacancy_d6_cliff_spec.md` (`cycle22-vacancy-d6-cliff-v1`);
  - Carbon High's Stage 2 proof sketches.
- **Live corpus checks:** I checked the claims against the live corpus (37 `Erdos103/` modules) and the sealed Cycle 19 Stage-1 code.
- **Role:** independent, read-only verifier.
  - `git status --short` stays empty.
  - `cycle19_witnesses_and_coords.json.gz` was not opened, so `confirm_peeks = 1` is preserved.
  - No optimization was run on any integer, and no surgery on `217 c0` / `697 c2`.
  - The only computations were symbolic identities, a dense boundary sweep, and n ≤ 151 toy shell enumerations, all in `<local-audit-dir>/c22_phase1_opus_scripts/`.

## Verdicts

| Track | Verdict |
|---|---|
| **1A** `K3DomainsAndCrystallinity.lean` | **PASS: ready to implement** (non-blocking notes 1A-N1–N5) |
| **1B** `UnitGraphConnectivityAndRotation.lean` | **PASS: ready to implement** (non-blocking notes 1B-N1–N5) |
| **1C** `InfinitesimalRigidityAndSharpMaxwell.lean` | **PASS: ready to implement** (non-blocking notes 1C-N1–N2) |
| **Track 2 spec v1** | **PASS WITH FIXES: NOT ready to seal.** 7 blockers (T2-B1–B7) and 14 non-blocking pins (T2-N1–N14) |

**Corpus dependencies confirmed live, with exact signatures and public visibility** (all inside `@[expose] public section`, unless noted):
- `SmallN.orthoFrameIsometry`, plus `orthoFrameIsometry_apply` (`@[simp]`, `rfl`);
- `Eleven.cyclicPoly_support_pos` and `Eleven.cyclicPoly_det_triple_pos` (signature: `0 < a < b < m`);
- `UnitContactAndDegreeBounds.disjoint_openSegment_of_unitEdges` (Sym2 edges, `hne`, `hsep`);
- `SixSectorBounds.eventually_uniform_offLattice_ge_three_div_500_sqrt`;
- `VoronoiPacking.polyArea` (explicitly `@[expose] public`);
- `SmallN.minDiam_two` / `minDiam_three`;
- `Tensegrity.collective_linear_release_h_eq_top` (cable condition `< 0 ∨ v p = v q`);
- `Tensegrity.pinned_interior_maxwell_bound` (`4 ≤ n`);
- `Tensegrity2Local.exists_pos_local_stress_every_vertex_of_h_lt_top` (`3 ≤ n`);
- `UnifiedCaging.mem_extremePts_of_diamPartner_nonempty`;
- `BezdekFodor8.exists_cyclicPoly`, `extremePts_subset`, `notMem_convexHull_erase_of_mem_extremePts`, `cyclicNext_ne_self`;
- `HullDefectScaling.polyPerim_le_pi_mul_diam`;
- `UnitContactAndDegreeBounds.card_unitEdges_lt_three_mul_sub_diam_of_isMinimiser`.

**Private items** (must be re-proved, as the plan already states):
- `volume_triangle_plane` and `volume_convexHull_le_polyArea` (private in both `SharpOler` and `VoronoiPacking`);
- `perp2` in `PlateauElimination`;
- `rot60` in `SixSectorBounds`.

**No name collisions.** None of the planned new declarations collides with an existing name: `unitTriangles`, `K3Adj`, `k3Component`, `k3Domain`, `UnitAdj`, `IsUnitGraphConnected`, `cayleyRot`, and every listed theorem.

**Symbolic checks.** 27/27 algebraic identities used by Tracks 1A–1C re-derive exactly in sympy (`symbolic_checks.py`).

---

## 1. Track 1A: `K3DomainsAndCrystallinity.lean` ✅

**5-bucket partition and reduction to I₀ (all boundaries checked).**
- Setup: u = q − p on the unit circle in the (e₁, e₂ = perp2 e₁) frame. Unit separation from q₀ gives ‖u − e₁‖² = 2 − 2x ≥ 1, so **x ≤ 1/2**.
- The buckets are:
  - J₁: y > 0, −1/2 < x ≤ 1/2;
  - J₂: y > 0, x ≤ −1/2;
  - J₃: y ≤ 0, x < −1/2;
  - J₄: y < 0, −1/2 ≤ x < 1/2;
  - J₅: y < 0, x = 1/2, which is exactly {w₅}.
- They cover the arc {x ≤ 1/2} and are pairwise disjoint. In angle terms they are [60°, 120°), [120°, 180°), [180°, 240°), [240°, 300°) and {300°}.
- So (c_k, s_k) = (⟪w_k, u⟫, det2 w_k u) is u rotated by −60k°, and it lands in I₀ = [0°, 60°) for k = 1…4.
- Every claimed formula and factorization matches:
  - c₁ = x/2 + √3y/2, s₁ = y/2 − √3x/2, and similarly for J₂–J₄;
  - 3(1 − x²) − (1 − x)² = 4(1 − x)(x + 1/2);
  - 3(1 − x²) − (1 + x)² = 2(1 + x)(1 − 2x).
- Every strict/non-strict pairing is consistent:
  - J₁ needs x > −1/2 strictly for c₁ > 1/2;
  - J₂ uses y > 0 to get x > −1;
  - J₄ needs x < 1/2 strictly;
  - the s_k ≥ 0 branches use x² ≤ 1/4.
- **Sweep:** a 2·10⁶-point dense sweep found 0 violations, and an exact sympy check places w₁…w₅ in their own buckets with (c_k, s_k) = (1, 0).

**At most one point per bucket.**
- For two points of I₀, c₁c₂ + s₁s₂ = cos(φ₁ − φ₂) > 1/2, because |φ₁ − φ₂| < 60°. The grid minimum is 0.50023, approached only as the angle gap tends to 60°, which is excluded.
- The inner product is rotation-invariant, so it equals ⟪u, u′⟫ > 1/2, giving ‖u − u′‖ < 1 and contradicting unit separation.
- An algebraic proof route: rotate by −30°, so a_i ≥ √3/2 and |b_i| ≤ 1/2; equality is excluded only because φ < 60° is strict.
- So `bucket : S′ → Fin 5` is injective, hence bijective with |S′| = 5, which forces |unitNeighbors| = 6 and u₅ = w₅.

**Backward cascade.**
- In the rotated frame ⟪u_k, w_{k+1}⟫ = c/2 + √3s/2, and this is ≤ 1/2 because u_{k+1} = w_{k+1} is a distinct point of S′.
- Hence 0 ≤ √3 s ≤ 1 − c, so 3(1 − c²) ≤ (1 − c)², which factors as (1 − c)(2 + 4c) ≤ 0. With c > 1/2 this forces c = 1 and s = 0.
- The sweep finds 0 non-(1, 0) points of I₀ that pass this test. The cascade u₅ → u₁ is valid.
- **`unitNeighbors_degSix_eq_rot60_orbit` is sound.**

**Shared-edge reflection and lattice embedding.**
- `eq_add_sub_of_shared_unitEdge_triangles` is sound: the two unit-distance apices over a unit edge pq are m ± (√3/2)·perp2(q − p). So r₁ ≠ r₂ gives r₁ + r₂ = p + q and dist = √3.
- `isTriangularLatticeSubset_of_k3Domain` is sound.
  - f = `(orthoFrameIsometry p₀ u₁ u₂ …).symm` sends p₀ ↦ (0, 0), q₀ ↦ a2Vec(1, 0), and r₀ ↦ (1/2, ±√3/2). The ± is fixed by u₂ = sgn(det2 u₁ (r₀ − p₀))·perp2 u₁, using ⟪perp2 x, w⟫ = det2 x w (verified).
  - `a2Lattice` is closed under a + b − c.
  - `ReflTransGen` induction on `K3Adj` (|T₁ ∩ T₂| = 2 when T₁ ≠ T₂) closes the argument.
- Chaining onto `SixSectorBounds` is sound. It uses a2Lattice = planarLattice(a2Vec(1, 0), a2Vec(0, 1)), and the image filter is contained in f(A \ k3Domain).
- **T₀ ∉ unitTriangles A:** `k3Component = ∅`, because `ReflTransGen.cases_head` needs a first `K3Adj` step from T₀, which requires T₀ ∈ unitTriangles. Then (A \ ∅).card = n ≥ (3/500)√n. So the statement holds for every T₀, and `k3Domain_ne_self` follows for n ≥ 1. ✅

**Empty triangle (Lagrange identity).**
- Σ w_i‖x − v_i‖² = Σ_{i<j} w_i w_j ‖v_i − v_j‖² holds exactly by sympy.
- (Σw)² − 3Σ_{i<j} w_i w_j = ½Σ(w_i − w_j)² ≥ 0, so the left side is ≤ 1/3 < 1 ≤ the value forced for any x ∈ A \ T. ✅

**Disjoint interiors.** I traced every step:
- **Case |T₁ ∩ T₂| = 2:** det2(b − a, (a + b − c) − a) = −det2(b − a, c − a) (sympy), giving opposite half-planes.
- **Case |T₁ ∩ T₂| ≤ 1:**
  - The affine exit t\* ∈ (0, 1) lands on an edge of T₁ inside the interior of conv T₂ (`Convex.combo_interior_self_mem_interior`), so it is not a vertex.
  - A second exit toward w ∈ {a, b} \ T₂ gives q\* ∈ openSegment(a, b).
  - The open unit segment contains no point of A, so q\* lies in the open segment of the T₂ edge.
  - s(a, b) ≠ s(u_i, u_j), which contradicts `disjoint_openSegment_of_unitEdges`.
- No gap was found. ✅

**Volume shortcut via U_open.**
- g(U_open) is an open subset of conv T, hence contained in its interior; its volume is |det|·½ = √3/4.
- `polyArea` is public, and the only missing piece is a re-proved `volume_convexHull_le_polyArea`. The private original is 36 lines using `cyclicPoly_support_pos'`, which has the same statement as the public Eleven lemma, so ~55 lines is realistic. ✅

Non-blocking notes:
- **1A-N1:** The sketch's A₂-separation step reads "(2dx + dy)² + 3dy² ≥ 1". It must be **≥ 4** to give ‖a2Vec‖ ≥ 1, and ≥ 4 holds: odd dy gives ≥ 1 + 3; even dy ≠ 0 gives ≥ 12; dy = 0 gives 4dx² ≥ 4.
- **1A-N2:** Naming is inconsistent: the debate uses `unitNeighbors_degSix_eq_rot60_orbit`, the sketch uses `…_eq_hexagon`. Pick one.
- **1A-N3:** Prove affinity of `.symm` from the public forward `orthoFrameIsometry_apply` plus `apply_symm_apply` and injectivity, rather than unfolding the `symm` structure. This is more robust to exposure; both work today, since SmallN is `@[expose]`.
- **1A-N4:** Use `ReflTransGen.cases_head` explicitly for the T₀ ∉ unitTriangles case.
- **1A-N5:** The lower bound volume(interior conv T) ≥ √3/4 is the only volume fact the final theorem needs. The `U_closed` equality is optional.

## 2. Track 1B: `UnitGraphConnectivityAndRotation.lean` ✅

**`h_eq_top_of_pair_dist_injOn`.**
- Congruent sets share their finite distance set, which has at most C(n, 2) values.
- Choose N·C(n, 2) + 2 distinct t ∈ (0, δ). They give distinct distances, and at most one of those distances is 0.
- One congruence class can absorb at most C(n, 2) of them, so there are at least N pairwise non-congruent minimisers for every N, hence h n = ⊤. Sound.

**`cayleyRot`.**
- ‖R_t u‖ = ‖u‖, and ‖R_t u − w‖² − ‖u − w‖² = (4t/(1 + t²))(det2 w u + t⟪u, w⟫) (sympy).
- The strut condition (det2 > 0 ∨ (det2 = 0 ∧ ⟪⟫ ≥ 0)) and the cable condition (≤ 0 version) are exactly the sign conditions for all small t. When D = 1 (n ≤ 3), both conditions together force p = c or q = c, which is consistent.
- The factorization f(t) − f(s) = 4(t − s)(A(1 − st) + B(s + t))/((1 + s²)(1 + t²)) holds, with A² + B² = ‖u₀‖²‖w₀‖² > 0 (sympy).
- **δ′ check:** take st < 1/4 and 2δ′|B| ≤ |A||B|/(2(|B| + 1)) < |A|/2. Then |A(1 − st) + B(s + t)| > |A|/4 when A ≠ 0, and if A = 0 then B(s + t) ≠ 0. So the map is injective. ✅
- The rotated configuration stays separated with diameter ≤ D for small t. Cross pairs with slack are handled by continuity; same-side pairs are rigid. So it is a minimiser. ✅

**`not_disjoint_continuous_paths_alternating_on_cyclicPoly`** (stress-tested):
- **Grid:** ‖F‖ ≥ η > 0 on the compact square K, and uniform continuity gives δ. Any two corners of a 1/N-cell are within max-distance 1/N < δ, and 2⟪u, v⟫ = ‖u‖² + ‖v‖² − ‖u − v‖² > ‖v‖² > 0 (sympy).
- **arctan lemma:** 1 + t_u t_v = ‖n‖²⟪u, v⟫/(⟪n, u⟫⟪n, v⟫) and (t_v − t_u)/(1 + t_u t_v) = det2 u v/⟪u, v⟫ (sympy).
  - cos θ > 0 on (−π/2, π/2), so cos(θ_v − θ_u) = cos θ_u cos θ_v (1 + t_u t_v) > 0.
  - θ_v − θ_u ∈ (−π, π), so the difference lies in (−π/2, π/2) and `arctan_tan` applies. ✅
- **Strict half-planes:** v ∈ extremePts means v ∉ conv(A.erase v), which is compact and convex. `geometric_hahn_banach_point_closed` plus Riesz representation gives 0 < ⟪n_v, x − v⟫. This correctly replaces the weak `Release.exists_support_vector`.
- **The four side normals:**
  - side t = 0 uses n_{q₁}, since γ₁ ⊆ conv(A \ {q₁, q₂}) ⊆ conv(A.erase q₁);
  - side s = 1 uses −n_{p₂};
  - side t = 1 uses n_{q₂};
  - side s = 0 uses −n_{p₁}.
- **Four side signs** via `cyclicPoly_det_triple_pos` (each offset pair satisfies 0 < a < b < m):

| Side | Origin | Offsets | Valid because | Gives |
|---|---|---|---|---|
| 1 | j₁ = i₀ + a | (b − a, m − a) | b < m, a > 0 | det2(p₁ − q₁, p₂ − q₁) < 0 |
| 2 | i₂ = i₀ + b | (c − b, m − b + a) | c < m + a, a < b | det2(q₁ − p₂, q₂ − p₂) < 0 |
| 3 | j₂ = i₀ + c | (m − c, m − c + b) | b < c | det2(p₂ − q₂, p₁ − q₂) < 0 |
| 4 | i₀ | (a, c) | — | det2(q₂ − p₁, q₁ − p₁) < 0 |

- det2(n, v)⟪n, u⟫ − det2(n, u)⟪n, v⟫ = ‖n‖² det2(u, v) (sympy), so each side telescopes to a strictly negative arctan difference.
- Interior edges cancel by antisymmetry, and each cell sums to 0. The contradiction holds. ✅

**Contiguous-arc chord separator.**
- For 0 < r < k, det2(b − a, P.v(i₀ + r) − a) < 0; for k < s < m it is > 0 (both from `cyclicPoly_det_triple_pos` at i₀). So u = perp2(b − a) gives ⟪p − q, u⟫ < 0 strictly.
- **k = 0:** the complement is a contiguous arc of length k′ = m − 2 with 1 ≤ k′ < m − 1 (since m ≥ 3), and negating its separator works. ✅

**Minimal-span extraction.**
- Interleaving is impossible:
  - two unit-edge paths, in conv(C) ⊆ conv(A \ {q₁, q₂}) and in conv(C′), must meet;
  - a meeting point in both open segments contradicts `disjoint_openSegment`;
  - a meeting point at a vertex puts a point of A inside an open unit segment, which unit separation forbids.
- Hence the extreme sets of the components are laminar. A component of minimal cyclic span contains no other component's extreme vertex, because that component would sit in an internal gap with smaller span. So its extreme set is a proper contiguous arc.
- Translating that component by u releases every cross cable with ⟪p − q, u⟫ < 0. Cable endpoints are extreme by `mem_extremePts_of_diamPartner_nonempty`, there are no cross struts, and `collective_linear_release_h_eq_top` applies.
- A purely interior component has no cables, so translation by a constant e₀ works.
- n ∈ {0, 1, 2}: n ≤ 1 is trivial, and n = 2 has D = 1, so the pair is adjacent.
- `isConnected_unitGraph_of_h_lt_top` holds for all n. ✅

Non-blocking notes:
- **1B-N1:** Budget a helper lemma: a unit-graph walk gives a `ContinuousOn` piecewise-linear path on `Icc 0 1` whose image lies in the union of the walk's unit segments ⊆ conv(C). The sketch omits it.
- **1B-N2:** The cyclic-interval / span combinatorics on `Fin m` will likely be the longest part. Formalize "span = m − largest gap" early.
- **1B-N3:** The global grid telescoping (cells → boundary) needs careful double-sum bookkeeping. It is not a ~10-line step.
- **1B-N4:** State the crossing theorem with `ContinuousOn γ (Icc 0 1)` and endpoint equalities, plus `Set.MapsTo γ (Icc 0 1) (convexHull ℝ (A \ {q₁, q₂}))`.
- **1B-N5:** `h_eq_top_of_cayley_rotation_release` should state both hinge conditions for every cross pair at distance 1 and at distance `Metric.diam`, as sketched.

## 3. Track 1C: `InfinitesimalRigidityAndSharpMaxwell.lean` ✅

**`three_le_finrank_bilateralFlex` (for 2 ≤ |A|, no collinearity hypothesis).**
- ι(u₀, α)(x) = u₀ + α·perp2(x − p₀) satisfies ⟪p − q, ι p − ι q⟫ = 0 for all pairs (sympy).
- ι is injective: evaluating at p₀ gives u₀ = 0, and at p₁ ≠ p₀ gives α = 0.
- `Plane × ℝ` has dimension 3. ✅

**Rank–nullity bound with finrank ≤ 3.**
- Sym2-indexed constraints are well defined, because each is symmetric in (p, q). Double counting when D = 1 only weakens the bound, which is harmless. ✅

**`card_extremePts_le_pi_mul_minDiam`.**
- Re-export the proof of `card_diamEdges_le_pi_mul_minDiam`, `GlobalRigidityAndHullSharp.lean` l. 369–389: |ext| ≤ Perim ≤ πD. Every lemma it uses is public. ✅

**+3-sharpened Maxwell bound: 2n − 2|ext| + 1 ≤ |E_unit| for 3 ≤ n, h n < ⊤.**
- There is no ℕ truncation, since ext ⊆ A.
- Case A = ext (covers n = 3): the left side is 1, and `exists_pos_local_stress_every_vertex_of_h_lt_top` (3 ≤ n) gives a unit neighbour, so |E_unit| ≥ 1.
- Case with nonempty interior (forces n ≥ 4): `pinned_interior_maxwell_bound` on S = A \ ext, plus monotonicity of `incidentUnitEdges A S` in S.
- The real form 2n − 2πD + 1 ≤ |E_unit| follows from |ext| ≤ πD.
- The sandwich with the Cycle 21 Harborth upper bound is consistent. ✅

Non-blocking notes:
- **1C-N1:** `SmallN.minDiam_three` is not needed. The A = ext branch covers n = 3, because every 3-point minimiser is in convex position.
- **1C-N2:** `finrank_bilateralFlex_sandwich_of_h_lt_top` combines the new lower bound with the existing `finrank_bilateralFlex_le_card_diamEdges_add_two_of_h_lt_top` (`1 ≤ n`). It also implies |E_diam| ≥ 1, which is worth stating.

---

## 4. Track 2 spec v1: PASS WITH FIXES (not ready to seal)

### Blockers (fix in spec v2 before writing or sealing the script)

**T2-B1 — Q = 2⁴⁰ oracle overflow; `int64` must be banned.**
- At n = 1600, D ≈ 42, so |Δx|·2⁴⁰ ≈ 2^45.4 and Δx² + Δy² ≈ **2^91.8**, far above the int64 limit of 2⁶³.
- The spec's "chunked int64" option is therefore unsound.
- Fix: mandate Python big ints (numpy `object` arrays), or an explicitly specified limb split with runtime bound assertions. Also require a `Fraction` cross-check on a deterministic sample of pairs per configuration.
- The rest of the oracle is sound:
  - D_ratio = √(max_d2/min_d2) is scale-invariant;
  - the certified object is (P_int, min_d2_int, max_d2_int);
  - quantization error (~10⁻¹²) is far below the 10⁻⁷ / 10⁻⁵ / 10⁻⁴ gate margins.

**T2-B2 — Arm A gates are not exhaustive.**
- Counterexample: one run reaches c ≥ c_base + 10⁻⁵ but keeps ≥ 1 rattler, while another 0-rattler run improves by an amount in (10⁻⁷, 10⁻⁵).
  - Gate 1 fails, because the 0-rattler run is below 10⁻⁵.
  - Gate 2 fails, because not every improving run keeps a rattler.
  - Gate 3 fails, because some run reaches +10⁻⁵.
  - No verdict results.
- Fix: add a final `INCONCLUSIVE_H_C22_7` outcome. Also report per-target verdicts (217 and 697) alongside the pooled rule.

**T2-B3 — The Stage-1 rattler definition and active tolerance conflict with the C19/C20 baselines.**
- (a) The sealed C19 `run_stage1_v4` (which produced the C20 cores of 208 and 684) peels a vertex only on a **strict open half-plane escape** (LP δ\* > 1e-9). The spec additionally peels any vertex with `deg_active < 3`. Two opposed contacts block strict escape, so the two rules disagree, and a "0-rattler" result would no longer be comparable to the baselines.
- (b) At the spec's 1e-7 strut tolerance, 697 c2's four genuine core micro-gaps of **4.438e-8** would be classified as *active*, which contradicts the exact C20/C21 active set (1671 + 53).
- Fix:
  - pin Stage-1 to the `run_stage1_v4` semantics (or define the new rule and recompute the baselines under it);
  - build baseline anatomy from the **persisted exact `core_active_struts`/`core_active_cables`**;
  - add a regression assertion that |S₁| = 208/684 and that the rattler sets equal the persisted complements of `s1_verts`;
  - require the PASS rattler status to be robust across all three tolerances (1e-8, 1e-7, 1e-6).

**T2-B4 — The B1 "origin-D₆ shell" is ill-defined for many integers.**
- My n ≤ 151 toy enumeration (`d6_toy.py`) shows the problem:
  - shells with q ∉ {k², 3k²} consist only of 12-element D₆ orbits;
  - **8 of 25** integers n ≡ 1 mod 6 in [7, 151] (25, 49, 67, 79, 103, 115, 133, 145) cannot be reached with D₆ orbits inside the minimal shell;
  - they need a *chiral C₆ split*, which gives only C₆ symmetry, not D₆.
- So the "4 strict D₆-equivariant seeds" (origin shell seed) do not exist at such n. The spec's split rule "by b mod parity" is also wrong: each C₆ orbit contains both parities of b.
- Fix: define c^{D₆_origin}(n) exactly. Either:
  - restrict the B1 pool to n admitting a D₆-invariant origin cut in the minimal shell, or
  - allow a C₆ split, label it C₆, and use a C₆-equivariant parameterization for those seeds.
- In either case, give an explicit chirality rule and tie-breaks.
- Note: any C₆- or D₆-invariant set contains −x for every x, so the diameter is 2·r_outer and c^{origin} depends only on the outer shell. This makes the value well defined once the reachability rule is fixed.

**T2-B5 — Arm B per-run budgets are unspecified, and the runtime target is infeasible.**
- "Same wall-clock / iteration cap per run" has no numbers for B1 (D₆ or unconstrained) or B2.
- The ≤ 180 s total target is not credible:
  - Arm A alone is 32 runs of 80–120 SLTP iterations with 5 s LP limits;
  - Arm B is 80 runs at n ≈ 1100–1600, plus a 501-integer × 228-centre baseline;
  - for comparison, Cycle 19 took 350 s for 168 runs at n ≤ 928.
- Fix: pin numeric iteration caps per arm and family. Make wall-clock non-binding or set a realistic figure. Use iteration-based caps, not time-limited LPs, wherever results feed gates (see T2-N6).

**T2-B6 — The B2 inference is asymmetric.**
- c_best is only a **certified lower bound** on c_n:
  - c_best ≥ 0.25 is genuine [V] support for a high floor;
  - c_best < 0.220 may simply reflect an 8-seed budget at n ≈ 1100–1600.
- `PASS_H_C22_4_CliffDecay` is therefore systematically biased toward "decay".
- Fix:
  - relabel it "best-found [E], not evidence that c_n < 0.22";
  - add a pre-registered **budget-calibration control**: the identical 8-seed budget on exposed, non-N_confirm integers with known reference values, e.g. the Cycle 18 Part-3B / Tier-A exposed n;
  - optionally require c_best to exceed the all-shift baseline by a margin before declaring decay.

**T2-B7 — Non-surgical controls are mixed into the Arm A gates.**
- Seeds 12–15 include "two fresh non-c0/c2 armchair-shifted A₂ controls". If such a control improves with 0 rattlers, it would trigger `PASS_H_C22_7` without testing rattler relocation.
- Fix: exclude the controls from the H_C22-7 gates and report them separately. Also pin the exact seed-to-family mapping, since 12–15 currently mixes two families.

### Non-blocking pins (recommended for v2)

- **T2-N1:** Add an explicit **pre-seal execution ban**: no runs on 217 c0, 697 c2 or any [1100, 1600] integer before the seal (only `--smoke-test` on n = 127 and synthetic n = 151). Target enumeration happens only inside the sealed run.
- **T2-N2:** Use **exact tie-breaks** for shell and disk cuts: integer q(a, b) for the origin, exact rational norms for shifted centres, and no float `atan2` keys (the C19 caveat K2). Define "exact diameter-peel refinement" by reference to the Cycle 16 method.
- **T2-N3:** The "exact O(2) symmetry order within 1e-5" is an [E] tolerance test, not exact. Name the algorithm (centroid-radius signature plus candidate maps).
- **T2-N4:** Stage-2 ("exact rigidity", "E⁺ = ∅") is a float LP/SVD, so it is [E].
  - State that `solver_unknown` means SUPPORT fails.
  - Pin the rank rule (C20 spectral gap ≥ 10⁶).
  - At n ≈ 1100–1600 a float64 Stage-2 may hit the same ill-conditioning as 697 c2 did in Cycle 20.
- **T2-N5:** "Matched budget" is matched per run but **1:2 in total** (4 D₆ seeds vs 8 unconstrained seeds per integer). Disclose this, or use 8 vs 8. As it stands, SUPPORT is conservative and FALSIFY is liberal.
- **T2-N6:** Determinism. HiGHS `time_limit = 5 s` under parallel load is machine- and load-dependent. Pin BLAS/HiGHS threads and log every time-limit hit.
- **T2-N7:** Phrase `KILL_H_C22_7_CoreUnbeaten` as "no improvement found by 32 runs [E]". It does not show local optimality.
- **T2-N8:** The B2 comparison with Cycle 19's 0.2779 crosses definitions (origin-seed N_confirm cliffs vs all-shift cliffs). It is narrative only and has no gate role.
- **T2-N9:** Disclose that 15 × 15 + 3 Wyckoff centres (228) is a discretization of the all-shift optimum. The triangle centroid (1/3, 1/3) is already on the grid.
- **T2-N10:** "Strict unit separation on P_norm" is a tautology (min = 1 exactly after rescaling). Keep (P_int, min_d2_int) as the certificate.
- **T2-N11:** Strengthen `open_tracked` from a "cycle19" substring check to a strict **allowlist** (`cycle20_u8_highprec_coords.json.gz`, `cycle15_sltp_pilot.json`). Assert that only the keys `C15_n217_a2_reul3_1` and `C16_n697_a2_disk_02` are accessed.
- **T2-N12:** The quantized hull partition will almost never yield `frontier_non_extreme > 0`. Compute baseline partitions on the exact 10⁸⁵ integers.
- **T2-N13:** Regression expectations.
  - For 217 c0, "6 extreme + 0 frontier + 3 interior" matches my exact check ({186, 188, 190, 195, 196, 197} extreme; {126, 130, 131} interior).
  - For 697 c2, my earlier exact hull (70 strict extreme vertices) puts rattler **680** on the hull. Add it as a partial expectation.
- **T2-N14:** `run_counter` and `confirm_peeks` are literals (the Cycle 21 N1 disclosure carries over). Record the start timestamp relative to the seal commit.

### What is already sound in v1

- The holdout set is correct (10 N_confirm integers, disjoint from [1100, 1600] and from {217, 697}).
- The cycle20 archive contains only the two targets.
- The smoke input `cycle15_sltp_pilot.json` contains the exposed n = 127 `a2_disk_0` run.
- The baselines are exact: c_base(217) = 0.36919551451036866 and c_base(697) = 0.28967495341391931 (matching C20).
- The Arm A gate thresholds (10⁻⁵ improvement, 10⁻⁷ tie guard) sit far above quantization noise.
- The B1 gates are mutually exclusive and exhaustive (FALSIFY needs all 4 beaten by ≥ 10⁻⁴; SUPPORT needs a peak unbeaten within 10⁻⁴).
- The B2 gates are exhaustive.
- Greedy spacing ≥ 50 is deterministic once a tie-break (smaller n) is pinned.
- The [V]/[E] tagging rules and the provenance fields are appropriate.

## 5. Reproduction (read-only)

```
python3 symbolic_checks.py   # 27 sympy identities (1A buckets/cascade/Lagrange/A2; 1B cayleyRot/arctan/det; 1C iota)
python3 bucket_sweep.py      # 2e6-point boundary sweep, exact w_k placement, I0 separation minimum, cascade
python3 d6_toy.py            # n <= 151 origin A2 shells: D6 orbit sizes, C6-split integers, b-parity counterexample
```
