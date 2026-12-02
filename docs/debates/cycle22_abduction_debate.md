# Erdős Problem #103 — Cycle 22 Two-Stage Abduction Debate & Converged Blueprint

- **Branch / Base Commit:** `research/cycle22` @ `4441964251609b3a2293c2f0b3cf844e2ab962d5` (`as_of: 2026-12-02 UTC`)
- **Protocol:** Strict Two-Stage Zero-Anchoring Abduction (fresh uncontaminated Debate Partner session; Stage 1 strictly raw-facts-only, followed by Stage 2 adversarial cross-challenge and live read-only verification against all 37 `Erdos103/` modules and Cycles 1–21 empirical/audit archives).
- **Holdout Hygiene (`assay I5.c`, `I9.d`):** Zero access to `experiments/results/cycle19_witnesses_and_coords.json.gz`; `confirm_peeks = 1` preserved.

---

## 1. Raw Facts Supplied in Stage 1 (Zero Hypotheses / Zero Direction Seeding)

Stage 1 supplied strictly verified primary-source facts at `4441964`:
- 37 compiled `sorry`-free Lean 4 (`v4.36.0` + Mathlib) modules in `Erdos103/`, including Cycle 21's `UnitContactAndDegreeBounds.lean` (13 theorems: open/closed unit-edge non-crossing, `deg₁ ≤ 3`/`4` extreme/frontier bounds, `diam(A_{≥5}) ≤ D - 1`, `diam(A_6) ≤ D - √3`, unconditional `|A_{≤4}| > Ω(D)`, Harborth upper bound `|E_unit| < 3n - (π/(2√3))(1+2c_n)D + 1`), `UnconditionalCablesAndHullConstants.lean` (unconditional 2D cable spanning `∀ n ≥ 3`, sharp sagitta hull constants under `h n < ⊤`, `isMinimiser_curvedHex_one`), and `WeylEquidistributionAndCavities.lean` (local Weyl ball counting, unconditional boundary-inclusive `dist z x < 8√D + 1` covering radius).
- Cycle 21 Track 2 closure of `[U] #8` on `697 c2`: exact limb-split Weyl/Horn/Gershgorin certificate `σ_low = 0.003461144... > 0`, exact rank `1365 = 2·684 - 3` (verified over `ℚ` by mod-`p` elimination), 120-digit & exact `Fraction` strictly positive stress (`min ω = 1.74677e-10`, `R_hi = 1.4858e-111`), classifying `697 c2` as `first_order_rigid_core_H3a [E-hp]`; exact core symmetry `G(S_1) = C_1`; `17` $K_3$ domains where `D0, D1, D2` share one identical $A_2$ orientation to `< 3e-79°` separated by a pure translational offset of `5.1246e-8` generating the four identical `4.438e-8` micro-gaps.
- Open status: Erdős #103 (`h(n) → ∞`), `limsup h(n) ≥ 2`, eventual `h(n) ≥ 2`, exact `D(n)` for all `n ≥ 9`, and `CurvedHex` optimality for `k ∈ {2, 3, 4, 5}` (`n ∈ {19, 37, 61, 91}`) remain unconditionally OPEN.

---

## 2. Stage 1 Independent Unanchored Divergence (Debate Partner Output)

### 2.1 Eight Competing Hypotheses (`H_C22-1`–`H_C22-8`)
1. **`H_C22-1` (Generic Continuum via Rigid Frame + Vacancy Rattlers):** Minimizing diameter at generic large `n` favors locking a circularized rigid frame `S_1` of `k = n - r` vertices while leaving `r ≥ 1` unjammed mismatch rattlers (immediately forcing `h(n) = ⊤`).
2. **`H_C22-2` (0-Rattler Rigid Polytypism & Chirality):** True global minimisers at infinitely many `n` are 0-rattler unit-saturated rigid tensegrities (`h(n) < ⊤`), with `h(n) → ∞` driven by discrete combinatorial placements / sector chiralities forced by mandatory `Ω(√n)` off-lattice defects and `K_3`-domain fracture.
3. **`H_C22-3` (Coherent-Orientation $A_2$ Translational Shear-Band Mechanism):** Motivated by `697 c2` (`D0, D1, D2` aligned to `< 3e-79°` across a `5.1246e-8` translational slip), large-`n` minimisers avoid wide rotational grain-boundary moats by splitting a single-orientation $A_2$ crystal along translational `60° + ε` rhombus slip lines terminating at boundary pockets.
4. **`H_C22-4` (Transient $O(n^{-1/6})$ Gauss-Circle Decay Toward Small $c_\infty$):** Medium-`n` `c_n ≈ 0.30–0.41` at `n ∈ [247, 913]` is inflated by decaying `O(n^{-1/6})` Gauss-circle fluctuations (`n^{-1/6} ∈ [0.32, 0.40]`), whereas true large-`n` cliffs decay below `0.22` toward `0.004 ≤ liminf c_n ≲ 0.15`.
5. **`H_C22-5` (Multi-Row Slip-Coupled Belts Sustain $\liminf c_n \ge 0.20$):** Rival to `H_C22-4`: shear bands let multi-row boundary belts bow flush against `∂B(0, D/2)` without a width-1 moat, maintaining `c_n ≥ 0.22–0.25` even at worst-case large-`n` all-shift $A_2$ cliffs.
6. **`H_C22-6` (Three-Regime Crossover):** Small-`n` discrete cage/rattler alternation (`n ≤ 24`) → mesoscopic `CurvedHex` polytypes (`25 ≤ n ≤ 110`) → post-crossover shear-band/polycrystalline regime (`n ≥ 120`).
7. **`H_C22-7` (Mandatory Artifact Hypothesis — SLTP / $A_2$-Seed Basin-Trapping):** High rattler counts (`159/160` on `N_confirm`; `9` on `217 c0`; `13` on `697 c2`) are a continuous-optimizer basin-trapping artifact that discrete rattler relocation + vacancy healing can eliminate while strictly improving `c_n`.
8. **`H_C22-8` (Mandatory Null / Skeptical Counterexample — Sparse $D_6$ Closed-Shell Uniqueness):** An infinite sparse subsequence of $D_6$-symmetric closed shells (`n = 1 + 6m` or `6m`, analogous to `n = 7, 19, 24, 37`) could retain unique 0-rattler rigid optima, keeping `liminf h(n) = 1` even if `limsup h(n) = ∞`.

### 2.2 Three Provable Dead-End Obstructions (Explicitly Ruled Out)
1. **No unconditional linear lower bound on `|E_unit|`, `|A_6|`, or `|T_1|` without `h n < ⊤`** (an outer rigid ring enclosing a `1 + 10^{-9}`-dilated interior subcrystal drops interior unit degree to `0`).
2. **Even first-order rigid cores refute `|E_unit| = 3k - O(√k)`** (`697 c2`'s `E+ = ∅` core has `1671` struts vs `3·684 = 2052`, a deficit of `381 ≫ √684` due to translational rhombus micro-gaps).
3. **Unconditional hull edges cannot be upgraded from `O(D^{2/3})` to `O(D^{1/2})` via Oler/cavity area alone** (Oler's `Θ(D)` slack absorbs a circular lens of length `L` and area `Θ(L³/D)` up to `L = Θ(D^{2/3})`).

### 2.3 Stage 1 Ranked Tracks
- **Rank 1:** Lean 4 modules for `K_3`-domain $A_2$-crystallinity & mandatory large-`n` fracture (**Track 1A**), single-pair distance release + Cayley $SO(2)$ rotation release + unit-graph connectivity under `h n < ⊤` (**Track 1B**), and `se(2)` flex sandwich + `2n - 3` infinitesimal rigidity + `+3`-sharpened Maxwell bounds (**Track 1C**).
- **Rank 2:** Pre-registered empirical test of `H_C22-7` (vacancy-relocation surgery on `217 c0` & `697 c2`) + `H_C22-8` / `H_C22-4` vs `H_C22-5` ($D_6$ symmetry breaking & large-cliff decay).
- **Rank 3:** Gated `n = 11` box-complexity diagnostic for `h 11 = ⊤`.
- **Rank 4 (Deferred):** Incremental `SixSectorBounds` constant tweak (`1/250 → 1/230`, low leverage).

---

## 3. Stage 2 Adversarial Cross-Challenge & Live Verification

### 3.1 Cross-Challenge 1 (Track 1A — `K3DomainsAndCrystallinity.lean`)
- **Lead challenge:** Replace 4 overlapping closed `60°` arcs with a 5-bucket pairwise-disjoint half-open partition `J₁..J₅` + single `rot60`-invariant backward cascade; resolve frozen-private visibility of `volume_triangle_plane` / `volume_convexHull_le_polyArea` in `SharpOler.lean` / `VoronoiPacking.lean`; verify zero-topology disjointness of unit-triangle interiors.
- **Stage 2 resolution (verified live):**
  - All four buckets `J₁..J₄` reduce uniformly to `I₀ := {(c, s) | c² + s² = 1 ∧ 1/2 < c ∧ 0 ≤ s}`, giving a 1-lemma `deg_1 = 6` uniqueness proof and a 6-line backward cascade `(1 - c_k)(2 + 4 c_k) ≤ 0 ⇒ u_k = w_k` (`u₅ = w₅ ⇒ … ⇒ u₁ = w₁`).
  - `SmallN.orthoFrameIsometry` is explicitly affine-linear (`f(p + q - r) = f p + f q - f r`), propagating `f '' k3Domain A T₀ ⊆ a2Lattice` across `Relation.ReflTransGen (K3Adj A)` with zero orientation tracking, and chaining directly onto public `SixSectorBounds.eventually_uniform_offLattice_ge_three_div_500_sqrt` (holding unconditionally for every `T₀ : Finset Plane`, even when `T₀ ∉ unitTriangles A`).
  - Open-simplex shortcut `U_open := {0 < x ∧ 0 < y ∧ x + y < 1}` proves `volume (interior (convexHull ℝ T)) = volume (convexHull ℝ T) = ENNReal.ofReal (√3 / 4)` with zero frontier measure-zero lemmas; public `Eleven.cyclicPoly_support_pos` keeps `volume_convexHull_le_polyArea` to ~55 lines.
  - Lagrange identity (`∑ w_i ‖x - v_i‖² = w_a w_b + w_b w_c + w_c w_a ≤ 1/3 < 1`) proves `convexHull_unitTriangle_inter_eq` in 8 lines; shared-edge opposite-side `det2` sign + double affine-exit into `UnitContactAndDegreeBounds.disjoint_openSegment_of_unitEdges` proves `disjoint_interior_convexHull_of_ne_unitTriangles` in ~65 lines with zero planar topology.

### 3.2 Cross-Challenge 2 (Track 1B — `UnitGraphConnectivityAndRotation.lean`)
- **Lead challenge:** Verify exact `cayleyRot` identity (`≤ 0` hinge cables + minimal `p₀ ≠ c, q₀ ≠ c` non-degeneracy), stress-test the `N × N` grid `arctan` winding proof and boundary half-plane strictness, and verify both interior and hull-arc cases of `isConnected_unitGraph_of_h_lt_top`.
- **Stage 2 resolution (verified live):**
  - Adopted both `cayleyRot` tightenings (`≤ 0` cross-cable condition + exact difference factorization `4(t-s)(A_det(1-st) + B_dot(s+t))/((1+s²)(1+t²))` requiring only `∃ p₀ ∈ S, p₀ ≠ c` and `∃ q₀ ∈ A \ S, q₀ ≠ c`).
  - **Refinement 1 (Strict half-planes):** Caught that `Release.exists_support_vector` gives only weak `≤`, whereas `arctan_det2_div_inner_eq_sub` needs strict `0 < ⟪n, F z⟫`; using `BezdekFodor8.extremePts` (`v ∉ convexHull ℝ (A.erase v)`) + `geometric_hahn_banach_point_closed` yields strict `0 < ⟪n_v, x - v⟫` in 10 lines, and public `Eleven.cyclicPoly_det_triple_pos` gives `det2 (F start) (F end) < 0` on all 4 boundary sides.
  - **Refinement 2 (Zero-Hahn–Banach contiguous-arc separator):** For a contiguous arc `E_* = {P.v(i₀ + r) | 0 ≤ r ≤ k}` (`1 ≤ k < m - 1`), `u = perp2 (P.v(i₀ + k) - P.v i₀)` strictly separates `E_*` from `ext \ E_*` via `Eleven.cyclicPoly_det_triple_pos` in 10 lines; the `k = 0` singleton case flips to the complementary `m - 2 ≥ 1` arc! Combined with constant translation for purely interior components and `n ≤ 2` (`SmallN.minDiam_two`), `isConnected_unitGraph_of_h_lt_top` holds for **all `n : ℕ`**.

### 3.3 Cross-Challenge 3 (Track 1C — `InfinitesimalRigidityAndSharpMaxwell.lean`)
- **Lead challenge:** Drop `A ≠ extremePts A` and lower Maxwell threshold to `3 ≤ n`; export `card_extremePts_le_pi_mul_minDiam` publicly (resolving Paper 2 note `O1`).
- **Stage 2 resolution (verified live):**
  - Adopted all tightenings (`3 ≤ n`, zero `A ≠ extremePts A` hypothesis, zero `ℕ` truncation since `extremePts A ⊆ A`).
  - **Bonus strengthening:** `three_le_finrank_bilateralFlex` and `2 * A.card ≤ |E_unit| + |E_diam| + 3` (`finrank ≤ 3`) hold for **all `2 ≤ A.card`** with zero `¬ Collinear` hypothesis (`ι(u₀, α)(x) = u₀ + α • perp2 (x - p₀)` is injective whenever `p₀ ≠ p₁ ∈ A`).

### 3.4 Cross-Challenge 4 (Empirical Scope & `n = 11` Cross-Audit)
- **Lead fact correction:** On persisted `217 c0` (`Q = 10^85`, 37 strict hull vertices), 6 of the 9 rattlers (`{186, 188, 190, 195, 196, 197}`) are extreme hull vertices and only 3 (`{126, 130, 131}`) are strict interior. Arm A therefore logs exact extreme-hull vs frontier vs strict-interior rattler decompositions on both `217 c0` and `697 c2`.
- **Decisive `n = 11` finding against Option II:** Live read-only check of `experiments/results/cycle14_gates_p1_bc.json` (`n11_c02`) shows that in `D₁₁ ≈ 2.8674545` (`m = 8, |I| = 3`), all 3 interior vertices already lie in the 10-point rigid core with `|E₁(A, I)| = 10 ≥ 7` (`nullity = 0`, `stiemke_min_lambda = 0.0758 > 0`), while the single rattler is the 8th extreme hull vertex (which at pocket Corner 1 touches `2 struts + 1 cable`, `G₁` connected, failing caging solely via the continuous `199.958° > 180°` angle gap at zero diameter margin). Thus `pinned_interior_maxwell_bound` and `isConnected_unitGraph` do NOT prune the `D₁₁` neighborhood on `T03`.
- **Converged Decision (Option III):** Execute **Lean Tracks 1A + 1B + 1C** + **Pre-Registered Empirical Track 2** (`docs/specs/cycle22_vacancy_d6_cliff_spec.md`: Arm A on `217 c0` & `697 c2`, Arm B on `[1100, 1600]` $D_6$ steelman shells & true all-shift $A_2$ cliffs eliminating Cycle 19 Caveat `K1`), deferring `n = 11` to Cycle 23+ as a standalone Krawczyk + Farkas campaign.

---

## 4. Converged Cycle 22 Blueprint Summary

| Track | Deliverable | Key Public Theorems / Gates |
| :--- | :--- | :--- |
| **1A** | `Erdos103/K3DomainsAndCrystallinity.lean` | `unitNeighbors_degSix_eq_rot60_orbit`, `isTriangularLatticeSubset_insert_degSix`, `eq_add_sub_of_shared_unitEdge_triangles`, `isTriangularLatticeSubset_of_k3Domain`, `eventually_card_sdiff_k3Domain_ge_three_div_500_sqrt`, `eventually_k3Domain_ne_self_of_isMinimiser`, `convexHull_unitTriangle_inter_eq`, `disjoint_interior_convexHull_of_ne_unitTriangles`, `sqrt_three_div_four_mul_card_unitTriangles_le_polyArea` |
| **1B** | `Erdos103/UnitGraphConnectivityAndRotation.lean` | `h_eq_top_of_pair_dist_injOn`, `cayleyRot`, `h_eq_top_of_cayley_rotation_release`, `not_disjoint_continuous_paths_alternating_on_cyclicPoly`, `h_eq_top_of_not_isUnitGraphConnected`, `isConnected_unitGraph_of_h_lt_top` (`∀ n`) |
| **1C** | `Erdos103/InfinitesimalRigidityAndSharpMaxwell.lean` | `three_le_finrank_bilateralFlex` (`2 ≤ |A|`), `finrank_bilateralFlex_sandwich_of_h_lt_top`, `two_mul_card_le_activeEdges_add_three_of_finrank_bilateralFlex_le_three`, `card_extremePts_le_pi_mul_minDiam`, `two_mul_card_sub_two_mul_extremePts_add_one_le_unitEdges_of_h_lt_top`, `two_mul_card_sub_two_pi_diam_add_one_le_unitEdges_of_h_lt_top`, `card_unitEdges_sharp_sandwich_of_h_lt_top` |
| **2** | `docs/specs/cycle22_vacancy_d6_cliff_spec.md` + `experiments/audit_c22_vacancy_d6_cliff.py` | Pre-registered Arm A (`H_C22-7` vs `H_C22-1`/`H_C22-3` on `217 c0`, `697 c2`) + Arm B (`H_C22-8` $D_6$ symmetry breaking + `H_C22-4` vs `H_C22-5` all-shift cliff decay on `[1100, 1600]`); zero `N_confirm` touch (`confirm_peeks = 1`) |

---

## 5. Honest Attribution Separation (`AGENTS.md`)

- **Stage 1 Partner-Originated:** `H_C22-1`–`H_C22-8`, 3 provable dead-ends, $O(n^{-1/6})$ Gauss-circle peak diagnosis, and core Tracks 1A / 1B / 1C / 2 / 3 architecture.
- **Stage 2 Lead Cross-Challenges:** 5-bucket `J₁..J₅` backward cascade, private-visibility catch on `volume_convexHull_le_polyArea`, `≤ 0` hinge + `p₀ ≠ c, q₀ ≠ c` `cayleyRot` tightenings, dropping `A ≠ extremePts A` (`3 ≤ n`) + exporting `card_extremePts_le_pi_mul_minDiam`, Opus's `217 c0` `6 hull + 3 interior` rattler fact, Options I–III scoping.
- **Stage 2 Partner Audit & Refinements:** Uniform `I₀` reduction, `U_open` open-simplex volume shortcut, 65-line Lagrange + double affine-exit disjoint-interior proof, `geometric_hahn_banach_point_closed` strict `<` half-plane fix, 10-line zero-Hahn–Banach `cyclicPoly_det_triple_pos` contiguous-arc separator, dropping `¬ Collinear` to `2 ≤ A.card` in 1C, `n = 11` `D₁₁` hull-rattler refutation of Option II, and `[1100, 1600]` all-shift cliff / $D_6$ steelman specification.
