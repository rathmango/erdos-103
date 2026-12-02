# Cycle 21 Phase 1 Audit (Pre-Implementation / Pre-Seal)

- **Target:** `research/cycle21` @ `01834959`.
- **Files audited:**
  - `docs/debates/cycle21_abduction_debate.md`
  - Carbon's Stage-2 blueprint, `stage2_convergence.md`
  - `docs/specs/cycle21_u8_697_exact_stage2_spec.md` (v1)
- **Role:** independent, read-only verifier. `git status` is clean.
  - No solver was run on `697 c2`, and N_confirm was not touched.
  - One numerical feasibility test of the Track 2 Weyl certificate was run **on `217 c0` only**: `scratch/c21_phase1_opus_scripts/weyl_feasibility_217.py`.
- **Method:**
  - Every algebraic step was re-derived by hand.
  - Every cited Lean declaration was located in the repo, with its signature and visibility checked.

## Verdicts

| Track | Verdict | One-line reason |
|---|---|---|
| **1A** `UnitContactAndDegreeBounds.lean` | **PASS** | Everything re-derives exactly: the non-crossing proof, the bucket identity, the 3/4/5-bucket covers (every boundary point), the frontier bound via public `Release.exists_support_vector`, and the `A_6` / `A_{≥5}` / edge-count constants with a strict `<`. Two minor nits only. |
| **1B** `UnconditionalCablesAndHullConstants.lean` | **PASS** | The `f_ε` stretch plus the blocking-stress argument is correct and needs only `2 ≤ n` and `IsMinimiser`. n = 3 is direct; n ≥ 4 uses D ≥ √2 > 1. The constants are exact. |
| **1C** `WeylEquidistributionAndCavities.lean` | **PASS** | The patch-replacement count, the strict exact-ρ cavity bound, and the global `8√D + 1` bound (both branches) all re-derive using only public Cycle 20 exports. |
| **2** spec v1 | **PASS WITH FIXES — NOT seal-ready** | The core H3a certificate (cokernel + Weyl + Gershgorin + projection) is mathematically sound, and the 217 test confirms it is feasible. But there are **5 blockers**: a G sign contradiction, the Gershgorin `|A_jj|` term, the H3b complementary certificate reusing the wrong σ, an infeasible exact `v_ℚ` certificate, and the Outcome-1 tag scope. Pins P1–P6 also apply. |

---

## Track 1A — Unit contacts and degree bounds (PASS)

**Non-crossing** (`disjoint_openSegment_of_unitEdges`) ✅

Setup:
- u = p₁ − z = b₁(p₁ − q₁), so ‖u‖ = b₁.
- v₊ = z − p₂ = −b₂(p₂ − q₂), so ‖v₊‖ = b₂.
- v₋ = z − q₂ = a₂(p₂ − q₂), so ‖v₋‖ = a₂.
- Hence a₂v₊ + b₂v₋ = 0 exactly.

Cases:
- **Shared endpoint** (four sub-cases, by relabelling within each edge): equal norms force b₁ = b₂ and then q₁ = q₂, contradicting e₁ ≠ e₂.
- **Four distinct endpoints:**
  - Separation gives 2 ≤ ‖p₁ − p₂‖ + ‖q₁ − q₂‖ ≤ (b₁ + b₂) + (a₁ + a₂) = 2, so every triangle inequality is tight.
  - Hence ⟪u, v₊⟫ = b₁b₂ and ⟪u, v₋⟫ = b₁a₂.
  - So 0 = ⟪u, a₂v₊ + b₂v₋⟫ = 2a₂b₁b₂ > 0, a contradiction.

**Closed-segment corollary** ✅: if p₁ ∈ [p₂, q₂], then 2 ≤ |p₁p₂| + |p₁q₂| = 1, a contradiction. Interior–interior intersections are handled by the lemma above, since the edges are distinct.

**Bucket identity** ✅
- Expanding the stated right-hand side gives exactly 3/4 − u₁² − u₂² + u₁u₂ (checked term by term).
- In the case u₁u₂ ≤ 1/2, both u₁, u₂ < 1, so (1 − u₁)(u₁ − 1/2) > 0 and the identity is strictly positive.
- Then (v₁v₂)² > (1/2 − u₁u₂)² ≥ 0 with v₁v₂ ≥ 0, so u₁u₂ + v₁v₂ > 1/2, i.e. two unit vectors in one bucket are less than 1 apart.

**`bucket3_upper` on [0°, 180°)** ✅

| k | Range | Map | Key identity |
|---|---|---|---|
| 0 | x > 1/2 | identity | — |
| 1 | −1/2 < x ≤ 1/2 (forces y > 0) | R₋₆₀ | 3(1 − x²) − (1 − x)² = 2(1 − x)(1 + 2x) > 0, and v′ ≥ 0 ⇔ x ≤ 1/2 |
| 2 | x ≤ −1/2 (forces y > 0, x > −1) | R₋₁₂₀ | 2(1 + x)(1 − 2x) > 0, and v′ ≥ 0 ⇔ x² ≥ 1/4 |

All six special points land in exactly one bucket: (1, 0) and (s, 1/2) in k = 0; (1/2, s) and (0, 1) in k = 1; (−1/2, s) and (−s, 1/2) in k = 2. The point (−1, 0) is correctly excluded.

**Covers for "some neighbour has x ≥ 1/2" (deg ≥ 5) and "x ≥ √3/2" (deg ≥ 6)** ✅
- **4-bucket cover of {x < 1/2}:**
  - For y > 0, k ∈ {1, 2}.
  - For y ≤ 0, apply the cover to (−x, −y). When y = 0, x = −1 maps to (1, 0), which is in the domain, and k ∈ {0, 1}.
- **5-bucket cover of {x < s}, via the −30° rotation:** the claim "x₀ ≥ 1/2 ∧ y₀ ≤ 0 ⇒ x ≥ s" was re-derived for both y ≥ 0 and y < 0, giving y ≥ −1/2.
  - In angles, the y₀ ≤ 0 branch is φ ∈ [210°, 330°), so x₀ ∈ [−1, 1/2), strictly.

**Extreme vertex has degree ≤ 3** ✅
- `support_nonneg` applies because A ⊆ conv(extremePts A); it gives y ≥ 0.
- A neighbour at direction (−1, 0) would put v = (Lq + v_next)/(L + 1) inside conv(A.erase v), contradicting the `extremePts` filter.

**Frontier vertex has degree ≤ 4** ✅
- **Signature verified:** `Release.lean:147`, `lemma exists_support_vector {A} (hcol : ¬ Collinear ℝ (A : Set Plane)) {x} (hfr : x ∈ frontier (convexHull ℝ (A : Set Plane))) : ∃ ν, ν ≠ 0 ∧ ∀ y ∈ A, inner ℝ ν y ≤ inner ℝ ν x`.
- It is public: inside `@[expose] public section`, not `private`.
- With the inward normal, the neighbours lie in [0°, 180°) ⊔ {180°}, which is 3 + 1 buckets.

**Degree-deficit diameter bounds** ✅

The two-sided projection argument: let q ∈ N(p₂) with ⟪q − p₂, u⟫ ≥ 1/2 (resp. ≥ s), and q′ ∈ N(p₁) with ⟪q′ − p₁, −u⟫ ≥ 1/2 (resp. ≥ s). Then |q − q′| ≥ d + 1 (resp. d + √3), which is ≤ D.

- **Note:** when p₁ = p₂ the lemma must choose an arbitrary unit u. This case is what yields A₆ = ∅ when D < √3.

**Sharp-Oler cancellations** ✅ (re-derived)

- **`A_6`:** (π/(2√3))(D − √3)² + (π/2)(D − √3) + 1 = (π/(2√3))D² − (π/2)D + 1. Substituting n = (π/(2√3))(D + c)² gives **|A₆| ≤ n − (π/2 + (π/√3)c)D + 1**; the dropped −(π/(2√3))c² ≤ 0 is fine.
  - For D < √3, A₆ = ∅, and the right-hand side is (π/(2√3))(D − √3/2)² + (1 − π√3/8) + (π/(2√3))c² ≥ 0.3198 > 0 ✓.
- **`A_{≥5}`:** with D′ = D − 1 ≥ 0 (because n ≥ 2 ⇒ D ≥ 1), **|A≥5| ≤ n − π(1/√3 − 1/2 + c/√3)D + 0.33610**. Hence |A≤4| > π(…)D − 1, strictly.
- **Edge count:**
  - 2|E| ≤ 4n + |A≥5| + |A₆|. The D-coefficients sum to (π/√3)(1 + 2c), and the constants to 1.3361.
  - So |E| ≤ 3n − (π/(2√3))(1 + 2c)D + 0.668 **< … + 1**.
  - This needs no case split on n ∈ {3, 4, 5}. Spot checks: n = 3 gives 3 < 7.61; n = 4 gives 4 < 9.96.
- **`card_le_sharp_oler_of_diam_le` helper:** the cases |S| ≤ 1, collinear (|S| ≤ D + 1), and non-collinear (`SharpOler.card_le_sharp_oler` + `polyArea_le_isodiametric_deficit` + `polyPerim_le_pi_mul_diam`) are all sound.
  - Signature checked: `public theorem card_le_sharp_oler {A} {m} (hsep : IsSeparated' 1 A) (P : CyclicPoly (extremePts A) m) : |A| ≤ (2/√3)·polyArea P + (1/2)·polyPerim P + 1`.
  - The strict version for D ≥ 1 holds in all three cases.

**Nits**
- (a) `unitNeighbor_card_le_six` lives in `PlateauCollapse.lean:111`, not in `Caging`. `unitNeighbors` is `Caging.lean:40`.
- (b) The Maxwell–Harborth lower half is Cycle 20's theorem. Cite it rather than reprove it.

## Track 1B — Unconditional cables and hull constants (PASS)

**`not_parallel_of_ne_diamEdges`** ✅ (holds for any finite A)
- **Shared endpoint:** the other ends are either equal or antipodal; antipodal gives distance 2D > D.
- **Disjoint endpoints:** orient q₂ − p₂ = q₁ − p₁. The parallelogram law gives a diagonal of squared length > D² (2D² + 2|p₂ − p₁|² split between two diagonals), a contradiction.
- If D = 0, `diamEdges` is empty and the statement is vacuous.

**Unique diametral pair ⇒ contradiction, for n ≥ 4** ✅
- **The stretch is distance-nondecreasing:** dist(fx, fy)² = dist² + (2ε + ε²)(ΔY)².
- **Unit pairs keep equal Y** (since dist ≥ 1 and ε > 0).
- **The diameter is kept and still attained by (p₀, q₀):**
  - f fixes p₀ and q₀, because Y(q₀) = 0.
  - Every other pair satisfies dist² ≤ D² − η + 3εD² ≤ D² − η/2.
- **η > 0:** `P_other` contains the diagonal pairs, and every off-pair is strictly below D by uniqueness.
- **Result:** A_ε is a minimiser by `isMinimiser_iff_diam_eq`, whose signature (A ∈ separatedSets n ∧ diam = minDiam n) was verified.

**Blocking-stress step**, `exists_second_order_blocking_stress_of_isMinimiser` (`Tensegrity2.lean:1008`, `(hn : 2 ≤ n) (hA : IsMinimiser n A) (v) (hv_strut) (hv_cable)`) ✅
- **Hypotheses hold for the chosen v:** `hv_strut` gives 0 on equal-Y pairs, and `hv_cable` gives 0 because v(p₀) = v(q₀) = 0 (X(q₀) = D).
- **What the conclusion gives:**
  - c is supported on the unique cable with Σc = 2, so c(p₀, q₀) = 1.
  - Projecting equilibrium at p₀ onto e gives −D.
  - The second-order inequality gives Σs‖Δv‖² ≤ 2·1·0 = 0.
- **Contradiction:**
  - Neighbours of p₀ with s ≠ 0 have Y = 0, so they are p₀ ± e. Hence s(p₀, p₀ + e) ≥ D.
  - Since ‖Δv‖² = (D − 1)² > 0 because D ≥ √2, this gives the contradiction.
- **n = 3:** the minimiser is the unit equilateral triangle with 3 pairwise non-parallel diametral pairs. This is handled directly via `minDiam_three` (`SmallN.lean:253`).
- **Names verified:** `minDiam_four` (`SmallN.lean:864`), `minDiam_seven` (`BatemanErdos.lean:2683`).
- **Nit:** the theorem lives in namespace `Erdos103`, not `Tensegrity2`.

**Constants** ✅
- `card_extremePts_gt_of_h_lt_top`: L ≥ πD − 2π(√3/2 − c) − 2√3/D (Cycle 20 Barbier), and every hull edge is < 2√(2D − 1) (Cycle 20 sagitta). So m > numerator / (2√(2D − 1)), strictly.
- `card_diamEdges_gt_of_h_lt_top`: |diamEdges| ≥ |ext|/2 gives the same bound with 4√(2D − 1). It needs 4 ≤ n because `card_diamEdges_ge_half_extremePts` does.
- `isMinimiser_curvedHex_one`: `curvedHex_diam (hk : 1 ≤ k)` gives diam = 1/sin(π/6) = 2 = `minDiam_seven`.

## Track 1C — Weyl equidistribution and cavities (PASS)

**Containment and local counts**
- `convexHull_subset_diamHull` ✅: closed balls are convex.
- `card_inter_closedBall_le` ✅: the Oler helper with D = 2r gives (2π/√3)r² + πr + 1.
- `exists_a2_subset_closedBall_card_ge` ✅ (translation averaging). The Bridge exports used are all public in `@[expose] public section`:
  - `volume_disk_eq` (`Bridge.lean:386`), stated on ℝ × ℝ;
  - `a2Map` (`:125`);
  - `det_a2Map` (`:134`);
  - `IsTriangularLatticeSubset` (`Defs.lean:80`).

**`card_inter_ball_gt_of_isMinimiser`** ✅
- **2(r − 1) ≤ D:** take p with dist(z, p) ≥ D/2. Then w = z + (r − 1)·(z − p)/|z − p| lies in diamHull, and dist(w, p) = |z − p| + r − 1 ≤ D.
- **A′ = (A \ B(z, r)) ∪ S:**
  - It is unit-separated: S to outside points is ≥ r − (r − 1) = 1.
  - It has pairwise diameter ≤ D: S ⊆ diamHull, and S–S pairs are ≤ 2(r − 1) ≤ D.
  - The union is disjoint.
- **Count:** with n ≥ (π/(2√3))D² + (π/√3)cD, the strict helper gives the stated LHS < k ✓.
- **Exact ρ makes the LHS 0, and the bound is robust:** with ρ = √X, (√X)² = max(X, 0) ≥ X, so LHS ≥ 0 even if X < 0. The Lean proof should use `X ≤ √X ^ 2` rather than `Real.sq_sqrt`, which requires 0 ≤ X.

**Global bound `8√D + 1`** ✅
- **D ≤ 64:** dist(z, x) ≤ D ≤ 8√D.
- **D > 64:**
  - Set R_in = D/2 − 3√D > √D > 8 and R_pull = D/2 − 4√D > 0.
  - dist(z, z₀) ≤ D − R_in = D/2 + 3√D. This uses conv(A) ⊆ closedBall(z, D) and the collinear point w at distance R_in beyond z₀.
  - ρ < √D, because ρ² ≤ (√3/4 + √3/(2π))D ≈ 0.709D (using c ≥ 0 and D ≥ 1). Hence closedBall(z′, ρ) ⊆ closedBall(z₀, R_in) ⊆ conv(A) ⊆ diamHull.
  - Total: 7√D + 1 + ρ < 8√D + 1.
- **Sharp variant:** using Part 2, the bound 1 + 2(E_w + E_out + ρ) also re-derives, under E_w + E_out + ρ ≤ D/2.

---

## Track 2 — Spec v1 (PASS WITH FIXES — **not seal-ready**)

### Sound as written ✅

**Cokernel**
- **Translations:** each column has equal and opposite ±u_e at its two endpoints.
- **Rotation:** ⟪u_e, J(p_i − p_j)⟫ = 0 because u_e ∥ p_i − p_j exactly in ℝ, with irrational u_e on rational P.
- dim se(2) = 3 as soon as the core has ≥ 2 distinct points. Hence rank ≤ 2k − 3.

**Weyl chain**
- **The bound:** A = ŨᵀM̃Ṽ exactly, so σ_min(ŨᵀMṼ) ≥ σ_min(A) − ‖Ũ‖₂η_M‖Ṽ‖₂. Horn's inequality σ_r(XYZ) ≤ σ₁(X)σ_r(Y)σ₁(Z) then gives **σ_low = (α − uηv)/(uv) ≤ σ_r(M)**, with every inequality direction correct.
- **Rank:** σ_low > 0 together with the cokernel gives rank = 2k − 3 and ‖M⁺‖ ≤ 1/σ_low.
- **u_max = √(1 + ε_U) is rigorous:** ‖Ũ‖₂² = λ_max(ŨᵀŨ) ≤ 1 + ‖ŨᵀŨ − I‖₂ ≤ 1 + ‖·‖_F, with ŨᵀŨ = Q₀⁻²Ĝ_U exact.
- **Fan–Hoffman step:** for any real square A, σ_min(A) ≥ λ_min((A + Aᵀ)/2), since ‖Ax‖ ≥ ⟨Ax, x⟩. No precondition on A_jj is needed for this step itself.

**Projection bound and E⁺ = ∅**
- ω_true = ω* − M⁺Mω* ∈ ker M, and ‖ω_true − ω*‖∞ ≤ ‖Mω*‖₂/σ_low.
- So δ_cert > 0 gives a strictly positive exact self-stress, and Gordan then gives **E⁺ = ∅**.

**M_raw vs M_unit**
- M_raw(P_rat) = M_unit(P_rat)·diag(d_e) with d_e > 0, so the kernel, positivity, support and E⁺ all correspond.

**Overflow margin**
- 1724 × 2²⁶ ≈ 2^36.75 < 2⁵³, a 2¹⁶ margin, for any single 13-bit-limb pair product summed over m.

**Feasibility, measured on `217 c0` only** (k = 208, m = 478, r = 413)

| Quantity | Value |
|---|---|
| Float s_r | 3.444034e-2 |
| min A_jj | 3.444034e-2 (no negative diagonal) |
| α (signed, \|A_ij + A_ji\|) | 3.443903e-2 |
| α (spec form) | 3.443841e-2 |
| ε_U | 2.5e-6 |
| ε_V | 2.5e-6 |
| η_M | 1.48e-7 |
| **σ_low** | **3.44388e-2** |
| max\|B\| for B = ÛᵀM̂ | 53 bits, so **5 limbs** are needed |

The architecture works, and every exact partial sum stayed below 2⁵³ (asserted at runtime).

### Blockers (resolve in v2 before writing or sealing the script)

- **T2-B1 — G sign contradiction.**
  - The spec's column convention (struts −u_e at i, +u_e at j; cables +u_e at i, −u_e at j) makes **M_unitᵀ equal C19's `neg_G`**. I checked `build_neg_G_sparse`: s = −sign.
  - The spec then states both "G_unit = M_unitᵀ" **and** "row e of −G_unit has −u_e at i, +u_e at j, so (G_unit v)_e = ⟨u_e, v_i − v_j⟩ ≥ 0 means non-shortening". These contradict each other: the latter needs **G_unit = −M_unitᵀ = −neg_G**, which is C19's G.
  - E⁺ is invariant under v ↦ −v, so the stress certificate is unaffected. But the H3b release direction x + εv **is** sign-sensitive: with the wrong sign the exact release check fails and the result is misclassified as Outcome 3/4/5 instead of 2.
  - **Pin:** G_unit := −M_unitᵀ (C19's −neg_G), G_raw likewise, and release along +v.
- **T2-B2 — the Gershgorin formula uses |A_jj|.**
  - Gershgorin on (A + Aᵀ)/2 needs the **signed** diagonal A_jj. With |A_jj|, the bound is invalid whenever some A_jj < 0, e.g. after an SVD sign flip.
  - **Pin:** α := min_j (A_jj − ½Σ_{i≠j}|A_ij + A_ji|) (tighter; the spec's (|A_ij| + |A_ji|) is also valid), and require α > 0. Alternatively, sign-normalise the columns of V̂ so that every A_jj > 0 before computing.
- **T2-B3 — the H3b complementary certificate reuses the wrong σ.**
  - "min ω_sub − R_sub/σ_low > 0" uses σ_low of the **full** M. The projection onto ker M_sub (columns E \ E⁺_cert) needs ‖M_sub⁺‖ = 1/σ_{rank(M_sub)}(M_sub), together with the **exact** rank of M_sub.
  - The rank can drop: Phase 2B found strut (436, 473) to be critical, and removing it gives rank 2k − 4.
  - **Pin:** run the same Weyl certificate on M_sub at r = 2k − 3. If it fails, the partition is not certified and Outcomes 3/4 are unavailable.
- **T2-B4 — the exact `v_ℚ` certificate is generally unattainable.**
  - Any valid flex v has (Gv)_e = 0 **exactly** on every positively stressed edge (Gordan). A rounded rational v_ℚ will violate about half of those rows by ±10⁻¹⁰⁰, so "(G_raw v_ℚ)_e ≥ 0 for all 1724 edges" fails.
  - Getting an exact rational kernel vector would mean fraction-free elimination on a ~1700 × 1368 matrix with 85-digit entries, which is infeasible.
  - **Pin:** base Outcome 2 solely on the exact full-n release certificate (as in C19/C20), which is a nonlinear check and needs no exact v. Treat the H3b identification of E⁺ as [E-hp], without "certified".
- **T2-B5 — scope of the Outcome-1 tag.**
  - `[V]-cert-rank-stress / [E-hp] basin` is acceptable **only if** the scope is explicit.
  - **[V]** covers the exact linear-algebra statements about the frozen rational tensegrity (P_rat, A_s ∪ A_c): rank = 2k − 3 and a strictly positive self-stress, hence E⁺ = ∅ and nullity 0.
  - The "true local minimum / closure of [U] #8" statement is **[E-hp]**:
    - the active edges are tight only to 1e-75, not exactly;
    - the hyperstatic tight system is not certified to have an exact solution;
    - so no exact KKT point is certified.
  - **Pin:** classification tag **[E-hp]** (as in Cycle 20's 217 Outcome 3), with the [V] sub-certificates listed. Downstream summaries must not state "[U] #8 closed [V]".

### Pins (fix in v2; not blocking on their own)

- **P1 — P_hp ≡ P_rat.** The persisted `pts_hp_str` equal `xs_int/10⁸⁵` exactly (Phase 2B check: `strings_consistent`). The "both P_hp and P_rat" duplication is vacuous; say so.
- **P2 — exact `Fraction` check on M_raw.** Pin the bound σ_r(M_raw) ≥ σ_low · min_e d_e, and use an exact rational ‖M_raw ω_raw‖₂ upper bound.
- **P3 — limb split.** Replace "verified on random probe rows" with a static guarantee:
  - Use 2 limbs of 13 bits plus sign for Û and V̂, and **5 limbs for B = ÛᵀM̂** (up to 2⁵⁴).
  - Assert max|limb| < 2¹³ and that the inner dimension × 2²⁶ < 2⁵³.
- **P4 — branch fallback.** State what happens if δ* > 1e-25 but the H3a certificate fails: go to Outcome 5 directly, or attempt H3b. Also declare the 1e-25 and 1e-18 thresholds as search plumbing only.
- **P5 — H3b nullity 0.** State whether "nullity = 0 on E \ E⁺ with no release" maps to Outcome 3 (κ* = 0) or to Outcome 5.
- **P6 — Outcome exclusivity.** Outcomes 1 and 2–4 are mutually exclusive in exact arithmetic only because both are evaluated on the same P_rat (a Gordan contradiction). Keep both on P_rat. Exhaustiveness via Outcome 5 is fine.

Also confirmed:
- §0 hygiene (C1/C3/C4/C5 fixes, file-level N_confirm isolation, `217 c0`-only smoke test, run accounting) is adequate.
- The §0.4 input facts match the Phase 2B record.

## Reproduction (read-only)

- Lean signatures: `grep`/`sed` on `Release.lean:147`, `Caging.lean:40`, `PlateauCollapse.lean:111`, `Tensegrity2.lean:1008`, `SharpOler.lean:6409`, `Minimiser.lean:76`, `SmallN.lean:253/864`, `BatemanErdos.lean:2683`, `Bridge.lean:125/134/386`, `Defs.lean:80`, `CurvedHex.lean:1569`, and `audit_c19_peak_cliff_jamming_u8.py` (`build_neg_G_sparse`).
- `python3 weyl_feasibility_217.py <repo>`: exact limb-split products, signed Gershgorin, ε_U/ε_V/η_M, σ_low. Run on **217 c0 only**.
