# Cycle 21 Summary — Planar Unit-Contact Bounds, Unconditional 2D Cable Spanning, Weyl Equidistribution & Global Covering Radius, and Exact Stage-2 Closure of `[U]` #8 on `697 c2`

- **Branch:** `research/cycle21`
- **Pre-Execution Seal Commit:** `72d95098d8ff52f97f51270205adc2568b744fc8`
- **Track 2 Results Commit:** `be9fccba4b991c3d37dfc8c989bb07b90feaad59`
- **Independent Verifier Verdicts (Opus `xhigh`, read-only):**
  - **Phase 1 (Pre-Implementation / Pre-Seal):** Tracks 1A / 1B / 1C **`PASS`**; Track 2 `v1` `PASS WITH FIXES` → Track 2 `v2` **`READY TO IMPLEMENT & SEAL`** ([`docs/verifications/cycle21_phase1_opus_audit.md`](verifications/cycle21_phase1_opus_audit.md), [`docs/verifications/cycle21_phase1_opus_spec_v2_reaudit.md`](verifications/cycle21_phase1_opus_spec_v2_reaudit.md))
  - **Phase 2A (Lean 4 Tracks 1A–1C):** **`PASS`** ([`docs/verifications/cycle21_phase2a_opus_lean_audit.md`](verifications/cycle21_phase2a_opus_lean_audit.md))
  - **Phase 2B (Track 2 `697 c2` Exact Stage-2 & `H3` Diagnostic):** **`PASS`** ([`docs/verifications/cycle21_phase2b_opus_empirical_audit.md`](verifications/cycle21_phase2b_opus_empirical_audit.md))
- **Open-Problem Status:** Erdős Problem #103 (`h(n) → ∞`), $\limsup_{n\to\infty} h(n) \ge 2$, eventual $h(n) \ge 2$, and exact values of `minDiam n` for all $n \ge 9$ remain **OPEN**.

---

## 1. Lean 4 Formalization (`[V]`, Zero `sorry`, Zero Warnings, Standard Axioms Only)

Three new standalone Lean 4 (`v4.36.0` + Mathlib) modules (`2,768` lines total) were added with zero edits to any frozen module or Paper 1 file (`Erdos103.lean` appended strictly 3 `public import` lines). Full `lake build Erdos103 Solution` (`7573 jobs`) passed with 0 errors and 0 warnings; comment-stripped scan found 0 forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `unsafe`, `implemented_by`, `extern`); all 27 exported declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.

### Track 1A — `Erdos103/UnitContactAndDegreeBounds.lean` (1,359 lines, 13 public theorems)
1. **Planar Non-Crossing of Unit Struts (Zero Trigonometry / Zero Topology):**
   - `disjoint_openSegment_of_unitEdges`: Any two distinct unit-distance struts of a unit-separated planar set have disjoint open segments.
   - `disjoint_segment_of_disjoint_unitEdges`: Vertex-disjoint unit struts have disjoint closed segments.
2. **Unified Zero-Trig `S¹` Bucket Architecture & Boundary Degree Bounds:**
   - `card_unitNeighbors_le_three_of_mem_extremePts`: Every extreme point of a non-collinear unit-separated planar set has `≤ 3` unit neighbors.
   - `card_unitNeighbors_le_four_of_mem_frontier`: Every point on `frontier (convexHull ℝ A)` has `≤ 4` unit neighbors (reusing `exists_support_vector`).
   - `two_mul_card_unitEdges_le_six_mul_sub_three_mul_extremePts`: `2 * |E_unit| ≤ 6 * |A| - 3 * |extremePts A|`.
3. **Directional Neighbor & Diameter-Shrinking Laws:**
   - `diam_degFive_le_sub_one`: `∀ p₁, p₂ ∈ A_{≥5}, dist p₁ p₂ ≤ D - 1` (including `p₁ = p₂`).
   - `diam_degSix_le_sub_sqrt_three`: `∀ p₁, p₂ ∈ A_6, dist p₁ p₂ ≤ D - √3` (forcing `A_6 = ∅` when `D < √3`).
4. **Universal `SharpOler` `diam ≤ D` Packing Helpers & Unconditional Harborth-Type Upper Bounds (`∀ n ≥ 3`, ZERO `h n < ⊤`):**
   - `card_le_sharp_oler_of_diam_le` (`0 ≤ D`) and strict `card_lt_sharp_oler_of_diam_le` (`1 ≤ D`), handling both collinear and non-collinear sets.
   - `card_degSix_le_of_isMinimiser`: `|A_6| ≤ n - (π/2 + (π/√3) c_n) D + 1`.
   - `card_degLeFour_ge_of_isMinimiser`: `π (1/√3 - 1/2 + c_n/√3) D - 1 < |A_{≤4}|` (unconditional `Ω(√n)` boundary-defect layer!).
   - `card_unitEdges_lt_three_mul_sub_diam_of_isMinimiser`: `|E_unit| < 3n - (π/(2√3))(1 + 2 c_n) D + 1` (unconditional).
   - `card_unitEdges_sandwich_of_h_lt_top`: Two-sided Maxwell–Harborth sandwich `2n - 2πD - 2 ≤ |E_unit| < 3n - (π/(2√3))(1 + 2 c_n) D + 1` under `h n < ⊤`, citing Cycle 20's Maxwell lower bound directly.

### Track 1B — `Erdos103/UnconditionalCablesAndHullConstants.lean` (721 lines, 6 public theorems + auto-generated `CurvedHex.diamK.eq_1`)
1. `not_parallel_of_ne_diamEdges`: Any two distinct diametral chords of any finite planar set satisfy `det2 (q₁ - p₁) (q₂ - p₂) ≠ 0`.
2. **Unconditional 2D Diametral-Cable Spanning (`∀ n ≥ 3`, ZERO `h n < ⊤`):**
   - `diamEdges_span_plane_of_isMinimiser`: No nonzero direction is orthogonal to all diametral chords of an `n`-minimiser (`n = 3` direct; `n ≥ 4` via transverse stretch `f_ε` preserving minimality and equal-`Y` struts, refuted by unconditional `exists_second_order_blocking_stress_of_isMinimiser`).
   - `two_le_card_diamEdges_of_isMinimiser`: Every `n`-minimiser (`n ≥ 3`) has at least `2` active diametral cables (sharp at `n = 4`).
3. **Sharp Circle-Sagitta Extreme-Point & Diametral-Cable Lower Bounds (`h n < ⊤`):**
   - `card_extremePts_gt_of_h_lt_top` (`3 ≤ n`): `(πD - 2π(√3/2 - c_n) - 2√3/D) / (2√(2D - 1)) < |extremePts A|`.
   - `card_diamEdges_gt_of_h_lt_top` (`4 ≤ n`): `(πD - 2π(√3/2 - c_n) - 2√3/D) / (4√(2D - 1)) < |diamEdges A|`.
4. `isMinimiser_curvedHex_one`: Exact optimality of `CurvedHex` at `k = 1` (`n = 7`, `D = 2 = minDiam 7`), bracketing the `CurvedHex` survival window (`k = 1` optimal, `∀ k ≥ 6` refuted in Cycle 20; `k ∈ {2, 3, 4, 5}` remain open, with `k = 5` conditional in `CurvedHex.lean` — noting Opus Phase 2A non-blocking docstring note `D1`).

### Track 1C — `Erdos103/WeylEquidistributionAndCavities.lean` (688 lines, 7 public theorems)
1. `convexHull_subset_diamHull`: `convexHull ℝ A ⊆ diamHull A` for every finite `A`.
2. `exists_a2_subset_closedBall_card_ge`: Translation-averaging `A₂`-lattice disk packing lower bound `(2π/√3) R² ≤ |S|` inside `closedBall z R` (`∀ R ≥ 0`).
3. **Two-Sided Local Weyl Ball-Counting (`∀ n ≥ 3`, ZERO `h n < ⊤`):**
   - `card_inter_closedBall_le_of_isSeparated`: `|A ∩ closedBall z r| ≤ (2π/√3) r² + π r + 1`.
   - `card_inter_ball_gt_of_isMinimiser`: Whenever `1 ≤ r` and `closedBall z (r - 1) ⊆ diamHull A`, `(2π/√3)(r - 1)² - (π/√3)(√3/2 - c_n) D - 1 < |A ∩ ball z r|`.
4. `exists_mem_dist_lt_of_closedBall_subset_diamHull`: Exact interior cavity bound `∃ x ∈ A, dist z x < 1 + ρ` at `ρ = √((1/2)(√3/2 - c_n) D + √3/(2π))`.
5. **Unconditional Boundary-Inclusive Global Covering Radius (`∀ n ≥ 3`, ZERO `h n < ⊤`, ZERO `D > D₀`):**
   - `exists_mem_dist_lt_of_mem_diamHull_of_isMinimiser`: `∀ z ∈ diamHull A, ∃ x ∈ A, dist z x < 8 √(minDiam n) + 1` (chaining onto Cycle 20's public `steiner_annular_circularity_of_isMinimiser`).
   - `exists_mem_dist_lt_sharp_of_mem_diamHull_of_isMinimiser`: Sharp defect-sensitive variant `1 + 2(E_w + E_out + ρ)` whenever `E_w + E_out + ρ ≤ D / 2`.

---

## 2. Track 2 — Pre-Sealed Exact Stage-2 Closure of `[U]` #8 on `C16 n=697 a2_disk_02` (`c2`) & `H3` Translational Domain-Offset Discovery

- **Specification & Script:** `docs/specs/cycle21_u8_697_exact_stage2_spec.md` (`cycle21-u8-697-exact-stage2-v2`), `experiments/audit_c21_u8_697_exact_stage2.py`, co-sealed at `72d9509` (pre-seal `--smoke-test` run strictly on `C15 n=217 a2_reul3_1 c0`; `cycle19_witnesses_and_coords.json.gz` never opened, `confirm_peeks = 1`).
- **Results (`be9fccb`, runtime `10.81s`, started `13.8s` after seal):** `experiments/results/cycle21_u8_697_exact_stage2.json`, `experiments/results/cycle21_u8_697_exact_stage2_certs.json.gz`.

### 2.1 Closure of `[U]` #8 on `697 c2` — `first_order_rigid_core_H3a` (`[E-hp]`)
- **Frozen-Tensegrity Linear Sub-Certificates on Canonical `P_rat` (`Q = 10^85`, `[V]`):**
  - Bit-exact 4-word limb-split integer + `mpmath.iv` Weyl/Horn/Fan–Hoffman/Gershgorin certification (`T2-B1`, `T2-B2`, `P3`, independently reproduced to 40 digits by Opus via CRT + Garner reconstruction and independently confirmed over `ℚ` by mod-`p` Gaussian elimination):
    $$\sigma_{1365}\bigl(M_{\text{unit}}(P_{\text{rat}})\bigr) \ge \sigma_{\text{low}} = 0.0034611441506168478847\ldots > 0,$$
    certifying exact $\operatorname{rank}(M_{\text{unit}}(P_{\text{rat}})) = 1365 = 2\cdot 684 - 3$ and $\operatorname{nullity}_{\text{bilateral}} = 0$.
  - 120-digit strictly positive equilibrium self-stress on `M_unit(P_rat)`:
    $$\min_e \omega_e^* = 1.74677156865541223025 \times 10^{-10}\ \text{(on critical strut }(436, 473)\text{)}, \quad R_{\text{hi}} = 1.4858 \times 10^{-111} < 10^{-90},$$
    $$\delta_{\text{cert}} = \min_e \omega_e^* - \frac{R_{\text{hi}}}{\sigma_{\text{low}}} = 1.74677156865541223025 \times 10^{-10} > 0\ \text{(98.61 orders of magnitude margin!)}.$$
  - Exact `fractions.Fraction` cross-check on `M_raw(P_rat)` (`P2`, denominator $10^{100}$, 575-bit numerator): $R_{\text{raw,hi}} = 8.5782611121 \times 10^{-99} < 10^{-88}$, $\delta_{\text{cert,raw}} = 1.74677\ldots \times 10^{-10} > 0$.
  - By Gordan's lemma, **$E^+(P_{\text{rat}}, A_s \cup A_c) = \emptyset$ `[V]`** on the frozen rational tensegrity.
- **Evidence-Tag Scope (`T2-B5`):** **`[V]`** covers strictly the exact linear-algebra properties of the frozen rational tensegrity `(P_rat, A_s ∪ A_c)`. Because active edge lengths are tight to $10^{-75}$ rather than algebraically exact and no exact hyperstatic tight realization is certified, the classification of `697 c2` as a true first-order rigid core local-minimum basin (closing `[U]` #8 alongside Cycle 20's `217 c0`) is tagged **`[E-hp]`** (NOT `[V]`).

### 2.2 `H3` Micro-Gap Crystallographic Anatomy (`[E-hp]`, with Opus Phase 2B Orientation Refinement)
- **Exact Global Core Symmetry:** $G(S_1) = C_1$ (trivial; Opus independently proved all 684 exact squared centroid radii are pairwise distinct with minimum gap $4.46 \times 10^{-5}$).
- **Equilateral-Triangle (`K₃`) Rigid-Domain Decomposition:** The 1,671 core struts form 823 equilateral triangles grouped into 17 edge-sharing $K_3$ domains led by `D0` (`314` vertices, `555` triangles), `D1` (`151` vertices, `242` triangles), and `D2` (`12` vertices, `10` triangles).
- **Translational Stacking-Fault Offset (Not Rotational Grain Boundary — Opus Note `N5`):** Opus independently established that `D0`, `D1`, and `D2` share **one identical $A_2$ lattice orientation to below $3 \times 10^{-79\circ}$** ($59.32109923087843896\ldots^\circ \bmod 60^\circ$). All four Quartet-1 core–core struts `{(340,392), (361,411), (395,439), (432,470)}` bridge `D0 ↔ D2` with identical displacement vectors to 1 ULP of $10^{-85}$ and identical gap `4.43804940370649588339e-8` — arising from a **pure translational domain offset of $5.1246 \times 10^{-8}$** ($30^\circ$ off the bridging lattice vector).
- **Quartet 2 & True Core Inactive Gaps (`C3` fix):** Quartet 2 (`1.5894033887e-7` on three edges, `1.5894035571e-7` on `(403,436)`) connects `D0` to the isolated triangle `{396, 436, 473}` (containing the min-stress critical strut `(436, 473)`) and to non-$K_3$ vertices `408, 441` (does not bound a single domain pair). Exact all-pairs core inactive gaps: minimum inactive strut gap `4.43804940370649588339e-8` at `(361, 411)` (Quartet 1), minimum inactive cable gap `3.95781927056758496275e-4` at `(645, 657)`.
