# Erdős Problem #103 — Cycle 24 Two-Stage Abduction Debate & Converged Blueprint

- **Branch / Base Commit:** `research/cycle24` @ `cca4815`
- **Protocol Compliance (`AGENTS.md` Rule 1, `assay I1`, `I3`, `I4`, `I5`, `I9`):**
  - Fresh, uncontaminated Abduction Debate Partner session (`gemini-4-carbon-high`) launched strictly for Cycle 24.
  - **Stage 1** was strictly raw-facts-only (zero Lead-proposed hypotheses, candidate lists, proof sketches, or mechanism hints).
  - **Stage 2** introduced Lead Researcher cross-challenges, algebraic bug catches, constant sharpenings, and algorithmic critiques only after Stage 1 settled.
  - Holdout firewall intact throughout: `experiments/results/cycle19_witnesses_and_coords.json.gz` was never opened, read, or stat-probed; zero integers in `N_confirm = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` were touched; `confirm_peeks = 1` is unchanged.

---

## 1. Raw Facts Supplied in Stage 1 (Zero Anchoring)

Stage 1 provided strictly verified state as of `3215c86` / `cca4815`:
- **Lean 4 Corpus:** 43 `sorry`-free modules (`7585` build jobs, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only), including Cycle 23's `CutVerticesAndBridges.lean`, `InteriorSparsityAndDegreeLaws.lean`, and `ApproximateHexagonStability.lean`.
- **Cycle 23 Track 2 Verified Record (`PASS WITH CAVEATS`):**
  - Three new exact `[V]` lower-bound records: $c_{506} \ge 0.319137991636300$, $c_{1261} \ge 0.281193446103714$, $c_{1395} \ge 0.255109062348555$.
  - `Gate 2A`: `INCONCLUSIVE_Arm2A_MixedOrFlex [E]` — all `H1` conjuncts passed on `506`/`697` (exact `Fraction` `max rho_indiv = 0.2285 / 0.0532 [V]`, `c_bare_core = -0.1784 / -0.0172`, `svd_full_rank = True`), failing only `E+(S_1) = ∅` via 2 zero-stress struts at a single exact-$\pi$ chain vertex (`v = 254` / `583`), while 100-digit core GN converged to `1.4e-70`–`4.2e-70` (`hp_converged = False` solely from wedged-rattler `1e-13` nudges).
  - `Gate 2B`: `INCONCLUSIVE_Arm2B_ClampIneffective [E]` (`cage_collapse_clamp` de-jammed 5/5 inputs; 0/39 `zero_rattler_robust` runs).
  - `Gate 2C-B1`: `FALSIFY_D6_Advantage_SeedArtifact [E]` under matched `r0 = 0.06`, with Caveat 6 that C22's `$D_6$` `r0 = 0.08` record `0.315810` at $n = 1483$ still stands overall.
  - `Gate 2C-B2`: `PERSISTENT_DEEP_CLIFF_BELOW_023 [E]` (`1395: 0.255109`, `1573: 0.187478 < 0.23`), with Caveat 1 that LP probes confirmed all 8 winners are approximate LP-stationary KKT points (`Δc ≤ 7e-12`).
  - Independent audit diagnostic on `1261` (`0.281193`): genuine `1,172`-vertex / `2,027`-strut + `70`-cable KKT self-stress (residual `≤ 1.6e-7`), yet strict Stage-1 peeling unraveled all `1,261` vertices starting at vertex `810` (angle `2.3e-5 rad` from $\pi$, axial multiplier `0.0433`, peeled lateral prop `~1e-6`).
- **Previously Killed Dead-Ends (`T1`–`T6`):** Pure global Maxwell/Oler without $c_n$-coupling, sheared degree-4 rhombic grids (`d_1 = 4, T_1 = 0`), micro-slip fragility of exact contacts, uncalibrated fixed-budget cliff comparisons, single-vertex closed-half-plane peeling (`n_rat_upper = n` on 22/39 runs), and `cage_collapse_clamp`.

---

## 2. Partner-Originated Unanchored Stage 1 Outputs

### 2.1 Five Cross-Cutting Raw Observations Extracted First-Hand (`O1`–`O5`)
- **`O1` (Status of Multiplicity Theorems):** Unconditional $h(n)$ in Lean holds only for $1 \le n \le 7$ ($h=1$) and $n = 8$ ($h = \infty$); `Twins48` and `Triplet61` establish unconditionally that zero-rattler locally rigid tensegrities can achieve $h > 1$ via discrete rearrangements.
- **`O2` (Exact Lateral-Prop Balance at `n = 1261`):** $\omega_{\text{arch}} \cdot \delta\theta = 0.0433 \times 2.3 \times 10^{-5} = 0.996 \times 10^{-6}$ matches the peeled lateral contact `~1e-6` to three digits (`[V]`).
- **`O3` (The $(\sqrt{3}/2)^2 = 0.75$ Inscribed-Hexagon Seam & Lenticular-Cap Thickness):** A regular hexagon inscribed in $B(0, R)$ covers radial index fraction $0.750$, leaving 6 lenticular caps of sagitta $(1 - \sqrt{3}/2)R \approx 0.1340 R$ that grow from `1.02` (~1 layer) at $n = 217$ to `1.84` (~2.1 layers) at $n = 697$ and **`2.80` (~3.2 layers) at $n = 1573$** (`[V]`). Rattlers vanish in the inner core and erupt right at the $0.75$ seam (`1123/1483 = 75.7%`, `504..578/697 = 72%–83%`).
- **`O4` (Direct Within-Cycle Positive Control of Cold-Seed Trapping at `n = 697`):** On cliff $n = 697$ (`c_grid228 = 0.1003`), C23's cold `r0 = 0.06` seeds (`s1_grid228`, `s2_radial_bow`) converged cleanly (`r_conv_tol`) to LP-stationary KKT local optima at `c = 0.2174` and `0.2143 < 0.23` — **`0.0886` below** the certified `[V]` lower bound `0.302871` found in C22 with `sigma = 0.02, r0 = 0.08`. At $n = 1573$, C23 ran only 2 cold `r0 = 0.06` runs.
- **`O5` (Gap-Clean Two-Orbit Rattlers in C22 `1483` `$D_6$` Record):** C22's `armB1_n1483_d6_winner` (`0.315810`, `|G| = 12`) has zero micro-gap ambiguity (`min_inactive_strut_gap = 3.42e-4`, `min_inactive_cable_gap = 1.25e-2`) and cleanly isolates 24 Stage-1 rattlers in two exact 12-element `$D_6$` orbits (`1123..1134`, `1165..1176`).

### 2.2 Seven Competing Hypotheses (`H24-1`–`H24-7`)
- **`H24-1` (Porous-Seam Rattler Dominance, $\forall^\infty n, h(n) = \infty$):** Metric incommensurability ($\pi\sqrt{3} \neq 6$) at the $r \approx (\sqrt{3}/2)R$ seam forces locked tensegrity arches with $\ge 1$ (empirically $\Theta(\sqrt{n})$) continuous rattlers; eliminating all rattlers costs $\Delta c \ge 0.01\text{–}0.05$.
- **`H24-2` (Discrete Jammed-Isomer / Fixed-Hull Defect-Switch Multiplicity, $h(n) \to \infty$ Without Requiring $h = \infty$):** Even if some large-$n$ minimisers are jammed, $\Omega(\sqrt{n})$ fracture/non-hexagonal defects permit localized chiral or fixed-hull interior switches preserving $\mathrm{diam}(A) = \mathrm{diam}(\mathrm{ext}(A))$ identically.
- **`H24-3` (Null / Skeptical Falsification — Stoichiometric Magic-Shell Uniqueness, $\liminf h(n) < \infty$):** Erdős #103 is false along a sparse infinite sequence of maximally symmetric (`$D_6$`/`$C_6$`) zero-rattler magic shells that strictly beat all competitors.
- **`H24-4` (Algorithmic Optimization Artifact — LP Euler-Buckling Saddle & 3-Layer Cold-Cap Freezing):** First-order LP and symmetric L-BFGS-B have zero first-order transverse descent on straight compressed chains despite quadratic $O(t^2)$ Euler buckling, and cold `r0 = 0.06` seeds freeze 3.2-layer outer caps on cliffs (`O3`, `O4`).
- **`H24-5` (Diagnostic / Gate-Oracle Artifact — Prop-Peel Cascade, T-Node Pollution, 1D Nudge):** C23's `INCONCLUSIVE` verdicts and `hp_converged = False` are artifacts of single-vertex peeling, keeping an unstressed T-node in $S_1$, and 1D nudging of `1e-13`-wedged rattlers.
- **`H24-6` (Genuine Macroscopic Shell-Commensurability Oscillation):** True $c_n$ genuinely oscillates ($\sim 0.19\text{–}0.22$ at deep cliffs like $1573$ vs $\sim 0.31\text{–}0.37$ at peaks) even under calibrated warm/hybrid seeds.
- **`H24-7` (Continuum Quasi-Rhombic Elastic Shear):** Large-$n$ minimisers relieve circular frustration via smooth $O(1/D)$ degree-4 $(1+\eta)$-rhombic shear rather than only sharp dislocations.

### 2.3 Six New Traps / Dead-Ends (`T7`–`T12`)
- **`T7`:** Lateral-prop arch unraveling — no fixed near-$\pi$ angle window can rescue single-vertex cone peeling.
- **`T8`:** First-order LP stationarity $\neq$ nonlinear local optimality on straight compressed chains (Euler-buckling saddle).
- **`T9`:** $2n$-slack trap in `InteriorSparsityAndDegreeLaws` when $|A_6| = n - \Theta(\sqrt{n})$.
- **`T10`:** Boundary $(1+\eta)$-degree jumps from $3 \to 4$ on `extremePts A` for **every** $\eta > 0$ (4-neighbor upper-half-plane counterexample), whereas `≤ 4` holds cleanly on `frontier (convexHull ℝ A)`.
- **`T11`:** Centered-pentagon zero-triangle trap at degree 5 ($p \in A_5$ can lie in zero $(1+\eta)$-triangles for $\eta < 0.1756$).
- **`T12`:** Unknown-$D(n)$ constructive-isomer barrier — asymptotic $h(n) \to \infty$ proofs must quantify over arbitrary unknown `IsMinimiser n A`.

### 2.4 Partner-Ranked Stage 1 Directions (`R1`–`R6`)
- `R1`: Stiemke stress-support core (`V_stress`), LP pocket re-placement (`Q = 10^{85}` + Weyl/Farkas), and Euler-buckling probe.
- `R2`: `Erdos103/NearPlanarityAndHarborthStability.lean` (crossing-chord $\ell_1^2 + \ell_2^2 \ge 4$, $(1+\eta)$ planarity, frontier `≤ 4`, low-degree & Harborth stability).
- `R3`: `Erdos103/TriangleConservationAndStraightChains.lean` (zero-topology triangle conservation, $I_3$/$I_4$ straight-chain obstructions, extreme-point cable upgrade).
- `R4`: `HexCore + ConcentricCap` hybrid seeds, `697`-calibrated cliff test (`1165, 1395, 1573`), and direct `1483` `$D_6$` symmetry-breaking closure.
- `R5A`: `Erdos103/PocketSwitchMultiplicity.lean` (`T12`-compliant fixed-hull interior pocket-switch multiplicity).
- `R6`: Multi-scale $\eta$-spectrum scan (`H24-7`) and fixed-hull interior re-packing probe (`H24-2`).

---

## 3. Stage 2 Adversarial Cross-Challenges & Resolutions

All seven Lead Researcher cross-challenges were audited and converged with Carbon High:

1. **Challenge 1 (Track 1A Bug Catch + 2× Sharpening):**
   - *Caught:* Stage 1's linear crossing-chord weights `(2-s-t, s+t, 1+s-t, 1-s+t)` fail off `s = t = 1/2` (counterexample `s = 1/4, t = 1/2` yields `5.25 ≠ 5`).
   - *Fixed:* Replaced with the exact division-free bilinear identity `4((1-s)(1-t)‖p₁-p₂‖² + st‖q₁-q₂‖² + (1-s)t‖p₁-q₂‖² + s(1-t)‖q₁-p₂‖²) = 4s(1-s)‖p₁-q₁‖² + 4t(1-t)‖p₂-q₂‖² ≤ ‖p₁-q₁‖² + ‖p₂-q₂‖²`, proving the closed `segment` bound uniformly on `s, t ∈ [0, 1]` and the sharp `(1 + η)^2 < 2` planarity threshold.
   - *Sharpened:* Direct polynomial bound `4η(1+η)^4 - η(2+η)(2+6η+3η^2) = 2η^2 + 12η^3 + 13η^4 + 4η^5 ≥ 0` combined with `ApproximateHexagonStability.cos_le_one_sub_inv_two_sq` sharpens `dist_nearDegGeFive_le_sub_one_add` from `D - 1 + 8η` to **`D - 1 + 4η`** across the full **`0 ≤ η ≤ 1/7`** domain, makes `card_nearNeighbors_le_four_of_mem_frontier` **unconditional** (dropping `¬ Collinear`), sharpens Harborth's coefficient from `(9π/√3)η` to **`(7π/√3)η`** (`0 ≤ η ≤ 1/10`), and exports explicit `η = 0` reduction lemmas (`nearNeighbors_zero_eq_unitNeighbors` with `hp : p ∈ A`, `nearUnitEdges_zero_eq_incidentUnitEdges`).
2. **Challenge 2 (Track 1B Unification & `ℕ`-Safeguards):**
   - Master lemma `exists_pos_inner_unitNeighbor_of_not_mem_extremePts_of_h_lt_top` (`4 ≤ n`, `h n < ⊤`) derived directly from `Tensegrity.pinned_interior_no_nonneg_mode` yields both `I₃` non-collinearity (`h_eq_top` contrapositive) and `I₄` strict X-bracing cleanly.
   - `mem_extremePts_iff_diamPartners_nonempty_of_h_lt_top` holds for all **`2 ≤ n`** (`UnifiedCaging.no_strut_cable_cone_escape` + Hahn–Banach), reusing `HullDefectScaling.diamEdges` for `card_extremePts_add_degOne_le_two_mul_diamEdges_of_h_lt_top` (`3 ≤ n`).
   - Triangle conservation stated in truncation-free additive `ℕ` form using `∃ p ∈ T, ∃ q ∈ T, s(p, q) = e`.
3. **Challenge 3 (Track 1C Promotion + Two Fixes + `Plateau` Hook):**
   - Promoted `PocketSwitchMultiplicity.lean` to Track 1C (3 clean modules total).
   - *Fixed:* Added mandatory cross-pocket `1 ≤ dist x y` separation (`i ≠ j`) which simultaneously proves disjointness, cardinality, global `1`-separation, and exact injectivity of `pocketConfig` with zero auxiliary local invariants (`sqSum` dropped).
   - *Simplified:* Verified that `Erdos103/Plateau.lean:722` ALREADY publicly exports `card_isometries_preserving_le` (`≤ 2 * H.card` for any non-collinear `H`) and imports `MazurUlam`, making the entire dihedral-stabilizer and multiplicity chain (`∏ (F i).card ≤ 2|ext(A)|·h(n)`, `2^k ≤ 2π D(n)·h(n)`, and `h_eq_top_of_infinite_interior_pocket`) short and airtight.
4. **Challenge 4 (Arm 24A Hybrid 100-Digit Stiemke Pipeline):**
   - Float64 `A^T ω = 0` residual pollution resolved via 2-stage pipeline: float64 min-residual + capped-support LP (`E_cand` restricted to `gap ≤ 1e-9` or `ω_e ≥ 1e-11` to avoid `3e-8` bystanders) → 100-digit Chord-GN (`< 10^{-65}`) → exact 100-digit primal `E^+` stripping → 100-digit Chord-GN re-polish + 120-digit `M_pinv` nullspace stress projection (`R_hi < 10^{-85}`) → nonlinearly conservative joint multi-rattler LP pocket re-placement → exact `Q = 10^{85}` oracle + unsquared rectangular limb-split `certify_weyl_rank` (`Q0_BITS = 28`, `LIMB_BITS = 15`, `L_UVM = 2`, `L_B = 5`, plus `Q0_BITS = 42` fallback and `int64 % (10^9+7)` rank cross-check) + exact `Fraction` full-segment `rho_indiv`.
5. **Challenge 5 (Arm 24A-Buckle Snap-Through Direction):**
   - Strictly separated `bilateral_blocked` X-junctions from `unilateral_open` chains (open-cavity normal `+n_⊥` where opposite contacts carry `< 1e-4 ω_arch`), kicking strictly along `+n_⊥` (`δ ∈ {1e-3, 4e-3}`) to clear any $\frac{1}{8}(\delta\theta)^2$ snap-through ridge.
6. **Challenge 6 (Arm 24B `1483` Symmetry + Arm 24C `HexCore` Corner-Collision Fix):**
   - Symmetric warm (`armB1_n1483_d6_winner`) + cold (`d6_radial_compress`, `r0 = 0.08`) `$D_6$` vs `unconstrained` runs close Caveat 6 without bias, and `Gate 24B` explicitly separates jammed `$D_6$` (`H24-3`) from porous `$D_6$` (`n_rat_stiemke ≥ 1`).
   - *Caught:* Full circular rings around an exact hexagon $H_M$ collide head-on with its 6 corners ($r_{\text{corner}} = M > \frac{\sqrt{3}}{2}M$). Fixed with two collision-free hybrid seeds: `s0_a2disk_concentric_rings` (disk-clipped $A_2$ core + 2 staggered circular rings + 25-step soft-core pre-relaxation) and `s1_hex_lenticular_arcs` ($H_M$ + lenticular-cap candidates strictly filtered by $\mathrm{dist}(x, H_M) \ge 0.92$ + 25-step soft-core pre-relaxation), paired with 6 warm seeds (`sigma = 0.015–0.02, r0 = 0.08`) and gated by positive control $n = 697$ (`c ≥ 0.295`).
7. **Challenge 7 (Arm 24D Diagnostics + Gate Ordering Hygiene):**
   - `24D-1` multi-scale $\eta$-spectrum (`< 1 s`) tests `H24-7` and checks Track 1A Lean bounds numerically; `24D-2` fixed-hull interior re-packing (`< 15 s`, `217 c0` & `506 freshwin`) filters out continuous rattler motion by comparing extracted Stiemke-core isomorphism invariants (`H24-2`).
   - Final gate-ordering hygiene check: placed `PARTIAL_H24_4_BucklingImprovesDefect_StillPorous` ahead of `SUPPORT_H24_1_and_H24_5_CertifiedPorousStiemkeCores` in `Gate 24A` so a buckling improvement (`≥ +1e-5`) can never be masked by a simultaneous 4/4 Stage-2 cert pass, and mandated Stage-2 `Q = 10^{85}` verification for any run claiming `n_rat_stiemke == 0` in `Gate 24A` or `Gate 24B`.

---

## 4. Converged Cycle 24 Lean 4 Track 1 Blueprint

- **Frozen Boundary:** Zero edits to all 43 existing `Erdos103/*.lean` modules, `lakefile.*`, `lean-toolchain`, and Paper 1/2 files; `Erdos103.lean` adds strictly `+3` `public import` lines.
- **Verification Bar:** `lake build Erdos103 Solution` exit `0` with `0` warnings, `0` `sorry`, `0` `native_decide`/`decide`/`maxHeartbeats`/`set_option`, and `#print axioms` strictly within `[propext, Classical.choice, Quot.sound]`.

### Track 1A — `Erdos103/NearPlanarityAndHarborthStability.lean` (`3` Defs, `10` Public Theorems)
```lean
noncomputable def nearUnitEdges (A : Finset Plane) (η : ℝ) : Finset (Sym2 Plane) :=
  (((A ×ˢ A).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 ≤ 1 + η))).image (fun e => s(e.1, e.2))

noncomputable def nearDegGeFive (A : Finset Plane) (η : ℝ) : Finset Plane :=
  A.filter (fun p => 5 ≤ (nearNeighbors A η p).card)

noncomputable def nearDegLeFour (A : Finset Plane) (η : ℝ) : Finset Plane :=
  A.filter (fun p => (nearNeighbors A η p).card ≤ 4)

theorem nearNeighbors_zero_eq_unitNeighbors {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p : Plane} (hp : p ∈ A) :
    nearNeighbors A 0 p = unitNeighbors A p

theorem nearUnitEdges_zero_eq_incidentUnitEdges {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) :
    nearUnitEdges A 0 = incidentUnitEdges A A

theorem four_le_dist_sq_add_dist_sq_of_disjoint_segment_inter {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p₁ q₁ p₂ q₂ : Plane}
    (hp₁ : p₁ ∈ A) (hq₁ : q₁ ∈ A) (hp₂ : p₂ ∈ A) (hq₂ : q₂ ∈ A)
    (hdisj : Disjoint ({p₁, q₁} : Finset Plane) {p₂, q₂})
    (hinter : (segment ℝ p₁ q₁ ∩ segment ℝ p₂ q₂).Nonempty) :
    4 ≤ dist p₁ q₁ ^ 2 + dist p₂ q₂ ^ 2

theorem four_le_dist_sq_add_dist_sq_of_openSegment_inter {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p₁ q₁ p₂ q₂ : Plane}
    (hp₁ : p₁ ∈ A) (hq₁ : q₁ ∈ A) (hp₂ : p₂ ∈ A) (hq₂ : q₂ ∈ A)
    (hne₁ : p₁ ≠ q₁) (hne₂ : p₂ ≠ q₂) (hne_edge : s(p₁, q₁) ≠ s(p₂, q₂))
    (hinter : (openSegment ℝ p₁ q₁ ∩ openSegment ℝ p₂ q₂).Nonempty) :
    4 ≤ dist p₁ q₁ ^ 2 + dist p₂ q₂ ^ 2

theorem disjoint_openSegment_of_nearUnitEdges {A : Finset Plane} {η : ℝ}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hη0 : 0 ≤ η) (hη : (1 + η) ^ 2 < 2)
    {p₁ q₁ p₂ q₂ : Plane}
    (he₁ : s(p₁, q₁) ∈ nearUnitEdges A η) (he₂ : s(p₂, q₂) ∈ nearUnitEdges A η)
    (hne : s(p₁, q₁) ≠ s(p₂, q₂)) :
    Disjoint (openSegment ℝ p₁ q₁) (openSegment ℝ p₂ q₂)

theorem disjoint_segment_of_disjoint_nearUnitEdges {A : Finset Plane} {η : ℝ}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hη0 : 0 ≤ η) (hη : (1 + η) ^ 2 < 2)
    {p₁ q₁ p₂ q₂ : Plane}
    (he₁ : s(p₁, q₁) ∈ nearUnitEdges A η) (he₂ : s(p₂, q₂) ∈ nearUnitEdges A η)
    (hdisj : Disjoint ({p₁, q₁} : Finset Plane) {p₂, q₂}) :
    Disjoint (segment ℝ p₁ q₁) (segment ℝ p₂ q₂)

theorem card_nearNeighbors_le_four_of_mem_frontier {A : Finset Plane} {η : ℝ}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hη0 : 0 ≤ η) (hη : η ≤ 1 / 7)
    {p : Plane} (hp : p ∈ A) (hfr : p ∈ frontier (convexHull ℝ (A : Set Plane))) :
    (nearNeighbors A η p).card ≤ 4

theorem dist_nearDegGeFive_le_sub_one_add {A : Finset Plane} {D η : ℝ}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hdiam : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ D)
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 7)
    {p₁ p₂ : Plane} (hp₁ : p₁ ∈ nearDegGeFive A η) (hp₂ : p₂ ∈ nearDegGeFive A η) :
    dist p₁ p₂ ≤ D - 1 + 4 * η

theorem card_nearDegLeFour_ge_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 7) :
    Real.pi * (1 / Real.sqrt 3 - 1 / 2 + secondOrderDefect n / Real.sqrt 3 -
      (4 / Real.sqrt 3) * η) * minDiam n - 1 <
      ((nearDegLeFour A η).card : ℝ)

theorem card_nearUnitEdges_lt_three_mul_sub_diam_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 10) :
    ((nearUnitEdges A η).card : ℝ) <
      3 * (n : ℝ) - ((Real.pi / (2 * Real.sqrt 3)) * (1 + 2 * secondOrderDefect n) -
        (7 * Real.pi / Real.sqrt 3) * η) * minDiam n + 1
```

### Track 1B — `Erdos103/TriangleConservationAndStraightChains.lean` (`4` Defs, `12` Public Theorems)
```lean
noncomputable def triangleVertices (A : Finset Plane) : Finset Plane :=
  (unitTriangles A).biUnion id

noncomputable def boundaryTriangleEdges (A : Finset Plane) : Finset (Sym2 Plane) :=
  (incidentUnitEdges A A).filter (fun e =>
    ((unitTriangles A).filter (fun T => ∃ p ∈ T, ∃ q ∈ T, s(p, q) = e)).card = 1)

noncomputable def nonTriangleUnitEdges (A : Finset Plane) : Finset (Sym2 Plane) :=
  (incidentUnitEdges A A).filter (fun e =>
    ((unitTriangles A).filter (fun T => ∃ p ∈ T, ∃ q ∈ T, s(p, q) = e)).card = 0)

noncomputable def interiorDegFour (A : Finset Plane) : Finset Plane :=
  (A \ BezdekFodor8.extremePts A).filter (fun p => (unitNeighbors A p).card = 4)

theorem card_unitTriangles_containing_edge_le_two {A : Finset Plane} {e : Sym2 Plane}
    (he : e ∈ incidentUnitEdges A A) :
    ((unitTriangles A).filter (fun T => ∃ p ∈ T, ∃ q ∈ T, s(p, q) = e)).card ≤ 2

theorem six_mul_degSix_add_sdiff_le_three_mul_unitTriangles {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) :
    6 * (A.filter (fun p => (unitNeighbors A p).card = 6)).card +
      (triangleVertices A \ A.filter (fun p => (unitNeighbors A p).card = 6)).card ≤
      3 * (unitTriangles A).card

theorem two_mul_card_degSix_le_card_unitTriangles {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) :
    2 * (A.filter (fun p => (unitNeighbors A p).card = 6)).card ≤ (unitTriangles A).card

theorem three_mul_card_unitTriangles_eq_two_mul_unitEdges {A : Finset Plane} :
    3 * (unitTriangles A).card + (boundaryTriangleEdges A).card +
      2 * (nonTriangleUnitEdges A).card = 2 * (incidentUnitEdges A A).card

theorem unitTriangle_degree_conservation {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) :
    3 * (unitTriangles A).card + (∑ p ∈ A, (6 - (unitNeighbors A p).card)) +
      (boundaryTriangleEdges A).card + 2 * (nonTriangleUnitEdges A).card = 6 * A.card

theorem card_unitTriangles_lt_two_mul_sub_diam_of_isMinimiser {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((unitTriangles A).card : ℝ) <
      2 * (n : ℝ) - (Real.pi / (3 * Real.sqrt 3)) * (1 + 2 * secondOrderDefect n) * minDiam n + 2 / 3

theorem exists_pos_inner_unitNeighbor_of_not_mem_extremePts_of_h_lt_top {n : ℕ}
    (hn : 4 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p w : Plane} (hp : p ∈ A \ BezdekFodor8.extremePts A) (hw : w ≠ 0) :
    ∃ q ∈ unitNeighbors A p, 0 < inner ℝ (q - p) w

theorem no_collinear_unitNeighbors_of_mem_interiorDegThree_of_h_lt_top {n : ℕ}
    (hn : 4 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ : Plane} (hp : p ∈ interiorDegThree A)
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p) (hne : q₁ ≠ q₂) :
    BezdekFodor8.det2 (q₁ - p) (q₂ - p) ≠ 0

theorem h_eq_top_of_interiorDegThree_collinear_pair {n : ℕ} (hn : 4 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ : Plane} (hp : p ∈ interiorDegThree A)
    (hq₁ : q₁ ∈ unitNeighbors A p) (hq₂ : q₂ ∈ unitNeighbors A p) (hne : q₁ ≠ q₂)
    (hdet : BezdekFodor8.det2 (q₁ - p) (q₂ - p) = 0) :
    h n = ⊤

theorem opposite_sides_of_mem_interiorDegFour_antipodal_of_h_lt_top {n : ℕ}
    (hn : 4 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p q₁ q₂ q₃ q₄ : Plane} (hp : p ∈ interiorDegFour A)
    (hN : unitNeighbors A p = {q₁, q₂, q₃, q₄})
    (hdet : BezdekFodor8.det2 (q₁ - p) (q₂ - p) = 0) :
    BezdekFodor8.det2 (q₁ - p) (q₃ - p) * BezdekFodor8.det2 (q₁ - p) (q₄ - p) < 0

theorem mem_extremePts_iff_diamPartners_nonempty_of_h_lt_top {n : ℕ}
    (hn : 2 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A)
    {p : Plane} (hpA : p ∈ A) :
    p ∈ BezdekFodor8.extremePts A ↔ (diamPartners A p).Nonempty

theorem card_extremePts_add_degOne_le_two_mul_diamEdges_of_h_lt_top {n : ℕ}
    (hn : 3 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    (BezdekFodor8.extremePts A).card +
      (A.filter (fun p => (unitNeighbors A p).card = 1)).card ≤ 2 * (diamEdges A).card
```

### Track 1C — `Erdos103/PocketSwitchMultiplicity.lean` (`2` Defs, `7` Public Theorems)
```lean
noncomputable def pocketConfig (B : Finset Plane) {k : ℕ} {F : Fin k → Finset (Finset Plane)}
    (c : ∀ i : Fin k, F i) : Finset Plane :=
  B ∪ Finset.univ.biUnion (fun i => (c i).1)

def IsPocketSwitchFamily (A B : Finset Plane) {k : ℕ}
    (sz : Fin k → ℕ) (F : Fin k → Finset (Finset Plane)) : Prop :=
  BezdekFodor8.extremePts A ⊆ B ∧
  (B : Set Plane) ⊆ convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) ∧
  IsSeparated' 1 (B : Set Plane) ∧
  B.card + ∑ i : Fin k, sz i = A.card ∧
  (∀ i : Fin k, ∀ P ∈ F i,
    P.card = sz i ∧
    IsSeparated' 1 (P : Set Plane) ∧
    (P : Set Plane) ⊆ convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) ∧
    ∀ x ∈ P, ∀ y ∈ B, 1 ≤ dist x y) ∧
  (∀ i j : Fin k, i ≠ j → ∀ P ∈ F i, ∀ Q ∈ F j, ∀ x ∈ P, ∀ y ∈ Q, 1 ≤ dist x y)

theorem image_extremePts_of_isometry_image_eq {A₁ A₂ : Finset Plane} {f : Plane ≃ᵢ Plane}
    (hf : f '' (A₁ : Set Plane) = (A₂ : Set Plane)) :
    f '' ((BezdekFodor8.extremePts A₁ : Finset Plane) : Set Plane) =
      ((BezdekFodor8.extremePts A₂ : Finset Plane) : Set Plane)

theorem isMinimiser_and_extremePts_pocketConfig {n k : ℕ} {A B : Finset Plane}
    {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F)
    (c : ∀ i : Fin k, F i) :
    IsMinimiser n (pocketConfig B c) ∧
      BezdekFodor8.extremePts (pocketConfig B c) = BezdekFodor8.extremePts A

theorem pocketConfig_injective {k : ℕ} {A B : Finset Plane}
    {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    (hFam : IsPocketSwitchFamily A B sz F) :
    Function.Injective (pocketConfig B : (∀ i : Fin k, F i) → Finset Plane)

theorem prod_card_le_two_mul_extremePts_mul_h_of_pocketSwitchFamily {n k : ℕ} (hn : 3 ≤ n)
    {A B : Finset Plane} {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F) :
    (∏ i : Fin k, ((F i).card : ℕ∞)) ≤ (2 * (BezdekFodor8.extremePts A).card : ℕ∞) * h n

theorem two_pow_le_two_mul_extremePts_mul_h_of_pocketSwitchFamily {n k : ℕ} (hn : 3 ≤ n)
    {A B : Finset Plane} {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F)
    (hbin : ∀ i : Fin k, 2 ≤ (F i).card) :
    (2 ^ k : ℕ∞) ≤ (2 * (BezdekFodor8.extremePts A).card : ℕ∞) * h n

theorem two_pow_le_two_pi_minDiam_mul_h_of_pocketSwitchFamily {n k : ℕ}
    (hn : 3 ≤ n) (hh : h n < ⊤) {A B : Finset Plane}
    {sz : Fin k → ℕ} {F : Fin k → Finset (Finset Plane)}
    (hA : IsMinimiser n A) (hFam : IsPocketSwitchFamily A B sz F)
    (hbin : ∀ i : Fin k, 2 ≤ (F i).card) :
    (2 ^ k : ℝ) ≤ 2 * Real.pi * minDiam n * ((h n).toNat : ℝ)

theorem h_eq_top_of_infinite_interior_pocket {n sz : ℕ} (hn : 3 ≤ n)
    {A B : Finset Plane} {𝒞 : Set (Finset Plane)}
    (hA : IsMinimiser n A) (hEB : BezdekFodor8.extremePts A ⊆ B)
    (hB_hull : (B : Set Plane) ⊆ convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane))
    (hsepB : IsSeparated' 1 (B : Set Plane)) (hcard : B.card + sz = n)
    (h𝒞_inf : 𝒞.Infinite)
    (h𝒞_valid : ∀ P ∈ 𝒞,
      P.card = sz ∧
      IsSeparated' 1 (P : Set Plane) ∧
      (P : Set Plane) ⊆ convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane) ∧
      ∀ x ∈ P, ∀ y ∈ B, 1 ≤ dist x y) :
    h n = ⊤
```

> **Phase 1 `A-B1` Addendum (Resolved before Implementation):** The independent Phase 1 audit (`docs/verifications/cycle24_phase1_codex_audit.md`) caught a missing fixed-shell hull containment hypothesis `(B : Set Plane) ⊆ convexHull ℝ ((BezdekFodor8.extremePts A : Finset Plane) : Set Plane)` in `IsPocketSwitchFamily` and `h_eq_top_of_infinite_interior_pocket` (refuted via the centered 7-point unit hexagon with `B = H ∪ {(10, 0)}`, `k = 0`). Both declarations above are re-locked with the missing containment hypothesis restored prior to Lean implementation and Phase 1 re-audit.

---

## 5. Converged Track 2 Specification

Detailed pre-registered experimental protocol, exact oracles, seeds, run matrix, runtime budgets, and decision gates are locked in `docs/specs/cycle24_stiemke_buckle_cap_spec.md` (`cycle24-stiemke-buckle-cap-v4`, resolving all Phase 1 blockers `B-B1`–`B-B7`, delta blockers `V3-B1`–`V3-B3` and `V4-B1`–`V4-B4`, pins `B-P1`–`B-P6`, and reporting notes `B-N1`–`B-N2`).
