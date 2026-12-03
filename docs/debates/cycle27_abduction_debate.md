# Cycle 27 Abduction Debate & Decision Record

**Branch:** `research/cycle27` (base commit `179491f3828ab3668994a08aaeb0c3dc2c1d84af`)  
**Protocol:** Strict Two-Stage Zero-Anchoring Abduction Debate (`AGENTS.md` §1, `assay` `I3`)  
**Holdout Status:** `N_CONFIRM = {247, 264, 364, 384, 499, 517, 690, 704, 913, 928}` strictly untouched (`confirm_peeks = 1`); zero access or stat to sealed holdout files.

---

## 1. Stage 1 — Raw-Facts-Only Unanchored Prompt Sent by Lead

The Lead Researcher supplied strictly raw verified observations from the 52-module `sorry`-free Lean 4 corpus and Cycle 26 sealed outputs (`research/cycle26 @ 179491f`), with **zero** Lead-proposed hypotheses, candidate lists, or proof sketches:

- **Deductive corpus (`52` modules, `0` `sorry`, `[propext, Classical.choice, Quot.sound]`):**
  - `SupportFourierAndConstantWidthObstruction.lean`: exact single-partition Hurwitz–Blaschke identity, unconditional third-harmonic defect penalty, and exact constant-`2` Fejér–Barbier even-harmonic bound `2 * ‖ĉ_P(2k)‖ ≤ D - L / π`.
  - `HullStabilizerAndCrystalQuotient.lean`: `hullIsoCard (E : Finset Plane)`, unconditional `|T₁(D)| + 3 ≤ 2|D|`, `prod_pocket_card_le_hullIsoCard_mul_h`, and `12g`-fold polycrystalline quotient requiring `2n - 2 ≤ |T₁(K₀)| + |⋃_{j<g} T₁(K_j)|`.
  - `DegreeTwoContractionAndStressDuality.lean`: low-degree flex/zero-stress dichotomy and exact $180^\circ$ midpoint contraction equivalence on `(V, S, C)`.
  - `ChiralWidthAndSymmetryObstruction.lean` & `Tensegrity2.lean`: `C₆/D₆` ruled out for `n % 6 ∈ {2,3,4,5}` with `0 ∉ A, ∀ x ∈ A, 1 ≤ ‖x‖` when `6 ∣ n`; `IsUnitSaturated A` under `h n < ⊤` (`3 ≤ n`).
- **Cycle 26 empirical facts (`experiments/results/cycle26_stiemke_connelly_pockets.json`, Phase 2B audit verified):**
  - Arm 26A: `217_c0` certified Branch Ib; `506_c22win` converged pre-strip (`4.00e-81`), exposed soft buckling mode (`d_f = 1`, `beta_star = -0.01051`, verified kick `+1.67e-5`) while exact $\mathbb{F}_p$ rank was `967 = 2·485 - 3`; `6/7` remaining $Q = 2^{40}$ targets exhausted `45` drops stalling in `1.82e-23..6.52e-22` (`697_c22win` at `1.98e-10`).
  - Arm 26B: `0/42` vacancy swaps reduced strict-interior mobility within `10^{-5}` defect (`7` qualifying slots; `21` non-qualifying; `14` skipped); `g_cov = None` on `217_c0`, `506_c22win`, `506_freshwin`; `8/8` (`217_c0`) and `64/64` (`506_c22win`) exact `IsPocketSwitchFamily` configurations certified with `hullIsoCard = 1`.
  - Arm 26C: `s_micro3_h025_bow` broke `n = 1573` to `c_40 ≥ 0.251604` (`+0.0244` over `s2_bow_004`), whereas `s_micro3_h050_bow` dropped to `0.17921` and `n = 697` peaked at `0.27424`.

---

## 2. Partner-Originated Unanchored Findings & Competing Hypotheses (Stage 1)

Independent primary-source inspection by the Abduction Debate Partner surfaced four verified mechanisms (`[V]`):

1. **Cluster I (`F27-05` — Pre-Strip GN `10^{-23}` Wall & Buckling Prevalence):**
   - `H27-I.A1` *(numerical linear-algebra artifact)*: `np.linalg.pinv(J, rcond=1e-12)` truncates flex/soft singular values $\sigma \le 10^{-11}$, leaving the second-order Fredholm floor $(2^{-40})^2 \approx 8.3 \times 10^{-25}$ amplified by $O(10^2)$.
   - `H27-I.A2` *(algorithmic ordering artifact)*: sorting GN drops by `(w_ms, -rf)` instead of `(-rf, w_ms)` deletes compatible low-weight bulk struts while leaving incompatible $E_+$ slack chords.
   - `H27-I.S1` *(structural second-order saddle prevalence)*: large-$n$ SLTP stopping points generically sit on rank-deficient / near-singular saddles with negative Connelly prestress $\beta^* < 0$.
   - `H27-I.N0` *(null / skeptical)*: `506_c22win`'s `+1.67e-5` kick is local float64 polish noise comparable to matched-norm random perturbations.
2. **Cluster II (`F27-08` — Arm 26C Confounders):**
   - `H27-II.S1` *(genuine micro-odd facet desynchronization)*: small odd harmonic $\beta_3 \cos(3\theta + \pi/6)$ breaks antipodal shell quantization ties at zero linear Barbier cost while staying below the Hurwitz–Blaschke curvature cliff.
   - `H27-II.A1` *(seed-builder & phase confounders)*: `s_micro3_*` used `_peel_18_exact_hull(n + 18 -> n)` whereas `s2_*` used `_exact_a2_diameter_peel` (no matched `beta3 = 0` + `_peel_18_exact_hull` control existed!), AND `h025` used `phi3 = π/6` ($A_2$ mirror-aligned) whereas `h050` used `phi3 = π/12` (chiral/misaligned).
   - `H27-II.A2` *(trust-region overshoot & outlier calibration)*: `D2_hybrid_v2` (`r0 = 0.08`) collapsed in `44–77` iterations; `n = 697` Cycle 25 `0.30590` was a 1-of-8 schedule/seed outlier.
   - `H27-II.N0` *(null)*: single-seed basin luck at `n = 1573`.
3. **Cluster III (`F27-06`, `F27-07` — Self-Pocket Re-Insertion & `2n - 2` Floor):**
   - `H27-III.A1` *(methodological artifact)*: all `7/7` qualifying Arm 26B slots (`cav_idx = 0`) re-inserted `v_rat` within `0.000–0.081` of its own vacated pocket, while all `21/21` non-self slots (`c1..c3`) hit sub-unit exterior halo vertices (`d_min = 0.80–0.89`) and triggered `~1.24x` global cloud dilation via `P * (1/d_min0)`.
   - `H27-III.S1` *(curvature-induced trapping & pocket multiplicity)*: annular circular boundary + bulk $A_2$ crystallinity forces under-coordinated ($d_1 \le 4$) defect pockets whose glide is blocked by peripheral tension.
   - `H27-III.N0` *(skeptical / null)*: raw SLTP Step-7 mobile vertices are single path-connected continuous rattler cells rather than discrete locally jammed bistable states.
4. **Cluster IV (Deductive Bridge Toward Erdős #103):**
   - `H27-IV.S1`: replacing `2n - 2` by relative shell-defect threshold `6 ∑ sz_i + |T₁(B) \ U| < |T₁(K₀)|`, localizing single-vertex switches to `dist < 1` and `deg ≤ 4`, and eliminating `C₆` (`6 ∣ n`) and high-order `C_m` symmetries under `h n < ⊤`.
   - `H27-IV.S2`: chaining uniform $O(1)$ even-harmonic bounds with formalized second-order Connelly saddle-escape duality on `(V, S, C)`.
   - `H27-IV.N0` *(skeptical meta-hypothesis)*: proving $h(n) \ge 2$ for general large $n$ ultimately requires constructing a surgical move $A \mapsto A'$ (or contradicting `IsUnitSaturated` + rigidity) directly from `IsMinimiser n A` + `h n < ⊤`.

---

## 3. Stage 2 — Lead Cross-Challenges & Verified Resolution

The Lead Researcher challenged five technical points, all verified read-only against compiled `Erdos103/*.lean` modules and live in-memory Python/SciPy/mpmath checks:

1. **Sharpening `Track 27-1B` from `m ≥ 13` (`hullIsoCard A ≤ 24`) to Sharp `m ≥ 12` (`hullIsoCard A ≤ 22`) + Universal Hollow-Center `m ≥ 6` (`[V]`):**
   - For every `m ≥ 6` and `n % m ≠ 1` (`c₀ ∉ A`), `2 sin(π/m) ≤ 1` puts `c₀ = c_A ∈ conv(A) ⊆ diamHull(A)` at distance `≥ 1` from all of `A`, contradicting `IsUnitSaturated A` under `h n < ⊤` (`not_isC6Symmetric_of_dvd_six_of_h_lt_top` follows in 2 lines, eliminating `C₆/D₆` on **`5/6` of all positive integers**).
   - At `m = 12` with `c₀ ∈ A`, the exact identity `r₀ = 1/(2 sin(π/12)) = 2 cos(π/12) = √(2 + √3) > 1.93` forces any outer orbit outside `O₁` to have radius `≥ 2` (`(2 - r₀)² + 8(1 - cos(π/12)) < 0.285 < 1`), so placing `z` at radius `1` on the bisecting ray of `y₀, R_{π/6} y₀` (`z ∈ conv{c₀, y₀, R_{π/6} y₀} ⊆ diamHull(A)`) violates `IsUnitSaturated A` (`m = 11` is strictly sharp since `r₀ ≈ 1.775 < 2 cos(π/11) ≈ 1.919`).
   - Verified scope distinction (`I5.b`): `hullIsoCard A ≤ 22` bounds the ambient stabilizer of the **full point set `A`** (non-collinear for `n ≥ 3`), **not** `hullIsoCard (extremePts A)`.
2. **Factor-of-1 Verification & Zero-Trig Proof in `Track 27-1A` (`[V]`):**
   - Verified `card_unitTriangles_sdiff_le_six_mul_sdiff` via a 45-line zero-trigonometry `Bool`-sign injection using `PlateauCollapse.unitNeighbor_card_le_six` (`≤ 2` unit neighbors of `q` inside `N` ⇒ `≤ 12` ordered pairs ⇒ `≤ 6` triangles per vertex in `D \ B`).
   - Verified against `HullStabilizerAndCrystalQuotient.lean` that **exact factor-of-1** `(unitTriangles B \ U).card + 6 * ∑ sz_i < (unitTriangles K₀).card` forces `(imgT₀ ∩ U).Nonempty` and pins `iso D` to `12 * g` choices.
   - Verified `no_single_vertex_switch_of_five_le_unitDeg_of_h_lt_top` (`0 < t < 1` + 4-bucket `S¹` sector ⇒ `dist z q ^ 2 ≤ 1 + t² - t < 1`).
3. **Eliminating `O(t³)` & Pure-Strut Branches in `Track 27-1C` + Including Compact `Track 27-1D` (`[V]`):**
   - Strict `b₂ > 0` on moving struts (or exact co-motion `v p = v q ∧ a p = a q`) eliminates all `O(t³)` failure on the primal side; Hahn–Banach strict positivity produces `b₂ > 0` on every `v`-tight strut and `b₂ < 0` on every `v`-tight cable.
   - A 3-line scalar Virial identity (`0 = ∑_V ⟪p, ∑_V s(p,q)(p-q)⟫ = (1/2) ∑ s(p,q) ‖p-q‖²`) proves `no_nonzero_nonneg_pure_strut_subEquilibriumStress`, completely eliminating the degenerate `c ≡ 0` branch on `(V, S, C)`!
   - `Track 27-1D` (`EvenHarmonicCapAndBarbierSobolev.lean`) requires ~320 lines of pure algebra chaining `SupportFourierAndConstantWidthObstruction` with `CircularityAndWidthStability.barbier_perim_deficit_le_const` (`‖ĉ_P(2k)‖ ≤ (√3/2 - c_n) + √3/(π D)` verified to exact constant!).
4. **Live Read-Only Empirical Verification of Track 27-2 Mechanisms (`[V]`):**
   - **`27-2A` GN wall shattered:** Direct `pool(1e-6)` + `safe_chord_gn(rcond=1e-9, step_guard=1e-3)` + residual-first batch drop converged all 7 stalled Cycle 26 targets below `10^{-76}` (`506_freshwin`: `8.04e-83`, `beta_star = -0.25308`; `c25_winner_697`: `7.64e-77`, `beta_star = +1.97e-22` blocked saddle; `1483_uncon_c24win`: `1.48e-81`, `beta_star = -3.93e-8`; `c25_winner_1573`: `4.05e-82`, `beta_star = -0.02788`), while `697_c22win` properly failed at `confirm` (`failed_eplus_empty`), making it an ideal negative stationarity control!
   - **`27-2B` phase confounder exposed (`n = 1573` surged to `0.25765`):** Holding `_peel_18_exact_hull` + `bow_004` + `phi3 = π/6` fixed showed Cycle 26's `h050` crash (`0.17921`) was **100% due to `phi3 = π/12` chiral misalignment**; at `phi3 = π/6`, `n = 1573` rose monotonically `0.22942 (0.000) -> 0.25160 (0.025) -> 0.25765 (0.050)`! Therefore Arm 27B extends `beta3 * D/2` to `{0.000, 0.025, 0.050, 0.075, 0.100}` at `phi3 = π/6` alongside `{0.025, 0.050}` at `phi3 = π/12` and `ctrl_peel10_s2_bow004` (`96` primary `D2` runs + `24` paired `Gentle` runs on `6` cells × `4` sizes at `k_rep = 0` = `120` runs).
   - **`27-2C` pocket topology check:** `217_c0` (`3/3`) and `506_c22win` (`6/6`) raw SLTP pockets are path-connected continuous rattler cells (`min_along_segment = 1.000000`), focusing Arm 27C on non-self 1D $A_2$ chain glide (excluding `B(P_base[v_rat], 1.0)`, local frozen-hull LP with zero global `1/d_min` blowup) plus exact `Q = 10^{85}` `IsPocketSwitchFamily` + exact `g_cov_rel` (`27-1A`) + segment-barrier connectivity across all Arm 27A Stiemke-confirmed cores (`217` to `1573`).

---

## 4. Converged Cycle 27 Decision

1. **Track 27-1 (Lean 4 — 4 New Modules, 3 Defs + 17 Theorems, Zero Edits to 52 Frozen Modules):**
   - `Erdos103/RelativeCrystalQuotientAndPocketLocalization.lean`
   - `Erdos103/RotationalCrystallographicObstructions.lean`
   - `Erdos103/ConnellyPrestressAndBucklingEscape.lean`
   - `Erdos103/EvenHarmonicCapAndBarbierSobolev.lean`
   - Full blueprint sealed in `docs/specs/cycle27_lean_blueprint.md`.
2. **Track 27-2 (Empirical Audit — Pre-Registered & Holdout-Safe):**
   - `experiments/audit_c27_stiemke_buckling_deconfounded_pockets.py` covering Arms `27A`, `27B`, and `27C` under mutually exclusive exact-`Fraction` outward-interval gates (`Gate 27A`, `Gate 27B`, `Gate 27C`) and zero-I/O smoke suite (`ST-1..ST-7`).
   - Full spec sealed in `docs/specs/cycle27_stiemke_buckling_deconfounded_pockets_spec.md`.
3. **Next Step:** Submit both Cycle 27 Phase 1 specs to the Independent Verifier (`codex` `gpt-6.2-sol` `xhigh`) before writing any Lean or Python code.
