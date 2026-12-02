# Cycle 17 — Two-Stage Zero-Anchoring Abduction Debate & Decision Record

**Branch:** `research/cycle17` (branched from `research/cycle16` @ `c23655a`)  
**Date:** `2026-12-01`  
**Protocol Compliance:** Strict Two-Stage Zero-Anchoring Abduction (`AGENTS.md` §1) — Stage 1 sent strictly primary-source verified raw facts, exact Lean theorem statements, Opus-audited Cycle 15/16 measurements, and previously killed dead-ends ONLY, with zero Lead-proposed candidate directions or mechanism hints, to a fresh uncontaminated `Gemini 4 Carbon (High)` session.

---

## 1. Raw Facts Sent in Stage 1 (Zero Anchoring)

- Open Erdős #103 status (`[U1]`–`[U4]`, verified as of `2026-12-01 UTC`).
- Complete verified `sorry`-free Lean 4 theorem inventory across `Erdos103/` (`7,327 jobs`, 0 errors, 0 warnings, standard axioms only), including `SmallN`, `BatemanErdos`, `BezdekFodor8`, `Eleven`, `VoronoiPacking`, `UnifiedCaging`, `Tensegrity`, `PlateauCollapse`, `PlateauElimination`, `HullDefectScaling`, `LatticeSecondOrder`, `Twins48`, `Triplet61`, `DiskRelease`, `CurvedHex`.
- Opus-audited numerical datasets: Cycle 15 28-run SLTP pilot (`n = 127, 129, 217, 331`) and Cycle 16 sealed 54-run H5 adversarial scaling audit (`n = 331, 506, 697, 902, 1057`, verdict `decay_consistent_lower_bound_limited`, non-saturation gap at `n = 331`, `max_iter` never binding, stressed core rank deficits, finite-move rattlers, and `n = 902 a2_reul3_09` witness).
- Previously killed dead-ends (Cycles 10–16).

---

## 2. Partner-Originated Unanchored Stage 1 Findings (`Gemini 4 Carbon High`)

### Three Primary-Source & Empirical Catches
1. **Missing Deductive Upper Bound on `secondOrderDefect n`:** Direct codebase audit confirmed `Erdos103/` proves `0 ≤ secondOrderDefect n` and pure-lattice `O(|S|^{-1/6})`, but **no general upper bound on `secondOrderDefect n` yet**. Moreover, `VoronoiPacking.card_le_voronoi_packing` (`|A| ≤ (2/√3) polyArea P + (1/√3) polyPerim P + 1`, perimeter factor `1/√3` rather than Oler's sharp `1/2`) implies **`limsup secondOrderDefect n ≤ 1`** (not `√3/2`).
2. **Hidden Multi-Body Collective Rattler Clusters in 4/5 Cycle 16 Winners:** Even after removing all single-vertex `escape_lp` rattlers and verifying full bilateral rigidity rank (`rk = 2|S|`), unilateral cone-flex LPs uncovered coupled `2–6`-vertex collective shearing clusters (`506`: 6 pts, `697`: 2 pts, `902`: 2 pts, `1057`: 5 pts) with exact-`Fraction` finite-move clearance `ε = 10⁻⁴..10⁻³`.
3. **Oler Slack Decomposition & Wyckoff `n = 331` Witness:** On top winners (`n = 129..1057`), `94–95%` of `√3/2 - c_n` comes from internal Delaunay defect-triangle slack; initializing `run_sltp` at the $D_3$ Wyckoff barycenter `(1/2, √3/6)` produced an exact-`Fraction` witness `c_331 ≥ +0.34893` (beating both Cycle 15 and Cycle 16).

### Stage 1 Explicit Kills (`K1`–`K4`)
- **`K1` (Zero-triangulation `B(p, 1/√3) ∩ Q_{√3/4}` sharpening of `VoronoiPacking` to `1/2` perimeter):** KILLED — exact flat-boundary 4-neighbor counterexample has truncated cell area `0.850845 < √3/2 = 0.866025` (deficit `-0.01518`).
- **`K2` (Low-jitter `10⁻³`, fixed `O(1)` boundary collar, & `highs-ipm` SLTP repair):** KILLED — `10⁻³` jitter + `highs-ipm` collapses `c_331` to `0.2619` (`highs-ipm` analytic centers suppress symmetry-breaking buckling), and fixed `O(1)` collars drop `c_331` to `0.178–0.314`.
- **`K3` (Quasi-plateau perturbation `Δ_n ≤ C/√n` for `limsup h(n) = ⊤`):** KILLED — any `Δ_n > 0` means `Y \ {y}` is not an `n`-minimiser, giving zero caging constraint without an unknown global stability modulus.
- **`K4` (Local `Tensegrity2` proof of unconditional `minDiam n < minDiam(n+1)`):** KILLED — a hypothetical `≥ 2`-layer triangulated `A₂` annulus enclosing a single central rattler leaves an infinitesimally rigid (`ker_cone = {0}`) deletion `S` that is a strict local minimiser to all orders `t^k`.

### Five Partner-Originated Surviving Candidates (`H1`–`H5`)
- **`H1` (`Erdos103/Tensegrity2.lean`):** Collective quadratic-arc release (`h n = ⊤`), unconditional Connelly second-variation prestress stability (`∀ n ≥ 2`, zero `h n < ⊤`), and diametral-hull unit saturation (`∀ n ≥ 3`).
- **`H2` (`[U4]` Upper Bounds):** `H2.1` (`secondOrderDefect n ≤ 1 + C/minDiam n`, `limsup ≤ 1`) vs `H2.2` (sharp `√3/2` via lifted-paraboloid Delaunay or strict `< √3/2`).
- **`H3` (Skeptical Null):** `lim_{n → ∞} secondOrderDefect n = 0` via hard-core unilateral non-compressibility making isolated `5-7` edge-dislocation Voronoi slack diverge.
- **`H4` (Methodological/Jamming):** Multi-body unilateral cone-flex jamming census (`H4a`) and simplex-only T1/dislocation annealing (`H4b`).
- **`H5` (Constructive Non-Lattice Asymptotic Family):** Infinite unit-separated family with `configSecondOrderDefect S_k ≥ δ₀ > 0`, unlocking `LatticeSecondOrder.not_lattice_minimiser_of_secondOrderDefect_ge` unconditionally.

---

## 3. Stage 2 Cross-Challenge, Lead Counter-Discovery, & Adversarial Stress-Tests

### Lead-Originated Breakthrough Challenging `H3`: Closed-Form Armchair Pocket-Doubling (`H5-ClosedForm`)
While testing periodic hard-disk surface reconstruction on rational `(p, q)` faces of `A₂` and 1D line packing above irrational-cut `A₂ ∩ {y ≤ 0}`, the Lead Researcher discovered a **100% closed-form, zero-optimizer, zero-greedy, zero-dislocation construction** inside `B(0, R)`:
- Rotate `A₂` so armchair columns sit vertically at `x_k(s_x) = (√3/2) k + s_x`, `y_{k,j}(s_y) = j + (1/2)(k mod 2) + s_y` (`(s_x, s_y) ∈ Q_arm = [0, √3/2) × [0, 1)`).
- On a single tiny top circular cap `|x| ≤ X_max = R / 200` (`f(x) = √(R² - x²)`), carve out points with `y > f(x_k) - H` (`H = 505/1000`), let `t_k = (f(x_k) - H) - y_k ∈ [0, 1)`, and for every column `|x_k| ≤ X_max - 1`:
  - If `t_k ∈ [938/1000, 1)` and `k % 4 ∈ {0, 1}`: place **2** points `(x_k ± 501/1000, f(x_k ± 501/1000))` on `∂B(0, R)`;
  - Else if `t_k ∈ [509/1000, 1)`: place **1** point `(x_k, f(x_k))` on `∂B(0, R)`;
  - Else place **0** points.
- **Expected 2D Fubini gain:** `+0.017` net points per active column (`((1 - 0.509) + ½(1 - 0.938)) - 0.505 = +0.017 > 0`), proving:
  1. **`∃ δ₀ > 0, ∀ᶠ n, δ₀ ≤ secondOrderDefect n`** (specifically `δ₀ = 1/100000`, killing `H3` deductively and solving the lower-bound half of `[U4]`!).
  2. **Unconditional all-large-`n` lattice-minimiser exclusion** via Cycle 16's `LatticeSecondOrder.not_lattice_minimiser_of_secondOrderDefect_ge`: for **all** sufficiently large `n`, NO `n`-point diameter minimiser is congruent to a subset of ANY unit-separated planar lattice `Λ` — with **zero `h n < ⊤` hypothesis**!

### Carbon High Stage 2 Adversarial Audit & Critical Catches
Carbon High stress-tested every inequality and edge case of `H5-ClosedForm`, `H1`, `H2.1`, and `H4a`:
1. **`H5-ClosedForm` verified 100% sound (`min_d = 1.002000000` across all adversarial shifts)**, catching two vital implementation guards:
   - *Catch #1 (Uncarved boundary transition):* For `|x_k| ≤ X_max - 1` and `|x_j| > X_max`, `x_j - (x_k + 0.501)` cannot be bounded by `X_max` directly (`0.499 < 1`); instead `(√3/2)|j - k| > 1 > √3/2` forces integer `|j - k| ≥ 2`, giving `|x_j - (x_k ± 0.501)| ≥ √3 - 0.501 > 1.231 > 1`. Use `Int.emod` everywhere.
   - *Catch #2 (`R₀ = 25,000` threshold):* Because up to 4 edge columns (`X_max - 1 < |x_k| ≤ X_max`) lose `≤ 2.02` integrated points, expected gain is negative at `R = 1,000` (`-1.02`) and crosses zero at `R ≈ 11,138`; taking **`R ≥ 25,000`** yields `∫_{Q_arm} Δ|S| ≥ (17/100000) R - 1.8934 ≥ (8/100000) R`, cleanly proving `∀ᶠ n, (1 / 100000 : ℝ) ≤ secondOrderDefect n`.
   - *Three Lean 4 shortcuts:* Pure-translation `Q_arm` tiling (zero `addHaar_image_linearMap`), calculus-free Lipschitz `|f(a) - f(b)| ≤ (1/199)|a - b|`, and two-interval `[0, 1)` slice integration (zero periodic measure theory).
2. **`H1` (`Tensegrity2.lean`):** Confirmed sound at `D = 1` (`n = 2, 3`) and `E_c^0(v) = ∅` via homogenized Gordan `(a, τ)` + max-norm-squared exclusion of `c ≡ 0, s ≠ 0`, plus a 35-line zero-calculus `exists_injOn_quartic`.
3. **`H2.1` (`secondOrderDefect` upper bound):** Confirmed `secondOrderDefect 1 = √(2√3/π) = 1.050075 < 11/10`, `∀ n ≥ 3, secondOrderDefect n ≤ 1 + 1/(16 * minDiam n)`, and `∀ ε > 0, ∀ᶠ n, secondOrderDefect n < 1 + ε` using public `VoronoiPacking.card_le_voronoi_packing` alone (zero edits to frozen `VoronoiPacking.lean`).

---

## 4. Converged Cycle 17 Portfolio & Decision

1. **Mandatory Gate — Phase 1 Opus `xhigh` Independent Audit (6-Item Checklist):** Audit `H5-ClosedForm` geometry/constants/Fubini, `R₀ = 25,000` → `1/100000` conversion, primary-source literature novelty, `H1` soundness, `H2.1` constants, and `H4a` pre-registration spec BEFORE Lean coding or census execution.
2. **Track 1 (Flagship Lean) — `Erdos103/SecondOrderBounds.lean` (`~750 lines`, `0 sorry`):**
   - `exists_armchair_pack_gt_thue`, **`eventually_secondOrderDefect_ge`** (`1/100000 ≤ secondOrderDefect n`), **`eventually_not_isLatticeSubset_of_isMinimiser`** (unconditional all-large-`n` exclusion of all planar lattices, zero `h n < ⊤`), and `H2.1` upper bounds (`secondOrderDefect_le_eleven_tenths`, `secondOrderDefect_le_one_add_inv`, `eventually_secondOrderDefect_lt_one_add`).
3. **Track 2 (Co-Primary Lean) — `Erdos103/Tensegrity2.lean` (`~500 lines`, `0 sorry`):**
   - `collective_quadratic_release_h_eq_top`, `exists_second_order_blocking_stress_of_isMinimiser` (unconditional Connelly prestress stability), and `isUnitSaturated_of_isMinimiser_of_h_lt_top`.
4. **Track 3 (Pre-Registered Empirical Audit) — `H4a` Multi-Body Unilateral & Second-Order Jamming Census (`docs/specs/cycle17_h4a_jamming_spec.md` + `experiments/audit_c17_multibody_jamming.py`):**
   - Sealed before execution; audits archived packings (`Tier A`: all KKT-certified Cycle 15/16 SLTP runs across `n = 127..1057`; `Tier B`: archived exploratory records `n = 9..62` & `125..134`) across the 3-stage rigidity hierarchy with exact-`Fraction` finite-move verification of all detected multi-body clusters.
5. **Deferred cleanly to Cycle 18:** `H2.2` (lifted-paraboloid sharp `√3/2` Oler) and `H4b` (fresh `n > 1057` T1/dislocation simplex SLTP).
