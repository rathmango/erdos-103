# Erdős Problem #103 — Cycle 23 Summary

- **Branch / Base → Archive:** `research/cycle23` (`d444082` → sealed `1996de1` → Cycle 23 archive)
- **Date:** `2026-12-02 UTC`
- **Holdout Hygiene (`assay I5.c`, `I9.d`):** `confirm_peeks = 1` preserved; `experiments/results/cycle19_witnesses_and_coords.json.gz` never opened or stat-probed; zero `N_confirm` integers touched.
- **Independent Verification Verdicts (Opus `xhigh`):**
  - **Phase 1 Pre-Implementation & Pre-Seal Audit (`docs/verifications/cycle23_phase1_opus_audit.md` + `docs/verifications/cycle23_phase1_opus_spec_v2_reaudit.md`):** Lean Tracks 1A–1C **`READY WITH PINS`** (0 blockers, 5 pins `A-P1`–`A-P5`); Track 2 Spec v2 **`READY TO SEAL`** (all 3 blockers `B-B1`–`B-B3`, 9 pins `B-P1`–`B-P9`, 6 nits `B-N1`–`B-N6`, plus co-seal pins `R1`–`R3` and `N-a`–`N-e` adopted verbatim).
  - **Phase 2A Independent Lean 4 Audit (`docs/verifications/cycle23_phase2a_lean_opus_audit.md`):** **`PASS`** (7585 jobs, 0 warnings, 0 forbidden tokens, 161/161 module constants strictly `[propext, Classical.choice, Quot.sound]`, 24/24 exact blueprint signatures, 0 edits to the 40 frozen pre-Cycle-23 Lean modules).
  - **Phase 2B Independent Track 2 Audit (`docs/verifications/cycle23_phase2b_track2_opus_audit.md`):** **`PASS WITH CAVEATS`** (19/19 exact `Q = 2^40` certificates verified to `|Δc| ≤ 3.4e-31`, 3/3 new exact `[V]` lower-bound records, bit-exact C22 `seed_idx = 1` reproduction, 57/57 exact Stage-1 matches, 15/15 exact `Fraction` continuous-segment `rho_indiv` full-interval certificates, 4/4 exact gate recomputations; 8 verified caveats documented for Cycle 24 Stage 1).

---

## 1. Deductive Lean 4 Formalization (Tracks 1A–1C — 43 `sorry`-Free Modules Total)

Wired into `Erdos103.lean` via strictly `+3` `public import` lines (0 edits to all 40 frozen modules, Paper 1/2 files, or release branches):

1. **Track 1A — `Erdos103/CutVerticesAndBridges.lean` (507 lines, `crossDiamEdges` + 7 public theorems):**
   - `h_eq_top_of_unitCut_without_pos_diamTorque`: Contrapositive Cayley `SO(2)` rotation release at any unit cut-vertex `c` without strictly positive cross-diametral torque (`∀ n : ℕ`, zero `h n < ⊤` hypothesis).
   - `exists_opposite_diamTorques_of_unitCut_of_h_lt_top`: Every unit cut-vertex under `h n < ⊤` carries cross diametral cables of strictly opposite `det2` torques and hence `2 ≤ (crossDiamEdges A S R).card`.
   - `nonempty_inter_extremePts_of_unitCut_of_h_lt_top`: Zero interior peninsulas under `h n < ⊤`.
   - `ray_torque_obstruction_of_unitBridge_of_h_lt_top`: Exterior-ray torque/collinear-cable obstruction across any unit bridge `{c₁, c₂}` around `c = c₂ + lam • (c₂ - c₁)` (`0 ≤ lam`, `0 < lam ∨ 2 ≤ A₂.card`).
   - `exists_opposite_diamTorques_of_unitBridge_of_h_lt_top` & `two_le_cross_diamEdges_of_unitBridge_of_h_lt_top`: Strict opposite `det2` torques at hinge `c₂` (`2 ≤ A₂.card`) and universal `2 ≤ |crossDiamEdges|` across every unit bridge (`3 ≤ n`, `h n < ⊤`).
   - `two_le_diamPartners_opposite_sides_of_degOne_of_h_lt_top`: Every degree-1 unit leaf `p` (`3 ≤ n`, `h n < ⊤`) lies in `extremePts A` with `≥ 2` diametral partners strictly on opposite sides of `p - q`.
2. **Track 1B — `Erdos103/InteriorSparsityAndDegreeLaws.lean` (537 lines, `interiorDegThree`, `interiorDegLeFour` + 7 public theorems):**
   - `sparsity_and_boundary_of_subset_interiorDegLeFour`: For `4 ≤ n`, `h n < ⊤`, and nonempty `S ⊆ I_{≤4}`, `|E(S, S)| + |S ∩ I₃| + 1 ≤ 2 |S|` and `|S ∩ I₃| + 2 ≤ |E(A, S) \ E(S, S)|`.
   - `forest_sparsity_of_subset_interiorDegThree`, `exists_le_one_internal_deg_of_subset_interiorDegThree`, `no_injective_unitCycle_in_interiorDegThree`, `no_unitTriangle_subset_interiorDegThree`: `I₃` induces a strictly acyclic unit-distance forest (`|E(S,S)| ≤ |S| - 1`, `≥ |S| + 2` exit struts, peelable leaf with `deg_S ≤ 1` and `deg_{A \ S} ≥ 2`, zero injective cycles of any length `m ≥ 3`, zero unit triangles).
   - `card_interiorDegThree_add_two_le_sum_ext_add_highDeg_of_h_lt_top` & `card_interiorDegThree_add_two_le_three_mul_ext_add_highDeg_of_h_lt_top`: For all `3 ≤ n` and `h n < ⊤`, `|I₃| + 2 ≤ (∑_{v ∈ ext(A)} d₁(v)) + |A₅| + 2 |A₆| ≤ 3 |ext(A)| + |A₅| + 2 |A₆|`.
3. **Track 1C — `Erdos103/ApproximateHexagonStability.lean` (958 lines, `nearNeighbors`, `nearDegSix` + 5 public theorems):**
   - `card_nearNeighbors_le_six`: Universal `(1 + η)`-kissing number `≤ 6` for `0 ≤ η ≤ 1 / 7` via asymmetric-radius concavity `cos Δ ≤ 1 - 1 / (2(1 + η)²)` and the zero-calculus heptagonal cubic `8x³ + 4x² - 4x - 1` (`g(79/128) = -16849/262144 < 0`).
   - `nearNeighbors_degSix_approx_rot60_orbit`: Quantitative `O(η)` stability (`0 ≤ η ≤ 1 / 10`): `‖(v j - p) - (rot60Vec^[j]) (v 0 - p)‖ ≤ 12 η` and `1 ≤ dist (v j) (v ((j + 1) % 6)) ≤ 1 + 13 η`.
   - `dist_nearDegSix_le_sub_sqrt_three_add`: Micro-gap-immune diameter shrinking `diam(A_{6,η}) ≤ D - √3 + 10 η` (including `p₁ = p₂`).
   - `card_nearDegSix_le_of_isMinimiser` & `card_sdiff_nearDegSix_ge_of_isMinimiser`: Unconditional (`∀ n ≥ 3`, `0 ≤ η ≤ 1/10`) lower bound `((π/2) + (π/√3) * secondOrderDefect n - (10π/√3) * η) * minDiam n - 1 ≤ |A \ A_{6,η}|`, preserving the exact `- 1` constant and reducing to Cycle 21's `card_degSix_le_of_isMinimiser` at `η = 0`.

---

## 2. Sealed Empirical Investigation (Track 2 — `cycle23-converged-kkt-arch-v2`)

Executed `39` deterministic single-threaded runs (`200.6 s` wall-clock on 8 workers) after pre-execution co-seal commit `2424ba5` (`results @ 1996de1`), with `19/19` persisted `Q = 2^40` certificates independently re-verified to `|Δc| ≤ 3.4e-31`.

### 2.1 Three New Exact `[V]` Lower-Bound Records (Independently Audited)

| `n` | Winning Certificate | Verified Exact Lower Bound `c_n ≥` `[V]` | Prior Best (C22) | Improvement |
| ---: | :--- | :--- | :--- | :--- |
| **`506`** | `arm2b_n506_fresh_winner_q40` (`s2_radial_bow`) | **`0.3191379916362999569164`** | `0.316918432796628762` | **`+0.0022196`** |
| **`1261`** | `2C-B1-uncon_n1261_winner_q40` (`uncon_0995_1e-5`) | **`0.2811934461037138946782`** | `0.280860757377866300` (C22 `$D_6$`) | **`+0.0003327`** |
| **`1395`** | `2C-B2_n1395_winner_q40` (`s1_rad_0995`) | **`0.2551090623485550826105`** | `0.253164952856682030` | **`+0.0019441`** |

### 2.2 Pre-Registered Gate Verdicts & Key Audited Findings

| Gate | Verdict (Independently Recomputed) | Key Verified Measurements |
| :--- | :--- | :--- |
| **Gate 2A** (`H1` vs `H5`) | **`INCONCLUSIVE_Arm2A_MixedOrFlex [E]`** | Bit-exact C22 `506 seed_idx=1` repro (`c = 0.315362564253094753117083493542`, 10 C22 rattlers); ALL other `H1` conjuncts passed on both `506` and `697` (`r_conv_tol`, `n_rat_strict = 21 / 13`, exact `Fraction` continuous-segment pockets `max rho_indiv = 0.228455 / 0.053183 [V]`, `c_bare_core = -0.1784 / -0.0172`, bilateral `svd_full_rank = True` with `svd_gap > 3e12`); failed **only** `E+(S_1) = ∅` via 2 robust zero-stress struts incident to a single exact-`π` straight-chain vertex (`v = 254` at `506`, `v = 583` at `697`). |
| **Gate 2B** (`H1` vs `H4`/`H6`) | **`INCONCLUSIVE_Arm2B_ClampIneffective [E]`** | Zero `zero_rattler_robust` runs across all `14` Arm 2B runs (`min n_rat_strict = 6, 10, 15` across `217, 506, 697`); `cage_collapse_clamp` Phase 1 de-jammed inputs (`clamp_effective = False` on 5/5 runs). |
| **Gate 2C-B1** (`Caveat C2`) | **`FALSIFY_D6_Advantage_SeedArtifact [E]`** | Under matched C23 `r0 = 0.06` radial-bowing seeds, unconstrained beat `$D_6$` at `1261` (`0.281193` vs `0.267614`, ALSO beating C22 `$D_6$` `0.280861`!), `1483` (`0.304967` vs `0.297308`), and cliff `1165` (`0.256203` vs `-0.158734`). **Caveat:** C22's `$D_6$` (`r0 = 0.08`) record `0.315810` at `1483` still stands overall. |
| **Gate 2C-B2** (`Caveat C3`) | **`PERSISTENT_DEEP_CLIFF_BELOW_023 [E]`** | Both `1395` (`0.255109`, `81` cables) and `1573` (`0.187478`, `84` cables) reached `r_conv_tol`; `min_c_b2 = 0.187478 < 0.23` (C22 best at `1573` was `0.202144`, also `< 0.23`). |

### 2.3 Audited Diagnostic Discoveries Carried into Cycle 24 Stage 1

1. **True Multi-Basin LP-Stationary Landscape (`Opus Caveat 1`):** Independent trust-region LP probes (`r = 1e-2..1e-5`) on 8 persisted winners confirmed all are genuine LP-level approximate KKT stationary points (best decrease `1–4e-9`, `Δc ≤ 7e-12`). Differences between C22 (`r0 = 0.08`) and C23 (`r0 = 0.06`) are true basin path dependence, not premature stops.
2. **Straight-Chain Exact-`π` Peeling Hypersensitivity (`Opus Caveat 2`):** Single-vertex closed-half-plane peeling (`n_rat_upper = n` on 22/39 runs) and even strict peeling at `1261` (vertex `810`, stressed straight chain `2.3e-5 rad` from antipodal carrying LP multiplier `0.0433` inside a `1,172`-vertex KKT stress network!) unravel genuinely prestress-bearing chains. Stress-support rattler diagnostics (complement of maximal Stiemke/LP self-stress support) are needed in Cycle 24+.
3. **Wedged-Rattler GN Placement Artifact (`Opus Caveat 5`):** Core 100-digit Gauss-Newton converged to `1.4e-70` – `4.2e-70` in 5 steps on all 3 Arm 2A runs; `hp_converged = False` occurred solely because wedged rattlers (`rho_min ~ 5e-13`) tripped inactive-pair checks after the `~1e-8` core shift.
