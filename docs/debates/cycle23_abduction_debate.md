# Erdős Problem #103 — Cycle 23 Two-Stage Abduction Debate & Converged Blueprint

- **Branch / Base Commit:** `research/cycle23` @ `d444082` (`as_of: 2026-12-02 UTC`)
- **Protocol:** Strict Two-Stage Zero-Anchoring Abduction (fresh uncontaminated Debate Partner session; Stage 1 strictly raw-facts-only, followed by Stage 2 adversarial cross-challenge and live read-only verification against all 40 `Erdos103/` modules and Cycles 1–22 empirical/verification archives).
- **Holdout Hygiene (`assay I5.c`, `I9.d`):** Zero access to `experiments/results/cycle19_witnesses_and_coords.json.gz`; `confirm_peeks = 1` preserved.

---

## 1. Raw Facts Supplied in Stage 1 (Zero Hypotheses / Zero Direction Seeding)

Stage 1 supplied strictly verified primary-source facts at `d444082`:
- 40 compiled `sorry`-free Lean 4 (`v4.36.0` + Mathlib) modules in `Erdos103/` (`lake build Erdos103 Solution` 7579 jobs, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]`), including Cycle 22's 3 new modules (23 theorems, Opus Phase 2A `PASS`): `K3DomainsAndCrystallinity.lean`, `UnitGraphConnectivityAndRotation.lean`, and `InfinitesimalRigidityAndSharpMaxwell.lean`.
- Verified Cycle 22 Track 2 empirical & certificate record (`1bd0590`, Opus Phase 2B `PASS WITH CAVEATS`, 26/26 exact `Q = 2^40` all-pairs certificates matched to `< 1e-25`): Arm A `KILL_H_C22_7_NoImprovementFound [E]` (Caveat C1), Arm B1 `INCONCLUSIVE_D6_RattlerOrTie [E]` (`D_6` peaks `1483, 1261` carried `24`/`42` rattlers; Caveats C2, C5), Arm B2 `INCONCLUSIVE_IntermediateBand [E]` (35-iter budget limit on `1573`, Caveat C3), and two new exact `[V]` lower-bound records from calibration controls (`c_506 >= 0.316918432796628761...`, `+0.068448`, 21 rattlers; `c_697 >= 0.302871454675194008...`, `+0.013197`, 13 rattlers, strictly refuting global optimality of Cycle 20/21's `697 c2`, Caveat C4), with zero 0-rattler optima observed across all 120 runs (`min rattlers = 8`).
- Verified open problem status and previously proved dead-ends.

---

## 2. Stage 1 Independent Unanchored Divergence (Debate Partner Output)

### 2.1 Seven Competing Mechanistic Hypotheses (`H1`–`H7`)
1. **`H1` (Porous-Arch Rattler-Hosting Dominance — Eventual `h(n) = ⊤`):** Post-crossover quasi-circular fractured packings build a rigid stress-bearing arch `S_1` leaving `r = Θ(√n)` irregular cavities; placing free rattlers inside them costs zero diameter while supplying most of `c_n`! Exact arithmetic on persisted baselines: deleting the `9` rattlers of `217 c0` drops bare core defect to `c_208(S_1) = 0.04503` (**87.8%** of `0.3692` from rattlers!); deleting the `13` rattlers of `697 c2` drops bare core defect to `c_684(S_1) = 0.02994` (**89.7%** of `0.2897` from rattlers!).
2. **`H2` (Discrete Polytype / Isometric Sub-Patch Degeneracy):** True global minimisers achieve `h(n) → ∞` via combinatorially independent diameter-preserving sub-patch switches (`Twins48`, `CurvedHex` pattern), though vulnerable to elastic stress coupling splitting algebraic roots in `C_1` cores.
3. **`H3` (Arithmetic Shell-Quantization Oscillation — `limsup h(n) = ⊤` vs `liminf h(n) < ∞`):** Magic commensurable peaks `n*` could remain 0-rattler rigid (`h(n*) = 1`), while `n* + 1` cliffs trap rattlers (`h(n* + 1) = ⊤`).
4. **`H4` (Null / Skeptical Generic-Uniqueness Counterexample — `h(n) = 1` Generically):** True global minimisers are 0-rattler `C_1` jammed tensegrities (unique up to full `E(2)` including reflections); all observed rattlers are suboptimal porous-basin traps (exemplified by `697 c2` losing by `-0.0132`).
5. **`H5` (Layer-1 Algorithmic Artifact — Unconverged 35–60 Iter SLTP & Seed Asymmetry):** Directly reflects Opus Caveats `C1–C4`; governs `n = 506`, `n = 697` armchair winner, `n = 1573`, and Arm B1 peak asymmetry.
6. **`H6` (Layer-2 Topological-Freezing Artifact):** Even 100-digit KKT polish preserves initial seed Delaunay topology and traps interior dislocation vacancies (e.g. `12` strict interior rattlers in `697 c2`).
7. **`H7` (Numerical Contact-Threshold / Near-Degenerate Escape Artifact):** Finite-tolerance Stage-1 LP peeling conflates open pockets (`> 1e-4`), near-threshold `π + O(1e-9)` contacts (`n = 1429` vertex `1223`, Caveat C5), and `4.4e-8` micro-gaps.

### 2.2 Six Newly Exposed Structural Traps (`T1`–`T6`)
- **`T1` (Crossing-Cable Bowtie Counterexample to Unit-Graph 2-Connectivity):** Under `h n < ⊤`, a cut-vertex `c` of `UnitAdj A` CAN survive in a strictly first-order rigid prestress-stable tensegrity **iff** `≥ 2` cross diametral cables exert strictly opposite `det2` torques around `c` (explicit counterexample: `c = (0,0)`, `p_1=(-1,3), p_2=(1,3)`, `q_1=(1,-1), q_2=(-1,-1)` with `det2 = +2` and `-2`).
- **`T2` (Boundary-Pinned Sheared Rhombic Grid Counterexample to `|A_{≥5}| = Ω(n)`):** An `m × m` rhombic grid with `v_2 = (1/2 - ε, √(1 - (1/2-ε)²))`, `ε = n^{-2}`, has `A_5 = A_6 = ∅` and `|T_1(A)| = 0`, yet satisfies Oler covolume `√3/2 + O(n^{-1})`, `pinned_interior_maxwell_bound`, and `2n - O(√n)` unit struts!
- **`T3` (Combinatorial-vs-Metric Decoupling Under `10^{-8}` Micro-Slips):** Translational micro-slips delete `Θ(n)` exact `d = 1` contacts at `O(10^{-8} n)` area cost, requiring metric `(1 + η)`-near-contact stability rather than exact `d = 1` counts.
- **`T4` (Local Rigidity ≠ Global Proximity):** `697 c2`'s exact positive-stress rigid core (`E+ = ∅`) was beaten by `+0.0132` by an armchair-seeded basin.
- **`T5` (`E(2)` Reflection Quotient & Generic Root Splitting):** Full `E(2)` identifies chiral enantiomers, so `|G| = 1` symmetry breaking does not by itself yield `h(n) ≥ 2`.
- **`T6` (Kernel `decide` Complexity on `Q = 2^{40}` & Onion Vernier Barrier `π√3 ≠ 6`):** Proving `limsup c_n < √3/2` requires discrete annular geometric rigidity infrastructure; Track 1C builds its required local metric hexagon-stability foundation first.

---

## 3. Stage 2 Adversarial Cross-Challenge & Resolutions

1. **Cross-Challenge 1 (Track 1A — `CutVerticesAndBridges.lean`):**
   - **Lead catch:** On a unit bridge `{c_1, c_2}` (`A = A_1 ⊔ A_2`), rotating `A_1` around an exterior ray point `c = c_2 + λ(c_2 - c_1)` (`λ > 0`) fails strict opposite `det2` torques if a cross cable is collinear with `c_1 c_2` (`det2 = 0` but `inner (p - c) (q - c) > 0` because `c ∉ A`!).
   - **Stage 2 resolution + Partner edge-case catch:** Split into (a) weak exterior-ray obstruction `0 < det2 ∨ (det2 = 0 ∧ 0 < inner)` requiring `0 < lam ∨ 2 ≤ A_2.card` (Partner caught that `λ = 0 ∧ |A_2| = 1` fails `hq_0_ex` at `n = 2`!), (b) strict opposite `det2` torques at bridge endpoint `c_2 ∈ A` (`2 ≤ A_2.card`) + universal `2 ≤ |crossDiamEdges|` for all `3 ≤ n`, and (c) Lead's new degree-1 leaf corollary `two_le_diamPartners_opposite_sides_of_degOne_of_h_lt_top` (`3 ≤ n`, `h n < ⊤`). Confirmed cut-vertex theorem works for all `n : ℕ` (non-vacuous via contrapositive release at `n = 8`).
2. **Cross-Challenge 2 (Track 1B — `InteriorSparsityAndDegreeLaws.lean`):**
   - **Lead catch & sharpening:** Corrected off-by-1 on `I_{≤4}` internal edges (`2|S| - 1 - |S ∩ I_3|`, not `2|S| - 2`), and derived the strictly sharper global interior degree-3 defect law directly from Cycle 22 Track 1C: `|I_3| + 2 ≤ (∑_{v ∈ ext} d_1(v)) + |A_5| + 2|A_6| ≤ 3|ext| + |A_5| + 2|A_6|` (factors `5×` and `3×` sharper on `|A_5|, |A_6|`, holding for all `3 ≤ n` even when `I_{≤4} = ∅`!).
   - **Stage 2 additions:** Added peelable-leaf lemma `exists_le_one_internal_deg_of_subset_interiorDegThree`, full cycle-freeness `no_injective_unitCycle_in_interiorDegThree` (`m ≥ 3`), and `no_unitTriangle_subset_interiorDegThree`.
3. **Cross-Challenge 3 (Track 1C — `ApproximateHexagonStability.lean`):**
   - **Lead proposal & Partner asymmetric-radius catch:** Adopted unified `BezdekFodor8.angle2` + `Tuple.sort` radial order (matching `BatemanErdos.lean`) + cubic polynomial `8x³ + 4x² - 4x - 1` at `79/128 < cos(2π/7)` (`0 ≤ η ≤ 1/7`). Partner caught the asymmetric-radius concavity inequality `P(r_1, r_2) = (2M² - 1)r_1 r_2 - M²(r_1² + r_2² - 1) ≥ 0` proving `cos Δ ≤ 1 - 1/(2(1+η)²) ≤ 1/2 + η` cleanly, and derived exact integer constants valid on all `0 ≤ η ≤ 1/10`: `Δ_j ≥ π/3 - 2η`, orbit error `≤ 12η`, consecutive chord `≤ 1 + 13η`, `diam(A_{6,η}) ≤ D - √3 + 10η`, and exact `- 1` preserved in `card_sdiff_nearDegSix_ge_of_isMinimiser` with defect slope `10π / √3 · η`.
4. **Cross-Challenge 4 (Track 2 — `cycle23_converged_kkt_arch_spec.md` & `n = 11` Deferral):**
   - Converged on 39 deterministic runs across Arms `2A` (full KKT + 100-digit Gauss-Newton + `Q = 10^85` Weyl/Farkas & clearance on `506, 697`), `2B` (matched fresh seeds + `cage_collapse_clamp` anti-rattler steelman on `{217, 506, 697}`), and `2C` (matched `radial_compress` resolution of `B1` peaks `1261, 1483` / cliff `1165` + converged `B2` cliffs `1395, 1573`), ~8–10 min on 8 workers using `cKDTree` inside SLTP + exact Gordan angular-gap Stage-1 peeling (50-digit tiebreak eliminating Caveat C5) + exact all-pairs `Q = 2^40` 3-limb oracle. Confirmed `n = 11` stays deferred to Cycle 24+.

---

## 4. Converged Cycle 23 Blueprint Summary

| Track | Deliverable | Key Public Theorems / Pre-Registered Gates |
| :--- | :--- | :--- |
| **1A** | `Erdos103/CutVerticesAndBridges.lean` | `crossDiamEdges`, `h_eq_top_of_unitCut_without_pos_diamTorque`, `exists_opposite_diamTorques_of_unitCut_of_h_lt_top`, `nonempty_inter_extremePts_of_unitCut_of_h_lt_top`, `ray_torque_obstruction_of_unitBridge_of_h_lt_top`, `exists_opposite_diamTorques_of_unitBridge_of_h_lt_top`, `two_le_cross_diamEdges_of_unitBridge_of_h_lt_top`, `two_le_diamPartners_opposite_sides_of_degOne_of_h_lt_top` |
| **1B** | `Erdos103/InteriorSparsityAndDegreeLaws.lean` | `interiorDegThree`, `interiorDegLeFour`, `sparsity_and_boundary_of_subset_interiorDegLeFour`, `forest_sparsity_of_subset_interiorDegThree`, `exists_le_one_internal_deg_of_subset_interiorDegThree`, `no_injective_unitCycle_in_interiorDegThree`, `no_unitTriangle_subset_interiorDegThree`, `card_interiorDegThree_add_two_le_sum_ext_add_highDeg_of_h_lt_top`, `card_interiorDegThree_add_two_le_three_mul_ext_add_highDeg_of_h_lt_top` |
| **1C** | `Erdos103/ApproximateHexagonStability.lean` | `nearNeighbors`, `nearDegSix`, `card_nearNeighbors_le_six` (`η ≤ 1/7`), `nearNeighbors_degSix_approx_rot60_orbit` (`η ≤ 1/10`, `12η` / `1+13η`), `dist_nearDegSix_le_sub_sqrt_three_add` (`10η`), `card_nearDegSix_le_of_isMinimiser`, `card_sdiff_nearDegSix_ge_of_isMinimiser` |
| **2** | `docs/specs/cycle23_converged_kkt_arch_spec.md` + `experiments/audit_c23_converged_kkt_arch.py` | 39 deterministic runs across Arms 2A (`506, 697` 100-digit KKT/Weyl/Farkas), 2B (`217, 506, 697` seed topology + `cage_collapse_clamp`), 2C (matched-seed `B1`/`B2` Caveats `C2–C3` closure); zero `cycle19` / `N_confirm` touch (`confirm_peeks = 1`) |

---

## 5. Honest Attribution Separation (`AGENTS.md`)

- **Stage 1 Partner-Originated:** `H1`–`H7` (including the porous-arch `87.8%`/`89.7%` bare-core defect decomposition), Traps `T1`–`T6` (including bowtie 2-connectivity counterexample and sheared rhombic grid counterexample), and core Tracks `1A`, `1B`, `1C`, `2` architecture.
- **Stage 2 Lead Cross-Challenges:** Bridge exterior-ray collinear-cable bug catch (`λ > 0`) + degree-1 leaf opposite-side diametral partners corollary, `I_{≤4}` off-by-1 fix (`2|S| - 1`) + `5×/3×`-sharper global degree-3 law from Cycle 22 Track 1C, cubic `8x³+4x²-4x-1` route for `cos(2π/7) > 79/128`, Track 2 runtime realism + `cage_collapse_clamp` anti-rattler steelman + matched `radial_compress` Arm 2C fix.
- **Stage 2 Partner Audit & Refinements:** `0 < lam ∨ 2 ≤ A_2.card` non-degeneracy fix on bridge ray, exact asymmetric-radius concavity proof of `cos Δ ≤ 1 - 1/(2(1+η)²) ≤ 1/2 + η` with clean constants `(12, 13, 10)` on `0 ≤ η ≤ 1/10`, `cKDTree` SLTP runtime budget, exact Gordan angular-gap Stage-1 peeling with 50-digit tiebreak (`Caveat C5` closure), and exhaustive 3-arm pre-registered gates.
