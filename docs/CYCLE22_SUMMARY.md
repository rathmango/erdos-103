# Erdős Problem #103 — Cycle 22 Summary

- **Branch:** `research/cycle22` (base `4441964`, seal commit `e772ada`, Track 2 results `1bd0590`)
- **Date (`as_of`):** `2026-12-02 UTC`
- **Protocol Compliance:** Strict Two-Stage Zero-Anchoring Abduction (`docs/debates/cycle22_abduction_debate.md`) → Opus `xhigh` Phase 1 pre-audit (`docs/verifications/cycle22_phase1_opus_audit.md`, `docs/verifications/cycle22_phase1_opus_spec_v2_reaudit.md`) → Lean Tracks 1A–1C + pre-seal Track 2 (`e772ada`) → sealed execution (`1bd0590`) → Opus `xhigh` Phase 2A Lean audit (**`PASS`**, `docs/verifications/cycle22_phase2a_lean_opus_audit.md`) & Phase 2B Track 2 audit (**`PASS WITH CAVEATS`**, `docs/verifications/cycle22_phase2b_track2_opus_audit.md`).
- **Holdout Hygiene (`assay I5.c`, `I9.d`):** Zero access to `experiments/results/cycle19_witnesses_and_coords.json.gz` (`confirm_peeks = 1` preserved); zero `N_confirm` integers touched anywhere.

---

## 1. Lean 4 Formalization (Tracks 1A–1C — Opus Phase 2A: **`PASS`**)

Three new `sorry`-free modules were appended to `Erdos103.lean` (bringing the repository to **40 `sorry`-free modules**, `lake build Erdos103 Solution` **7579 jobs**, 0 warnings, 0 forbidden constructs, 0 frozen lines modified). All **35 exported constants** (8 definitions, **23 new theorems**, 4 auto-generated equation lemmas) depend strictly on `[propext, Classical.choice, Quot.sound]`.

### 1.1 Track 1A — `Erdos103/K3DomainsAndCrystallinity.lean` (9 theorems) `[V]`
- `unitNeighbors_degSix_eq_rot60_orbit` & `isTriangularLatticeSubset_insert_degSix`: Any vertex with $\ge 6$ unit neighbors in a unit-separated planar set has exact unit degree $6$, forming an exact regular hexagon (`rot60Vec^[j]` orbit) isometric to a subset of $A_2$.
- `eq_add_sub_of_shared_unitEdge_triangles`: Two distinct unit equilateral triangles sharing a unit edge $pq$ reflect across $pq$ ($r_1 + r_2 = p + q$, $\mathrm{dist}(r_1, r_2) = \sqrt{3}$).
- `isTriangularLatticeSubset_of_k3Domain`: Every edge-sharing $K_3$ connected component (`k3Domain A T₀`) embeds isometrically into `a2Lattice` under a single rigid isometry.
- `eventually_card_sdiff_k3Domain_ge_three_div_500_sqrt` & `eventually_k3Domain_ne_self_of_isMinimiser`: **Unconditional** large-$n$ fracture (zero $h(n) < \infty$ hypothesis): for all sufficiently large $n$, every $n$-minimiser places at least $\frac{3}{500}\sqrt{n}$ points outside **every single** $K_3$ domain `k3Domain A T₀` (note per Opus Phase 2A C1: those external points need not themselves form crystalline domains).
- `convexHull_unitTriangle_inter_eq`: By the Lagrange squared-distance identity, every unit equilateral triangle $T \subseteq A$ is empty of all other points of $A$.
- `disjoint_interior_convexHull_of_ne_unitTriangles`: Distinct unit equilateral triangles in any unit-separated set have pairwise disjoint open convex-hull interiors (purely elementary double affine-exit + `disjoint_openSegment_of_unitEdges`, zero planar topology).
- `sqrt_three_div_four_mul_card_unitTriangles_le_polyArea`: Unconditional unit-triangle area packing bound $(\sqrt{3}/4)\,|T_1(A)| \le \mathrm{polyArea}(P)$.

### 1.2 Track 1B — `Erdos103/UnitGraphConnectivityAndRotation.lean` (5 theorems) `[V]`
- `h_eq_top_of_pair_dist_injOn`: Single-pair distance injectivity on an open parameter interval $(0, \delta)$ forces `Erdos103.h n = ⊤` (bypassing `sqSum` cancellations).
- `cayleyRot` & `h_eq_top_of_cayley_rotation_release`: Rational $SO(2)$ Cayley rotation around any hinge $c$ releases `h n = ⊤` under exact first/second-order strut and cable sign conditions (requiring only non-degeneracy $\exists p_0 \in S \setminus \{c\}$, $\exists q_0 \in (A \setminus S) \setminus \{c\}$).
- `not_disjoint_continuous_paths_alternating_on_cyclicPoly`: Zero-topology continuous chord-crossing theorem for `ContinuousOn` paths joining alternating extreme vertices of a `CyclicPoly` inside the respective vertex-deleted convex hulls (proved via an $N \times N$ Heine–Cantor grid `arctan` telescope + strict Hahn–Banach boundary normals).
- `h_eq_top_of_not_isUnitGraphConnected` & `isConnected_unitGraph_of_h_lt_top`: **Universal** unit-graph connectivity under `h n < ⊤` for **all** $n \in \mathbb{N}$ (handling $n \le 2$, purely interior components, and minimal-span contiguous extreme arcs with a zero-Hahn–Banach chord separator).

### 1.3 Track 1C — `Erdos103/InfinitesimalRigidityAndSharpMaxwell.lean` (9 theorems) `[V]`
- `three_le_finrank_bilateralFlex` (for all $2 \le |A|$, no collinearity needed), `finrank_bilateralFlex_sandwich_of_h_lt_top`, `one_le_card_diamEdges_of_h_lt_top` (note per Opus C2: the conclusion also holds without `h n < ⊤`).
- `two_mul_card_le_activeEdges_add_three_of_finrank_bilateralFlex_le_three` & `two_mul_card_sub_three_le_activeEdges_of_finrank_bilateralFlex_le_three`: Exact `2n - 3` infinitesimal rigidity active-edge lower bound.
- `card_extremePts_le_pi_mul_minDiam`: Public export of $|{\rm ext}(A)| \le \pi D(n)$ for all $n \ge 3$ (closing Paper 2 note O1).
- `two_mul_card_sub_two_mul_extremePts_add_one_le_unitEdges_of_h_lt_top` ($3 \le n$, zero $A \ne {\rm ext}(A)$ hypothesis), `two_mul_card_sub_two_pi_diam_add_one_le_unitEdges_of_h_lt_top` (`+3` improvement over Cycle 20's `2n - 2πD - 2`), and `card_unitEdges_sharp_sandwich_of_h_lt_top` (sandwiching $|E_{\mathrm{unit}}(A)|$ between $2n - 2\pi D + 1$ and Cycle 21's Harborth upper bound $3n - \frac{\pi}{2\sqrt{3}}(1 + 2 c_n) D + 1$).

---

## 2. Pre-Registered Empirical Investigation (Track 2 — Opus Phase 2B: **`PASS WITH CAVEATS`**)

Executed cleanly after seal commit `e772ada` (`meta.start_utc` = `12.5 s` post-seal; 573.2 s across 8 single-threaded workers; 120 deterministic runs; **26/26** exact $Q = 2^{40}$ all-pairs certificates independently verified over all $\binom{n}{2}$ pairs to $< 10^{-25}$ by Opus `xhigh`).

### 2.1 Verified Exact Baselines & Pre-Registered Verdicts
- **Baseline Regression (`Q = 10^85` exact integer hulls):**
  - `217 c0`: $c = 0.369195514510\dots$, $|S_1| = 208$, $9$ rattlers = **$6$ strict extreme-hull (`{186, 188, 190, 195, 196, 197}`) + $0$ frontier + $3$ strict interior (`{126, 130, 131}`)**.
  - `697 c2`: $c = 0.289674953414\dots$, $|S_1| = 684$, $13$ rattlers = **$1$ strict extreme-hull (`{680}`) + $0$ frontier + $12$ strict interior**.
- **Arm A (Vacancy-Relocation Surgery on `217 c0` & `697 c2`, 32 surgical + 4 excluded controls):**
  - **Headline Pooled & Per-Target Verdict:** **`KILL_H_C22_7_NoImprovementFound [E]`** (`0/32` surgical runs improved by $\ge 10^{-5}$; best at `217`: `n217_surg_08` reached $c = 0.369023$ ($\Delta c = -1.72 \times 10^{-4}$, still $8$ rattlers); best at `697`: $\Delta c = -0.1133$).
- **Arm B1 (Exact $D_6$-Minimal-Shell Reachable Pool in `[1100, 1600]`, 45 reachable integers, 4 spaced targets $\times$ 6 $D_6$ vs 6 unconstrained):**
  - **Verdict:** **`INCONCLUSIVE_D6_RattlerOrTie [E]`**.
  - On the 2 $D_6$ **peaks** (`n = 1483, 1261`), $D_6$-equivariant circularization reached $c = 0.315810$ and $0.280861$ (beating the 35-iter unconstrained saddle-stalled lattice cuts $0.288400, 0.248240$), **yet every $D_6$ winner still carried $24$ / $42$ Stage-1 rattlers** (`zero_rattler_robust = False`, `E+ = False`, `svd_full_rank = False`).
  - On the 2 $D_6$ **cliffs** (`n = 1165, 1429`), unconstrained symmetry breaking (`|G_tol| = 1`) beat $D_6$ by **`+0.4211`** ($-0.1587 \to 0.262340$) and **`+0.1494`** ($0.0822 \to 0.231626$).
- **Arm B2 (Discretized `grid228` All-Shift Cliffs in `[1100, 1600]` + Calibration Controls `n = 506, 697`):**
  - **Verdict:** **`INCONCLUSIVE_IntermediateBand [E]`**.
  - 4 deepest `grid228` cliffs: `n = 1573` ($0.0659 \to 0.202144$), `n = 1102` ($0.0880 \to 0.246954$, 19 rat), `n = 1315` ($0.0920 \to 0.209885$, 26 rat), `n = 1395` ($0.0920 \to 0.253165$, 20 rat); mean certified lower bound $\bar{c}_{\mathrm{cliff}} = 0.228037$ ($c_{\min} = 0.202144$, mean lift `+0.1436` above `grid228`).

### 2.2 Two Major New Certified `[V]` Witness Records (Opus Caveat C4)
- **`n = 506`:** Certified exact witness (`armB2_calib_n506_winner`, `uncon_grid228_best`) gives **$c_{506} \ge 0.316918432796628761\dots$** (`+0.068448` over the previous Cycle 18 archived best `0.248471`; 21 rattlers, `|G_tol| = 1`).
- **`n = 697`:** Certified exact witness (`armB2_calib_n697_winner`, `uncon_armchair_shifted_a2`) gives **$c_{697} \ge 0.302871454675194008\dots$** (`+0.013197` over Cycle 20/21's `697 c2` `0.289675`; **13 rattlers at `1e-7`** / `12` at `1e-6`, `|G_tol| = 1`).
  - **Key scientific consequence:** Cycle 20/21's `697 c2` (whose 684-point core is exact first-order rigid `H3a [E-hp]`) is **strictly NOT a global minimiser** for $n = 697$; a higher-defect basin beats it by `+0.0132` while STILL carrying $13$ Stage-1 rattlers!

### 2.3 Honest Interpretive Caveats Carried Forward (`Opus Phase 2B C1–C5`)
- **C1 (Arm A at `n = 697` budget-limited):** 40 SLTP iterations after deleting/reinserting 13 rattlers did not re-converge (`best Δc = -0.113`); thus "no improvement found" at `697` reflects local surgery budget rather than local optimality.
- **C2 (Arm B1 peak asymmetry):** Unconstrained runs at `1483, 1261` stalled on the exact flat $A_2$ lattice saddle (0 accepted SLTP steps) while $\sigma = 0.02/0.05$ kicks diverged within 35 iterations; meanwhile $D_6$'s winning `radial_compress_0995` quadratic bowing seed had no unconstrained counterpart. Thus B1 peak gaps do not imply $D_6$ superiority (and even $D_6$ winners carried 24/42 rattlers).
- **C3 (Arm B2 unconverged at 35 iterations):** Most B2 cliff winners hit the 35-iteration cap; in particular `n = 1573` had only 1 active cable at `1e-7` (all 1573 vertices peeled), so `c_best` values are valid `[V]` lower bounds on $c_n$, but `c_min = 0.2021` is budget-limited.
- **C4 (Calibration shortfall):** Negative shortfall (`-0.0684`, `-0.0132`) shows the prior archived references at `506` and `697` were weak, not that 35 iterations reaches global optimality at $n \in [1100, 1600]$.
- **C5 (Near-threshold Stage-1 degeneracy):** At `n = 1429` unconstrained winner, vertex `1223` has angular gap $\pi + 4.4 \times 10^{-9}$, causing a $\pm 1$ difference (`25` LP vs `26` exact angular gap) with zero effect on any gate.
