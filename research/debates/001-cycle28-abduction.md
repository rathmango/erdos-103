# Debate 001: Cycle 28 Research Direction Selection (Dual-Track Deductive & Empirical Frontier)

- Date (UTC): 2026-12-06T01:35Z
- Trigger: `I3.a` — new research cycle (`research/cycle28`) following flagship formalization lock and Cycle 27 empirical/verification gate results (`C001`–`C008`).
- Facts & constraints sent in Round 1: `C001`–`C008` from `research/ledger.md` plus previously killed premises #1–#7 and holdout/module-freeze constraints (`scratch/cycle28_r1_brief.md`, `sha256: 36d1ff86363a29e28f19088ff4192280de639b5475ad67af989ed3a2e282c7a6`). Zero Proposer draft, zero candidate lists, zero Palomar editorial framing.
- Proposer Round-1 slate: frozen before launching or reading Abductor (`scratch/cycle28_r1_proposer.md`, `sha256: d9bc969a378fbdd02fed886dd1a2de4ad98a6068c29508c617b6cc9f0d56fe1e`).
- Abductor: `abductor` role from `.assay.local.toml` (`L2`, cross-family blind abduction; independent verifier family reserved and unexposed).

## Phase 1A — Proposer Blind Mechanisms (Frozen Pre-Abduction)

1. **`P1` (Small-$n$ Exact Frontier):** Attack exact $D(9)$ / $h(9)$ (or $n \in \{9, 10, 11\}$) via integral-free $2m$-arc Reinhardt perimeter bounds and interval branch-and-bound.
2. **`P2` (Analytic $\liminf c_n$ Lifting):** Lift the proved floor `1/250 = 0.004` via an explicit analytic axis-aligned constant-width ($\phi_3 = \pi/6$) $A_2$ cut.
3. **`P3` (Structural Contradiction / Upper Ceiling):**
   - `P3a`: Couple already-proved $\Omega(D)$ non-hexagonal Voronoi excess (`+1/92`, `+1/36`) into the area budget to tighten $\limsup c_n < \sqrt{3}/2$.
   - `P3b`: Test whether a prestress-stable asymmetric rigid $h(n)=1$ configuration (`n_mob = 0`, `beta* > 0`, `|Sym(A)| = 1`) is consistent with all currently proved theorems (`C007`).
4. **`P4` (Null & Artifact Rival):** Cycle 27 solver/selector artifacts (`10^{-9}` non-core shift, `failed_zero_cables`, `P_prov` `c4` collisions) + Null hypothesis that all observed pockets and `3/3` buckling escapes are suboptimal-basin artifacts that vanish (`n_mob -> 0`) once all `beta* < 0` buckling modes are relaxed.

## Phase 1B — Abductor Unanchored Mechanisms (Stage 1 Raw-Facts-Only)

1. **`H1` [Artifact / Methodological]:** Two-part numerical handoff artifact in `safe_chord_gn` — (a) passive-rattler `s_base ≈ 1 - 10^{-9}` global dilation destroying `500–2259` exact `10^{-60}` unit triangles on all 4 large cores; (b) one-way cable-drop starvation on smooth micro-odd winners (`4/9` `failed_zero_cables`) and single-shot buckling kicks needing event-driven strut/cable activation + iterated buckling-GN.
2. **`H2` [Null / Impossibility — "Rattler-Illusion Null"]:** Single-vertex pocket switches cannot drive `2 <= h(n) < infinity` under strict topological/geometric obstructions on `F(B)` (`B = A \ {p}`): vacancy collapse (`||p - p'|| >= 1`), continuous-arc collapse (`pi_0(F(B)) >= 2`), and the 2-disk lens-pinch barrier `sqrt(3) < ||b_1 - b_2|| < 2`. Predicts `k_disc^(m=1) -> 0` once circular-arc connectivity and mutual exclusivity are enforced.
3. **`H3` [Constructive Crystal-Envelope Law]:** Bragg-row commensurability halving (`D_6 -> D_3` via `O(1)` unnormalized constant-width odd mode `|delta| <= sqrt(3)/4` locked to `phi_3 = pi/6`, matching `|a_9|/|a_3| = 0.1147 ≈ 1/9`) halves radial quantization frustration from `sqrt(3)` to `sqrt(3)/2` at vanishing `O(n^{-1/2})` area cost, predicting period-2 oscillation of `Delta c_n` vs `D / (sqrt(3)/2) mod 2`.
4. **`H4` [Cooperative Defect-Switch Mechanism]:** Because diameter is an `l_infinity` minimax functional, stress-free boundary/dislocation cavities outside `V_core` shield cooperative `m in {2, 3}` switches (2D T1 dimer flips, terrace-kink toggles) that can remain jammed and path-disconnected where `m = 1` switches fail, certifiable in `O(k^2)` via baseline-consistent conflict-graph MWIS + restored `|T_1(K_0)|`.
5. **`H5` [Deductive Lean 4 Candidate]:** Zero-rattler conical jamming (`unitDeg(v) >= 3`, `A* cap partial conv(A*) = ext(A*)`, `V_core^(deg>=3)(A*) = A*`) under `h(n) < infinity`.

## Phase 2 — Direct Cross-Examination, Stress-Tests & Explicit Kills

1. **`H5` — KILLED (Already Proved in Repository):**
   - Direct check of frozen Lean 4 modules confirms `Caging.lean`, `UnifiedCaging.lean` (`three_le_active_deg_of_h_lt_top`, `frontier_eq_extremePts_of_h_lt_top`, `h_eq_top_of_strut_cable_cone_escape`, `h_eq_top_of_quadratic_arc_escape`), `Release.lean`, and `GlobalRigidityAndHullSharp.lean` already prove every claim in `H5`. Both parties unanimously killed `H5`.
2. **`P2` — KILLED (Algebraic Discrepancy & Necklace-Integral Obstruction):**
   - Rigid `A_2 cap K` inside any constant-width body `K` yields `|A_2 cap K| = (2/sqrt(3)) Area(K) + O(D^{2/3})`, hence `c_n <= O(D^{-1/3}) -> 0`; `100%` of positive `c_n` comes from Oler's `+(1/2) Perim` boundary excess.
   - An outer unit-spaced circular necklace around shift-averaged `A_2` excludes scalloped depth `int_{-1/2}^{1/2} sqrt(1 - x^2) dx = sqrt(3)/4 + pi/6 ≈ 0.95661`, yielding net linear coefficient `2*pi*R * (1/2 - pi/(3*sqrt(3))) ≈ -0.1046 * 2*pi*R < 0`.
   - Fixed-`M` pie-wedges lose sagitta alignment (`(pi^2 / (2 M^2)) R -> infinity`), while `M = Theta(sqrt(R))` wedges lose `Theta(R^{3/2})` seam area. `SixSectorBounds.lean` only modifies `14.3%` of perimeter without radial seams. Both parties unanimously killed `P2` and retained `H3` strictly as an `N_DEV` empirical commensurability law test.
3. **`P3a` (Direct Voronoi Plug-In) — KILLED (`H_k` Counterexample); Interior Holonomy DEFERRED:**
   - In `BulkCrystallinityAndDefectScaling.lean`, `Q_{1/sqrt(3)}` starts at `2/sqrt(3) ≈ 1.1547`, so subtracting `+1/36` across `Omega(D)` sites only reaches `~1.123 > 0.8660 = sqrt(3)/2`.
   - Furthermore, on the regular hexagonal crystal `H_k` (`n = 1 + 3k(k+1)`), all `6k = Theta(D)` boundary sites already carry truncated-Voronoi area excess `>= +1/36` via outward `B(p, 1/sqrt(3))` caps, yet Oler's inequality holds with zero slack — proving boundary Voronoi excess is already spent in Oler's `+(1/2) Perim` term. Beating `sqrt(3)/2` requires proving `Omega(D)` defects strictly at interior depth `>= 1/sqrt(3)` (deferred).
4. **`P1` (`D(9)`) — DEFERRED:**
   - `BezdekFodor8.lean` required `4,009` lines without `native_decide` on a symmetric 7-gon core; `n = 9` has substantially larger case-split complexity and likely `h(9) = 1`.
5. **`H2` — STRESS-TESTED & STRENGTHENED INTO AIRTIGHT DEDUCTIVE SUITE (`SELECT`):**
   - Two subtle geometric edge cases were caught before formalization:
     - Naive half-plane separation fails for `b_1 + (-1, +-eps)` where `[p, p']` avoids `B^o(b_1, 1)`; replacing it with closed-segment crossing `[p, p'] cap [b_1, b_2] != empty` yields the sharp bipartite bilinear inequality `4 <= dist p p' ^ 2 + dist b_1 b_2 ^ 2` (matching the division-free bilinear identity of `NearPlanarityAndHarborthStability.lean`), giving unconditional `sqrt(3) < dist b_1 b_2` whenever `dist p p' < 1`.
     - For `p in ext(A)`, `dist p p' > D(n)` is logically distinct from `1 <= dist p p' <= D(n)`; the exact unconditional law is the dichotomy `dist p p' < 1 or D(n) < dist p p'`, which collapses unconditionally to `dist p p' < 1` whenever `p in conv(A \ {p})` (in particular for all non-extreme points).
   - Strengthening added at synthesis (verified via `Erdos103/Defs.lean`): for any `n >= 3` with `h(n) < top` and `B = A \ {p}` (`|B| >= 2`), pairing any two distinct points `b_1 != b_2 in B` with the finite set of pairwise distances across the finitely many congruence classes of `M_n` proves by circle-circle intersection (`<= 2` points per radius pair) that **`F(B)` itself is finite** (`F(B).Finite`), which immediately yields **zero nontrivial continuous paths** (`not JoinedIn (F B) p p'` for any `p != p'`), open-segment obstruction against `cup_{b in B} B^o(b, 1)`, and total disconnectedness of `F(B)`.

## Converged Verdict

- **Converged:** Yes (unanimous across Proposer and Abductor).
- **Selected Dual-Track Cycle 28 Program (zero `N_CONFIRM` exposure):**
  - **Track 28-1 (Deductive Lean 4 — `Erdos103/PocketSwitchObstructions.lean`, zero frozen-module edits):** Formalize `F(B).Finite` (with explicit circle-intersection finiteness bound), `not JoinedIn (F B) p p'`, open-segment obstruction, antipodal-or-subunit dichotomy (`dist p p' < 1` on `conv(B)`), and exact `< 2`-bridge crossing threshold `4 - dist p p' ^ 2 <= dist b_1 b_2 ^ 2` (`sqrt(3) < dist b_1 b_2` for `dist p p' < 1`), `sorry`-free with standard axioms only.
  - **Track 28-2 (Sealed `N_DEV` Empirical & Exact `Q = 10^{85}` Audit):**
    - **Gate 28A (`H1 + P4 + P3b`):** Rattler Chebyshev LP/SOCP re-centering + event-driven strut/cable activation & iterated Connelly buckling-GN on `{506, 697, 1483, 1573}` and micro-odd winners `{26C_n1165, 26C_n1395, 26C_n1573, 27B_n1573}`, testing the null/rigid-model prediction `n_mob -> 0` on `beta* >= 0` cores.
    - **Gate 28B (`H2` vs `H4`):** Exact circular-arc arrangement `pi_0(F_i)` + `dist p p' < 1` + `sqrt(3) < ell < 2` / hull-corner classification of `m = 1` pockets (including `697`'s `1/6` obstructed chord), plus baseline-consistent conflict-graph MWIS over `m in {1, 2, 3}` switches with exact `Q = 10^{85}` `c1–c6` certification.
    - **Arm 28C (`H3`):** Matched `D_6` vs axis-aligned `D_3` (`phi_3 = pi/6`, `1a` vs `2b`) Bragg-row commensurability scan across 8–10 unsealed `N_DEV` sizes spanning two periods of `D / (sqrt(3)/2) mod 2` + unsealed `n in {61, 91}` check against `1 / sin(pi / (6k))`.
