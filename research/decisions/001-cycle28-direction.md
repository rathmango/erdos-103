# Decision 001: Cycle 28 Dual-Track Direction (Pocket-Switch Obstructions & `N_DEV` Jamming/Pocket/Bragg Audit)

- Status: accepted
- Date (UTC): 2026-12-06T01:36Z
- Trigger: `I3.a` — launch of Cycle 28 after flagship formalization milestone and Cycle 27 verification audits (`C001`–`C008`).
- Facts used: `C001` `[V]`, `C002` `[V]`, `C003` `[V]`, `C004` `[V]`, `C005` `[V]`, `C006` `[V]`, `C007` `[V]`, `C008` `[V]` (`research/ledger.md`).
- Mechanisms considered (`>= 3`, incl. null + artifact):
  - `P1` (Small-$n$ exact $D(9)$ frontier)
  - `P2` (Analytic $\liminf c_n$ lifting via rigid constant-width $A_2$ cut)
  - `P3a` (Direct Voronoi area-excess tightening of $\limsup c_n < \sqrt{3}/2$)
  - `P3b` (Synthetic/empirical rigid asymmetric $h(n)=1$ consistency test)
  - `P4` (Null + artifact: solver/selector artifacts & suboptimal-basin buckling/pocket collapse `n_mob -> 0`)
  - `H1` (Artifact: passive-rattler `s_base ≈ 1 - 10^{-9}` dilation + one-way cable-drop starvation in `safe_chord_gn`)
  - `H2` (Null / deductive obstruction: finiteness/disconnectedness of `F(B)`, antipodal-or-subunit dichotomy, and `sqrt(3) < dist b_1 b_2` crossing-bridge barrier)
  - `H3` (Constructive envelope law: Bragg-row commensurability halving `D_6 -> D_3` with period-2 modulation in `D / (sqrt(3)/2) mod 2`)
  - `H4` (Cooperative `m in {2, 3}` T1/dimer switches + `O(k^2)` baseline-consistent conflict-graph MWIS certification)
  - `H5` (Deductive zero-rattler conical jamming under `h(n) < infinity`)
- Killed:
  - `H5`: killed as duplicate/already proved (`Caging.lean`, `UnifiedCaging.lean`, `Release.lean`, `GlobalRigidityAndHullSharp.lean`).
  - `P2`: killed by exact lattice discrepancy (`A_2 cap K` gives `c_n <= o(1)`), scalloped necklace integral (`-0.1046 * 2*pi*R < 0`), and pie-wedge sagitta/seam loss.
  - `P3a` (direct Voronoi plug-in): killed by `Q_{1/sqrt(3)}` baseline `2/sqrt(3) ≈ 1.1547` and the regular hexagonal crystal `H_k` counterexample showing boundary truncated-Voronoi excess is already spent in Oler's `+(1/2) Perim` term.
  - Deferred (not killed): `P1` (`D(9)` formalization cost vs likely `h(9) = 1`) and `P3a` interior Burgers/orientation holonomy.
- Decision: Execute Cycle 28 on a sealed Dual-Track plan (logged in full in `research/debates/001-cycle28-abduction.md`):
  1. **Track 28-1 (Deductive Lean 4):** Seal statement spec `research/specs/001-cycle28-lean-blueprint.spec.md` and implement a new standalone module `Erdos103/PocketSwitchObstructions.lean` (`0`-line diff on all 56 frozen modules; `sorry`-free, zero `native_decide`, standard axioms only) proving:
     - `finite_singleVertexFreeSpace_of_h_lt_top` (`F(B).Finite` for `n >= 3`, `h(n) < top`);
     - `not_joinedIn_singleVertexFreeSpace_of_h_lt_top` (zero nontrivial continuous paths in `F(B)`);
     - `exists_openSegment_lt_one_of_h_lt_top` (open segment `(p, p')` intersects `cup_{b in B} B^o(b, 1)`);
     - `dist_lt_one_or_minDiam_lt_of_mem_singleVertexFreeSpace` & `dist_lt_one_of_mem_convexHull_erase` (antipodal-or-subunit dichotomy, collapsing unconditionally to `dist p p' < 1` on `conv(B)` / all non-extreme points);
     - `four_le_dist_sq_add_dist_sq_of_bipartite_segment_inter` & `sqrt_three_lt_dist_of_crossing_pocket_bridge` (`sqrt(3) < dist b_1 b_2` whenever `[p, p']` intersects `[b_1, b_2]` and `dist p p' < 1`).
  2. **Track 28-2 (Sealed `N_DEV` Empirical & Exact `Q = 10^{85}` Audit):** Seal `research/specs/002-cycle28-empirical.spec.md` (`assay seal --anchor-git`) BEFORE execution, strictly on `N_DEV` with zero `N_CONFIRM` exposure:
     - **Gate 28A (`H1 + P4 + P3b`):** Rattler Chebyshev LP/SOCP re-centering + event-driven contact activation & iterated Connelly buckling-GN on `{506, 697, 1483, 1573}` and `{26C_n1165, 26C_n1395, 26C_n1573, 27B_n1573}`; measure whether `n_mob -> 0` on `beta* >= 0` cores.
     - **Gate 28B (`H2` vs `H4`):** Exact circular-arc arrangement `pi_0(F_i)` + `dist p p' < 1` + `sqrt(3) < ell < 2` / hull-corner audit of `m = 1` pockets, plus baseline-consistent conflict-graph MWIS over `m in {1, 2, 3}` switches with exact `Q = 10^{85}` `c1–c6` certification.
     - **Arm 28C (`H3`):** Matched `D_6` vs axis-aligned `D_3` (`phi_3 = pi/6`, `1a` vs `2b`) Bragg-row commensurability scan across 8–10 unsealed `N_DEV` sizes spanning two periods of `D / (sqrt(3)/2) mod 2`, plus unsealed `n in {61, 91}` check against `1 / sin(pi / (6k))`.
- Exposure impact: `N_CONFIRM` `confirm_peeks` unchanged at `1` (`evaluated_confirm_sizes = []`); `N_DEV` `explore_trials` increments only after `002-cycle28-empirical.spec.md` is sealed and executed.
- Verification: `L2` cross-family blind abduction completed (`research/debates/001-cycle28-abduction.md`); `L3` unexposed independent verification (`claude:opus-xhigh`, fallback `codex:gpt-6.2-sol-xhigh`) scheduled after Track 28-1 build and Track 28-2 execution.
- Open `[U]`:
  - Whether relaxing all `beta* < 0` buckling modes drives `n_mob -> 0` (`P4`/`P3b` null) or preserves `n_mob > 0`.
  - Whether any `m = 1` pocket on `N_DEV` passes exact `pi_0(F_i) >= 2`, `dist p p' < 1`, and local jamming (`H2` vs `H4`), specifically `c25_winner_697`'s `1/6` obstructed chord.
  - Whether `Delta c_n = c_n(D_3, pi/6) - c_n(D_6)` oscillates periodically modulo `D / (sqrt(3)/2) mod 2` with `O(1)` unnormalized `|a_3|` (`H3`), and whether `n = 91` beats `1 / sin(pi / 30)`.
