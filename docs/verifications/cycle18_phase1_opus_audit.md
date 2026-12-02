# Cycle 18 — Phase 1 Independent Pre-Implementation Audit (6 Items)

- **Role:** Independent Verifier (`assay` I2), read-only on tracked files. No tracked file was modified (`git status` identical before/after: pre-existing ` M docs/RESEARCH_PROTOCOL.md`, two untracked drafts).
- **Verifier:** Claude Opus 5.5 (Claude Code), fresh context, different model family from the proposer (Carbon, Gemini family).
- **Independence (I2.c):** L3 by model family and context. **Caveat (I2.b):** the brief and the draft debate log carry proposer claims and expected values (e.g. "minimum area = √3/2 exactly", "+0.134 margin"), so blindness to expected answers is partial. I did **not** open any Carbon scratch probe, script or output.
- **Inputs audited (as_of 2026-12-01T21:12Z):** `research/cycle18` @ `0396912`; drafts `docs/specs/cycle18_h5_h4_spec.md` (sha256 `b0dbf883…7a0d42`) and `docs/debates/cycle18_abduction_debate.md` (sha256 `796e3602…25fc`); committed Lean files (`Defs`, `Minimiser`, `Tensegrity2`, `UnifiedCaging`, `VoronoiPacking`, `SecondOrderBounds`, `HullDefectScaling`); committed result JSONs (exposure only).
- **Scripts and raw outputs:** `c18_phase1_opus_audit_scripts/` next to this file (`/usr/bin/python3` 3.9.6, numpy 1.26.4, scipy 1.13.1, `OPENBLAS_NUM_THREADS=1`).
- **Tags:** `[V]` = checked first-hand in this audit (analytic proof re-derived, or a stated finite numerical search); `[E]` = judgment; `[S]` = secondary source; `[U]` = unknown.

---

## 0. Verdict Summary

| Item | Verdict | Blocks next step? |
|---|---|---|
| **Audit-1** H1 interior `p ∈ A∖E` | **PASS WITH NOTES** | No. One lemma must be added explicitly: the straddle lemma N1.1. |
| **Audit-2** H1 vertices `v_i ∈ E` + defect corollary | **PASS WITH NOTES** | No for starting Lean. The regime θ > 172.32° with a shallow opposite edge needs its own sub-lemma (N2.1, repair supplied and verified). I recommend the simpler G-region accounting over T_ext. |
| **Audit-3** `2A`, `2A-Supp` | **PASS** | No. Formalization traps T1–T4 below. |
| **Audit-4** `2B.1`, `2B.2` (∀ n ≥ 3) | **PASS WITH NOTES** | No. Attribution should be "formal strengthening of UnifiedCaging; standard local-jamming notion". |
| **Audit-5** `2C.1`, `2C.2` | **PASS WITH NOTES** | No. M must be hierarchical per step (a uniform M is false, toy below); escapes must be taken against `S_r` including same-round rattlers. |
| **Audit-6** spec `cycle18-h5-h4-v1` | **FAIL — do not seal v1** | **Yes:** B1 (anchor pin forces κ* ≤ 0), B2 (exposure disclosure false for n = 91, 125, 126), B3 (unresolved inline text and a forked procedure). |

**Ground truth for H1 (Audits 1–2), `[V]` for the stated search:** I computed `vol(V(p) ∩ Q_{√3/4}(conv A))` directly, bracketing Q between inscribed and circumscribed polygons and counting a violation only when the *upper* bound falls below the target by more than 1e-9.
- **Coverage:** 137,966 configurations and 1,517,223 cells over 4 adversarial families (triangular-lattice patches with jitter σ ∈ {0, 1e-4, 1e-3, 1e-2, 3e-2, 0.1}; random unit-separated sets including thin boxes; vertex gadgets with θ ∈ (0, π) including θ → π; near-collinear chains and two-row strips).
- **Result:** **0 violations** of `≥ √3/2` (non-extreme points) or `≥ f(β)` (extreme points). The minimum upper-bound margin is +1.9e-6, attained only at exact lattice equality cases, so it is discretization-level.
- **Perturbation test:** around 8 equality configurations (triangle, rhombus, 7-hexagon, 6- and 10-point lattice triangles, trapezoid, chain, square) at amplitudes 1e-4, 1e-3, 1e-2, with a 11,520-gon discretization: 0 violations, and margins grow with amplitude (no first-order descent direction).
- **Transparency (I4.e):** my first search used a hull tolerance of 1e-15. That let a float-collinear lattice vertex through and corrupted one Q polygon (it was caught by the structural check). I fixed it (tolerance 1e-10, no wrap-around on reflex-by-roundoff vertices) and re-ran everything. Only the re-run (`*_v2.out`) is cited here.

---

## Audit-1 — H1 Interior Points: `vol(W(p)) ≥ √3/2`

Notation: R = 1/√3, r = √3/4, thr = 1/2 − √3/4 = 0.0669873, c = π/3 − √3/2 = 0.181172.

### 1.1 Cap geometry `[V]`
- 1/(2√3) = 0.288675 < r = 0.433013.
- **Voronoi caps lie in Q.** For x in the Voronoi cap C_q ⊂ B(p, R), the parallelogram law gives ‖x − (p+q)/2‖² ≤ (2R² − 1/2)/2 = 1/12. Since (p+q)/2 ∈ K, dist(x, K) ≤ 1/(2√3) < r, so C_q ⊆ Q_{√3/4}(K). Voronoi caps are therefore disjoint from edge caps, which lie outside Q. A Monte Carlo check (200k samples) gave a maximum distance of 0.2737 ≤ 0.2887.
- 2·arccos(3/4) = 82.82° < 90°, and cos(2·arccos(3/4)) = **1/8** > 0.
- **Exterior normal cones are avoided** for interior p: ‖x − p‖² ≥ ‖v − p‖² ≥ 1 > 1/3. This holds for any r.
- **Lean note (N1.0).** At depth √3/4, an edge cap in B(p, R) is non-empty iff h_j < **1/(4√3) = 0.144338**, not 1/√3 − 1/2. The following lemmas in `VoronoiPacking` are `private`, frozen, and hard-wired to depth 1/2, so local copies must be re-parametrized:
  - `edge_caps_maximal_disjoint`
  - `cos_gt_half_of_caps_inter` (new conclusion: cos(φ₁ − φ₂) > 1/8)
  - `tangent_gt_inv_sqrt3` (new hypothesis h < 1/(4√3); then s² ≥ 1 − 1/48, so s > R)
  - `edge_cap_subset_ccw/cw` (the Cauchy–Schwarz step works for any depth d > 0)

### 1.2 Subcase I.1 `[V]`
- If h_j ≥ thr, the depth √3/4 + h_j ≥ 1/2, so the cap half-angle is at most π/6. The linear cap bound (c/π)·α then applies, the half-angles sum to at most π, and vol ≥ √3/2.
- "Verbatim" holds mathematically, but not literally: `cell_volume_interior` is private and frozen at Q_{1/2}, so it must be copied with the new depth.
- **Consistency of the case split.** An edge with h < thr cannot have its cap nested in a Jmax cap of depth ≥ 1/2. A cap of depth < 1/2 is larger, and an open connected cap covered by disjoint open caps lies inside one of them. So the I.1/I.2/I.3 split over Jmax is consistent.

### 1.3 Subcase I.2 — single shallow edge
- **R_ear(h₁) ⊆ V(p) `[V]`.** For q ∈ A∖{p} we have q_y ≥ −h₁ (support line) and |q| ≥ 1.
  - If q_y ≥ 0 the claim is immediate.
  - If q_y = −y with y ∈ (0, h₁], the margin is |q|² − 2⟨x, q⟩ ≥ 1 − (1 − h)√(1 − y²) − (√3/2 + 2h)·y ≥ h(1 − √3/2 − 2h) ≥ 0, which holds iff h ≤ thr.
  - Numerics: 400k samples, 0 violations, minimum margin 1.0e-3.
  - The sharp ear threshold sits slightly above thr (margin 2.1e-3 at thr). So thr is the cap-angle threshold, not the ear threshold.
  - A 6-line `nlinarith` is plausible `[E]`; it needs the sign split on q_y and the hint √(1 − y²) ≤ 1.
- **Critical check — can a non-shallow edge j₂ clip R_ear outside Q? NO `[V]`.**
  - Q_{√3/4}(K) ⊇ Q_{√3/4}(seg_{j₁}) because seg_{j₁} ⊆ K (the parallel body is monotone in K).
  - Every point (a, b) of R_ear(h₁) lies within max(h₁, √3/4) = √3/4 of its foot (a, −h₁). That foot lies on seg_{j₁} as soon as the segment **straddles** p's foot by (1 − h₁)/2 on each side.
  - Other edges bound K from outside and can never shrink Q below Q(seg). "Clipping" is a category error.
  - The Lead's example (normal of u₂ at 5° from u₁ with h₂ = 0.07) is also geometrically impossible once j₁ straddles. Any edge whose normal makes angle δ with u₁ needs h ≥ √(1 − h₁²)·|sin δ| + h₁·cos δ, which is ≥ 0.0872 at δ = 5° even for h₁ = 0.
  - Numerically, edges with non-empty caps have normals only in [−98.2°, −81.8°] or [77.9°, 102.1°].
- **N1.1 (required lemma: straddle).** Straddling is not automatic for an arbitrary small-h edge. If both endpoints sit on one side of p's foot (possible for an edge whose cap is nested in a neighbour's), R_ear corners can be farther than √3/4 from K (for example p near the corner of a thin wedge). Straddling does hold for:
  - (a) the global argmin of h;
  - (b) any local minimum of h along the cycle with h < 1/(4√3);
  - (c) any Jmax edge. Proof: if not straddling, the adjacent edge j₀ has h₀ = h₁·cos φ − x₁·sin φ < h₁, with φ ≤ arctan(h₁/x₁) ≤ 3.84° and s > R. The nesting lemma gives cap_{j₁} ⊊ cap_{j₀}. But cap_{j₀} is open and convex and is covered by the disjoint open Jmax caps, so it lies inside one of them, namely cap_{j₁}. Contradiction.

  For Lean, either add "Jmax elements are local minima of h" to the re-proved maximal-disjoint lemma's output, or formalize the connectedness argument. Numerics `[V]`: 1,869 locally-minimal shallow edges across 4 families, **0 straddle failures**.
- **Arc window and decomposition behind the stated bound `[V]`.**
  - Voronoi cap directions lie in [−arcsin h₁, π + arcsin h₁], because q_y ≥ −h₁ and |q| ≥ 1. Widening by π/6 on each side gives a window of length 4π/3 + 2·arcsin h₁.
  - Other Jmax edge caps have normals within 12.1° of −u₁, so they sit inside the window.
  - No second Jmax cap can sit near u₁: it would meet cap_{j₁}, since R·cos 8.2° = 0.571 > √3/4 + h₁ ≤ 1/2.
  - Reconstructed region: U = (B ∪ R_ear) ∖ cap_{j₁}. Its area is at least π/6 (upper half-disc) + c/6 (the two side pieces B ∩ {|x| > (1−h)/2, y < 0}, at their h = 0 value; their maximum depth 0.340 stays above the cap line at 1/2) + (1 − h)(√3/4 + h).
  - All Voronoi caps and other Jmax caps are contained in U and lie in the window, so their total area is at most (c/2π)(4π/3 + 2·arcsin h₁).
- **Combined bound `[V]`.** Let g(h) = π/6 + c/6 + (1 − h)(√3/4 + h) − (c/2π)(4π/3 + 2·arcsin h) − √3/2.
  - g(0) = 0 **exactly**: equality at boundary non-extreme points, consistent with lattice equality.
  - g(thr) = 0.02963.
  - g is concave (maximum second difference −2.2e-13), so its minimum on [0, thr] is 0 at h = 0.

### 1.4 Subcase I.3 — two shallow edges
- **Angle bound `[V]`.** From v_L, v_R ∈ K: |sin δ| ≤ (h₁·cos δ + h₂)/√(1 − h₁²) ≤ 0.13428 < 0.135. The sampled feasible maximum was 0.1307.
- **(i) Area `[V]`.** The minimum over the feasible (h₁, h₂, δ) set (400k random samples plus boundary sweeps) is 0.8660254037844386 = √3/2 **exactly**, at h₁ = h₂ = δ = 0.
- **(ii) Containment in V(p) `[V]`.** V(p) is convex; BL and BR lie in R_ear(h₁), and TL and TR lie in R_ear(h₂) (in the u₂ frame), all inside V(p).
- **(iii) Third near-parallel edge j₃ — cannot clip `[V]`.** Q_{√3/4}(K) is **convex**, BL and BR lie in Q(seg_{j₁}), and TL and TR lie in Q(seg_{j₂}), so the convex hull lies in Q. Only the straddling of j₁ and j₂ is needed (N1.1).
- **Exhaustiveness.** There are at most 2 shallow Jmax edges (one near u₁, one near −u₁), so I.1/I.2/I.3 cover every case. Any j₃ has its cap nested in cap_{j₁} or cap_{j₂} inside B, which is irrelevant for the ball-free quad.
- **No different proof route is needed.** The watertight repair is to replace "no edge clips" with "Q is monotone in K and convex, plus N1.1".

---

## Audit-2 — H1 Extreme Vertices and Defect Corollary

f(β) = √3/2 − (√3/(4π) − 3/32)·β, with θ = π − β.

### 2.1 Exterior sector and incident rectangles `[V]`
- **R₁ ⊆ V(v).** R₁ = [0, 1/2] × [−√3/4, 0] in the edge-1 frame. Since q₂ ≥ 0 and |q| ≥ 1: ⟨x, q⟩ ≤ ½·max(q₁, 0) ≤ ½|q| ≤ ½|q|². This holds for every θ ∈ (0, π); R₂ is symmetric.
- **Exterior sector ⊆ V(v).** ⟨x, q − v⟩ ≤ 0 by the normal-cone property.
- **Disjointness.** The pieces are pairwise disjoint up to null sets for all θ ∈ (0, π). R₁ ∩ R₂ would require ⟨x, e₂⟩ ≤ 0 for x ∈ R₁ when cos θ < 0, or x₁ ≤ 0 when cos θ > 0.
- **Numerics:** 900k samples, 0 violations.
- **Critical check — can a non-incident edge clip R₁ or R₂ out of Q? NO.** Each R_i lies within √3/4 of its incident segment (L_i ≥ 1 > 1/2), and Q is monotone in K. The exterior sector lies within √3/4 of v.

### 2.2 T_ext lemma
- **(7/32)·tan φ ≥ (√3/(4π))·φ `[V]`.** Trivial, since 7/32 > √3/(4π) = 0.1378 and tan φ ≥ φ (minimum difference ≈ 0).
  - **Note N2.2:** T_ext *alone* has area (√3/8)(sec φ − 1) + (3/32)·tan φ, and (3/32)·tan φ < (√3/(4π))·φ for small φ.
  - The 7/32 is reached only by adding the in-cone wedge triangle {0 ≤ arg ≤ φ₁, left of q₁'s bisector}, which has area (1/8)·tan φ = (4/32)·tan φ.
  - The formal statement must use this union, and the wedge triangle must also be certified in V(v). It is: its points are within 1/(2·cos φ₁) ≤ R of v, and any inactive q has |q|/2 ≥ R.
- **L₁ bound `[V]`.** L₁ ≥ r₁·cos φ₁ + √(1 − r₁²·sin²φ₁) ≥ 2·cos φ₁, with the minimum at r₁ = 1 (grid check). Also x_max(φ₁) ≤ cos φ₁ (margin 0.0387 at 30°), so the v₊ bisector at L₁/2 ≥ x_max.
- **T_ext ⊆ V(v) `[V]`.** The minimum of |q|²/2 − ⟨x, q⟩ is **0.0670**, i.e. **0.134** in the |q|² − 2⟨x,q⟩ normalization, matching the Lead's "+0.134".
  - It binds at **q = v₊ with L₁ = √3, φ₁ = 30°**, not at a q₂.
  - Other q: Monte Carlo (600k samples) ≥ 0.1417; the targeted case |q₂| = 1, |q₂ − q₁| = 1 gives 0.2114.
- **Critical check — can any non-incident edge clip T_ext out of Q? NO `[V]`.** The corner (0.82735, −√3/4) has its foot at (0.82735, 0), which lies on seg[v, v₊] because L₁ ≥ √3. A sharp backward turn at v₊ does not remove seg[v, v₊] from K.
- **Closure over "0, 1, ≥ 2 active caps" and θ < π/3: `[U]` as written.** The brief and debate do not state how the T_ext accounting combines the in-cone budget, the overhang of q₁'s arc, and the remaining caps, so I could not audit that route itself. Instead I re-derived and verified a **simpler route that needs no case split on active caps and no T_ext.**

**Recommended G-region route `[V]`:**
- **Decomposition.** W(v) ⊇ ExtSector (3β/32) ⊔ R₁ ⊔ R₂ (together √3/4) ⊔ (G ∖ caps), where:
  - G := (B(v, R) ∩ cone) ⊔ SP₁ ⊔ SP₂;
  - SP_i := B(v, R) ∩ {⟨x − v, e_i⟩ > 1/2} ∩ (outer side of edge i). Each SP_i is half of a π/6 cap (area c/12), occupies the angular range [−π/6, 0] or [θ, θ + π/6], and lies in Q via its foot on the incident edge.
- **Caps.** Every Voronoi cap lies in B with its arc inside [−π/6, θ + π/6], and avoids R_i (since R_i ⊆ V). So every cap lies inside G. The caps are pairwise disjoint (Jung), so their total area is at most (c/2π)(θ + π/3).
- **Total.** 3β/32 + √3/4 + θ/6 + c/6 − (c/2π)(θ + π/3) ≡ **f(β) identically** (checked to 1e-16). It is exact at the equilateral triangle.
- **Requirement: cone sector ⊆ Q, case by case.**
  - θ ≤ 97.18° (= 2·arcsin(3/4)): automatic.
  - θ ≤ **163.40°** (cos(θ/2) ≥ 1/(4√3)): automatic, because a non-incident edge cap reaching the cone needs a normal in [0, θ] and h ≥ L·cos(θ/2).
  - 163.40° < θ ≤ **172.32°**: non-incident edge caps exist, but h ≥ cos(θ/2) ≥ thr gives half-angle ≤ π/6 and normals in [0, θ], so they join the same arc budget. This needs the depth-√3/4 maximal-disjoint lemma applied at a vertex.
- **Numerics:** area(G ∩ V(v) ∩ Q) ≥ (√3/(4π))·θ on **4,023 vertices** with θ ≤ 172.32°; minimum margin −1.6e-15 (exact equality at lattice angles).

**N2.1 — gap and repair for θ > 172.32° with a shallow opposite edge (h < thr).**
- **Gap.** Here the opposite edge cap has half-angle > π/6, so the linear cap bound fails. **No cap-budget route (T_ext or G) covers this regime**, and it is not hypothetical: a thin triangle with L = 1 gives h = cos(θ/2).
- **Repair `[V]`.** W(v) ⊇ conv(R₁ ∪ R₂ ∪ ExtSector ∪ R_ear^{opp}(h)).
  - Each piece lies in V(v) ∩ Q and both sets are convex.
  - R_ear^{opp} ⊆ V(v) by the I.2 ear lemma: every q lies on the inner side of the opposite edge and |q − v| ≥ 1.
  - R_ear^{opp} ⊆ Q needs the opposite edge to straddle. It does for the locally minimal opposite edge, because the upper chain runs from v₊ to v₋, which project to opposite sides.
- **Numerics:** area − f(β) ≥ **+0.0024** over 200k samples, with θ ∈ (172.32°, 180°], normals ω over the full feasible range (arccos thr, θ − arccos thr), and h ∈ [max(cos ω, cos(θ − ω)), thr). The margin tends to 0 only as θ → π and h → 0.
- **Lean exhaustiveness for vertices:** θ ≤ 172.32° → G-route. θ > 172.32° → G-route if the minimal non-incident h ≥ thr, otherwise the repair.

### 2.3 Finite-n defect constant and attribution
- **Constant `[V]`.**
  - From n ≤ (2/√3)·A + P/2 + 1 with A ≤ (π/4)·D² and P ≤ πD: (2√3/π)·n ≤ (D + √3/2)² + κ, where κ = 2√3/π − 3/4 = 0.352658.
  - Hence **secondOrderDefect n ≤ √3/2 + C/minDiam n for all n ≥ 3, with C = √3/π − 3/8 = 0.176329** (the sharp constant for this chain of inequalities).
  - For Lean, **C = 3/16** is convenient. It needs only 2√3/π < 9/8, already formalized in `secondOrderDefect_le_one_add_inv` (`hconst_lt`): (D + √3/2 + 3/(16D))² ≥ (D + √3/2)² + 3/8 > (D + √3/2)² + κ.
  - Non-collinearity (m ≥ 3) reuses the existing lemmas. limsup ≤ √3/2 follows.
- **Attribution (`[S]`, partially checked by web search this session).**
  - The exact form |A| ≤ (2/√3)·A + P/2 + 1 is **Oler's inequality**: N. Oler, *Acta Math.* 105 (1961), proving a Zassenhaus conjecture. J. H. Folkman & R. L. Graham, *Canad. Math. Bull.* 12 (1969), give a short proof for compact convex sets.
  - H. Groemer, *Math. Z.* 73 (1960), is a related, earlier area–perimeter bound for circles in a convex domain. I could **not** confirm it states this exact form, so `[U]`.
  - Recommended citation: "Oler 1961 (Zassenhaus conjecture); Folkman–Graham 1969; cf. Groemer 1960". Do not attribute the exact form to Groemer alone.
  - Novelty of the Voronoi ∩ Q_{√3/4} proof route: `[U]` (it may appear in Böröczky Jr., *Finite Packing and Covering*, 2004; not checked). Claim "self-contained formal proof of a classical bound", not a new theorem.

---

## Audit-3 — `Tensegrity2Local`: 2A and 2A-Supp

### 3.1 2A `[V]` (analytic)
- **Primal ⇒ h n = ⊤.** Suppose a : S → Plane (zero off S) exists with strictly positive second-order terms on v-tight struts incident to S and strictly negative ones on v-tight cables incident to S. Then `collective_quadratic_release_h_eq_top` applies to all of A:
  - edges with both endpoints off S have Δv = Δa = 0 and satisfy the strut "third-order ≥ 0" branch and the cable "rigid translate" branch;
  - `hnontriv` follows because v is non-constant.

  So h n = ⊤. **This needs `IsMinimiser n A`.** The brief's quantifier list in item 3.1 omits it, so keep it in the Lean statement.
- **Gordan dual.** Use the generators {(dip_e|_S, ‖Δv_e‖²)} over tight struts incident to S, {(−dip_e|_S, −‖Δv_e‖²)} over tight cables incident to S, and (0, 1). If 0 lies in their convex hull, there are s, c, r ≥ 0 with S-equilibrium and ∑s‖Δv‖² + r = ∑c‖Δv‖².
  - If ∑c > 0: case (i), after scaling to ∑c = 2.
  - If ∑c = 0: then r = 0 and s ≠ 0 on struts with ‖Δv‖ = 0, giving case (ii) normalized to ∑s = 1.
- **D = 1 (n = 2, 3).** Every active pair is both strut and cable, so case (i) holds trivially with s = c on the same pair (∑c = 2). True but contentless.
- **S = A** recovers the existing theorem minus the virial.
- **Formalization traps:**
  - **T1.** Generators must be restricted to edges with **at least one endpoint in S**. An edge with both endpoints off S has the generator (0, 0), which puts 0 in the hull trivially and makes the theorem vacuous.
  - **T2.** Keep strut and cable indices disjoint (D = 1), as in `Tensegrity2`.
  - **T3.** Output symmetric s and c (symmetrize ordered-pair weights); 2A-Supp's virial needs this.
  - **T4.** Do not claim ∑s = 2D² for S ⊊ A (non-S nodes carry reactions).

### 3.2 2A-Supp virial `[V]` (analytic)
- In case (ii), s is supported on tight struts with ‖Δv‖ = 0, i.e. v p = v q. With S = {p ∈ A : v p ≠ 0}, this gives p ∈ S ⇔ q ∈ S, so supp(s) ⊆ S × S.
- Equilibrium holds at every p ∈ S, so 0 = ∑_{p∈S} ⟨∑_q s_pq (p − q), p⟩ = ½ ∑ s_pq ‖p − q‖² = ½ ∑ s = ½ > 0. Contradiction.
- Hence **∑c = 2 unconditionally on S = supp(v)** whenever v is non-constant on A (which also makes S non-empty).
- **Quantifier checks:** symmetry (T3); unit length on supp(s); equilibrium at all of S; S ≠ ∅. **No loophole found.**
- The Lead's counterexample family for S ⊋ supp(v) is confirmed: a node with v = 0 and two antipodal unit neighbours pinned outside S carries s > 0 in S-equilibrium.

---

## Audit-4 — 2B.1 and 2B.2 (∀ n ≥ 3)

### 4.1 2B.1 `[V]` (analytic, plus independent constructive check)
- **n ≥ 4.**
  - v := v₀·1_{p₀} is a unilateral flex, and S = {p₀}. 2A-Supp gives case (i).
  - Tight cables lie on p₀ + ℝw (w ⊥ v₀); two of them would be 2D > D apart, so the tight cable q_c is unique and c_{p₀q_c} = 1 (the ordered sum is 2).
  - Since ‖Δv‖² ≡ ‖v₀‖², the blocking inequality gives ∑_q s_{p₀q} ≤ 1.
  - Then D = ‖c(p₀ − q_c)‖ = ‖∑ s(p₀ − q)‖ ≤ 1 < √2 ≤ D. Contradiction. The factor-2 conventions are consistent.
- **Independent cross-check.** If v₀ ≠ 0 escapes weakly, move p₀ alone along p₀ + t·v₀ − (λt²/2)(p₀ − q_c) with λ ∈ (‖v₀‖²/D², ‖v₀‖²/D). This interval is non-empty **iff D > 1**. Tight struts open strictly and the tight cable shrinks strictly, so h n = ⊤ directly. The midpoint is exactly `UnifiedCaging.h_eq_top_of_quadratic_arc_escape`'s coefficient (D + 1)/(4D²).
- **n = 3.** The minimiser is the unit equilateral triangle (D = 1). Each neighbour is both strut and cable, so ⟨p₀ − q_i, v₀⟩ = 0 at a 60° angle, forcing v₀ = 0. No h-hypothesis is needed.
- **n = 2 is sharp:** v₀ ⊥ (p₀ − q) is allowed.

### 4.2 2B.2 `[V]` (analytic)
- Apply Stiemke to a_i ∈ {p₀ − q_s} ∪ {q_c − p₀}. 2B.1 says there is no y ≠ 0 with all ⟨a_i, y⟩ ≥ 0, which is stronger than Stiemke's alternative. So there is a componentwise λ > 0 with ∑λ_i a_i = 0, and the a_i positively span ℝ² (equivalently 0 ∈ int conv). In particular every vertex has incident active edges.
- **n = 3 confirmed trivial:** s_q = c_q = 1 cancels p₀ − q against q − p₀, since the same q is both strut and cable.
- **Lean route:** sum one Farkas witness per generator, or reuse the homogenized Hahn–Banach machinery.

### 4.3 Novelty and attribution `[S]` / `[E]`
- 2B.1 unifies, with weak inequalities, `UnifiedCaging.h_eq_top_of_strut_cable_cone_escape` (struts ≥ 0, cables **strict**) and `h_eq_top_of_quadratic_arc_escape` (the collinear 1-strut + 1-cable case). Its new content is the arbitrary tight-strut set together with the unique tight cable, via 2A-Supp.
- 2B.2 is the Erdős #103 analogue of **local jamming**: a particle's contact normals are not contained in a closed half-plane (Torquato–Stillinger 2001; Donev–Torquato–Stillinger–Connelly 2004), here with diametral cables as reversed contacts and at second order (Connelly–Whiteley 1996).
- **Recommended wording:** "clean formal strengthening of UnifiedCaging; standard local-jamming notion". Whether the cable-augmented version already appears in print is `[U]`.

---

## Audit-5 — 2C.1 and 2C.2 (arbitrary unit-separated A)

### 5.1 2C.1 `[V]` (analytic)
- **Lifting step.** At the fold step adding rattler p_r with escape w_r strict against the current set S (S₁ plus already-lifted rattlers), choose M_r > max_e |⟨u_e, v(q)⟩| / |⟨u_e, w_r⟩| over p_r's active edges. Every active edge at p_r is then first-order strict.
- **Non-active pairs** are handled by small t, chosen after all the M_r are fixed. So all per-edge release conditions hold on A.
- **sqSum.** If a is non-constant on A, c₄ = ¼∑‖Δa‖² > 0; this includes a ≡ const ≠ 0 on S₁ with a = 0 on rattlers. If a is constant, c₂ = ∑‖Δv‖² > 0 iff v is non-constant.
- **Edge cases.**
  - k = 0: trivial.
  - |S₁| = 1: nontriviality on S₁ is unsatisfiable, so state nontriviality on A.
  - D = 1: a rattler with an active edge has no strict escape (the edge is both strut and cable), so the theorem is vacuous there.
  - Collisions are impossible for small t.
- **N5.1 (must).** M must be **hierarchical per step**, increasing along the fold. **A single uniform M fails** (`a6_lp_toy.py`):
  - Setup: u₁₂ = (1, 0); the round-1 escape w₁ = (0.2, 0.98) is strict against p₂; the round-2 escape w₂ = (1, 0) was computed without p₁.
  - Result: ⟨u₁₂, M·w₁ − M·w₂⟩ = −0.8M for every M, while M₁ = 10, M₂ = 1 gives +1.0.
- **N5.2.** The fold order is the reverse peeling order, and the round-r escape must be strict against **S_r = S₁ ∪ R_r ∪ (later rounds)**, *including* same-round rattlers (this is what C17 Stage 1 actually does). Same-round edges are then fine for any positive M (mutual escapes). The C18 spec's wording "against S₁ ∪ ⋃_{j>r} R_j" is wrong (see M6).

### 5.2 2C.2 `[V]` (analytic)
- Diametral pairs inside S₁ shrink strictly by hypothesis; rattler-incident ones shrink at first order after lifting; struts are preserved; pairs below D stay below D. So there is t > 0 with diam F(t) < diam A and F(t) ∈ separatedSets, hence ¬IsMinimiser.
- **S₁ with no diametral pair** works, but **N5.3:** the S₁-internal strut hypothesis must allow Δv = Δa = 0 (for example the "tight to second order with third order ≥ 0" branch). Otherwise (v, a) = 0 on S₁ is excluded.

---

## Audit-6 — Spec `docs/specs/cycle18_h5_h4_spec.md` v1: **FAIL (do not seal)**

### Blocking
- **B1 — the §1.3 anchor pin kills κ.** The primal LP pins a_a = a_b = 0 on the canonical anchor (a, b) ∈ E_c(S₁) ∖ E⁺. That anchor is itself a tight cable of G_tight, hence one of the LP's cable rows: ⟨p_a − p_b, a_a − a_b⟩ + ‖w_a − w_b‖² ≤ −κ.
  - With the pin this becomes ‖w_a − w_b‖² ≤ −κ, so **κ* ≤ 0**: κ* = 0 if w_a = w_b, infeasible otherwise.
  - The condition `κ* > 1e-7` **can never trigger**, so the closure of Opus `[U]` #8 would return a structural null.
  - Toy reproduction (`a6_lp_toy.py`: 3 collinear points with the middle one pushed sideways, D = 2):

    | Gauge | Toy 1 (w_a = w_b) | Toy 2 (w_a ≠ w_b) |
    |---|---|---|
    | Spec pin (4 equations) | κ* = 0 | infeasible |
    | 3-DOF gauge | κ* = 0.8 | κ* = 0.45 |

  - **Fix:** use the 3-DOF gauge a_a = 0 and ⟨a_b, J(p_b − p_a)⟩ = 0, or no pin at all (the box already bounds the LP, and rigid motions do not enter the constraints).
  - The 4-equation pin **is** valid for the first-order witness LP in §1.2, because the anchor is tight for every unilateral flex and the 4th equation is implied.
  - The second-order system is invariant under w ↦ w + (rigid motion), since the cross terms cancel, so the se(2)⊥ projection is harmless.
- **B2 — exposure disclosure is false for 3 of the 8 gate values (I4.a / I5.c) `[V]`.**
  - **n = 91:** studied in Cycle 9 (`cycle09_n91_{crossover,adversarial,30gon_polytypes,twelve_polytypes}.json`).
  - **n = 125, 126:** in Cycle 14 `census_125_134`, **and** in the committed Cycle 17 H4a jamming census Tier B (`cycle17_h4a_jamming_census.json`). There, n = 125 has 125/125 Stage-1 rattlers; n = 126 has 9 rattlers and nullity 0. Also n = 128, 130, 132.
  - The Cycle 18 Stage-1 brief to Carbon contained the Tier-B jamming summary.
  - So "[63, 126] 100% unexposed" is false, and Gate H4-Null/H4-Death's 8-value set contains 3 exposed values.
  - **Fix:** define the gates on {97, 103, 109, 115, 121} and report 91, 125, 126 as a disclosed-exposed stratum, **or** keep them under an explicit declared waiver with its rationale (prior packings were SLSQP or non-KKT). State that 63–85 are descriptive only (no gate) and that 136 is unexposed but sits in the bridge.
- **B3 — not sealable as written.**
  - §1.3 contains an inline self-correction ("— wait: to stay 100% self-contained …").
  - It also forks the procedure: "LP lift … — or scale v_lift on rattlers by M ∈ {1, 10, 100}".
  - A sealed spec needs one procedure. **Recommend the LP lift.** It is feasible whenever hierarchical escapes exist (N5.1), whereas a uniform M is not guaranteed to work (Audit-5 toy).

### Major
- **M1 — witness LP well-posedness (§1.2).** Answer to 6.2 `[V]`/`[E]`:
  - It is bounded below (L1 ≥ 0) and never unbounded. The optimum is generically degenerate and non-unique, so record the solver, the objective, and a hash of v.
  - It is feasible in exact arithmetic when Stage-1 escapes and E⁺ are correct (sum the per-edge witnesses, then lift rattlers hierarchically).
  - Numerically it **can** be infeasible: E⁺ may contain a spurious edge (σ* just above τ_σ), or a rattler escape may be near-degenerate (δ* ~ 1e-9 forces ‖v_r‖ ~ 1/δ*).
  - Add an outcome `witness_infeasible_all_solvers`, distinct from `solver_unknown`. Define `allow_status2_fallback` as "retry the next solver on status 2, report infeasible if all agree". Log max‖v‖ and the maximum constraint residual.
- **M2 — the Δρ²/ρ² ≤ −1e-12 "genuine" threshold is not scale-aware.**
  - The active-set band is tol = 1e-9 and KKT residuals are ~1e-9. Exact decreases near 1e-12 (e.g. the probe's −2.0e-12 at t = 1e-4) are below what float rounding of a near-KKT point can explain.
  - Conversely, a genuine second-order descent ~κt² at t = 1e-6 falls below 1e-12.
  - Recommend calling a decrease genuine iff:
    - (a) it is an exact decrease at ≥ 2 (preferably 3) consecutive t;
    - (b) Δρ²(t)/t² (or Δ/t for first order) is stable within a factor of 2 across those t;
    - (c) |Δρ²/ρ²| ≥ 10 × max(tol, KKT residual).
- **M3 — §1.3 row set.** The second-order rows should be the **w-tight** set {e ∈ E(S₁) : |(G w)_e| ≤ τ}, including E⁺ edges with (G w)_e ≈ 0 (admissibility allows (G w)_{E⁺} ≥ −1e-9). This matches `Tensegrity2`'s "tight" and 2C.2's hypothesis. Otherwise zero-slack E⁺ struts are unconstrained at second order, and the exact check then fails (false negatives).
- **M4 — direction sampling.** For "100 seeded directions … that are admissible", specify "draw exactly 100, then filter, and report the count". "Draw until 100 are admissible" may never terminate when the admissible cone is thin or empty.
- **M5 — lift magnitude versus the t-ladder.** Rattler cables shrink at first order (−2t·(Gv)) but lengthen at second order (t²‖Δv‖²). Large ‖v_lift‖ (~1/δ*) makes large t fail. Expect and report false negatives at t = 1e-2.
- **M6 — Stage-1 wording.** Replace "escape against S₁ ∪ ⋃_{j>r} R_j" with "against S_r", which is the C17 algorithm and what N5.2 requires.
- **M7 — Part 3B gates and schema.**
  - (a) "S1 == 0" collides with S₁, the core-set name. Use `n_stage1_rattlers == 0` and reuse C17's `completely_unilaterally_jammed`.
  - (b) State whether `is_control` (`curved_hex_ctrl`) runs can be the winner. The prose implies not, but the winner definition does not exclude them.
  - (c) Define "any other strictly unit-separated packing at the same n": only the 6 runs, non-KKT runs too, or archived packings such as the Cycle 9 n = 91 best?
  - (d) Add an explicit **Inconclusive** outcome (neither gate fires). For Death, report "0 jammed among k ≥ 6 evaluable winners, n_unknown = 8 − k".
  - (e) "Exchangeable" is a misnomer for 6 fixed, structurally different seeds.
  - (f) Pin the SLTP and seed-generator code (file + commit) and include it in the seal.
  - (g) I5.d oracle certification: pre-register a regression check that the v4 pipeline reproduces C17 v3.1's Stage-1/2 Tier-A counts, except for the documented fixes.
  - (h) Keep run-level n_unknown accounting for all 108 runs.
- **M8 — runtime `[E]`.** Brute-force exact all-pairs at n = 1057 (558,096 pairs × 7 ε values) in Python `Fraction` costs tens of minutes per run. Use common-denominator integers (coordinates are dyadic after `Fraction(float)`; ε = 10^−k) and set a runtime budget. Part 3B is cheap (n ≤ 136). A 1000-direction Stage-3 LP set, if included, costs about an hour.

### Minor
- **m1.** `Fraction(v / max_norm)` with float division is dyadic, so the integer path applies. Say so in the spec.
- **m2.** Part 3A has no gate, as disclosed. Phrase the `[U]` #8 outcome as "certificate found / not found".
- **m3 (hygiene, outside the spec).** The uncommitted `docs/RESEARCH_PROTOCOL.md` diff adds dispatch and terminal/session-style IDs (I7.d). Run `assay lint` before committing.

---

## Remaining `[U]`
1. The T_ext route's full case closure, as Carbon wrote it (not stated in the brief). It is moot if the G-route is adopted.
2. Whether Groemer 1960 states the exact Oler form.
3. Novelty of the Voronoi ∩ Q_{√3/4} proof route (possible prior presentation in Böröczky Jr., 2004).
4. Whether the cable-augmented local-jamming statement (2B.2) already appears in print.
5. Numerical H1 checks are finite searches: `[V]` for "no counterexample in these families", `[E]` for "the lemma is true". The analytic derivations above are the actual verification.

## Recommended Next Steps
- **Track 1** (`Tensegrity2Local`): proceed now, applying T1–T4 and N5.1–N5.3.
- **Track 2** (`SharpOler`): proceed. Add N1.0 (re-parametrized cap lemmas), N1.1 (straddle lemma), the G-route for vertices, and N2.1 (the convex-hull repair for θ > 172.32°). Use C = 3/16.
- **Track 3:** issue spec v2 fixing B1–B3 and M1–M8, then request a short re-audit (I4.b) before sealing.
