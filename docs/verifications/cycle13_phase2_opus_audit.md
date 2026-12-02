# Cycle 13 Phase 2: Independent Verification Audit (Lean Modules, B1 Gate, Fixed `n = 11` Witness)

**Role:** Verifier (independent audit). Read-only, except for this report.

**Branch:** `research/cycle13`, `HEAD = main = 86b1e4d`. All Phase 2 material is uncommitted: `Erdos103/{UnifiedCaging,VoronoiPacking,Eleven}.lean` are untracked, and `Erdos103.lean` is modified.

**Scripts:**
- My own scripts are outside the repo, under `<local-audit-dir>/c13_phase2_audit/` (`p1`–`p6`, plus `probe_rerun/`).
- Lean axiom and recompile checks were run from a temporary directory outside the repo.
- Python reruns of `probe_n11_caged.py` used a copy in scratch; nothing in the repo was regenerated.

**as_of for every `[V]`:** 2026-11-30 UTC (runs between 12:40Z and 13:45Z).

**Independence (I2.c): L2-reduced.** The proposer is a different model family, but I read the brief's expected numbers and the project scripts before writing my own code. Independence here is *algorithmic diversity*, not blindness:
- the contact-graph enumeration uses a different algorithm and its own canonical forms (§B1b);
- the thrackle code is my own;
- the exactness checks are my own `Fraction` / rational computations.

---

## 0. Verdict

**Lean (Part A) and the fixed witness (Part C): sound.**
- All three new modules build cleanly from source.
- Every new declaration depends only on `[propext, Classical.choice, Quot.sound]`.
- No frozen module changed.
- I found no vacuous hypothesis.

**The B1 gate (≤ 250 graphs) is decisively falsified, and B1 is structurally insufficient, not just too large.**
- I reproduced the project's 1,128 count exactly with an independent algorithm.
- I also found a configuration at exactly `D = D₁₁ < 1147/400` that passes **every** degree filter B1 uses.
- Its contact graph is therefore realisable below the cap. No sound refutation that sees only the graph can eliminate it; only the Route 5 escape-cone condition does.

| Check | Verdict |
|---|---|
| A1 Build, hygiene (0 errors / warnings / `sorry` / `native_decide` / `axiom` in new modules) | **PASS** |
| A2 `#print axioms`: 41 non-private declarations + `polyPerim`, `polyArea` | **PASS** (all ⊆ `[propext, Classical.choice, Quot.sound]`) |
| A3 Frozen v1.0–v1.2 modules, `Solution.lean`, `Challenge.lean` unchanged | **PASS** |
| A4 `UnifiedCaging.lean` (10 theorems, incl. the 2 new degree lemmas) | **PASS** |
| A5 `VoronoiPacking.lean`: `polyPerim`, `polyArea`, `card_le_voronoi_packing` | **PASS WITH NOTES** (correct and non-vacuous, but strictly weaker than Groemer–Oler) |
| A6 `Eleven.lean` (14 theorems + 10 lemmas) | **PASS WITH NOTES** (the `S₃` elimination is not formalized; new theorems are not in the comparator set) |
| B1a Thrackle orbit counts (`m = 5, 6, 7, 8`, `8 \ S₃`) | **PASS**: all 5 reproduced exactly |
| B1b 1,128 minimal `(G1, T03)` orbits and their breakdowns | **PASS**: reproduced exactly; no over- or under-count |
| B1c "≤ 250" tractability gate | **FALSIFIED**, on count *and* on soundness (§B1c) |
| B2 Degree-2 Shor SDP equals 1 on the 9-gon-minus-1 system | **PASS** (exact proof plus rational certificate) |
| C Regenerated witness JSON | **PASS WITH NOTES**: the witness is fixed and exact; 3 stale defects remain in the same artifact |

---

## Part A: Lean 4 formalization

### A1 Build and hygiene — PASS `[V]`

**`lake build`.**
- Completed 7,320 jobs successfully, with outputs up to date.
- The only warnings are the **25 intentional `sorry`s in `Challenge.lean`**, which is the statement file, unchanged from `main`.

**Fresh recompiles from source** (`lake env lean`):

| File | Wall time | Output |
|---|---|---|
| `Erdos103/UnifiedCaging.lean` | 10 s | none |
| `Erdos103/VoronoiPacking.lean` | 27 s | none |
| `Erdos103/Eleven.lean` | 27 s | none |
| `Erdos103.lean` | — | none |
| `Solution.lean` | — | none |

No output means zero errors and zero warnings.

**Forbidden constructs.** I grepped the three modules for:
- `sorry`, `admit`, `native_decide`, `ofReduceBool`, `trustCompiler`
- top-level `axiom`, `implemented_by`, `@[extern]`, `unsafe`, `opaque`
- `set_option maxHeartbeats` / `maxRecDepth`

The only hits are the word "`sorry`-free" inside docstrings. `lakefile.toml` keeps `autoImplicit = false`.

### A2 Axioms — PASS `[V]`

I ran `#print axioms` from an external file that does `import Erdos103`. It covered all **41** non-private declarations of the three modules: 25 `theorem`s, 11 `lemma`s and 5 `def`s. I also ran it on `polyPerim` and `polyArea`.

- Every declaration prints exactly `[propext, Classical.choice, Quot.sound]`.
- The single exception is the integer table `elevenWitnessInt`, which prints `[propext]`.
- This covers the brief's "23 new public theorems" and more.

### A3 Frozen modules — PASS `[V]`

- `git diff main -- Erdos103/ Solution.lean Challenge.lean comparator.json lakefile.toml lean-toolchain lake-manifest.json` touches only `Erdos103.lean`, which gains 3 `public import` lines (`UnifiedCaging`, `VoronoiPacking`, `Eleven`).
- None of the 18 frozen modules is modified.
- The only other tracked changes are in `docs/OUTREACH_DRAFTS.md` and `docs/RESEARCH_PROTOCOL.md` (not Lean).

### A4 `UnifiedCaging.lean` — PASS `[V]`

**Definitions** (verbatim): `unitNeighbors A p = A.filter (q ≠ p ∧ dist p q = 1)`, and `diamPartners A p = A.filter (q ≠ p ∧ dist p q = diam A)`.

**New theorems:**
- **`one_le_unitNeighbor_card_of_h_lt_top`** (`2 ≤ n`, `h n < ⊤`, `IsMinimiser n A`, `p ∈ A`, conclusion `1 ≤ (unitNeighbors A p).card`).
  - This is stronger than the debate's `n ≥ 3`.
  - It is non-vacuous: `exists_isMinimiser` holds for every `n`.
  - Mathematically sound: if `u_deg = 0`, then either `p` has no cable (any direction escapes), or `p` is extreme and the inward direction towards its cables escapes.
- **`unitNeighbor_card_le_three_of_extremePts`** (`IsSeparated' 1 A`, `v ∈ extremePts A`, conclusion `≤ 3`).
  - Correct statement: the unit neighbours lie in an open half-plane with pairwise angular gaps of at least 60°.
  - There are no extra hypotheses.

**Earlier Route 5 theorems:** the 8 statements are unchanged in meaning from my Phase 1 review. The cone escape uses struts `⟨p − q, w⟩ ≥ 0` and cables `⟨q − p, w⟩ > 0`. The quadratic-arc collinearity condition is `p − q_s = (1/diam)(p − q_c)`.

### A5 `VoronoiPacking.lean` — PASS WITH NOTES `[V]`

**Definitions.**
- **`polyPerim P = Σᵢ dist (P.v i) (P.v (cyclicNext i))`**, where `cyclicNext i = (i + 1) % m`. This is exactly the perimeter of the closed `m`-gon: `m` edges, the wrap-around edge included.
- **`polyArea P = Σ_{k < m−2} det2 (v_{k+1} − v₀, v_{k+2} − v₀) / 2`**. This is the fan triangulation from `v₀`.
  - There are exactly `m − 2` triangles, `(v₀, v₁, v₂) … (v₀, v_{m−2}, v_{m−1})`, so there is no off-by-one.
  - `det2 u v = u₀v₁ − u₁v₀`.
  - `CyclicPoly` enforces counterclockwise order (`det_edge_pos > 0`), and `Eleven.cyclicPoly_det_triple_pos` proves every fan determinant positive. So `polyArea` is the true (unsigned) area; there is no sign flip.
  - Numerically, `polyArea` and `polyPerim` match `ConvexHull.volume` and `ConvexHull.area` to `1e−9` on all test sets (`p4_packing_sanity.py`).

**Hypotheses** of `card_le_voronoi_packing`: `IsSeparated' 1 (A : Set Plane)` (the same `ℝ≥0∞` separation predicate used by `separatedSets`; `Eleven` passes `hA.2` straight in) and `P : CyclicPoly (extremePts A) m`.
- `CyclicPoly` carries a `perim_le` field (the Reinhardt bound), but `BezdekFodor8.exists_cyclicPoly` discharges it for every strictly extreme set of size ≥ 3.
- So the hypothesis is satisfiable whenever `A` has at least 3 extreme points. **It is not vacuous, and there is no type mismatch.**

**Note 1: weaker than Groemer–Oler.**
- The proved bound is `N ≤ (2/√3)·A + (1/√3)·P + 1`. Groemer (1960) / Oler give `N ≤ (2/√3)·A + (1/2)·P + 1`. Since `1/√3 ≈ 0.577 > 0.5`, the Lean theorem is **strictly weaker**: a valid "Groemer–Oler-type" bound, not the inequality itself.
- On triangular-lattice hexagons (`k = 1..8`), Groemer is tight (slack `+0.000`) while the Lean bound has slack `0.0774·P`. On the `D₁₁` configuration the slacks are 1.834 (Lean) vs 1.145 (Groemer).
- No counterexample appeared on any test set; the minimum slack was 0.464.
- Consequence: the theorem **suffices for `m = 4`**. There `2A + P < 17.01 < 10√3 = 17.32`, as used in `five_le_card_extremePts_of_diam_le`. It is weaker than the debate's "Oler RHS" figures for `m = 5..7`, which used the coefficient 1/2.
- Docstrings should not call it "the" Groemer–Oler inequality.

### A6 `Eleven.lean` — PASS WITH NOTES `[V]`

**Witness and `minDiam_eleven_le` (`minDiam 11 ≤ 1147/400`).** I checked the integer table independently, in exact rationals over `Q = 500000`:
- 11 distinct points;
- `min d² = 250001000001/250000000000 = 1.000004…`;
- `max d = 2.86746338 ≤ 2.8675`, with slack in `d²` of `2.1·10⁻⁴`.

The Lean proof uses kernel `decide` on integers (no `native_decide`). The witness is self-contained and does not depend on the probe JSON.

**Trigonometric bounds** (true, checked numerically):

| Lemma | Value | Bound |
|---|---|---|
| `sin(π/18) < 200/1147` | 0.173648 | 0.174368 |
| `sin(π/24) < 150/1147` | 0.1305262 | 0.1307759 (tight but correct) |
| `sin(π/8) < 0.383` | 0.382683 | 0.383 |

**Statements reviewed.**
- `card_extremePts_le_eight_of_diam_le`, `four_le…`, `five_le_card_extremePts_of_diam_le`, `card_extremePts_mem_Icc_of_minimiser` (`5 ≤ |E| ≤ 8`), `polyArea_four_le_half_diam_sq`, `dist_le_diam_sub_two_div_of_extreme`.
  - Hypotheses are exactly as advertised.
  - Minimiser-based statements are non-vacuous via `exists_isMinimiser`.
- **`abs_inner_crossing_diam_chords_le`.** The bound `D² − 2 + 1/(2D²)` equals `D²·cos(4 arcsin(1/(2D)))` exactly. This matches my Phase 1 tight crossing-angle value of 40.168°.
- **`lens_chain_perim_le` / `cyclicPoly_diam_arc_perim_le`.**
  - The bound is `2(k+2)·D·sin(π/(3(k+2)))`.
  - For `k = 6` it is `2.0884·D`, which is at least the true tight maximum `12 D sin(π/18) = 2.0838·D` (Phase 1). So it is consistent, and only slightly lossy.
  - At `D = 1147/400` it gives exactly `16·150/400 = 6` with strict `<`. For `k = 7` it gives 5.992 < 7.
  - Hence `no_step1_or_step2_diam_chord_of_eight` is correctly derived. Its hypotheses are consecutive distances ≥ 1, diameter ≤ `D`, and `D ≤ 1147/400`.
- `cyclicPoly_det_triple_pos`, `no_disjoint_noncrossing_diam_chords`, and `diam_chords_alternate_of_disjoint` are the standard convex-polygon and diameter-graph facts, stated with correct index arithmetic modulo `m`.

**Note 2: `S₃` elimination not formalized.**
- The 13b debate's Action 1 includes the analytic `S₃ = {(0,3),(1,6),(2,7)}` elimination of `T00` and `T01`. `Eleven.lean` contains **no such theorem**.
- Numerically it holds: the minimum `D` over convex 8-gons with cables `S₃ = D` and all pairs in `[1, D]` is **2.8793852416 = 1/(2 sin(π/18))** (542 feasible of 600 starts; `p3_sdp_s3.py`).
- So the "11 surviving orbits" premise is `[V]`-numerical but **unformalized**.

**Note 3: no multi-kernel replay yet.** `Challenge.lean` and `Solution.lean` are unchanged, so none of the new theorems is replayed by the multi-kernel comparator yet. They are checked by the standard Lean kernel only. If the 6-kernel standard is wanted for v1.3, they must be added to the Challenge/Solution pair.

---

## Part B: B1 contact-graph and SOS gate

### B1a Thrackle orbit counts — PASS `[V]` (`p1_thrackles.py`, own code)

"Minimal" means every chord has a degree-1 endpoint. That is equivalent to inclusion-minimal spanning, which is the project's test.

| Case | Spanning / minimal (mine) | Claimed |
|---|---|---|
| `m = 5`, steps {1,2} | 7 / 2 | 7 / 2 ✔ |
| `m = 6`, steps {1,2,3} | 14 / 4 | 14 / 4 ✔ |
| `m = 7`, steps {2,3} (no step 1) | 19 / 3 | 19 / 3 ✔ |
| `m = 8`, steps {3,4} | 20 / 4 | 20 / 4 ✔ |
| `m = 8`, steps {3,4}, no `D₈`-image of `S₃` | 11 / 2 (`T02`, `T03`) | 11 / 2 ✔ |

*Context:* with step 1 allowed, `m = 7` would give 25 / 4. The step-1 exclusion for `m = 7` is the project's premise; I did not re-prove it here.

### B1b Inclusion-minimal planar `(G1, T03)` graphs — PASS `[V]` (`p2_b1_enum.py`)

**Specification**, as in the probe:
- cables exactly `T03`, so every hull vertex has `c = 1` and every interior vertex `c = 0`;
- `G_E ⊆ C₈`;
- hull `u ∈ [2, 3]`; interior `u ∈ [3, 6]`;
- `K₄`-free and `K_{2,3}`-free;
- planar together with `C₈` and an outer apex;
- side separation;
- inclusion-minimal with respect to the lower degree bounds.

**My algorithm** differs from the project's:
- exhaustive and **hull-first**, over **all 256** subsets `G_E` and **all 8** interior graphs;
- no orbit representatives and no symmetry breaking;
- degree and minimality filters vectorised;
- `D₈ × S₃` canonical forms computed by my own code (96 maps).

**Result: 1,128 orbits.**
- By number of interior edges: `{0: 139, 1: 580, 2: 355, 3: 54}`.
- By `|E(G1)|`: `{13: 396, 14: 711, 15: 21}`.
- **This matches the project's numbers exactly.**
- Orbit–stabiliser check: the orbit sizes sum to 101,736, which equals the number of labelled admissible graphs. So the canonicalisation is consistent, with no over- or under-count from symmetry.

**Filter audit** (labelled graphs):

| Stage | Count |
|---|---|
| Degree-minimal | 1,575,696 |
| Rejected: `K_{2,3}` | 177,540 |
| Rejected: non-planar | 1,296,420 |
| Rejected: `K₄` (after `K_{2,3}`) | 0 |
| Rejected: side separation | **0** |
| Admissible | 101,736 |

- **Side separation is vacuous** under `G_E ⊆ C₈`. A hull vertex with no interior neighbour has `u ≥ 2` from hull edges only, so it has both `v ± 1`, one on each side.
- Re-checking minimality with side separation included changed nothing: 0 removable edges.
- So there is no bug in the project's backtracker; its symmetry breaking (`mk0 ≤ mk1 ≤ mk2` per the `S₃`-stabiliser of each interior graph) and its pre-filters are sound.

### B1c The "≤ 250" gate — FALSIFIED, on count and on soundness

**1. Count `[V]`.**
- 1,128 > 250 for the **single** cable graph `T03`-exact with `G_E ⊆ C₈`.
- This is a lower bound for `m = 8`. Every minimal graph in this sub-family must be refuted, and chord struts, the other 10 surviving cable orbits (including `T02`), and `m = 5..7` can only add more.
- *Caveat:* the count depends on the filters. Stronger cheap and sound filters (angles, faces) could lower it. Whether they could reach ≤ 250 is `[U]`, and it is moot given point 2.

**2. Soundness `[V]` — the decisive finding** (`p5_d11_degree_admissible.py`, `p6_d11_detail.py`).
- Slide the `D₁₁` rattler to its triple pocket corner. This gives an 11-point unit-separated set with `D = D₁₁ = 2.86745450037 < 1147/400`:
  - hull size 8, 14 struts, 7 cables;
  - cable orbit `((0,3),(0,4),(0,5),(1,5),(2,5),(2,6),(3,7))`. This contains `T03`, contains no `S₃`, and is spanning with steps {3,4}, so it is **one of the 11 surviving orbits**.
- It satisfies **every** degree condition used by B1:
  - all hull vertices: `c ≥ 1`, `1 ≤ u ≤ 3`, `u + c ≥ 3`, with `(u, c)` ∈ {(1,2), (2,1), (2,1), (2,1), (2,2), (2,3), (1,3), (2,1)};
  - all interior vertices: `c = 0`, `u = 5, 5, 4`.
- It fails **only** the Route 5 cone condition. One hull vertex (the rattler) has `u = 2, c = 1` and a blocking-vector gap of **199.96° > 180°**, so it escapes.
- **Its contact graph `(G1, G_D)` is realisable below the cap, so no sound "graph is not realisable for `D ≤ 1147/400`" certificate (SOS, algebraic, or anything else) can eliminate it.**
- Any workable B1 must therefore encode the **no-escape (positive-span) condition**. That requires multipliers `λ ≥ 0` with `Σ λ_j b_j = 0`, which is bilinear in the coordinates. Contact-graph degrees alone are not enough.
- This is consistent with my Phase 1 finding: the `T03` uncaged minimum is exactly `D₁₁`.

**3. Mechanism.** The rattler's pocket corner is a configuration in which degree data mimics caging. The gap is a sign condition, not a degree condition, and B1's filter does not see it.

*Abduction (I3):*
- **Tolerance artifact — killed.** The contacts are exact circle intersections on the (Phase 1 Krawczyk-certified) `D₁₁` core, with `min d − 1 = −1·10⁻¹⁶` and `D − D₁₁ = 2·10⁻¹⁵`.
- **Selection — killed.** The property depends only on the configuration, not on how it was found.
- **Genuine structural insufficiency — confirmed.**

### B2 Degree-2 Shor SDP — PASS `[V]` (`p3_sdp_s3.py`)

**Exact proof that `D_SDP = 1`.**
- *Lower bound.* Every cable satisfies `d² = D²`, and every pair satisfies `d² ≥ 1`, so `D² ≥ 1`.
- *Upper bound.* The centred Gram matrix `G = ½(I − J/8)` has eigenvalues ½ (×7) and 0, so it is PSD. Its rows sum to zero, and it gives **every** pairwise `d² = 1` (checked in exact rationals). That is the regular 7-simplex in ℝ⁷, so `(G, D² = 1)` is feasible.
- Hence `D_SDP = 1` exactly. The project's `1.00000000` is correct.
- The same argument shows that **any** relaxation whose constraints touch only pairwise squared distances returns 1, whatever the contact graph.
- This includes order-1 Lasserre on the 2D coordinates: take `X = blockdiag(G, 0)`.
- **Cause:** the relaxation drops `rank ≤ 2`. ✔

**True 2D minimum** of the same 8-vertex system (7 struts, 7 cables, all pairs in `[1, D]`): **2.8793852416 = 1/(2 sin(π/18))**, both with convexity (529/600 feasible) and without it (520/600) ✔.

"Degree-4 / rank-2 SOS is *necessary*" is supported. Whether degree 4 *suffices* is `[U]`. By B1c(2), no realisability-only certificate can work for the `D₁₁`-type graphs in any case.

---

## Part C: Regenerated `cycle13_n11_diagnostics.json` — PASS WITH NOTES `[V]`

**Fix confirmed.**
- `probe_n11_caged.py:199` now stores `int(p * Q)`. This is exact, because each `p` is `Fraction(k, Q)`.
- Reading `rat_pts_num / rat_Q` (`Q = 10⁷`) gives **11 distinct points**.
- Exact `min d² = 1 + 1.6665·10⁻⁷ ≥ 1`.
- `max d = 2.86745488`, which is ≤ `1147/400` **and** ≤ `2867455/10⁶`.
- The stored floats `rat_min_d2` and `rat_max_d` match the exact values.
- **This resolves the Phase 1 defect V3.**
- A clean rerun of a scratch copy (5 s) reproduces the JSON **content identically**.

**Remaining defects.**
1. **`m8_orbits` values are not minima** (20 SLSQP starts):

   | Orbit | JSON `min_D` | Actual minimum (Phase 1, 300 starts, same problem with strict `1e−4` convexity margins) |
   |---|---|---|
   | `T00` | 2.9604 | 2.9493 |
   | `T01` | 2.9753 | 2.9476 |
   | `T02` | 2.9138 | 2.8794 |
   | `T03` | 2.8701 | 2.86745450 = `D₁₁` |

   - The JSON's `T03` "margin +0.002688" is **false**.
   - The probe's own constraints (non-strict convexity) relax mine, so its true minimum is ≤ `D₁₁`.
   - `T03` has no positive uncaged margin: about `−5·10⁻⁷` against 2.867455, and `+4.6·10⁻⁵` against `1147/400`.
   - Fix: delete these values or label them "not certified".
2. **`corners`**: entries `(2, 7)` and `(6, 7)` are the same point (the triple corner), and the strut-only corner is missing (Phase 1 V4).
3. **Stale text** in `probe_n11_caged.py`: lines 11, 13 and 411 say "10 surviving orbits", but the code enumerates 4. The comment at line 133 says `Q = 10^6`, but the code uses `Q = 10**7`.

---

## Ledger summary and open unknowns

**`[V]` (as_of 2026-11-30 UTC):** A1–A6, B1a, B1b, B1c(1–2), B2 and C as scoped above.

**Open `[U]`:**
- whether cheap sound geometric filters could shrink the 1,128 count;
- whether degree-4 SOS suffices for any graph;
- multi-kernel (lean4lean / nanoda) replay of the new theorems;
- a formal proof of the `S₃` elimination;
- the `m = 7` step-1 exclusion premise.

**Recommendation.**
- Merge Part A as an analytic **v1.3.0** foundation, with two doc fixes:
  - name the packing bound "Groemer–Oler-type (perimeter coefficient 1/√3)";
  - add the new theorems to `Challenge`/`Solution` if the multi-kernel standard applies.
- **Do not pursue B1 as specified.** Any future `n = 11` attempt must encode the Route 5 no-escape condition (sign/multiplier constraints), not contact-graph degrees.
- Fix or annotate the three remaining artifact defects in Part C.
