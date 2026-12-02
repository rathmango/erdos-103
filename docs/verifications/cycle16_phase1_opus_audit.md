# Cycle 16 Phase 1: Independent Audit (H1 HullDefectScaling, H2 LatticeSecondOrder, H5 Spec)

**Role:** Verifier. Read-only: no tracked file was modified.

**Scripts:** `<local-audit-dir>/c16_phase1_audit/`:
- `p1_h1h2.py`, `p1b.py`: support-function identities, area and cubic bounds, constants, Pick.
- `p3_a2.py`, `p3b_cliffs.py`: pure-A₂ benchmarks and cliff screen.
- `a2_disk_screen.json`: screen output.

**as_of:** 2026-12-01 UTC.

**Independence:** L2. I re-derived everything from first principles, after reading the debate.

## Verdict

| Part | Verdict |
|---|---|
| **1. H1** | **PASS WITH NOTES.** Every mathematical step re-derived and numerically confirmed. Notes are Lean API and wording issues. |
| **2. H2** | **PASS WITH NOTES.** The `w'³` inequality holds, with the telescoping sign as corrected in the brief. All constants are exact. The Pick steps are correct, but the triangle case **requires** the bounding-box case with a vertex strictly inside the box. Pick is not in Mathlib, so the effort estimate is optimistic. |
| **3. H5 spec** | **FAIL as written.** The pure-A₂ baselines are wrong at 4 of 5 sizes (468, 662, 876, 1045), so those are not cliffs; `n = 876` has `c_n(A₂) = +0.274`, not +0.079. With the verified replacement sizes and the notes below, the spec becomes **PASS**. |

---

## Part 1: H1 (`HullDefectScaling.lean`)

### [H1-Math-1] — all correct

1. **Edge-angle convention.** The edge vector is `ℓ_i · tVec(α_i)` and the outward normal is `uVec(α_i)`, since `uVec` is `tVec` rotated by −90°.
   - On `(α_{i−1}, α_i)` the support vertex is `v_i`, so `h = ⟨v_i, u⟩` and `h' = ⟨v_i, tVec θ⟩`. (The debate's "`w_i` on `(α_i, α_{i+1})`" means `w_i = v_{i+1}`; keep that shift consistent in Lean.)
   - At `α_i`, `h'` jumps by `⟨v_{i+1} − v_i, tVec α_i⟩ = ℓ_i`.
2. **Area identity.** On each piece `h'' = −h`, so `∫(h² − h'²) = −[h h']`. Summing the jumps gives `Σ h(α_i)·ℓ_i`.
   - Since `ℓ_i·⟨v_i, u(α_i)⟩ = det2(v_i, v_{i+1})`, the sum is the shoelace sum, `= 2·polyArea P`.
   - This needs a small fan-to-shoelace lemma, because `polyArea` is defined as a fan from `v₀`.
   - `[V]` Quadrature on 165 polygons agrees with `2A` to a relative error ≤ 8·10⁻⁵, the quadrature error itself.
3. **Even/odd split.** Write `w = h(θ) + h(θ+π)` and `g = (h(θ) − h(θ+π))/2`.
   - The cross terms vanish because `w·g` and `w'·g'` are π-antiperiodic.
   - So `2A = (1/4)∫(w² − w'²) + ∫(g² − g'²)`.
4. **Wirtinger step.**
   - Choose `θ₀` with `g(θ₀) = 0` by the intermediate value theorem, since `g(θ+π) = −g(θ)`.
   - **Identity `[V]`:** with `g = sin(t)·ψ`, `g'² − g² = sin²·ψ'² + (cot t · g²)'`. Here `cot·g² = cos·sin·ψ²`.
   - `cot·g²` is continuous across the breakpoints of `g'`, because `g` is continuous.
   - Because `g` is Lipschitz with `g(0) = 0`, the boundary terms `cot(ε)·g(ε)² = O(ε)` vanish as `ε → 0`.
   - So `∫(g'² − g²) ≥ 0` on each half-period.
   - `[V]` Numerically, `2A − ¼∫(w² − w'²) ≤ 0` holds on all test polygons, with **equality for centrally symmetric polygons** (`g ≡ 0`, e.g. the regular hexagon).
5. **Arc integration.** On each merged arc, `w = R_k cos(θ − γ_k)`, where `R_k = |v_a − v_b| ≤ D` and `0 ≤ w ≤ D` (the width).
   - `∫(w² − w'²) = R_k²·sin Δ_k·cos(β_{k+1} + β_k − 2γ_k) ≤ D²·sin Δ_k` ✔ (`sin Δ_k ≥ 0`).
   - **`r' ≥ 2` always for `m ≥ 3`:** antiparallel edges merge at most in pairs. That rules out the degenerate `sin π = 0` case.
   - **Jensen** (`sin` is concave on `[0, π]`): `Σ sin Δ_k ≤ r'·sin(π/r')`. ✔
   - **Monotonicity:** `k ↦ k·sin(π/k)` is increasing (`[V]` for `k = 3…200`; analytically, `sin x / x` decreases).
6. **Conclusion.** `polyArea P ≤ (m/4)·sin(π/m)·D² ≤ (π/4 − π³/(32m²))·D²`.
   - **`[V]`** The bound holds on all test polygons: minimum relative slack +2.4·10⁻⁴, at the regular 101-gon.
   - The second inequality holds for every `m = 3…10⁴`. Analytically, `sin x ≤ x − x³/6 + x⁵/120` needs `m² ≥ π²/5`.

### [H1-Math-2] — all correct, with API notes

- **`minDiam n ≤ √((2√3/π)·n)` for all `n`.** Direct from `Bridge.pi_div_four_mul_minDiam_sq_le` (public). So `c_n ≥ 0` ✔.
  - The averaging argument behind it produces an **A₂ subset**, so `c_n(A₂) ≥ 0` too. Together with H2, `c_n(A₂) → 0` from both sides.
- **`polyPerim P ≤ πD`.** From `CyclicPoly.perim_le` (`Σ ≤ 2mD·sin(π/2m)`) and `sin x ≤ x` ✔.
- **Non-collinearity for `n ≥ 3`.** A collinear unit-separated set has `D ≥ n − 1`, and `(n − 1)² > (2√3/π)·n` holds for `n ≥ 3` (`[V]` for `n ≤ 10⁵`; it fails at `n = 2`, as expected) ✔.
  - **Lean:** a general `3 ≤ (extremePts A).card` lemma for non-collinear finite sets is needed. `three_le_card_extremePts_of_plateau` covers only `(n+1)`-minimisers with `n ≥ 4`.
- **Constant.** `16(1 + √3/π)/π² = 2.5149196…` ✔.
  - Derivation: `(π/(2√3))·D² ≤ n ≤ (2/√3)·A + (1/√3)·πD + 1`, with `A ≤ (π/4 − π³/(32m²))·D²`. This gives `D² ≤ (16m²/π²)·(D + √3/π) ≤ 2.515·m²·D` for `D ≥ 1`. So `D ≤ 3m²` ✔.
  - Then `n ≤ 3.72·D²` gives **`m ≥ 0.41·n^{1/4}`** for all `n ≥ 3` (explicit `c₀ ≈ 0.41`).
- **`|E_D| ≥ m/2`.** `Release.exists_diam_partner_of_frontier` needs `2 ≤ n`, `h n < ⊤`, `IsMinimiser`, **`¬Collinear`** (supplied by the bullet above), `x ∈ A` and `x ∈ frontier`. There is no other hidden hypothesis ✔.
  - **Citation fix:** `frontier_eq_extremePts_of_h_lt_top` lives in **`UnifiedCaging.lean`** (`Erdos103.`), not `Tensegrity`.
  - Only `extremePts ⊆ frontier` is needed, and that holds without `h < ⊤`. The PlateauCollapse helper for it is `private`.
- **`DefectBridge` upgrade to `m ≥ 5` ✔.**
  - The existing chain is: `k ≤ 3sM` (`a2_defect_extreme_bound`, no `s ≤ D` needed), `M²⁵⁰ ≤ C₀·D⁶`, `s^m ≤ n ≤ 25D²` (needs `2s ≤ n`; for `m = 5` this still follows from `s⁵ ≤ n` and `n ≥ 1000`).
  - The new step is `D ≤ 3k² ≤ 27·s²·M²`.
  - So `D²⁵⁰ ≤ 27²⁵⁰·(s⁵)¹⁰⁰·(M²⁵⁰)² ≤ C·D^{200+12} = C·D²¹²` ✔.
  - In general it works iff `4/m + 12/250 < 1`, i.e. `m ≥ 5` (`m = 4` fails: `1.048 > 1`).
  - `s ≤ D` still holds at `m = 5` (`D³ > 25` for `D ≥ 5`), though it is no longer needed: H1's `D ≤ 3k²` replaces the `s ≤ D`-dependent polar bound `D ≤ 192k⁴`.
  - **Lean:** H1 counts the Finset `BezdekFodor8.extremePts`, while `DefectBridge` counts Mathlib `extremePoints` of the hull (`Ef`). A bridging lemma that the two have equal cardinality for finite sets is needed.

### H1 Lean engineering notes

1. **Private APIs.** `VoronoiPacking.cyclicPoly_edge_angles`, `convexHull_subset_fan_triangles` and `volume_convexHull_le_polyArea`, and `PlateauCollapse.mem_frontier_of_mem_extremePts_finset`, are all **`private`**. They cannot be imported, and the frozen-module rule forbids exposing them. Either re-derive them (the public `BezdekFodor8.exists_edge_angles` works for a `CyclicOrder`) or copy the proofs.
2. **Integrals.** Use `intervalIntegral` with FTC on each arc (`integral_eq_sub_of_hasDerivAt`) and `integral_nonneg` for the `sin²·ψ'²` term. Define `h` and `w` piecewise from the edge angles rather than through `max`.
3. **Wording.** "Zero-measure" is inaccurate: interval integrals are Lebesgue integrals. "Zero-`BoxBM` / zero-`volume`" is accurate.
4. **Jensen.** Use `StrictConcaveOn` for `sin` on `[0, π]` with `ConcaveOn.le_map_sum`.

---

## Part 2: H2 (`LatticeSecondOrder.lean`)

### [H2-Math-1] `w'³` inequality — correct; the sign as written in the brief is right

- **Starting point.** From H1, `(π/4)·D² − A ≥ (1/8)∫(D² − w²) + (1/8)∫w'² ≥ (1/8)∫w'²`, using `0 ≤ w ≤ D` ✔.
- **Second derivative.** `w'' = −w` on each arc, with `w ≥ 0`. Hence `(w'³)' = −3w·w'² ≥ −3D·w'²` ✔.
- **Telescoping.** Per arc, `w'(β_{k+1}⁻)³ − w'(β_k⁺)³ ≥ −3D∫w'²`. Summing cyclically gives **`Σ_k [w'(β_k⁺)³ − w'(β_k⁻)³] ≤ 3D∫w'²`** ✔.
- **Jumps.** `J_k = Σ_{α_i ≡ β_k (mod π)} ℓ_i ≥ 0`. Each edge appears at exactly two angles in `[0, 2π)` (at `α_i` and `α_i + π`), which is the factor 2.
- **Cube bounds.** `b³ − a³ = (b − a)·(¾(a + b)² + ¼(b − a)²) ≥ (b − a)³/4` ✔, and `(Σℓ)³ ≥ Σℓ³` ✔.
- **Result.** `Σ J³/4 ≥ ½Σℓ³`, so `∫w'² ≥ Σℓ³/(6D)` and **`(π/4)·D² − A ≥ Σℓ_i³/(48D)`** ✔.
- **`[V]`** It holds on all 165 adversarial polygons: regular `m = 3…101`, acute and obtuse triangles, a skinny quadrilateral, a parallelogram and a hexagon with antiparallel edges, and random hulls. The deficit is at least **5×** the bound (1/48 is far from tight). The step `(1/8)∫w'² ≥ Σℓ³/(48D)` is nearly tight for large regular polygons (`a = −b` and `w ≈ D`).

### [H2-Math-2] Pick, shells and constants

- **(a) Right-triangle involution:** `2|T ∩ ℤ²| = WH + W + H + gcd(W, H) + 2`. `[V]` brute force for `W, H ∈ 0…8`, including the degenerate `W = 0` or `H = 0` case (`gcd(W, 0) = W`) ✔.
- **(b) General triangles via the bounding box: both cases are required.**
  - Each side of `R` contains a vertex, so by pigeonhole some vertex is a corner.
  - **Case I:** two vertices at opposite corners. The third can lie **strictly inside `R`**; `[V]` 585 of 3,000 random lattice triangles do this, e.g. `(0,0), (4,4), (1,3)`. Then `R \ T` = the other half-triangle + 2 right triangles + 1 rectangle.
  - **Case II:** one corner vertex, with the other two on the two far sides (possibly at adjacent corners). Then `R \ T` = 3 right triangles.
  - The classification is exhaustive, and shared boundary segments need inclusion–exclusion.
  - `[V]` Pick's formula `|T ∩ ℤ²| = A + b/2 + 1` showed **0 failures** on 3,000 random triangles.
- **(c) Fan indicator.** It holds with **equality** (not just ≤) on all of `P`:
  - at `v₀`: `(m − 2) − (m − 3) = 1`;
  - on a diagonal `d_k \ {v₀}`, including its far endpoint `v_{k+1}`: `2 − 1`;
  - at `v₁`, `v_{m−1}`, on edges and in interiors: 1;
  - outside `P`: 0.

  It needs strict convexity, which `CyclicPoly` provides. Summing it yields Pick for `P` exactly.
- **(d) Lattice facts and constants.**
  - The A₂ ≅ ℤ² map scales area by `√3/2`; `ℓ_i = b_i·g_i`; edge directions are distinct (strictly increasing angles), so the primitive vectors are distinct (`u` and `−u` count separately) ✔.
  - **Per edge:** `max_{b>0} (b/2 − g³b³/(24√3·D)) = (2·3^{1/4}/3)·D^{1/2}·g^{−3/2} ≈ 0.87738·D^{1/2}·g^{−3/2}` `[V]` ✔.
  - **Dyadic shells.** The `R ≤ D^{1/3}` shells contribute `Σ c·R²·D^{1/2}·R^{−3/2} ≲ D^{2/3}`. The `R ≥ D^{1/3}` shells contribute `(πD/R)·D^{1/2}·R^{−5/2} ≲ D^{2/3}`, using perimeter ≤ πD. **No Jarník needed** ✔.
  - **Collinear case:** `|S| ≤ D + 1` ✔.
  - **General unit-separated lattices:** use `Lattice.sqrt_three_div_two_le_covolume` (`det ≥ √3/2`). Shell counts are uniform through the disjoint-half-disk packing bound. So `limsup c_n(Λ) ≤ 0` holds uniformly ✔.

### H2 Lean notes

- **Pick's theorem is not in Mathlib.** Triangle Pick with both bounding-box cases, inclusion–exclusion and the fan telescoping is realistically **300–500 lines by itself**. The ~500-line estimate for all of Track 2 is optimistic. Plan for 800–1,200 lines, or split it into a `Pick.lean`.
- **Upper bound may suffice.** Only `|P ∩ ℤ²| ≤ A + b/2 + 1` is needed, but I see no route to it that is materially simpler than exact Pick.
- **Shell counts.** Use the packing bound `#{u ∈ Λ : |u| ≤ R} ≤ 4(R + ½)²` rather than exact counts.

### Novelty and attribution (for honest docstrings)

- **Classical:** `c_n ≥ 0` (lattice averaging; already in `Bridge`); `polyPerim ≤ πD` (Rosenthal–Szász style, here via Reinhardt's perimeter bound); the support-function/Wirtinger method (Hurwitz 1902, Bonnesen–Fenchel); Pick (1899).
- **The area bound `(m/4)·sin(π/m)·D²`** is a weakened, all-`m` relative of Reinhardt's sharp odd-`m` bound. Label it "elementary; to our knowledge not stated in this form".
- **Probably new, `[U]`:**
  - the `Σℓ³/(48D)` polygonal isodiametric deficit;
  - the elementary (Pick + cubic deficit + shells) proof of `|S| ≤ (π/(2√3))·D² + O(D^{2/3})`. The statement is folklore-adjacent (Jarník, Andrews, Bárány).
- **Project-internal:** `m = Ω(n^{1/4})` for minimisers, and the DefectBridge `m ≥ 5` upgrade.
- **Remove** the debate's unverified "90× sharper" phrase.

---

## Part 3: H5 spec (`docs/specs/cycle16_h5_scaling_spec.md`)

### Pure-A₂ baselines — FAIL

**Method.** My own search covered:
- 196 shifted disks;
- greedy diameter-endpoint peeling (`K = 12, 30`);
- rotated, shifted constant-width Reuleaux-3/5/7 gauge cuts (`ε ∈ {0.01, 0.025, 0.045}`).

Disk-cut diameters were recomputed **exactly** as integer A₂ norms.

| `n` | Spec `D_A₂` (`c_n`) | **This audit `D_A₂`** (`D²`) | **`c_n(A₂)`** | Status |
|---:|---|---|---:|---|
| 331 | 19.000000 (+0.104) | 19.000000 (361) | +0.1044 | ✔ cliff |
| 468 | 22.605309 (+0.111) | **22.516660 (507)**, via peel | **+0.1999** | ✘ not a cliff |
| 662 | 26.907248 (+0.111) | **26.888659 (723)**, plain disk | **+0.1291** | ✘ (the spec missed even the best disk) |
| 876 | 31.000000 (+0.079) | **30.805844 (949)**, plain disk | **+0.2735** | ✘✘ **not a cliff** (D² = 949 is reached already at `n = 867`) |
| 1045 | 33.867388 (+0.078) | **33.778692 (1141)**, plain disk | **+0.1665** | ✘ |

The spec's claim that pure-A₂ disk cuts are "suppressed to `c_n(A₂) ≤ +0.12`", and its statement "beating pure-A₂ by > +0.24", are false at 876 and 1045.

**Replacement cliffs (`[V]`, all survive the full search):**

| `n` | `c_n(A₂)` |
|---:|---:|
| 331 | 0.1044 |
| **506** | 0.1049 (`D² = 553`) |
| **697** | 0.1003 (763) |
| 746 | 0.0975 (817) |
| **902** | 0.1048 (988) |
| **1057** | 0.0955 (1159) |

**Recommended set: `{331, 506, 697, 902, 1057}`.**
- Cliff depth is uniform (0.095–0.105), which removes a confound in the original set: its A₂ baselines varied (0.104, 0.200, 0.129, 0.274, 0.167).
- `0.92·n^{−1/6}` = 0.3498, 0.3259, 0.3090, 0.2960, 0.2882.
- The `max_iter` schedule can stay (500…1300).
- **Caveat:** my search is heuristic; an even better A₂ subset may exist. Seal the baseline script and its output with the spec.

### Methodological notes

1. **Asymmetry of the verdicts.** `c_n^best` is a certified **lower bound**, so `bounded_away` is rigorous evidence. `decay` is not, because under-optimisation grows with `n` and biases toward "decay". Keep the label `decay_consistent…`, and add an effort-sensitivity check before any decay claim. For example: at the largest `n`, run 8 extra seeds; require that the best `c` does not improve by more than 0.01.
2. **Cliff-depth control.** Report `c_n^best − c_n(A₂)` at every `n`. Pre-register the thresholds on the corrected `n` values: `bounded_away` at ≥ 0.320 for `n = 902, 1057`; `decay` at ≤ 0.295 / 0.285.
3. **Validity gate.** In Cycle 15 every run stopped on `r_min`; none reached `max_iter`. So "stop_reason ≠ max_iter" is vacuous. Require KKT plus a final trust radius < 1e−10.
4. **Finite-move test.** A single `ε = 1e−6` misclassifies both pockets smaller than 10⁻⁶ and second-order escapes. Use a ladder `ε ∈ {1e−2, …, 1e−8}` and record the largest valid `ε` per rattler (as in the Cycle 15 Phase 2 audit).
5. **Seeds.** 8 exchangeable seeds per `n` from 2 families, with an order-invariant max ✔. The seed count still does not scale with `n` (Cycle 15 remediation); consider 8 / 8 / 10 / 12 / 12.
6. **Sealing.** Commit the spec, the probe, the **A₂ baseline script and its output**, and the master seed before the first run ✔ (planned). Record any post-seal change as a dated deviation.

---

## Required fixes before coding or running

1. **Spec:** replace the sizes with `{331, 506, 697, 902, 1057}`, correct the A₂ table, and re-derive the thresholds; adopt the methodological notes above.
2. **H1:**
   - plan around the `private` APIs;
   - fix the `frontier_eq_extremePts_of_h_lt_top` citation (it is in `UnifiedCaging`);
   - add a general non-collinear ⇒ `3 ≤ |extremePts|` lemma;
   - add a bridging lemma between `BezdekFodor8.extremePts` and Mathlib `extremePoints` for `DefectBridge`;
   - change "zero-measure" to "zero-BoxBM / zero-volume".
3. **H2:**
   - budget Pick realistically and implement both bounding-box cases;
   - keep the telescoping inequality in the corrected direction `3D∫w'² ≥ Σ(w'⁺³ − w'⁻³)`;
   - state novelty as "to our knowledge".
