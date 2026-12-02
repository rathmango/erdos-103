# Cycle 15 Phase 1: Independent Audit (H1 Plateau Elimination, Novelty, SLTP Pilot Spec)

**Role:** Verifier. Read-only: no tracked file was modified.

**Scripts:** `<local-audit-dir>/c15_phase1_audit/h1_checks.py`. It contains sympy identities and adversarial numerical sampling.

**as_of:** 2026-12-01 UTC.

**Independence:** L2. I re-derived every step myself before running the numerics, but I had read the proposer's proof sketch.

## Verdict

| Part | Verdict |
|---|---|
| 1. H1 (`∀ n ≥ 3, minDiam n = minDiam (n+1) → h n = ⊤`), Lemmas L1–L4 | **PASS.** I re-derived the proof step by step and found **no counterexample or gap**. The Lean-engineering notes below are not soundness issues. |
| 2. Novelty | **PASS (no prior publication found).** As far as I can verify, the result is not in the literature. Absence cannot be certified. |
| 3. SLTP pilot spec | **PASS WITH NOTES.** It needs a control arm, pre-registered decision rules, and a band / trust-region consistency check (§3). |

**Consequence.** If formalized, H1 **settles my Phase 1 `[U5]` negatively**: no unit-separated set satisfies plateau claims (a)–(d). It also makes `not_rotational_sym_of_plateau` a special case.

The H1 statement itself: **`h(n) < ∞ ⇒ D(n) < D(n+1)` for all `n ≥ 3`**, sharp at `n = 2`, where `D(2) = D(3) = 1` and `h(2) = 1`.

---

## Part 1: H1 audit

**Base facts used** (all already formalized and audited in Cycle 14):
- every deletion `Y.erase y` is an `n`-minimiser;
- `frontier = ext`;
- the star cycle: `diamPartners(v_i) = {v_{i+s}, v_{i+s+1}}`, `m = 2s + 1 ≥ 7`;
- `u_deg(v) = 3` on `E`;
- the robust positive span at interior points;
- `D ≥ D(5) > √2`.

### L1 (strict wedge order; zero-ε middle-ray inclusion) — PASS

**Wedge.** `0 < det2 e_next e_prev` is `cyclicPoly_det_triple_pos` with `a = 1, b = m − 1`. All of `conv Y − v` lies in the wedge `W`, whose opening is below π.

**Order.**
- Two distinct unit vectors in `W` cannot be parallel: they would be equal or antipodal, and `W` contains no antipodal pair.
- So `det2 ≠ 0`, and `det2 > 0` is a strict total order.
- **Plücker identity `[V]`** (sympy): `det2(e,b)·det2(a,c) = det2(e,c)·det2(a,b) + det2(e,a)·det2(b,c)`. ✔
- Transitivity: if `det2(e_next, b) > 0`, the right-hand side is positive, unless `a` and `c` both lie on the `e_next` ray, which forces `a = c` and contradicts `det2(a,b) > 0 > det2(c,b)`. Otherwise `b` lies on the `e_next` ray and the `e_prev` version applies. ✔

**Escape directions `[V]`** (sympy):
- `⟨z, (d₁, −d₀)⟩ = det2(z, d)` and `⟨z, (−d₁, d₀)⟩ = det2(d, z)`.
- **Case `det2(w₂ − v, d₂) > 0`.** Delete `u₁`.
  - Struts: `⟨v − u₂, w₀⟩ = 0` and `⟨v − u₃, w₀⟩ = det2(d₂, d₃) > 0`.
  - Cables: `det2(w₂ − v, d₂) > 0`, and `det2(w₁ − v, d₂) > 0` by transitivity, since `w₁ ≺ w₂ ≺ d₂` and `det2(w₁ − v, w₂ − v) > 0` by `det_triple_pos` with `a = s, b = s + 1`.
  - So all hypotheses of `h_eq_top_of_strut_cable_cone_escape` hold on `Y.erase u₁`. ✔
- **Mirror case.** Delete `u₃`. ✔

**Edge cases.**
- `u_k ≠ w_j`, because `‖d_k‖ = 1 < D`.
- Deleting `u₁` (or `u₃`) keeps `v`, keeps the diameter (`isMinimiser_erase_of_plateau`), and leaves `v`'s struts exactly `{u₂, u₃}` and its cables `{w₁, w₂}`.
- Boundary collinearity (`d₂ ∥ w_j − v`) is allowed: the conclusion is the closed form `0 ≤ det2(w₁ − v, d₂) ∧ 0 ≤ det2(d₂, w₂ − v)`. ✔

### L2 (every hull edge has length exactly 1) — PASS

Suppose an edge has length `L > 1`. Use the frame `v_i = (0,0)`, `v_{i+1} = (L, 0)`, with `conv Y ⊆ {y ≥ 0}` by `support_nonneg`, since `conv Y = conv E`.

- **L2a.** `s_k = 0` together with `d_k ∈ W` forces `d_k = (1,0)`: `(−1,0) ∉ W` by strict convexity. Then `u_k` lies on the open hull edge, contradicting `frontier = ext`. So `s_k > 0`. ✔
- **L2b.**
  - `w₂ = v_{i+s+1}` is a diametral partner of **both** `v_i` (index `+s+1`) and `v_{i+1}` (index `+s`). So `w₂ = (L/2, h_w)`, with `h_w² = D² − L²/4 ≥ 3L²/4`, using `L ≤ D`. ✔
  - L1 gives `det2(d₂, w₂) = c₂·h_w − s₂·L/2 ≥ 0`, so `c₂ > 0`. ✔
- **L2c.** Write `d₂ = α d₁ + β d₁^⊥`, so that `c₂ = αc₁ − βs₁` and `s₂ = αs₁ + βc₁`. ✔
  - `α ≤ 1/2` by separation; `β > 0` from the order.
  - If `α ≤ 0`, then `c₂ > 0` forces `c₁ < 0` and hence `s₂ < 0`, a contradiction. So `α > 0` and `c₁ > 0`.
  - Then `β ≥ √3/2`.
  - Then `½c₁ ≥ αc₁ > βs₁ ≥ (√3/2)s₁`, so `θ₁ < 30°`, giving `s₁ < ½` and `c₁ > √3/2`. ✔
- **L2d.**
  - `u₁ ≠ v_{i+1}` (because `s₁ > 0`), so `‖u₁ − (L,0)‖ ≥ 1`, which gives `L ≥ 2c₁ > √3` and `h_w > 3/2`.
  - Barycentric weights in the triangle `(v_i, v_{i+1}, w₂)`:
    - `λ_w = s₁/h_w > 0`;
    - `λ₁ = c₁/L − s₁/(2h_w) > 0`, since `2c₁h_w ≥ √3·c₁·L > 1.5L > s₁L`;
    - `λ₀ > 0`, since `c₁/L + s₁/(2h_w) < 0.578 + 0.167`.
  - So `u₁ ∈ int conv(Y \ {u₁})`, i.e. `u₁ ∈ I`. ✔
- **L2e.** Use `w = (−s₁, −c₁)`. Then `⟨u₁ − p, w⟩ = s₁x + c₁y`. With `ψ = arg(p − u₁)`:
  - separation from `v_i` gives `ψ ∈ [θ₁ − 120°, θ₁ + 120°]`;
  - `y ≥ −s₁` excludes `ψ ∈ (−180° + θ₁, −θ₁)`;
  - and `θ₁ + 120° ≤ 180° − θ₁` because `θ₁ < 30°`.
  - So `ψ ∈ [−θ₁, 180° − θ₁]`, i.e. `s₁x + c₁y ≥ 0` for **every** admissible `p`. This contradicts `robust_positive_span_of_plateau_interior(z = u₁, q = v_i)`. ✔
- **`[V]` numerics.** 1,357 adversarially sampled feasible instances (`L ∈ (1, 6]`, `D ∈ [L, L + 6]`, all angle combinations), each with 400 sampled neighbour directions: **zero violations** of any L2b–L2e conclusion.

### L3 (exact coordinates) — PASS `[V]` (sympy)

**Indices.**
- For `m = 2s + 1`, `s ≥ 3`: `A = v_{i+s}`, `B = v_{i+s+1}`, `C = v_{i+s+2}` are distinct from `v_i` and `v_{i+1}`.
- `A, B` and `B, C` are consecutive, so by L2 `dist = 1`.
- `diamPartners(v_{i+1}) = {B, C}`.

**Coordinates.** With `A = (3/2 − 1/(2D²), h(D² − 1)/D²)` and `B = (1/2, h)`, where `h = √(D² − ¼)`:

| Identity | Result |
|---|---|
| `\|A\|² = D²` | ✔ |
| `\|A − B\|² = 1` | ✔ |
| `det2(A, B)` | `√(4D² − 1)/2 > 0` ✔ |
| `\|C'\|² = D²` | ✔ |
| `\|C' − B'\|² = 1` | ✔ |
| `det2(B', C')` | `√(4D² − 1)/2 > 0` ✔ |

**Uniqueness.** `A` and `C` are pinned uniquely by the two circle equations together with the orientation (`det_triple_pos`). `C` is the mirror image of `A` in `x = ½`.

### L4 (collar contraction and kissing contradiction) — PASS

**Bounds on `u₀` (and, by mirror symmetry, `u₁`).**
- By L1, `u₀ ∈ cone(A, B)`.
- **x-bounds** (zero-trig route): decompose a unit `u` in the frame of `â = A/D`: `u_x = ⟨â,u⟩·â_x − det2(â,u)·â_y ≤ â_x`. The `b̂` side is similar. This gives `1/(2D) ≤ x₀ ≤ 3/(2D) − 1/(2D³)`.
- `x₀ ≤ ½` follows from `‖z_i − v_{i+1}‖ ≥ 1`, which is valid because `y₀ > 0 ⇒ z_i ≠ v_{i+1}`.
- So `y₀ ≥ √3/2 > ¾` and `1 − y₀ = x₀²/(1 + y₀) < 9/(7D²)`.
- The mirror bounds for `u₁` hold likewise. ✔

**Distance between consecutive middle neighbours.**
- `Δx ∈ [0, 1 − 1/D]` and `|Δy| < 9/(7D²)`.
- So `dist² < (1 − 1/D)² + 81/(49D⁴) < 1`, which is equivalent to `−2D³ + D² + 81/49 < 0`. That expression is −2.004 at `D = √2` and decreasing in `D`. ✔
- `[V]` sampling over `D ∈ [√2, 200]` (4,000 values × 300 cone directions) gives a **maximum `dist²` of 0.98972**, with zero violations.

**Conclusion.**
- Unit separation forces `z_{i+1} = z_i`. Chaining around the `m`-cycle, a single `z₀` lies at distance 1 from every hull vertex (so `z₀ ≠ v_i`).
- That gives `(unitNeighbors Y z₀).card ≥ m ≥ 7 > 6`, contradicting `unitNeighbor_card_le_six`. ✔

### Lean-engineering notes (not soundness issues)

1. **Sorting.** Ordering the three unit neighbours needs a small "sort 3 elements of a finset by the `det2` order" lemma. Alternatively, pick `u₂` as the unique neighbour with one neighbour on each side.
2. **Frames.** Avoid explicit rotations. Express everything through `e := v_{i+1} − v_i` and `e^⊥`, using `inner` and `det2`. That keeps the proof trig-free (the `rot2` from `PlateauCollapse` is available if needed).
3. **Square roots.** Carry `h_w² = D² − L²/4`, `h² = D² − ¼` and `h, h_w > 0` as hypotheses for `nlinarith`, rather than `Real.sqrt` algebra.
4. **Unit vectors in a cone.** The x-bounds need the decomposition `u = ⟨â,u⟩·â + det2(â,u)·â^⊥` (an exact identity for unit `â`). Plain cone coefficients only give the weaker bound `A_x/√(D² − ½)`.
5. **Cycle chaining.** L4 gives `z_i = z_{i+1}` for every `i`. Conclude by induction on `Fin m`, or directly: every `v_i` lies in `unitNeighbors Y z₀`, so `m ≤ 6`.

---

## Part 2: Novelty

**Sources checked:**
- erdosproblems.com/103, re-fetched 2026-12-01: unchanged. It says "It is not even known whether h(n) ≥ 2 for all large n", with no proof claims.
- arXiv:2611.03088 (Mordell's problem; covers Bateman–Erdős-type optima only for `n ≤ 8`).
- Bateman–Erdős (1951), which treats `n ≤ 7`.
- Bezdek–Fodor (JCTA 85 (1999) 105–111; DOI 10.1006/jcta.1998.2889), which treats `n = 8`.
- Targeted searches for strict monotonicity of `D(n)` or plateau results, which found nothing. The "Erdős diameter problem" for separated *distances* is a different problem.

**Not checked:** Graham–Lubachevsky and Schaer–Meir concern packing in containers, a different objective. The Brass–Moser–Pach text is `[U]` (not accessible).

**Verdict.** No prior statement of `h(n) < ∞ ⇒ D(n) < D(n+1)` found `[V-search, negative]`. Suggested wording: "to our knowledge new". Plain strict monotonicity of `D(n)` remains open.

---

## Part 3: SLTP pilot spec — PASS WITH NOTES

`experiments/probe_c15_sltp_pilot.py` does not exist yet; this reviews the spec in the brief and the debate (§2.2).

1. **Missing control (confound).** Changing both the optimizer (SLSQP → SLTP) and the seed family (r3 → r3-free) cannot attribute "seed heredity". Add an **r3-descended arm under the identical SLTP budget**: at minimum a 2×2 design (optimizer × seed family) at `n = 127`, and ideally also at `n = 129`.
2. **Certification criteria.** An LP residual below `1e−10` is not enough. Pre-register all of:
   - a non-zero, normalised cable stress (`Σc = 1`);
   - a contact set stable across tolerances `1e−12…1e−7`;
   - infeasibility of the first-order descent LP (the Motzkin dual), as in my Cycle 14 `g3_descent.py`;
   - per-vertex rattler classification via the max-support stress LP plus a single-vertex escape LP (as in `g2_stress.py`);
   - a high-precision (Krawczyk) polish before any claim of a "rattler-free / jammed singleton".
3. **Band versus trust region.** Pairs outside the active band have at least 0.08 of distance slack. A per-point box step `r` can change a pair distance by up to `2√2·r`, so either keep `r ≤ 0.028`, or re-check **all** pairs exactly (`Fraction`) before accepting each step.
4. **Exact oracle.** Compare `max_d²/min_d²` in `Fraction`; the ratio itself is irrational. Record `D_ratio_exact = √(that)` only for display.
5. **Floors.** Require every reported `D` to be at most `min(pure-A₂ benchmark, previous best)`, or flag an optimizer failure. In Cycle 14 the `n = 129` optimised set lost to the A₂ cut `√133`.
6. **`c_n` interpretation.** A best-found `D` only gives a **lower bound** on `c_n`, and four values of `n` cannot separate decay from boundedness. Pre-register a decision rule before running, for example:
   - "bounded-away signal" iff the KKT-certified best of `K` seeds satisfies `c₃₃₁ ≥ 0.30`, with a best-of-`k` plateau over the last 25% of seeds;
   - "decay signal" iff `c₃₃₁ < 0.20` after the plateau;
   - otherwise inconclusive.
7. **Effort scaling.** Scale seeds and iterations with `n` (in Cycle 14, `n = 217, 331` were under-converged), and report all runs, failures included (assay I4.e).
8. **Pre-registration.** Seal and commit the spec, seeds, tolerances and decision rules **before** execution (assay I4.a).

**Sources:**
- [erdosproblems.com/103](https://www.erdosproblems.com/103)
- [arXiv:2611.03088](https://arxiv.org/abs/2611.03088)
- [Bezdek–Fodor 1999 (MaRDI record)](https://portal.mardi4nfdi.de/wiki/Publication:1279661)
- [Separated-distances diameter problem (arXiv:2604.15305)](https://arxiv.org/html/2604.15305)
