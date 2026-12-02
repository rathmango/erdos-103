# Cycle 14 Phase 1: Independent Mathematical, Literature, and Gate Audit

**Role:** Independent verifier (data, numerics, mathematics). Read-only with respect to the repository: no tracked file was modified.

**Inputs:**
- `docs/debates/cycle14_abduction_debate.md` (untracked)
- `experiments/probe_c14_gates_bc.py`
- `experiments/results/cycle14_gates_p1_bc.json`
- saved configurations: `cycle06_probe_n43_50.json`, `cycle10_n127_crossover.json`, `cycle02/03/08` results

**Audit scripts:** my own, under `<local-audit-dir>/c14_phase1_audit/`:
- `q1_p1_verify.py` (P1.2 / P1.3 numerics)
- `q2_gate1b.py` (Gate 1B)

**Literature fetches:** erdosproblems.com/103, /99 and arXiv:2611.03088, accessed 2026-11-30 UTC.

**as_of for every `[V]`:** 2026-11-30 UTC.

**Independence:** **L2-reduced.**
- The proposer is a different model family.
- I read the debate and the brief's expected statements before checking them. The proofs below are my own reconstructions, not the proposer's.

---

## 0. Verdict

| Item | Verdict |
|---|---|
| **[U1]** Strict `D(n) < D(n+1)` | **`[U]` OPEN to my knowledge.** No proof found; the obvious deletion argument fails (deleting a point can leave a stressed, rigid configuration). |
| **[U2]** `h(n) ≥ 2` for some `n ≥ 9`; infinitude | **`[U]` OPEN.** erdosproblems.com/103: "It is not even known whether h(n) ≥ 2 for all large n." No published single-`n ≥ 9` result is known to me. `h(8) = ∞` is implicit in Bezdek–Fodor (1999) (heptagon plus a free centre) and is formalized here. |
| **[U3]** Second-order behaviour of `c_n` | **`[V]` −O(n^{−1/6}) ≤ c_n ≤ √3/2 + o(1)** from classical inequalities. Determining `liminf`/`limsup` is **`[U]` open**. **P4.1 is VALID**: I checked the proof sketch and could not break it. Novelty is `[U]`. |
| **[U4]** Erdős #99 | **`[U]` OPEN** (erdosproblems.com/99: \$100 for a counterexample, \$50 for a proof). I found no rigidity-conditional version and no published lower bound on `|E₁|` for minimisers. |
| **P1.1** collective linear release ⇒ `h = ⊤` | **PASS.** Hypotheses are vacuous when `D = 1` (`n = 2, 3`); otherwise sound. |
| **P1.2** unconditional equilibrium stress + virial laws | **PASS WITH NOTES:** correct for every minimiser, `n ≥ 2`, with no `h < ⊤` assumption. Mathematically classical (first-order optimality / Motzkin, and the standard stress–virial identity). New only as a formal #103 statement. |
| **P1.3** Stiemke pinned-interior stress + Maxwell `≥ 2\|S\| + 1` | **PASS.** All 4 claims follow; no hidden regularity hypothesis. |
| **P5 (a)–(d)** | **PASS.** All four follow from deletion sub-minimisers plus `UnifiedCaging`, Hopf–Pannwitz, and Woodall. The proof of (d) gives more than `5 ≤ u ≤ 6` (§B2). |
| **[U5]** realisability of (a)–(d) | **`[U]` OPEN.** New partial obstruction `[V-proof]`: **no configuration with rotational symmetry of order `m = \|E\|` can satisfy (a)–(d)**. The general case is unresolved. |
| **C1** P1.2 / P1.3 numerics (`n = 7, 43, 127 r3`) | **PASS WITH NOTES.** `n = 7` and `n = 43` match exactly and are tolerance-stable. The `n = 127` row matches only at the project's loose tolerance `1e−5`; at certified precision the counts differ. |
| **C2** Gate 1B / Paradigm P3 | **KILL P3 as a theorem or Lean target; KILL Gate 1B as designed.** P1.3 cannot force unit triangles, there is no bulk density penalty, and the optimised "triangle-free" data are dominated by a trivial scaling baseline. |

---

## Part A: Literature and open status

### [U1] Strict monotonicity `D(n) < D(n+1)` — `[U]` open to my knowledge

- **What is known.** `D(n) ≤ D(n+1)` is trivial: delete a point.
- **Exact values.** These are known only for `n ≤ 8`, so strictness is verified there and nowhere else:
  - `n ≤ 7`: Bateman–Erdős (1951);
  - `n = 8`: Bezdek–Fodor (1999).
  - arXiv:2611.03088 (Nov 2026, Mordell's problem) cites exactly these and gives nothing new for `n ≥ 9`.
- **Search.** I found no general proof in the sources checked (erdosproblems.com, arXiv, general search). I cannot confirm what Brass–Moser–Pach (2005) say on this point; treat it as `[U]`.
- **Why the elementary argument fails.** Deleting a point from an `(n+1)`-minimiser can leave a rigid, self-stressed set: the 7-point hexagon minus its centre is rigid at `D = 2 > D(6)`. So "delete and relax" does not give strictness.
- **Conditional route.** P5 below reduces strictness under `h(n) < ⊤` to the emptiness of `[U5]`.
- **Contrast.** The enclosing-radius analogue fails, as noted in the brief: `R_enc(6) = R_enc(7)`.

### [U2] `h(n) ≥ 2` for some `n ≥ 9`, or infinitely many `n` — `[U]` open

- erdosproblems.com/103 (accessed 2026-11-30) states the problem `h(n) → ∞?` with the note: *"It is not even known whether h(n) ≥ 2 for all large n."* No proof claim is listed.
- I know of no published unconditional `h(n) ≥ 2` for any single `n ≥ 9`.
- For `n ≤ 8`:
  - `h(n) = 1` for `n ≤ 7`;
  - `h(8) = ∞` follows from the Bezdek–Fodor optimum: a regular unit heptagon whose centre is at distance `1/(2 sin(π/7)) ≈ 1.152 > 1` from every vertex, so the centre is free. This project formalized it.

### [U3] `c_n := √(2√3 n/π) − D(n)` — rigorous bounds `[V]`; limits `[U]`

**Upper bound `[V]` (derivation from classical inequalities).**
- Groemer (1960) / Oler (1961) / Folkman–Graham (1969): `N ≤ (2/√3)·A(K) + P(K)/2 + 1` for `K = conv(A)`.
- Combine with the isodiametric bound `A ≤ πD²/4` and the perimeter bound `P ≤ πD` (convex set of diameter `D`).
- This gives `n ≤ (π/(2√3))·D² + (π/2)·D + 1`, hence **`D(n) ≥ √(2√3 n/π) − √3/2 − o(1)`**, i.e. `c_n ≤ √3/2 + o(1) ≈ 0.866`.

**Lower bound `[V]`.**
- Triangular-lattice points in a disk of diameter `D` number `(π/(2√3))·D² + O(D^{2/3})` (van der Corput / Sierpiński, for any centre).
- Hence `D(n) ≤ √(2√3 n/π) + O(n^{−1/6})`, i.e. `c_n ≥ −O(n^{−1/6})`.

**Literature.** I know of no result determining `liminf c_n` or `limsup c_n` for minimum *diameter* `[U]`. The cited works concern related problems:
- Graham–Lubachevsky (1995/97): curved hexagonal packings in a circle;
- Melissen (1997): circle packing;
- Fodor: circle packings.

Empirically, the project's certified configurations give `c₁₂₇ = 0.398` and `c₆₁ = 0.540`.

**P4.1 (`sup_{A ⊆ A₂, |A| = n} (√(2√3 n/π) − diam A) = O(n^{−1/6})`) — VALID.** I tried to break each step and could not. Reconstruction:

1. Let `P = conv(A)`, a lattice polygon. **Pick's theorem** holds for any lattice with determinant `det = √3/2`, and gives `n ≤ Area(P)/det + b/2 + 1`, where `b` is the number of boundary lattice points.
2. Let `Δ = (P − P)/2`. It is centrally symmetric with diameter `D`, so `Δ ⊆ B(0, D/2)`. **Brunn–Minkowski** gives `Area(Δ) ≥ Area(P)`.
3. **Edge lengths of `Δ`.** For each edge direction `g`, `L(g) = (ℓ_P(g) + ℓ_P(−g))/2`.
4. **Caps.** The nearest-point edge strips of a convex polygon are disjoint. The area of the disk beyond an edge of length `L` is at least the circular segment `seg(L) ≥ L³/(6D)`; the minimum occurs when the edge is a full chord. Hence `Area(P) ≤ πD²/4 − Σ L³/(6D)`.
5. **Boundary points.** `(det/2)·b = det·Σ_{pairs} L(g)/|g|`, where `g` is the primitive lattice direction of the edge.
6. **Per-direction gain.** `f(L) = det·L/|g| − c·L³/D` is at most `≈ D^{1/2}·|g|^{−3/2}`. Since an existing edge has `L ≥ |g|/2`, directions with `|g| ≳ D^{1/3}` contribute at most `det/2` each.
7. **Counting.** By **Jarník**, a convex lattice polygon of diameter `D` has `O(D^{2/3})` edges. Summing over primitive `|g| ≤ D^{1/3}` gives `D^{1/2}·D^{1/6} = D^{2/3}`.
8. Hence `n ≤ (π/(2√3))·D² + O(D^{2/3})`, i.e. **`D ≥ D₀ − O(n^{−1/6})`**. ✔

**Caveats.**
- **Scope.** This controls lattice subsets only. Together with the van der Corput bound it gives `|c_n(A₂)| = O(n^{−1/6})`.
- **Consequence.** If `c_n ≥ ε > 0` infinitely often, minimisers are not exact `A₂` subsets for those `n`. That does **not** contradict Erdős's belief in a `(1 − o(1))n` lattice intersection.
- **Novelty `[U]`.** The underlying lattice-point bound, "a convex set of diameter `D` contains at most `πD²/(4 det) + O(D^{2/3})` lattice points", looks folklore-adjacent (Jarník, Andrews, Bárány), but I did not find it stated. Cite it as "we include a proof".

### [U4] Erdős #99 — `[U]` open

- erdosproblems.com/99 (accessed 2026-11-30): for `n` large, must a diameter-minimising unit-separated set contain a unit equilateral triangle? There is a \$100 prize for a counterexample and \$50 for a proof.
- The page records that Sendov and Simonovits doubted the conjecture, notes it fails at `n = 4`, and lists no proof claim.
- I found no rigidity-conditional version (`h(n) < ∞ ⇒` unit triangle) `[U]`.
- I found no published lower bound on `|E₁|` for minimisers `[U]`. The classical penny-graph *upper* bound is Harborth's `⌊3n − √(12n − 3)⌋`.
- *Ambiguity to resolve before formalizing:* #99 can be read with "every minimiser" or "some minimiser". When `h(n) = ∞` these differ.

---

## Part B: Adversarial soundness audit

### B1. Paradigm P1

**P1.1 `collective_linear_release_h_eq_top` — PASS.**

Let `F(t) = {p + t·v(p)}` and write `Δ_pq = v(p) − v(q)`.

1. **Struts.** `|p − q + tΔ|² = 1 + 2t⟨p − q, Δ⟩ + t²|Δ|² ≥ 1` for `t ≥ 0`, because `⟨⟩ ≥ 0`.
2. **Cables.** `D² + 2t⟨⟩ + t²|Δ|² ≤ D²` for small `t` when `⟨⟩ < 0`, with equality when `Δ = 0`. ✔ The case `⟨⟩ = 0, Δ ≠ 0` is correctly excluded.
3. **Pairs in `(1, D)`** stay in `(1, D)` for small `t`, by continuity (finitely many pairs).
4. **Injectivity.** `p ↦ p + t·v(p)` is injective because all distances stay `≥ 1`. So `|F(t)| = n`, `F(t) ∈ separatedSets n`, and `diam F(t) ≤ D = minDiam n`, which makes `F(t)` a minimiser.
5. **`sqSum`.** `sqSum F(t) = c₀ + c₁·t + C₂·t²` with `C₂ = Σ|Δ|² > 0` (non-constant `v`). It is strictly monotone on `(0, δ')` with `δ' = min(δ, −c₁/(2C₂))` if `c₁ < 0`, and on `(0, δ)` otherwise.
6. **Infinitely many classes.** `sqSum` is invariant under congruence, so this gives infinitely many congruence classes and `h n = ⊤`. ✔

**Edge cases.**
- `n = 2, 3` (`D = 1`): every pair is both a strut and a cable, which forces `Δ = 0` on every pair. Then `v` is constant, the hypotheses are unsatisfiable, and the theorem is vacuously true (correct, since `h(2) = h(3) = 1`).
- Rotation fields (`⟨⟩ = 0` everywhere, `Δ ≠ 0` on cables) are excluded by hypothesis 2. ✔

**P1.2 unconditional self-stress — PASS WITH NOTES.**

*Proof.* Suppose `v` satisfied `⟨p − q, Δ⟩ ≥ 0` on `E₁` and `< 0` on **every** cable. Then by (1)–(3) above, `diam F(t) < D` with `F(t)` unit-separated, contradicting `D = minDiam n`. This is a direct second-order argument: no constraint qualification is needed, because the strut quadratic has a non-negative `t²` coefficient.

By **Motzkin's transposition theorem**, with the strict system non-empty because `n ≥ 2` gives at least one diameter pair, there exist `c ≥ 0` (not all zero) on `E_D` and `s ≥ 0` on `E₁` such that:
- the equilibrium holds at each `p`;
- normalising, `Σ_unordered c = 1`.

**Derived identities:**
- **Virial.** Dot the equilibrium with `p` and sum over `p`, using `⟨p − q, p⟩ + ⟨q − p, q⟩ = |p − q|²`. This gives `Σ_ordered s·1 = Σ_ordered c·D²`, i.e. `Σ_ordered s = 2D²`. ✔
- **Tensor.** Pairing the equilibrium with `M·p` for an arbitrary linear `M` gives `Σ s·(p − q)(p − q)ᵀ = Σ c·(p − q)(p − q)ᵀ`. That is the 2×2 identity (classical: `ΩP = 0 ⇒ PᵀΩP = 0`). ✔
- **`n = 2, 3` (`E₁ = E_D`):** take `s = c` (for example uniform). All four claims hold trivially, with `Σ s = 2 = 2D²`. ✔

*Notes.*
1. **No `h < ⊤` hypothesis is needed** ✔ (the Lead's tightening is right).
2. **Novelty.** This is the Fritz John/KKT condition of the min-diameter problem viewed as a strut/cable tensegrity, in the Roth–Whiteley (1981) / Connelly (1982, 2008) tradition, plus the standard stress–virial identity. It is mathematically classical; its value is as a clean, reusable formal statement.
3. **Lean.** Prefer the strict-inequality form of Motzkin/Gordan, since Mathlib has Farkas-type lemmas but the mixed strict/non-strict form may need a short derivation.

**P1.3 Stiemke pinned interior — PASS.**

Sub-checks:
- **(i)** `ext(A) ≠ ∅` for a finite non-empty `A`. `S ⊆ I` gives `ext(A) ⊆ A \ S`, so `ṽ` (zero off `S`, non-zero on `S`) is non-constant. ✔
- **(ii)** Every cable has both endpoints in `ext(A)`, because a farthest point is extreme (`UnifiedCaging.mem_extremePts_of_diamPartner_nonempty`). So `ṽ(p) = ṽ(q) = 0` on every cable, and P1.1's cable hypothesis holds through "`v(p) = v(q)`". ✔
- **Struts not incident to `S`** have `Δ = 0`, so `⟨⟩ = 0 ≥ 0`. Struts incident to `S` are exactly `(Φ_S v)_e`. ✔

**Claims:**
- **Claim 1.** If `Φ_S v ≥ 0` with `v ≠ 0`, then P1.1 gives `h = ⊤`, a contradiction. ✔
- **Claim 2.** `Φ_S v = 0 ⇒ Φ_S v ≥ 0 ⇒ v = 0`. ✔
- **Claim 3 (Stiemke 1915, pure finite-dimensional linear algebra, no regularity hypothesis).** Exactly one holds: (a) some `x` has `Φx ≥ 0, Φx ≠ 0`; (b) some `λ > 0` has `Φᵀλ = 0`. Claim 1 excludes (a): `Φx ≥ 0, Φx ≠ 0 ⇒ x ≠ 0`. So (b) holds, whether or not `S` is disconnected or edges are collinear. ✔
  - *Degenerate case:* if `E₁^inc(S) = ∅`, every `v` satisfies `Φv ≥ 0` vacuously, so Claim 1 already shows this cannot happen under `h < ⊤`.
- **Claim 4.** `rank Φ_S = 2|S| ≤ |E₁^inc|`. If equality held, `Φ_S` would be square and invertible, so `Φᵀλ = 0` would force `λ = 0`, contradicting `λ > 0` (with `|S| ≥ 1`). Hence `|E₁^inc(S)| ≥ 2|S| + 1`. ✔

### B2. Paradigm P5 (`n ≥ 4`, `D(n) = D(n+1)`, `h(n) < ⊤`, `Y` an `(n+1)`-minimiser)

**Basic fact.** For every `y ∈ Y`, `X_y = Y \ {y}` satisfies `D(n) ≤ diam X_y ≤ D`, so **every single deletion is an `n`-minimiser**. All `UnifiedCaging` theorems therefore apply to each `X_y`, since `n ≥ 4`.

**(a) PASS.**
- Suppose `y ∈ Y` lies in the relative interior of a hull edge `[a, b]`.
- `|Y| ≥ 5`, so there is some `z ∉ {a, b, y}`.
- In `X_z`: `y ∈ conv(X_z) ⊆ conv(Y)` and `y ∈ ∂conv(Y)`, so `y ∈ ∂conv(X_z)`.
- `y` lies between `a, b ∈ X_z`, so it is not extreme there.
- This contradicts `frontier_eq_extremePts_of_h_lt_top` for `X_z`. ✔

**(b) PASS.**
- Every `v ∈ E` has `c_deg ≥ 1` in `Y`; otherwise `v` is extreme in any `X_y` with no cable and escapes.
- If `c_deg_Y(v) = 1` with partner `w`, then `v ∈ ext(X_w)` with no cable in `X_w` (diameter unchanged). It escapes, a contradiction. So `c ≥ 2` on `E`.
- **Hopf–Pannwitz** on the cable endpoints (which are exactly `E`) gives `|E_D| ≤ m`, hence every vertex of `E` has exactly 2 cables and `|E_D| = m`.
- A 2-regular geometric thrackle (every two diameters meet) is a **single odd cycle**: by Woodall's characterisation / the classical diameter-graph lemma, there is no even cycle and at most one odd cycle. ✔

**(c) PASS** (the Lead's tightening is correct).

1. **`u_Y(v) ≥ 2`.** In `X_{w₁}`, `c = 1`, so `u + c ≥ 3` forces `u ≥ 2`. Deleting a cable partner removes no strut.
2. **Exclude `u_Y(v) = 2`, for `m ≥ 5`.**
   - `w₁w₂` is not a cable: it would create a 3-cycle in the single `m`-cycle.
   - So `|w₁ − w₂| < D`, and the cone angle `θ_c(v) < 60°`.
   - In `X_{u₁}`, `v` has struts `{u₂}` and cables `{w₁, w₂}`. No escape exists **iff** `u₂ − v ∈ C_v = cone(w₁ − v, w₂ − v)` (closed cone).
     - Proof: if `x ∈ C_v \ {0}`, then `⟨x, w⟩ > 0` on the open dual cone. If `x ∉ C_v`, a separating `w` exists.
     - So collinearity with `w₁ − v` or `w₂ − v` is **allowed but harmless**.
   - By symmetry `u₁ − v ∈ C_v`.
   - Then `∠(u₁, u₂) ≤ θ_c < 60° ⇒ |u₁ − u₂| < 1`, a contradiction. ✔
3. **`m = 3` (`θ_c = 60°`).**
   - Equality forces `u₁, u₂` onto the two hull edges `vw₁` and `vw₂`, i.e. boundary non-extreme points, which contradicts (a).
   - `u = 3` cannot fit in a 60° corner.
   - So `m = 3` is impossible. ✔
4. **Middle ray.** Let the three unit neighbours be ordered by angle, `u₁, u₂, u₃`.
   - Deleting `u₁` gives `cone(u₂, u₃) ∩ C_v ≠ {0}` (Motzkin). Deleting `u₃` gives `cone(u₁, u₂) ∩ C_v ≠ {0}`.
   - Both are angular intervals inside the hull angle, which is below 180°. An interval meeting both adjacent sectors contains their common ray, so **`u₂ − v ∈ C_v`**. ✔
5. **`m ≥ 7`.**
   - The three unit neighbours are pairwise at least 60° apart and lie in the closed hull angle, so `α_v ≥ 120°`.
   - Exterior angles are therefore at most 60° and sum to 360°, so `m ≥ 6`. Since `m` is odd, `m ≥ 7`. ✔
6. **Extra facts** (`[V-proof]`, useful for Gate 1C):
   - The middle neighbour `u₂(v)` is always an **interior** point.
   - The only possible unit hull neighbours are the *adjacent* hull vertices.
   - For `m ≥ 7`, if `|v − v₊₂| = 1` the vertex between them would have an angle of at most 60°, contradicting `α ≥ 120°`.
   - Deleting `w₁` (giving `c = 1, u = 3`) or any `u_i` imposes nothing new.

**(d) PASS, and stronger than stated.**

*`I ≠ ∅`:*
- If `I = ∅`, then `Σ u = 3m = 2|E₁|` forces `m` to be even, contradicting (b).

*Robust span at each `z ∈ I`:*
- **Deleting `y ∈ E` cannot expose `z`.** If `z` became extreme in `X_y` it would have no cable (cables lie only between points of `E`, and distances are unchanged), so it would escape.
- So `z` stays interior in every `X_y`, with `c = 0`. No escape is then equivalent to the strut directions having **max angular gap below 180° even after deleting any one unit neighbour**.
- With gaps of at least 60°:
  - `u = 3` is impossible (some pair of gaps sums to ≥ 240°, or ≥ 180° directly);
  - `u = 4` is impossible (the two disjoint adjacent pairs sum to 360°).
- Hence **`5 ≤ u ≤ 6`, with the stronger condition `g_i + g_{i+1} < 180°` for every pair of adjacent gaps.** ✔

*Parity:*
- `Σ_I u` is odd, because `Σ u = 3m + Σ_I u` is even and `3m` is odd.
- Hence **an odd number (≥ 1) of degree-5 interior points**.
- A degree-5 vertex has an angle above 60°, so one incident face is not a unit triangle. This matches the debate's "Gauss–Bonnet parity" remark. ✔

### B3. `[U5]` — realisability: `[U]` open; one new obstruction proved

**Proposition `[V-proof]`.** No `Y` with **rotational symmetry of order `m = |E|`** satisfies (a)–(d).

*Proof.*
1. Orbits have size `m` (only the centre `c` is fixed). `|E| = m` is odd, so `E` is a **single orbit**: a regular `m`-gon, and the hull is that `m`-gon.
2. **`c ∉ Y`.** Its unit neighbours would form whole `m`-orbits (`m ≥ 7`) on a unit circle, so `u(c) = 0 < 5`.
3. **The innermost point is interior.** Let `z` have minimal radius `r₀`. Interior points lie strictly inside the regular hull, at radius below `R_E`, so `z ∈ I`. Its own orbit has side `2r₀ sin(π/m) ≥ 1`, so `r₀ ≥ 1/(2 sin(π/m))`.
4. **Inward gap.** Every point has radius at least `r₀`. So every unit neighbour `q` of `z` satisfies `⟨q − z, −ẑ⟩ ≤ 1/(2r₀) ≤ sin(π/m)`. The gap containing the inward direction is therefore at least `180° − 360°/m`.
5. **Contradiction.** With `u(z) ≥ 5`, the angles total at least `(180° − 360°/m) + 4·60° = 420° − 360°/m > 360°` for `m > 6`. ∎

This kills every regular-polygon construction with a symmetric interior. The project's regular unit-hull table (`cycle14_gates_p1_bc.json`, `regular_mgon_geometry`) is consistent with it.

**General case `[U]`.**
- The project's NLP search (`nlp_search`, 9 runs, Powell, 600 iterations) gives a best maximum constraint error of 0.085 at `m = 9, N = 16`. That is non-convergence, not evidence of emptiness.
- Gate 1C should search **asymmetric or C₃** configurations with `N ≥ 20`, enforcing:
  - the Reuleaux condition (`E` = vertex set of a Reuleaux polygon; cone angles `Σθ_c = π`);
  - the middle neighbour on a double normal;
  - interior robust span (adjacent gap pairs below 180°);
  - for every `y ∈ E`, `I ⊆ int conv(E \ {y})`.
- I see no global angle or Euler obstruction: those reduce to the boundary exterior-angle identity.

---

## Part C: Numerical verification of `cycle14_gates_p1_bc.json`

### C1. P1.2 / P1.3 — PASS WITH NOTES `[V]` (`q1_p1_verify.py`, own LP/SVD code)

| Config | Tol | Struts / cables | P1.2 LP | Eq. residual | `Σs − D²` | Tensor residual | `\|I\|` | inc | Excess | Nullity | Stiemke `min λ` |
|---|---|---|---|---|---|---|---|---|---|---|---|
| `n = 7` exact | 1e−12…1e−5 | 12 / 3 | feasible | 2e−16 | −4e−15 | 1e−32 | 1 | 6 | 3 | 0 | **0.166667** ✔ |
| `n = 43` (c06) | 1e−12…1e−5 | 72 / 12 | feasible | 2e−14 | −4e−13 | 1e−13 | 24 | 55 | 6 | 0 | **0.004026** ✔ |
| `n = 127` r3 | **1e−5** | 255 / 18 | feasible | 4e−15 | −3e−13 | 6e−14 | 97 | 242 | 47 | **3** | 0 ✔ (matches JSON) |
| `n = 127` r3 | **1e−9 / 1e−12** | **250 / 17** | feasible | 1e−14 | −2e−13 | 3e−14 | 97 | **239** | **44** | **5** | 0 |

- `n = 7` and `n = 43` reproduce the JSON exactly and are stable across tolerances. P1.3 holds with strictly positive pinned stress and positive Maxwell excess.
- **`n = 127` r3.** The JSON row (tolerance 1e−5) silently counts near-contacts of the free points as struts and cables:
  - the free-point pockets are 1.17e−6 (point 23) and 4.99e−5 (point 34);
  - at certified precision there are 250 struts and 17 cables, with nullity 5 and 2 contact-free rattlers.
  - The qualitative conclusion is unchanged: **P1.3 fails** (Stiemke `min λ = 0`), as it must for a configuration with free points.
  - *Recommendation:* use tolerance ≤ 1e−9 on Krawczyk-polished coordinates, and report the rattlers and passengers explicitly.
- *Note:* the virial and tensor residuals are algebraic consequences of the equilibrium residual. They check the code, not independent evidence.

### C2. Gate 1B / Paradigm P3 — KILL `[V]` (`q2_gate1b.py`)

1. **Pure sheared-rhombic disks** (my own construction, `θ = 60.05°`, short diagonal 1.000756, so no unit triangles):

   | `n` | Hull-boundary points that are not extreme | Maxwell excess (`\|E₁^inc(I)\| − (2\|I\| + 1)`) |
   |---|---|---|
   | 37 | 12 | **−3** |
   | 61 | 18 | **−7** |
   | 127 | 30 | **−15** |

   These match the JSON exactly. The cause is confirmed: staircase boundary points that are not extreme have degree 2–3 and are counted in `I`. These disks already violate `frontier = ext`, so they say nothing about minimisers with `h < ⊤`.
2. **The curved-boundary question.** A pinned rhombic interior **does** satisfy P1.3. When I pin the boundary layer (every point of degree below 4), the degree-4 core is Stiemke-rigid:

   | `n` | Free points | Incident struts (≥ `2\|S\| + 1`) | Nullity | Stiemke `min λ` |
   |---|---|---|---|---|
   | 37 | 19 | 48 (≥ 39) | 0 | 0.0208 |
   | 61 | 37 | 88 (≥ 75) | 0 | 0.0114 |
   | 127 | 91 | 204 (≥ 183) | 0 | 0.0049 |

   Mechanism (`[V-proof]`): along each lattice row, a non-decreasing strut velocity pinned to 0 at both ends must vanish, so a constant positive row tension is a strictly positive self-stress.

   Hence **a triangle-free curved-boundary rhombic polycrystal can satisfy P1.3**, and:
   - P1.2 is only a KKT condition with no density content;
   - rhombi with `θ → 60°⁺` approach Thue density (area per point `sin θ → √3/2`), so there is **no bulk penalty**.

   The proposed mechanism (P1.3 count + triangle-free Euler `|E₁| ≤ 2n − 4`) cannot produce a contradiction: `2n − O(√n) ≤ 2n − 4` is consistent.
3. **The optimised "triangle-free" data are not informative.** Scaling any minimiser by 1.005 gives a set in which every triangle has maximum side ≥ 1.005, with diameter `1.005·D_best(n)`:

   | `n` | Project trifree `D` | Ratio to `D_best` | Trivial `1.005·D_best` |
   |---|---|---|---|
   | 19 | 3.8703 | 1.0017 | 3.8830 |
   | 37 | 5.7709 | 1.0021 | 5.7876 |
   | 61 | 7.7067 | 1.0059 | **7.6996 (beats the optimiser)** |
   | 127 | 11.7039 | 1.0234 | **11.4933 (beats the optimiser)** |

   - For `n ≥ 61` the soft-penalty optimiser loses to the trivial baseline. `ratio_to_thue` and `c_n` at `n = 61, 127` are optimiser artifacts.
   - Their P1.2 / P1.3 diagnostics (`p12_lp_feasible_1e3 = False`) are not computed at KKT points and are meaningless.
   - Fixed-tolerance triangle-freeness can never decide #99, which concerns *exact* minimisers.

**Decision:** **KILL P3 as a theorem or Lean target, and KILL Gate 1B as designed.** Keep "`h(n) < ⊤ ⇒` unit triangle" only as a stated conjecture. Any future test must work at exact KKT minimisers (`ε = 0`), not with penalised gaps.

---

## Open `[U]` (`n_unknown = 6`)

1. [U1] strict monotonicity of `D(n)`.
2. [U2] `h(n) ≥ 2` for any `n ≥ 9`.
3. [U3] `liminf` / `limsup` of `c_n`, and the novelty of P4.1.
4. [U4] a rigidity-conditional #99.
5. [U5] general (asymmetric) realisability.
6. Gate 1A, which is pending and out of scope.

## Recommendations

- **Formalize now:** P1.1, P1.2, P1.3 and P5(a)–(d). All are sound.
  - State P1.2 as the KKT/tensegrity form (classical) and do not claim novelty.
  - Strengthen P5(d) to the adjacent-gap robust-span form and add the parity corollary.
- **P4.1:** proceed as a paper-level theorem, with the proof outline above; Lean only if Pick and Jarník infrastructure is affordable.
- **Gate 1C:** re-run with the symmetric obstruction built in (search asymmetric or C₃ configurations only).
- **Gate 1B:** retire it.
