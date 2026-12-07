# Audit 008: Independent L3 adversarial audit of two deductive extensions of the bit-frozen `n = 11` certificate (Spec 006)

## VERDICT: PASS [V]

| Item | Verdict |
|---|---|
| **Claim 1:** `|Sym(B_10*)| = 1` via the 3-line contact-graph argument | **PASS [V]** |
| **Claim 2:** Global Core Presence for **every** `A ∈ Omega(D(11))`, plus the unit-equilateral-triangle corollary at `n = 11` | **PASS [V]**, with a scope note on how to cite Erdős #99 (§2.6) |
| **JSON type cleanliness:** every `sx`, `sy`, `axis` and interval leaf is a literal integer | **PASS [V]** |

Both claims follow rigorously and unconditionally from three inputs, with zero changes to code or certificate:

- the bit-frozen certificate and verifier;
- the soundness lemmas of Audit 007;
- the result `D(11) = sqrt(z_11*)` of Audit 007.

I found no gap, quantifier mismatch or counterexample. The stated scope boundary of Claim 2 is correct, and it is in fact **conservative**: injectivity holds on all of the closed pocket, not only at active degree `<= 2` (§2.7, informational).

**Header details:**

- **as_of:** 2026-12-07T01:44Z.
- **Scope:** Claims 1–2 exactly as stated in the Audit 008 brief, evaluated against `proofs/n11_exact/verify_n11_certificate.py` (`d856fec6…`) and `proofs/n11_exact/n11_certificate.json.gz` (`7daa2ece…`).
- **Repository state:** branch `research/cycle30` at `593fa4d`.
  - Nothing in `proofs/n11_exact/` and no tracked file was modified.
  - The only write is this report.
- **Role and independence (`I2.b`, `I2.c`):** `L3` Verifier (Claude Opus, fresh audit context). This is the same auditor as Audit 007, with no `I3` participation.
  - I did not open `research/debates/`, `research/decisions/` or `experiments/results/cycle19_witnesses_and_coords.json.gz`.
  - A plain `git status` printed the *names* of two untracked files there; I did not read them.
  - The brief supplied the proposed proofs, so the audit is anchored to them. I attacked every step independently and re-derived all facts from the certificate data.
- **Statement of Erdős #99:** taken from an earlier repo audit (`docs/verifications/cycle14_phase1_opus_audit.md`, which cites erdosproblems.com/99). It is `[S]` here and was not re-fetched.
- **Toolchain:** CPython 3.14.6 in a disposable venv with sympy 1.14.0 and mpmath 1.3.0. The auditor's own Audit 007 clean-room module was used; no author code was imported.

### Frozen-artifact hashes (`[V]`, recomputed at as_of)

| File | SHA-256 | Status |
|---|---|---|
| `proofs/n11_exact/verify_n11_certificate.py` | `d856fec6e5afd4f332f1c58bfaa28a9a6092fe2f5dcb0b149ff5cbc909da729d` | unchanged |
| `proofs/n11_exact/n11_certificate.json.gz` | `7daa2eceb2ad0408860f218006682eb78da3a793f29a23f4c8918017a72e335b` | unchanged |
| `n11_certificate.json` (raw) | `8e021e833a9c7b47ec730314615653779b9ee2c72019669bc8d1072fbc04eb64` | unchanged |

---

## 1. Claim 1: `|Sym(B_10*)| = 1` (`PASS [V]`)

### 1.1 Contact graph recomputed from the certificate

All 45 pairs were reduced exactly in `Q[z]/(P_11)` with SymPy from `core_eisenstein_polys`:
- 12 pairs reduce to `1`;
- 6 pairs reduce to `z`;
- both lists are identical to `unit_edges` and `diam_edges` in the certificate.

The frozen verifier additionally certifies that the other 27 pairs lie strictly inside `(1, z*)` (Audit 007 §1.6). This is the essential hidden premise: **the listed edges are exactly the pairs at distance 1 and `D`**, so the graph is complete.

| v | Unit neighbours | Unit degree | Diameter neighbours | Diameter degree | Active degree |
|---|---|---|---|---|---|
| 0 | 8 | 1 | 3, 6 | 2 | 3 |
| 1 | 9 | 1 | 3, 4, 5 | 3 | 4 |
| 2 | 6, 9 | 2 | 4 | 1 | 3 |
| 3 | 7 | 1 | 0, 1 | 2 | 3 |
| 4 | 5, 8 | 2 | 1, 2 | 2 | 4 |
| 5 | 4, 7 | 2 | 1 | 1 | 3 |
| 6 | 2, 7 | 2 | 0 | 1 | 3 |
| 7 | **3, 5, 6, 8, 9** | **5** | — | 0 | 5 |
| 8 | 0, 4, 7, 9 | 4 | — | 0 | 4 |
| 9 | 1, 2, 7, 8 | 4 | — | 0 | 4 |

### 1.2 Step-by-step audit

Let `phi` be any plane isometry, possibly orientation-reversing (`phi ∈ E(2)`), with `phi(B_10*) = B_10*`.

- **Preliminary.** `phi` preserves distances, so it maps pairs at distance 1 to pairs at distance 1 and pairs at distance `D` to pairs at distance `D`.
  - By completeness (§1.1), `phi` induces an automorphism of the 2-colored contact graph.
  - It therefore preserves every vertex's unit degree, diameter degree and colored neighbourhood. ✔
- **Step 1.** `v_7` is the unique vertex of unit degree 5, so `phi(v_7) = v_7`. ✔
- **Step 2.**
  - `{v_8, v_9}` is the set of unit-degree-4 vertices, so `phi` permutes it.
  - Suppose `phi(v_8) = v_9`. Then `phi` maps the unit neighbourhood `N(v_8) = {0, 4, 7, 9}` onto `N(v_9) = {1, 2, 7, 8}`.
  - Since `phi(v_7) = v_7` and `phi(v_9) = v_8`, it maps `{v_0, v_4}` onto `{v_1, v_2}`.
  - But their diameter-degree multisets are `{2, 2}` and `{1, 3}`. Contradiction.
  - Hence `phi(v_8) = v_8` and `phi(v_9) = v_9`. ✔
- **Step 3.**
  - `(7,8)`, `(7,9)` and `(8,9)` are all exact unit edges.
  - The exact Eisenstein determinant `det(v_8 − v_7, v_9 − v_7) mod P_11 = −1`, so the Cartesian area is `(sqrt 3 / 4)·|−1| ≠ 0` and the points are non-collinear.
  - An affine isometry of `R^2` that fixes 3 affinely independent points is the identity.
  - A reflection fixes only a line pointwise, so it is covered by this argument; no separate orientation case is needed. ✔
- **Conclusion.** `phi = id`, so `|Sym(B_10*)| = 1`. ∎

### 1.3 Independent cross-checks

- **Colored-graph automorphisms.** A brute-force search with degree pruning finds exactly one: the identity.
- **Exhaustive isometry search.** An Audit 007 search over all plane isometries finds `|Sym| = 1`.
- **Unit triangles.** `B_10*` contains exactly one unit triangle, `(7, 8, 9)`.

No hidden premise is missing: completeness of the contact graph and set-wise invariance are both satisfied.

---

## 2. Claim 2: Global Core Presence and the `n = 11` unit-triangle corollary (`PASS [V]`)

**Theorem.** Let `D(11) = sqrt(z*)`, which is Audit 007 `[V]`. Every `A ∈ Omega(D(11))` is isometric to `B_10* ∪ {p}` for some `p` in `P̄(B_10*) = {p : 1 <= ||p − q|| <= D(11) for all q ∈ B_10*}`. No `m`-minimality is assumed.

### 2.1 Definitions used

- **Normalization of `D(11)`.** Every `A ∈ Omega(D(11))` has minimum distance exactly 1 and diameter exactly `D(11)`. Otherwise `A/mu`, or `A` itself, would beat the minimum `D(11)`.
- **Active edges.** "Active" therefore means a pair at distance exactly 1 or exactly `D(11)`, uniformly for every element of `Omega(D(11))`. After the normalizing similarity `N_A` (scale `U/D(11)`), these are the squared distances `s* = U^2/z*` and `U^2`.
- **Counts.** `m(A)` is the number of diameter pairs. `z_0(A)` is the number of vertices of active degree 0.

### 2.2 Quantifier audit of the frozen verifier: no dependence on `m`-minimality

I re-read all 695 lines. The code never references `m` or `argmin`. The only related comment (line 418, "for any global minimizer in pts") concerns `S_max >= s*`, which holds for every feasible configuration in the boxes.

| Component | What it certifies, for real `X` in the boxes | Uses `m`-minimality? |
|---|---|---|
| `enumerate_grid_b_roots` plus the symmetry reduction | Every normalized `A ∈ Omega(D(11))` has an isometric copy in a canonical root. Reflections and the mirror preserve `Omega(D(11))`. | **No** |
| `propagate` and the interval leaves | No real `X` with all squared distances in `[L_11, U^2]` lies in the box. | **No** |
| `verify_farkas` | Same as above, via the secant/tangent relaxation. | **No** |
| `verify_cone` | For **every** such `X` with minimum squared distance `s*`: `(p_a − X_j)·h > 0` on every pair at `s*` incident to `a`, and `< 0` on every pair at `U^2` incident to `a`. | **No.** The geometry is unconditional; only Audit 007's *use* of `C` leaves (exclusion) relied on argmin. |
| `verify_frames_exact` and the `"L"` leaves | Every such `X` with `s* >= U^2/z*` has its 10 labeled slots exactly equal to `rho(X*_f)` (Lemma 3.1). | **No** |
| `verify_global_tree` | The leaves cover the root: closed children `[lo, cut] ∪ [cut, hi]`. | **No** |

### 2.3 Step-by-step audit of the proposed proof

1. **Descent lemma.** For any `A ∈ Omega(D(11))`, any diameter pair, any orbit element and any admissible cell choice, `X(A)` lies in at least one leaf. Every leaf containing `X(A)` is `"L"` or `"C"`, since interval and Farkas leaves contain no feasible real point.
   - If `X(A)` lies on a cut or a cell boundary, it lies in *both* children or cells, and *each* reached leaf is `"L"` or `"C"`.
   - The argument below works for any choice. ✔
2. **Case L.**
   - Lemma 3.1 needs `s* >= s0 = U^2/z*`. Here `s* = U^2/D(11)^2 = s0`, using Audit 007.
   - So the 10 labeled slots equal `rho(X*_f)` exactly.
   - `N_A` has scale `U/D(11)` and `X*_f` has scale `U/sqrt(z*)`. These are equal, so `N_A^{-1} ∘ rho ∘ S_f` is an **isometry** carrying `B_10*` onto the 10 core points of `A`.
   - The 11th point `p` satisfies `1 <= ||p − q|| <= D(11)`, because `A ∈ Omega(D(11))`. So `p ∈ P̄`. ✔
3. **Case C: the move lemma.** Let `p_a(ε) = p_a + ε·h`.
   - **Active minimum pairs at `a`:** `||p_a(ε) − X_j||^2 = s* + 2ε·dot + ε^2·||h||^2 > s*` for **all** `ε > 0`, since `dot > 0`.
   - **Active diameter pairs at `a`:** `U^2 + 2ε·dot + ε^2·||h||^2 < U^2` exactly when `0 < ε < −2·dot/||h||^2`.
   - **Inactive pairs at `a`:** finitely many, strictly inside `(s*, U^2)`; by continuity they stay strictly inside for small `ε`.
   - **Pairs not involving `a`:** unchanged.
   - Choose `ε` below every threshold. Then `A' = N_A^{-1}(X')` satisfies:
     - minimum distance `>= 1` and diameter `<= D(11)`, so `A' ∈ Omega(D(11))`;
     - `m(A') <= m(A) − 1`, because the pair `{0, 1}` is broken and no pair at `U^2` is created;
     - the moved vertex has active degree 0 in `A'`, while it had degree `>= 1` in `A` (the pair `{0, 1}`);
     - no vertex gains an active edge, and every vertex that had degree 0 keeps it.

     Hence `z_0(A') >= z_0(A) + 1`. ✔
4. **Can `A'` have minimum distance `> 1` or diameter `< D(11)`? No.**
   - If `diam(A') < D(11)` with minimum `>= 1`, `D(11)` is not the minimum. Contradiction.
   - If the minimum is `mu > 1`, then `A'/mu` has diameter `< D(11)`. Contradiction.
   - In both cases this uses only that `D(11)` is the minimum, which is established and attained in Audit 007. In particular, a `"C"` leaf whose move would break *all* diameter pairs can never contain a real optimum. ✔
5. **Iteration and termination.** Set `A_{r+1} = A_r'` while the chosen descent of `A_r` ends in `"C"`. Two independent bounds guarantee termination:
   - `m` strictly decreases inside `{1, …, 55}`;
   - `z_0` strictly increases inside `{0, …, 11}`.

   The final `A_k` ends in `"L"`. ✔
6. **Bound `k <= 1`.**
   - `A_k ≅ B_10* ∪ {p}`. The 18 active edges of `B_10*` are present in `A_k`, so each core vertex has active degree `>= 3` there (degrees `[3,4,3,3,4,3,3,5,4,4]`).
   - Hence `z_0(A_k) <= 1`.
   - Since `z_0(A_k) >= z_0(A_0) + k >= k`, we get `k <= 1`, and `z_0(A_0) >= 1` forces `k = 0`. ✔
7. **Case `k = 1`: bookkeeping.**
   - `A_1 = N^{-1}(X')`, where `N` is the composite of the normalizing similarity and the orbit isometry. `X'` differs from `X = N(A_0)` only in slot `a`.
   - So `A_1 \ {a_1} = A_0 \ {a_0}` **pointwise**.
   - In `A_1`, `a_1` has degree 0 while every point of the `"L"`-certified core copy has degree `>= 3`. So the copy is exactly `A_1 \ {a_1} = A_0 \ {a_0}`.
   - Therefore there is an isometry `psi` with `psi(A_0 \ {a_0}) = B_10*`.
   - `psi(a_0) ∈ P̄`, because `A_0 ∈ Omega(D(11))`. ✔ ∎

**Minor presentational notes (not gaps).**

- The cone step needs only `s* <= S_max`, which holds for any feasible `X` whatever `s*` is. The identity `s* = U^2/z*` is needed only in Case L.
- The bound "`k <= 54` by `m`" is superseded by `k <= 1`.
- "Equal `X*(B_10*)` up to isometry" should read "equal `rho(X*_f)` exactly in normalized coordinates". It is an isometry, not a similarity, *because* `D(11) = sqrt(z*)`.

### 2.4 Edge-case attacks requested by the brief

| Attack | Resolution |
|---|---|
| `X(A)` on a cut (`x = cut`) or cell boundary (`y = 0`) | Every leaf containing `X(A)` is `"L"` or `"C"` (§2.3.1). Empirically, both branches were followed at every boundary (tolerance `1e-40`) and no other leaf was ever reached (§2.8). |
| `z_0(A_0) >= 1` initially | `k = 0` is forced, so **every** descent of such an `A_0` must end in `"L"`. This is a sharp, testable prediction. Confirmed: 744/744 descents of degree-0 rattler configurations end in `"L"`. |
| `A'` with minimum `> 1` or diameter `< D(11)` | Impossible; see §2.3.4. |
| `p_a` with 0 unit and `>= 1` diameter pairs, or `>= 1` of each | Handled uniformly by the two strict inequalities in §2.3.3. The unit case holds for all `ε > 0`; the diameter case for `ε < −2·dot/||h||^2`. |
| Bookkeeping `A_0 \ {a_0} = A_1 \ {a_1}` | Exact pointwise equality (§2.3.7). Numerically, after the round trip through normalization, the move and denormalization, the other 10 points of all 91 moves agree with the originals to within `1e-40`. The residual is arithmetic round-off only. |
| Does the corollary follow with no extra assumptions? | Yes (§2.6). |
| Circularity with Audit 007 | None (§2.5). |

### 2.5 Dependency check (no circularity)

The dependencies form a chain:
- Audit 007 established `D(11) = sqrt(z*)` from the certificate, the upper-bound construction, and the argmin-`m` exclusion of `"C"` leaves.
- Claim 2 *consumes* `D(11) = sqrt(z*)` together with the same leaf-soundness lemmas (§2.2).
- Nothing in Audit 007 depends on Claim 2.

### 2.6 Corollary (unit equilateral triangle at `n = 11`) and the scope of the Erdős #99 citation

- **The corollary.** Every `A ∈ Omega(D(11))` contains the isometric image of the unit triangle `(v_7, v_8, v_9)` (§1.2, Step 3). This needs zero extra assumptions. It holds in the strong "**every** minimiser" reading, and for every one of the continuum many classes.
- **Scope of #99.** Erdős #99 asks whether, **for `n` sufficiently large**, diameter-minimising unit-separated sets must contain a unit equilateral triangle; per erdosproblems.com, as recorded `[S]` in an earlier repo audit, it fails at `n = 4`.
  - The corollary is therefore an exact verified **instance at `n = 11`**. It is not a resolution of #99.
  - It should be cited as "#99 holds at `n = 11` in the every-minimiser form", never as "#99 proved".
- **Extra triangles.** `B_10*` itself contains exactly one unit triangle. The rattler can create more; for example, `p_H = (1/2, sqrt3/2)` adds `(p, v_8, v_9)` and `(p, v_0, v_8)`.

### 2.7 Scope-boundary audit

- **Well-defined.** For every `p ∈ P̄`, `B_10* ∪ {p} ∈ Omega(D(11))`. The minimum is exactly 1 via the core's unit edges, and the diameter is exactly `D(11)` via the core's diameter edges. ✔
- **Surjective onto `Omega(D(11))/E(2)`.** This is the theorem. ✔
- **Injective at `p` of active degree `<= 2`.**
  - Suppose `phi(B_10* ∪ {p}) = B_10* ∪ {p'}`.
  - `phi` preserves active degree; both sets share the thresholds 1 and `D(11)`. Every core vertex has degree `>= 3` in either set.
  - So `phi(p) = p'`, hence `phi(B_10*) = B_10*`, so `phi = id` by Claim 1, and `p = p'`.
  - This covers the open disk `B_{1/20}(p_11^cert)`, where the degree is 0. ✔
- **No claim at degree `>= 3`, and no claim that `P̄` is a 2-disk.** Correctly stated, and not an overclaim.
- **Observation (informational, `[V]` high-precision numerics, beyond the claimed scope).** Injectivity in fact holds on **all** of `P̄`.
  - Suppose `phi(p) = v ∈ B_10*`. Then `phi(w) = p'` for some `w ∈ B_10*`, and `phi` maps `B_10* \ {w}` onto `B_10* \ {v}`.
  - An exhaustive search over all `(v, w)` and all `E(2)` maps finds only `v = w` with `phi = id` on the 9 points.
  - The distance multisets of non-congruent 9-subcores differ by `>= 0.310` in squared distance, against an arithmetic error of `~1e-100`.
  - So `phi = id`, and then `p = v`, which contradicts `||p − v|| >= 1`.
  - Hence `p ↦ [B_10* ∪ {p}]` is a **bijection** `P̄ → Omega(D(11))/E(2)`.
  - To *claim* this, the authors should add the finite 9-subcore check in exact or interval arithmetic. It is not needed for Claims 1–2.

### 2.8 Adversarial empirical stress of Claim 2's predictions (`[V]`)

Method:
- I sampled `p` over the **entire closed pocket**: 124 interior grid points (spacing 0.0125), 240 boundary points, and 7 corners.
  - Boundary points: rays from `p_11^cert`, bisected to the boundary, then projected exactly, at 110 digits, onto the active circle.
  - Corners: all pairwise intersections of unit and `D` circles that lie in `P̄`.
- The pocket is `≈ [0.375, 0.548] × [0.867, 1.172]` with area `≈ 0.0191`, well inside the sampled box.
- Every configuration was normalized by **every** diameter pair (core pairs and rattler pairs), every orbit element and every boundary cell choice, and traced through the frozen tree with both branches followed on cuts.

| Prediction | Result |
|---|---|
| P1: no feasible descent ends in an interval or Farkas leaf | 2,317 leaves reached: 2,226 `"L"` and 91 `"C"`. **0 excluded.** |
| P2: rattler of degree 0 (`z_0 >= 1`) means every descent ends in `"L"` | 124 configurations, 744 descents, **744 `"L"`**. |
| P3: every `"C"` leaf moves the rattler; a core anchor would need a second copy of `B_10*` | **91/91** move the rattler. 0 move a core vertex. |
| P4: each `"C"` move gives `m' < m`, moved degree 0 and `A' \ {a'} = A \ {a}`, and `A'` traces only to `"L"` | **91/91.** For example, `m` goes 7 → 6 and `z_0` goes 0 → 1. Every `A'` traces only to `"L"`, with 0 issues. |
| P5: every `"L"` leaf uses the true core (labels map to the core) | **2,226/2,226.** No alternative copy was ever used. |

Contact patterns of the rattler (unit, diameter):

| (unit, diam) | Count |
|---|---|
| (0, 0) | 124 |
| (1, 0) | 153 |
| (0, 1), the `v_3` diameter arc | 87 |
| (3, 0), `p_H = (1/2, sqrt3/2)` | 3 |
| (1, 1), corner `(0.3741, 0.9274)` | 1 |
| (2, 1), corner `(0.5498, 1.1778)` | 3 |

Every corner configuration gives 6 `"L"`, or 6 `"L"` + 1 `"C"` when it has a rattler diameter pair.

---

## 3. JSON type cleanliness (`PASS [V]`)

This confirms Audit 007 O2 on the archive. I re-parsed the raw certificate (`8e021e83…`) with strict hooks.

| Check | Result |
|---|---|
| JSON float tokens (`parse_float`) | **0** |
| `NaN`/`Infinity` tokens (`parse_constant`) | **0** |
| JSON `true`/`false` anywhere in the document | **0** |
| Objects with duplicate keys (`object_pairs_hook`) | **0** |
| `"L"` leaves: `f`, `sx`, `sy` with `type(...) is int` | 52/52, 52/52 and 52/52 |
| Split nodes: `idx`, `axis`, `cut` with `type(...) is int` | 801,250/801,250 each |
| Explicit interval leaves equal to the literal integer `0` | 209,414/209,414 |
| Implicit interval roots (absent keys; the verifier's literal default `0`) | 71,841 (209,414 + 71,841 = 281,255 interval leaves) |
| `"C"` (`a`, `hx`, `hy`) and `"F"` (`code`, `w`) integer-typed | 128,574 and 467,159 leaves, 0 violations |

The type laxness noted in Audit 007 O2 is therefore never exercised by the archived certificate.

---

## 4. Observations (none blocking)

- **O1.** Cite the corollary as an `n = 11` instance of Erdős #99 in the every-minimiser form, not as progress on the asymptotic question (§2.6).
- **O2.** The scope boundary is conservative. Full injectivity on `P̄` holds numerically, with a 0.31 margin (§2.7). Claiming it needs an exact or interval 9-subcore certificate.
- **O3.** The comment at verifier line 418 says "global minimizer". The inequality there holds for every feasible configuration in the boxes, which is the reading Claim 2 needs. A wording fix would help future readers, but the frozen code must stay as is.
- **O4.** In write-ups, describe Case L as "exact equality with `rho(X*_f)` in normalized coordinates, hence an isometry because `D(11) = sqrt(z*)`" (§2.3, notes).

**Blocking defects: none.**

---

## 5. Ledger-ready claims and scratch provenance

| ID (proposed) | Tag | Claim | Scope |
|---|---|---|---|
| A008-1 | `[V]` | `|Sym(B_10*)| = 1`, by the 3-step contact-graph proof (unit degree 5 then 4, diameter degrees of neighbours, fixed unit triangle). | Certificate `7daa2ece…`; exact `Q[z]/(P_11)`. |
| A008-2 | `[V]` | Every `A ∈ Omega(D(11))` is isometric to `B_10* ∪ {p}` with `p ∈ P̄(B_10*)`, with no `m`-minimality assumption. | Frozen artifacts plus Audit 007 `D(11) = sqrt(z*)`. |
| A008-3 | `[V]` | Every `n = 11` minimiser contains a unit equilateral triangle. This is an `n = 11` instance of Erdős #99, not a resolution. | Same. |
| A008-4 | `[V]` | `p ↦ [B_10* ∪ {p}]` is surjective onto `Omega(D(11))/E(2)` and injective at active degree `<= 2`, including the open disk `B_{1/20}(p_11^cert)`. | Same. |
| A008-5 | `[V]`, numerical | Injectivity extends to all of `P̄`: no two distinct 9-subcores of `B_10*` are congruent, with margin `>= 0.31`. | Informational; not exact-certified. |
| A008-6 | `[V]` | The archived certificate is type-clean: 0 floats, 0 bools, 0 NaN/Infinity, 0 duplicate keys. | Raw `8e021e83…`. |

Scratch provenance (Tier 3 in `/tmp`, not committed):

| File | SHA-256 |
|---|---|
| `/tmp/audit008/claim1_json.py` | `d588a7ef96ade6adee0caaee1a34234f9ce10d812eea85244e1c2c23c6a32332` |
| `/tmp/audit008/claim2_stress.py` | `02b3e279c3d5d46d7ff5f9b25b42fe03a91bf74b379e343f102bd305d4ae9bb5` |
| `/tmp/audit008/subcore_iso.py` | `de8b2bbb6f6f582ef26de04ea7ea0d35ae19225b960c78632abf9e41dfb6b411` |
| `/tmp/audit007_cleanroom.py` (the auditor's Audit 007 clean-room module, reused) | `6861bd6e53954968c91af7aecbb18f8111a3adbc819f7e74bf4ecf8b4ee8e327` |
