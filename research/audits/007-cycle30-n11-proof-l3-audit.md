# Audit 007: Independent L3 verification of the Cycle 30 `n = 11` exact computer-assisted proof (Spec 006)

## VERDICT: PASS [V]

The theorem in scope is:

1. `D(11) = sqrt(z_11*)`, where `z_11*` is the unique root in `(8.22, 8.23)` of `P_11(z) = 9z^4 - 90z^3 + 132z^2 - 6z + 19`.
2. `h(11) = infinity`.

Both parts are established by the audited artifacts together with the short pen-and-paper reductions in §1. No blocking defect was found. Specifically:

- I re-derived every logical link of the proof from first principles.
- The official verifier replays `PASS`.
- A clean-room verifier, written from scratch, independently replays 100% of the 75,790 roots and 877,040 leaves with zero failures.
- Every optimal configuration traced through the certificate tree lands in a rigidity (`"L"`) leaf. These are 6 + 120 + 6 + 6 traces.
- All 39 genuine surgical corruptions are rejected. A 40th, semantics-preserving mutation (T09b) is correctly accepted.

The non-blocking observations are listed in §7.

- **as_of:** 2026-12-07T00:39Z. Every run reported here completed before this time.
- **Scope:** the four files in `proofs/n11_exact/` at the hashes below, and claims 1–2 of Spec 006. Claim 3 of Spec 006 (`h(7..11)` non-monotonicity) depends on earlier results and is out of scope. It is `[L]` here.
- **Repository state:**
  - Branch `research/cycle30` at `07cb7fe`.
  - `proofs/` is untracked.
  - No tracked file and nothing under `proofs/` was modified. The only write is this report.
- **Role and independence (`I2.b`, `I2.c`):** `L3` Verifier (Claude Opus, fresh context). I took no part in any `I3` debate or in the design of Spec 005/006.
  - I did **not** open `research/debates/`, `research/decisions/` or `experiments/results/cycle19_witnesses_and_coords.json.gz`.
  - Incidental exposure:
    - A path-limited `grep` for the root-list digest prefix printed ledger row `C033`.
    - I read Audit 006 §3.1–3.2 only to learn the label of that digest.
  - The task brief named an expected leaf census, the root-hash prefix `fb41485f…` and "diam(4)". Matching those numbers is therefore *anchored*. All of them were nevertheless recomputed from scratch.
- **Toolchain:**
  - Official replay: CPython 3.14.6 (`/opt/homebrew/bin/python3 -B -I -S`, stdlib only).
  - Clean room: CPython 3.14.6 in a disposable venv with sympy 1.14.0 and mpmath 1.3.0.
  - Machine: 18 cores.
- **Scratch:** the scratch scripts are Tier 3 in `/tmp`, uncommitted and not cited as primary evidence. Their hashes are in §8.

### Artifact hashes (`[V]`, recomputed)

| File | SHA-256 | Expected |
|---|---|---|
| `proofs/n11_exact/verify_n11_certificate.py` | `d856fec6e5afd4f332f1c58bfaa28a9a6092fe2f5dcb0b149ff5cbc909da729d` | match |
| `proofs/n11_exact/generate_n11_certificate.py` | `7f92ca9909395fd1c9c74f05fa746dbc4b02cdf80bd602945af7a1357e55a8eb` | match |
| `proofs/n11_exact/n11_certificate.json.gz` | `7daa2eceb2ad0408860f218006682eb78da3a793f29a23f4c8918017a72e335b` | match |
| `n11_certificate.json` (raw, decompressed, 85,932,420 B) | `8e021e833a9c7b47ec730314615653779b9ee2c72019669bc8d1072fbc04eb64` | match |
| `proofs/n11_exact/n11_verification_receipt.json` | `8b0d04b920b834fffd48a7d191b2388af260a5d8b44eb68496d024834ab5a4df` | match |

### Check summary

| Check | Result |
|---|---|
| 1. First-principles soundness of the proof chain | **PASS [V].** Every link was re-derived (§1). The `verify_cone` lemma and the Lemma 3.1 constant `(16 + 8R)·Σw` are both sound. No counterexample could be constructed. |
| 2. Line-by-line code audit of the verifier | **PASS [V].** There is zero float arithmetic in any decision. The only `float`/`round` calls are post-check receipt cosmetics. There is no exploitable type bypass; bool/float laxness is harmless (§7, O2). |
| 3. Isolated official replay | **PASS [V].** Exit 0, stdout `PASS`, 359.3 s. The receipt matches field-by-field except `elapsed_sec`. |
| 4. Clean-room verifier (no author imports) | **PASS [V].** 75,790/75,790 roots and 877,040 leaves replayed with 0 failures. Every count, the depth (66) and the per-frame local counts match. The root list is byte-identical to the official one (`fb41485f…`). All 6 frames pass with the true interval Jacobian. |
| 5. Non-exclusion and geometric stress | **PASS [V].** 138/138 optimal-configuration traces end in `"L"` leaves. The 10 pocket-arc (`m = 7`) configurations end in `"C"` leaves, and each emitted direction strictly lowers `m` from 7 to 6 on the true configuration. |
| 6. Tamper controls | **PASS [V].** 39/39 genuine corruptions are rejected with a nonzero exit, each by the intended check; all 14 brief items are covered. One extra mutation (T09b) drops a redundant Farkas multiplier; the result is still a valid proof, so accepting it is correct, and this was confirmed independently. Benign controls: see §6. |

---

## 1. First-principles proof audit (`[V]`)

Notation:
- `Omega(D)` is the set of 11-point planar sets with minimum distance `>= 1` and diameter `<= D`.
- `D(11) = min{D : Omega(D) != empty}`.
- `m(A)` is the number of pairs at distance exactly `D(11)`.
- `U = 2^25`, `U2 = U^2`, `s0 = U^2 / z*`, `L = L_11 = 136,932,555,224,861`.

### 1.1 Existence and extremality

- **The minimum exists.** Translate one point to the origin. The configurations with minimum distance `>= 1` and diameter `<= sqrt(z*)` form a compact, nonempty set; it is nonempty by §1.6. The diameter is continuous on it, so `D(11)` is attained.
- **The argmin of `m` exists.** `m` takes values in `{1, …, 55}`, so `A* ∈ argmin_{Omega(D(11))} m` exists. No compactness is needed for this step.
- **Every `A ∈ Omega(D(11))` has minimum distance exactly 1.** If the minimum were `mu > 1`, then `A/mu` would have diameter `< D(11)`.
- **Every `A ∈ Omega(D(11))` has diameter exactly `D(11)`.** Otherwise the definition of `D(11)` is contradicted.
- **Consequently, `m(A) >= 1`.** After the similarity in §1.2, every pairwise squared distance lies in `[s*, U^2]`, where `s* = U^2 / D(11)^2` is attained.
- **The tree's lower bound is a relaxation.** By §1.6, `D(11)^2 <= z*`, so `s* >= s0 > L`.
  - The bound `L <= U^2/z_hi <= s0` is certified by `L·z_hi <= U^2 < (L+1)·z_lo`.
  - The clean room gives `U^2/z* − L = 0.41380535…`.
  - So `lo = L` is a valid relaxation of the true lower bound `s*`.

### 1.2 Grid B zero-loss cover and symmetry breaking

**Normalization.** Pick any diameter pair `(p0, p1)` of `A*`. The orientation-preserving similarity `p0 → (0,0)`, `p1 → (U,0)` scales by `U / D(11)`.

**Cover.**
- The other 9 points lie in the lens `x^2 + y^2 <= U^2`, `(x−U)^2 + y^2 <= U^2`.
- So `0 <= x <= U` and `|y| <= (sqrt 3 / 2)·U < 7U/8`, using `4·(7U/8)^2 = 3.0625·U^2 > 3·U^2`.
- The closed cells `[ix·U/4, (ix+1)·U/4] × [−7U/8 + iy·7U/32, …]` cover this region.
- Because `32 | U`, every cell endpoint is an integer.

**At most one point per cell.**
- The cell diagonal squared is `113·U^2/1024 = 124,244,813,938,688 < L <= s*`.
- So any choice of a containing cell per point (including points on cell boundaries) yields 9 **distinct** cells.
- Those cells are pairwise `possible` and `possible` with both anchors, because each cell contains its point. Hence they form a 9-clique of the compatibility graph.

**y-reflection.** Let `P`, `N`, `Z` count the free points with `y > 0`, `y < 0` and `y = 0`.
- If `P + Z >= 5`, assign the `Z` points to the upper cells (`iy >= 4`, i.e. `y ∈ [0, 7U/32]`).
- Otherwise `N >= 5`; reflect `y → −y` and do the same.
- Reflection is an isometry, so it preserves `Omega`, `m` and the argmin.

**x-mirror.**
- `x → U − x`, followed by relabeling the anchors, is an isometry. It maps cells by `(ix, iy) → (3 − ix, iy)` and preserves the upper count.
- The valid-cell set is mirror-closed (checked).
- For any `S`, one of `S` and `M(S)` is lexicographically `<=` the other, and `M(M(S)) = S`. So some element of the orbit satisfies `sorted(mirror) >= chosen`.
- No 9-set is mirror-fixed: no cell is self-mirror and 9 is odd. The clean room found 0 such sets.

**Root labeling.** The free points occupy slots 2..10 in increasing cell order. The verifier's pool positions are monotone in the cell index, so lexicographic order is identical either way.

**DFS completeness.**
- The DFS enumerates each clique once, in increasing order.
- The pruning `popcnt(nxt) >= need − 1` is a necessary condition, so it is sound.
- The clean room used a different clique-extension algorithm and got the same list.

Conclusion `[V]`: every argmin configuration has an isometric normalized copy inside some canonical root, with zero loss.

### 1.3 Anchor active-cone pruning (`verify_cone`). Critical scrutiny.

**Claim.** Suppose a normalized `X` (from `A* ∈ argmin m`) lies in the contracted boxes `pts` of a `"C"` leaf. Then a contradiction follows.

**Proof (re-derived).** Write `p_a ∈ {(0,0), (U,0)}`. The anchor boxes are degenerate, invariant under `propagate`, and checked again at verifier line 414.

1. **`s* <= S_max`.**
   - `s* = min_{i<j} ||X_i − X_j||^2`.
   - For every pair, `||X_i − X_j||^2 <= reach_x^2 + reach_y^2`, because `X_i ∈ pts[i]` and `X_j ∈ pts[j]`.
   - Taking the minimum over the same 55 pairs gives `s* <= S_max`. ✔
2. **The unit candidates capture every active minimum-distance edge at `a`.**
   - If `||p_a − X_j||^2 = s*`, then `gap(p_a, pts[j])^2 <= ||p_a − X_j||^2 = s* <= S_max`.
   - The test `dx_min² + dy_min² <= S_max` is non-strict. ✔
3. **The diameter candidates capture every active diameter edge at `a`.**
   - If `||p_a − X_j||^2 = U^2`, then `reach^2 >= U^2`.
   - The test is `>= U2`, also non-strict. ✔
   - `j = 1 − a` always qualifies, since `reach = (U, 0)`. Its test forces `hx > 0` when `a = 0` and `hx < 0` when `a = 1`. ✔
4. **The extrema are exact.**
   - `(p_a − q)·h = (ax − qx)·hx + (ay − qy)·hy` is separable and affine in each coordinate of `q`.
   - Over an axis-aligned closed rectangle, its exact minimum and maximum are the sums of per-coordinate endpoint extrema. This holds for zero-width boxes as well.
   - So `min_dot > 0` gives `(p_a − X_j)·h > 0` for the true `X_j`, and `max_dot < 0` gives `(p_a − X_j)·h < 0`. ✔
5. **The perturbation `p_a(ε) = p_a + ε·h` works for small `ε > 0`.**
   - `d/dε ||p_a(ε) − X_j||^2 |_{ε=0} = 2·(p_a − X_j)·h`.
   - Active minimum edges at `a` strictly increase.
   - Active diameter edges at `a` strictly decrease. This includes the pair `{0, 1}`.
   - Non-active pairs at `a` have `s* < d^2 < U^2`; by continuity they stay inside for small `ε`.
   - Pairs not involving `a` are unchanged.
   - The new set `A'` therefore has minimum distance `>= 1` and diameter `<= D(11)`, so `A' ∈ Omega(D(11))`.
   - It also has `m(A') <= m(A*) − 1`.
   - If `m(A') = 0`, its diameter is `< D(11)`, which contradicts the definition of `D(11)`. Otherwise it contradicts minimality of `m`. ∎
6. **Edge cases.**
   - **Collinear points or zero-width boxes:** handled by step 4.
   - **A pair at both `s*` and `U^2`:** impossible for 11 points. If the boxes allowed it, the two checks would conflict and the leaf would be rejected, never accepted.
   - **`D(11) < sqrt(z*)` versus `= sqrt(z*)`:** the lemma uses only `A* ∈ argmin m` over `Omega(D(11))`. It needs neither `L` nor `z*`.
   - **`pts[0]` and `pts[1]`:** checked equal to the fixed anchors.
   - **Signs of `ax − bx0`, `ax − bx1`, …:** handled exactly by min/max over both endpoints.
7. **Counterexample attempt.** In §5.2 I built configurations with `m = 7`, which are deliberately *not* in the argmin. Every `"C"` leaf they reached emitted a direction that, on the true configuration:
   - kept all 55 squared distances `>= s0` and `<= U^2`, and
   - reduced `m` from 7 to 6.

   All 138 traces of truly optimal configurations (`m = 6`) reached `"L"` leaves, never `"C"` (§5.1). No counterexample was found. The proof above shows none exists.

**Cone-leaf note.** The cone lemma excludes only argmin-`m` configurations, not all feasible ones. The logical chain in §1.7 uses it exactly that way.

### 1.4 Lemma 3.1 core rigidity (`verify_frames_exact` and the `"L"` leaves)

**Setup.**
- Frame `(a, b)` is a diameter edge of `B_10*`.
- `X*` is the U-scaled frame copy, with `X*_a = (0,0)` and `X*_b = (U,0)` exactly. Its unit edges have `g_e(X*) = s0` and its diameter edges have `g_e(X*) = U^2`, exactly in `Q[z]/(P_11)`.
- `Y = X − X*` on the 8 moving points. `Y_a = Y_b = 0` exactly.
- `r = ||Y||_∞`.
- `σ_e = −1` for the 12 unit edges and `+1` for the 5 non-anchor diameter edges.
- `Δg_e = 2·(X*_i − X*_j)·(Y_i − Y_j) + ||Y_i − Y_j||^2`.

**Sign of `σ_e·Δg_e`.**
- Unit edge: `g_e(X) >= s* >= s0`.
- Diameter edge: `g_e(X) <= U^2`.
- So `σ_e·Δg_e <= 0` in both cases. For unit edges, `σ_e·Δg_e <= −(s* − s0)`.

**Linear term.**
- Let `T = Σ_e w_e·σ_e·∇g_e(X*)`, the true Jacobian combination.
- `total` is the same sum with integer centers `c`, where `|X*_i[d] − c_i[d]| <= 1` (verified).
- Each edge contributes to at most 4 moving columns, with error `<= 2·w_e·(1 + 1) = 4·w_e` each.
- Hence `||T − total||_1 <= 16·Σw`, and `||T − U·S·t_k||_1 <= residual + 16·Σw`, where `S = weight_scale`.

**Quadratic term.**
- `σ_e·||ΔY||^2 >= −||ΔY||^2 >= −(2r)^2·2 = −8r^2` for unit edges.
- It is `>= 0` for diameter edges.

**Combining.** Choose `k` with `|Y_k| = r` and the sign that makes `t_k·Y = r`. Then:

```
0 >= Σ w σ Δg >= U·S·r − (residual + 16Σw)·r − 8r²·Σw
             >= r·(U·S − residual − (16 + 8R)·Σw)        (using r <= R)
```

- The check `residual + (16 + 8R)·Σw < U·S` therefore forces `r = 0`, so `X = X*`.
- Then the unit edges of `X` have squared length `s0`, so `s* <= s0`, i.e. `D(11)^2 >= z*`.
- Combined with `s* >= s0`, this gives equality.

**Re-derived constant.** The constant is exactly the verifier's `(16 + 8·radius)·Σw`. ✔

**Radius in the leaf.** `|X − X*| <= max(|box − c|) + |c − X*| <= max(|box − c|) + 1 <= R`. This is precisely the `+1 <= rad` test. ✔

**Orientations `(sx, sy)`.**
- `ρ ∈ {id, x → U − x, y → −y, both}` are exactly the isometries preserving `{(0,0), (U,0)}`.
- With `sx = 1`, frame anchor `a` (center `(0,0)`) maps to `(U,0)`, which is slot 1. That is why the labels require `(labels[a], labels[b]) = (1, 0)`. ✔
- `ρ^{-1}` preserves every distance constraint and maps boxes to boxes with identical per-axis offsets: `|x − (U − c)| = |(U − x) − c|`. So applying Lemma 3.1 to `ρ^{-1}(X)` is valid.
- The checks for all 10 `core_k` include the anchors, which hold trivially.
- `labels_10` is checked to be injective.
- No gap arises from swapping `sx`, flipping `sy`, or from the quadratic term. ✔

**Interval re-verification (clean room, `[V]`).** I used rigorous mpmath interval arithmetic for the *true* `X*`, computed from exact `B_10*`; the integer centers are **not** used for `T`. All 6 frames × 32 directions satisfy the true-Jacobian inequality `||T − U·S·t||_1 + 8R·Σw < U·S`. They also satisfy the integer inequality, recomputed independently.

| Frame | R (cert) | Max `R` allowed by the true Jacobian | Min relative slack (integer check) | Min relative slack (true Jacobian) | max `|U·X* − c|` | `σ_min(J)/U` |
|---|---|---|---|---|---|---|
| (0,3) | 58,140 | 58,144.34 | 4.34e-5 | 7.46e-5 | 0.4975 | 0.0593 |
| (0,6) | 61,540 | 61,544.24 | 3.97e-5 | 6.89e-5 | 0.4394 | 0.0596 |
| (1,3) | 56,071 | 56,075.35 | 4.39e-5 | 7.76e-5 | 0.4975 | 0.0660 |
| (1,4) | 57,799 | 57,803.28 | 4.13e-5 | 7.41e-5 | 0.4353 | 0.0688 |
| (1,5) | 55,407 | 55,410.87 | 3.65e-5 | 6.99e-5 | 0.4625 | 0.0695 |
| (2,4) | 55,698 | 55,702.14 | 4.11e-5 | 7.44e-5 | 0.4742 | 0.0733 |

The radii are chosen tightly, about 4 units below the true limit, but the slack is strictly positive and certified exactly. In each frame the 17×16 Jacobian has full column rank.

### 1.5 Farkas leaves and interval propagation are sound for all real configurations

**`narrow_axis`.** With `ny <= |py − qy| <= fy`:
- `(px − qx)^2 <= hi − ny^2`. If this is `< 0`, the box is empty. Otherwise `|px − qx| <= sqrt(rem) <= ceil_isqrt(rem)`.
  - `ceil_isqrt(n) = isqrt(n − 1) + 1` equals `⌈√n⌉` for `n >= 1`, and the function returns 0 for `n = 0`.
  - Rounding up is the sound direction for real points.
- `(px − qx)^2 >= lo − fy^2 = z`, so `|px − qx| >= sqrt(z) >= isqrt(z)`. Rounding down is sound.
  - If `b − c < lower`, then `px − qx >= lower` is impossible, so `px <= qx − lower <= d − lower`.
  - Symmetrically, if `d − a < lower`, then `px >= c + lower`.
- Every new endpoint is an integer, and the true real point stays inside. ✔

**`propagate`.**
- The rejection tests `gap^2 > hi` and `reach^2 < lo` are necessary conditions.
- Every narrowing uses old (superset) boxes.
- The anchors are degenerate and can only stay put or empty.
- The cap of 5 sweeps affects only tightness, never soundness. ✔

**Farkas, lower (`code` even).**
- Write `δ = X_i[d] − X_j[d] ∈ [α, β]`.
- The secant bound `(δ − α)(δ − β) <= 0` gives `δ^2 <= sδ − αβ`, with `s = α + β`.
- So `L <= Σ_d (s_d·δ_d − α_d·β_d)`. Multiplied by `w > 0`, this gives `−w·Σ s·δ <= −w·L − w·Σ αβ`.
- This matches `factor = −w·s` and `rhs −= w·L + w·αβ`. ✔

**Farkas, upper (`code` odd).**
- The tangent bound `(δ − s/2)^2 >= 0` gives `δ^2 >= sδ − s^2/4` for **any** `s`.
- Then `U^2 >= Σ (s·δ − s^2/4)`. Multiplied by `4w`, this gives `4w·Σ s·δ <= 4w·U^2 + w·Σ s^2`.
- This matches the code. ✔

**Farkas, combination.**
- Summing gives `coef·X <= rhs` for every feasible real `X` in the boxes.
- The verifier computes the exact box minimum of `coef·X` (lower endpoint for `c >= 0`, upper otherwise).
- `minimum > rhs` therefore proves infeasibility. ✔

**Ranges.** `w` must be an `int` and `> 0`. A negative `code` gives `i < 0`, which is rejected. `0 <= i < j < 11` is checked.

### 1.6 Upper bound and `h(11) = infinity`

- **`P_11` is irreducible.**
  - `P_11 ≡ 4z^4 + 2z^2 + 4z + 4 (mod 5)`; monic form `z^4 + 3z^2 + z + 1`.
  - It has no root in `F_5` and none of the 25 monic quadratics divides it.
  - The content is 1 and the leading coefficient is `9 ≢ 0 (mod 5)`, so `P_11` is irreducible over `Q`.
  - Independent confirmations:
    - SymPy factors over `Q`, mod 5 and mod 7, and finds `P_11` irreducible in each.
    - An exhaustive search over `Z` finds no rational roots (12 candidates) and no quadratic × quadratic factorization (24 divisor/sign cases, all with nonzero determinant).
- **Root isolation.**
  - The Sturm chain has length 5 and ends in a nonzero constant, so `P_11` is square-free.
  - `V(8.22) − V(8.23) = 1`.
  - `P(8.22) = −56221331/6250000` and `P(8.23) = 3031545169/100000000`.
  - `P_11` has two real roots in total: 1.8273158901833… and 8.2222953116864….
  - The discriminant is `−720076013568`.
- **Contact graph of `B_10*`.**
  - All 45 pairwise squared distances were reduced exactly in `Q[z]/(P_11)`.
  - 12 pairs reduce to `1` and 6 reduce to `z`.
  - The 27 inactive pairs lie strictly inside `(1, z*)`, rigorously: min `d² − 1 = 0.170568`, min `z* − d² = 0.779342`.
  - The Eisenstein-to-Cartesian map `(u + v/2, v·sqrt(3)/2)` is an isometry for the form `du² + du·dv + dv²`. The numerical residual on the active edges is `4.7e-89`.
- **Rattler disk** (center `(451103/10^6, 950717/10^6)`, `ε = 1/20`, rigorous intervals):
  - Minimum distance to the core minus 1 is `0.0523101874913`, attained at core 0.
  - `D − max distance` is `0.0523102032096`, attained at core 3.
  - So `B_{1/20}` is certified. The largest certifiable radius is about `0.05231`, and radius `1/10` fails (also confirmed by tamper T04).
  - For `|p − p_c| < ε`, the triangle inequality gives every `|p − q| ∈ (1, D)`. Hence `B_10* ∪ {p} ∈ Omega(sqrt(z*))`, with minimum distance exactly 1 and diameter exactly `sqrt(z*)`, which gives `D(11) <= sqrt(z*)`.
- **Non-congruence.** This is the specific "isometry maps `p` to a core vertex" worry, and it is rigorously excluded.
  - In `B_10* ∪ {p}`, `p` has active degree 0: all its distances lie strictly in `(1, D)`.
  - Every core vertex has active degree `>= 3`: the degrees are `[3,4,3,3,4,3,3,5,4,4]`.
  - An isometry `φ: B_10* ∪ {p} → B_10* ∪ {p'}` preserves the distances `1` and `D`, so `φ(p) = p'` and `φ(B_10*) = B_10*`.
  - `Sym(B_10*)` is **trivial**, `|Sym| = 1`. I established this two ways: an exhaustive search over all plane isometries mapping a fixed pair onto every equal-length pair, both orientations, at a tolerance of `1e-60`; and the automorphism group of the 2-colored active graph, which is trivial over all `10!` permutations.
  - So `φ = id` and `p' = p`.
  - The map `p ↦ [B_10* ∪ {p}]` is therefore **injective** on the open disk, giving continuum many pairwise non-congruent optimal sets. Hence `h(11) = infinity` `[V]`.

### 1.7 Assembly

1. By §1.6, `D(11) <= sqrt(z*)`.
2. Take `A* ∈ argmin m` and normalize it into a canonical root (§1.2).
3. Descend the verified tree. At each split, `[lo, cut] ∪ [cut, hi]` covers the box, so `X` stays in some child.
4. `X` cannot sit in an interval or Farkas leaf (§1.5), because its squared distances lie in `[s*, U^2] ⊂ [L, U^2]`.
5. `X` cannot sit in a cone leaf (§1.3).
6. So `X` lies in an `"L"` leaf, and §1.4 gives `D(11)^2 >= z*`.
7. Hence `D(11) = sqrt(z*)`, and by §1.6, `h(11) = infinity`. ∎

There is no circularity: the upper bound is from an explicit construction. `L` leaves exist (52 of them), as they must, since the optimum exists.

---

## 2. Line-by-line code audit of `verify_n11_certificate.py` (`[V]`, all 695 lines read)

| Area (lines) | Finding |
|---|---|
| Imports and float use (17–30, 282, 679–680) | Only stdlib. `float()` (L282) and `round(…, 9)` (L679–680) run **after** every check and only feed receipt display fields. `time` is used only for `elapsed_sec`. No float enters any decision. *(The brief cites lines 674–675; in this file those lines hold the SHA fields, and the float cosmetics are at 282/679–680.)* |
| `Box` (42–101) | Closed rational intervals with `check(lo <= hi)`. `+`, `−`, `*` and `square` are correct outward enclosures. `/` requires `0 ∉ o` and uses `[1/o.hi, 1/o.lo]`, correct for either sign. `sqrt`: the lower end `isqrt(⌊lo·s²⌋)/s <= √lo`; the upper end `isqrt(⌊hi·s²⌋) = ⌊√(hi·s²)⌋`, incremented unless exact, gives `>= √hi`. This is sound; `s = 2^245`. |
| Polynomials and Sturm (108–174) | `p_rem` does exact `Fraction` long division. Sturm uses negated remainders. Square-freeness is enforced by "last term is constant". Variations drop zeros. The endpoints are not roots: the bracket has a strict sign change, and `8.22`/`8.23` are rational while `P_11` is irreducible (checked before Sturm). |
| `check_quartic_irreducible_mod5` (177–196) | Checks the leading coefficient, all 5 roots and all 25 monic quadratic divisors, with correct synthetic division over `F_5`. Hand-verified and reproduced. |
| `verify_core_and_rattler` (203–282) | `P_11` is pinned to `EXPECTED_P11`. The bracket must have width `<= 1e-60`, lie inside `(8.22, 8.23)`, change sign, and contain a unique Sturm root. `L_11` is checked with `type(L11) is int` and the exact floor inequality. The 45 pairs are classified exactly mod `P_11`, and the list must equal the certificate's edge lists exactly; this enforces sorted `[i, j]` pairs with `i < j` and the counts 12/6. The rattler check is rigorous. `Fraction()` rejects NaN/inf and accepts only exact rationals. |
| `verify_frames_exact` (285–329) | The anchors must equal `diam_edges` in order. Centers are typed `int` and must lie in `±1` of the rigorous `U·X*`, with the anchors exact. The 17 edges and 32 directions are as in §1.4. `type(radius) is int`, `radius > 1`, `weight_scale` is an int `> 0`, and the weights are ints `>= 0`. The constant is correct. |
| `gap`/`reach`/`possible`/`ceil_isqrt`/`narrow_axis`/`propagate` (336–410) | Sound (§1.5). |
| `verify_cone` (413–448) | Sound (§1.3). `type(a) is int`, `type(hx/hy) is int` and nonzero are checked. Booleans are rejected; tamper T20 confirms this. |
| `verify_farkas` (451–481) | Sound (§1.5). `code` and `w` are typed `int`, and `w > 0`. |
| `enumerate_grid_b_roots` (484–542) | Sound (§1.2). `U % 32 == 0`, the cover check and the diagonal check are exact integers. Roots are regenerated from scratch, not read from the certificate. |
| `verify_global_tree` (545–643) | The `nontrivial` keys must be canonical ASCII decimal strings `< n_roots`, so `"00"`, `"99999"` and `"75790"` are rejected. Traversal uses an explicit stack, left child first. An interval leaf requires `propagate is None`. Every non-leaf requires `pts is not None`. The split requires `type(idx) is int`, `2 <= idx < 11` (anchors are never split), `type(cut) is int` and `lo < cut < hi` on the **contracted** box. Children are `[lo, cut]` and `[cut, hi]`. The `"L"` leaf requires an injective `labels_10`, the anchor mapping and the `+1 <= R` radius test. Counts, total leaves, the identity `leaves = roots + splits` and the depth are all compared. |
| `main` (646–691) | The schema is pinned, and `U == 2^25` is typed `int`. The receipt is written only after all checks. |

**Sneaky-bypass review.**

- `type(x) is int` is used for the cone `a`/`hx`/`hy`, Farkas `code`/`w`, split `idx`/`cut`, `f_idx`, labels, centers, weights, radius, `weight_scale`, `L_11` and `U`.
- Three fields use `in (0, 1)` instead: `sx`, `sy` and the split `axis`. These accept `True`/`False`/`1.0` (O2).
- The `nd == 0` test also accepts `False`/`0.0`.
- In every such case the semantics are identical to the canonical integer: truthiness for `sx`/`sy`, `pts[idx][True]` is the y-axis consistently with `axis == 0` being false, and a float `axis` raises `TypeError`. No unsound acceptance is possible. Benign control B02 confirms this (§6).
- The verifier does not pin the certificate hash; it validates content. This is fine for soundness.

---

## 3. Isolated replay of the official verifier (`[V]`)

```
/opt/homebrew/bin/python3 -B -I -S proofs/n11_exact/verify_n11_certificate.py \
    proofs/n11_exact/n11_certificate.json.gz /tmp/audit007_receipt.json
→ stdout "PASS", exit code 0, 358.35 s user, 5:59.55 wall (elapsed_sec 359.349)
```

The receipt comparison against `proofs/n11_exact/n11_verification_receipt.json` matches on every key:
- `status`, `theorem`, both SHA fields, `L_11`, `frame_radii_grid`;
- `rattler_disk_radius`, both clearance fields;
- the whole `global_proof` object.

The only difference is `elapsed_sec`: 359.349 versus the author's 348.139, as expected.

---

## 4. Clean-room independent verifier (`[V]`)

`/tmp/audit007_cleanroom.py` was written from scratch. It imports nothing from `proofs/` or `experiments/`, and reads the certificate only as data. It runs on SymPy and mpmath interval arithmetic plus my own pure-integer tree semantics, derived in §1.3–1.5.

### 4.1 Algebra

| Item | Result |
|---|---|
| Irreducibility | mod 5 (own brute force plus SymPy), mod 7, over `Q` (SymPy), and the exhaustive `Z` search: all irreducible. |
| Sturm and count | 1 root in `(8.22, 8.23)`; 2 real roots in total. |
| `z_11*` (100 digits) | `8.222295311686450687267559672714334870390717870834020924869284305177030548512023584679621384543924351…` |
| `D(11) = sqrt(z_11*)` (100 digits) | `2.867454500369003359448492764825049763784271257028925522579803028241542969960842452258552296193513221…` |
| `L_11` | `⌊U^2/z_hi⌋ = ⌊U^2/z_lo⌋ = 136,932,555,224,861` = the certificate value. `U^2/z* − L_11 = 0.41380535375097…` |
| Certificate bracket | Contains the clean-room `1e-90` bracket; width `5.93e-69`. |

### 4.2 Core, symmetry and rattler

- The 12 unit and 6 diameter edges match the certificate exactly.
- The 27 inactive pairs are strictly interior.
- `|Sym(B_10*)| = 1`, and the automorphism group of the colored graph is also 1.
- The active degrees are `[3,4,3,3,4,3,3,5,4,4]`.
- The rattler clearances are `0.0523101874913` (unit) and `0.0523102032096` (diameter), both rigorous lower bounds and both `> 1/20`.

### 4.3 Frames

See the table in §1.4. With the true interval Jacobian, all 6 × 32 directions pass, and all 6 × 32 pass the integer check.

### 4.4 Grid B roots

| Quantity | Value |
|---|---|
| Valid cells | 28 |
| Incompatible pairs | 54 |
| 9-cliques | 303,160 |
| With `>= 5` upper | 151,580 |
| Canonical | **75,790** |
| Mirror-fixed | 0 |
| Orbit-complete | yes |
| Valid set mirror-closed | yes |
| Cell diagonal² | 124,244,813,938,688 < `L_11` |

Root-list digests:
- The ordered list (pool positions, comma-separated, newline-terminated lines) has SHA-256 `fb41485f4d7e7a4c3ae2d4d999c4713a1180e32377d033b7c0debeb260ad1f75`. This equals the `fb41485f…` prefix in the brief.
- The box-list JSON digest `f86f41111f35533b3cc53dee206217e1c654bcb25c611dfd8f3e9c39c5a34802` is **byte-identical** between the clean room and the official `enumerate_grid_b_roots`. That comparison ran in a separate process, not inside the clean-room script.

### 4.5 Full tree replay

The replay covered 100% of roots and leaves on 16 processes, taking 159.7 s.

| Quantity | Clean room | Certificate / official |
|---|---|---|
| Roots | 75,790 | 75,790 |
| `nontrivial` keys | 3,949 (0 non-canonical) | 3,949 |
| interval | 281,255 | 281,255 |
| cone | 128,574 (`a = 0`: 80,271; `a = 1`: 48,303) | 128,574 |
| dual (Farkas) | 467,159 | 467,159 |
| local | 52 | 52 |
| split | 801,250 | 801,250 |
| Total leaves | 877,040 = roots + splits ✔ | 877,040 |
| `max_depth` | 66 | 66 |
| Local leaves by frame | {0: 9, 1: 2, 2: 6, 3: 7, 4: 14, 5: 14} | identical |
| **Failures** | **0** | – |

- The 52 `"L"` leaves sit in 10 roots: 23766, 23791, 24163, 24262, 24344, 24347, 67152, 67178, 67181 and 68444.
- The largest center deviation in any `L` leaf is 60,748, which is `<= R − 1` for its frame.

---

## 5. Non-exclusion and geometric stress tests (`[V]`)

Method:
- Configurations use 120-digit coordinates.
- Each configuration is normalized by every diameter pair and every orbit element (`id`, `ry`, `mx`, `ry∘mx`), and every valid cell assignment is used with a `1e-40` boundary tolerance.
- Every canonical placement is traced down the tree, following both children whenever the point lies on a cut.
- At every node, I asserted that the true configuration lies inside the **contracted** boxes, an end-to-end soundness check of `propagate`. Zero containment violations occurred in all traces.

### 5.1 Optimal configurations (`m = 6`) must all reach `"L"`

| Configuration | Traces | Leaves | Notes |
|---|---|---|---|
| `B_10* ∪ {p_11^cert}`, all 6 diameter anchors | 6 | **6 L** | Frames 0–5 each hit exactly once, via roots 67181, 23791, 67181, 67152, 23766 and 24347. The labels map every core vertex to its own slot. The distance to the true `X*` is `<= 4.8e-84`. |
| 20 random `p ∈ B_{1/20}(p_11^cert)` (seed 20261207) × 6 anchors | 120 | **120 L** | Identity labels in all 120. |
| Huang's `n = 11` set, snapped to exact `B_10* ∪ {p_H}`, × 6 anchors | 6 | **6 L** | Roots 67181, 23791, 67181, 67178, 23766 and 24163; identity labels. |
| Huang's `n = 11` set, raw published integers, × its 6 diameter pairs | 6 | **6 L** | Containment tolerance 1 U-unit, because the published rounding makes the set infeasible by `ratio² − z* = 1.23e-9`. The distance to `X*` is about `1e-3` U-units. |

**Huang's `n = 11` input.** Source: `papers_local/huang_2026/zenodo_v1/ppl083_results.json`, read-only, `illustrated[n=11].refined_seed`.
- Its active graph at tolerance has 15 unit and 6 diameter edges.
- After removing its point 9, it is isomorphic to `B_10*`'s colored graph. The similarity-fit residual is `1.2e-10`.
- Its rattler maps to `p_H ≈ (0.500000000049, 0.866025403773) → (1/2, √3/2)` in the `B_10*` frame.
- `p_H` is at unit distance from core vertices 0, 8 and 9. Snapping it to the exact intersection of two unit circles moves it by `5.0e-11`, and the third distance then equals 1 to working precision.
- `p_H` is a corner of the closed pocket, `0.0978` from `p_11^cert`. It lies outside the certified open disk but is still optimal with `m = 6`, and it still lands in `"L"` leaves.

**Result: 138/138 optimal traces end in `"L"`, with zero false exclusions by interval, cone or dual leaves.**

### 5.2 Pocket-boundary diameter arc (`m = 7`) and the cone directions

**Where the arc is.**
- I scanned the diameter circle of every core vertex. Exactly one vertex has a pocket-boundary arc: **core vertex 3 in the certificate's indexing**.
- It spans `θ ∈ [2.47618400107, 2.58293243173]` rad: angle `0.10674843` rad, length `0.30609627`.
- The brief's "diam(4)" therefore refers to a different labeling. The metrics coincide with the "vertex 4" arc described in Audit 006, so this is a label offset only.

**Tracing.**
- I placed 10 points `p` strictly inside the arc, where `|p − v_3| = sqrt(z*)`, every other distance lies in `(1, D)`, and `m = 7`.
- Each was normalized by the rattler-anchored pair `(p, v_3)`, in both orientations via the mirror, and traced.
- Each has exactly one canonical placement, and **all 10 reach `"C"` leaves**: root 23909 (1), 23840 (2), 24347 (3) and 23791 (4). These are rattler-anchored roots, as expected.

**Testing each emitted direction on the true configuration:**
- The moving anchor is always the rattler `p`: slot 0 (`a = 0`) when unmirrored, slot 1 (`a = 1`) when mirrored.
- The active derivative of the `(p, v_3)` diameter pair along `h` is between `−1.03e13` and `−4.11e13`, strictly negative.
- `p` has no active unit edges.
- Moves of L∞ size `1e-2`, `1e-6` and `1e-10` U-units were tested.
- In all 30 moves, all 55 squared distances stay `>= s0` and `<= U^2` (up to 1e-75 working-precision noise), and **`m` drops from 7 to 6**.

The cone directions are geometrically valid descent directions.

---

## 6. Adversarial tamper controls (`[V]`)

Method:
- Each control is a single surgical mutation of a decompressed copy of the certificate, re-gzipped into `/tmp/audit007_tamper/`, fed to the official verifier (`-B -I -S`), and deleted afterwards.
- Tree-level mutations target the first leaf of each type in the verifier's visiting order:
  - `C`: root 6348, path `[4,3,3,4,4]`;
  - `F`: root 1805, which is a root-level leaf;
  - `L`: root 23766, at depth 61;
  - split: root 2067, root node.

| ID | Brief item | Mutation | Exit | Verifier message (rejection reason) | Time (s) |
|---|---|---|---|---|---|
| T01 | 1 | core_algebra.L_11 -> L_11 + 1 | 1 | exact L_11 = floor(U^2 / z_11*) | 7.0 |
| T02 | 2 | P_11 constant term 19 -> 20 | 1 | P_11 polynomial mismatch | 7.1 |
| T03 | 3 | z_bracket shifted to [z_hi + 1e-62, z_hi + 2e-62] (off the root) | 1 | P_11 sign change on z bracket | 8.4 |
| T04 | 4 | rattler_disk.radius -> 1/10 | 1 | rattler disk violates unit sep at core 0 | 7.0 |
| T05a | 5 | local_frames[0].radius 58140 -> 58145 (just above true max 58144.34) | 1 | Lemma 3.1 pure-integer radius check failed at dir 0 | 4.7 |
| T05b | 5 | local_frames[3].radius doubled | 1 | Lemma 3.1 pure-integer radius check failed at dir 0 | 7.1 |
| T06 | 6 | first C leaf (hx, hy) -> (0, 0) | 1 | nonzero integer cone vector | 8.5 |
| T07 | 7 | first C leaf (hx, hy) -> (-hx, -hy) | 1 | cone diameter separation failed at j=1 | 13.2 |
| T07b | 7+ | first C leaf anchor a -> 1 - a | 1 | cone diameter separation failed at j=0 | 13.3 |
| T08a | 8 | first F leaf, first multiplier w -> -w | 1 | Farkas multiplier types | 10.5 |
| T08b | 8 | first F leaf, first multiplier w -> 0 | 1 | Farkas multiplier types | 8.4 |
| T09a | 9 | first F leaf, all multipliers -> 1 (positive but non-separating) | 1 | nonseparating Farkas certificate | 10.7 |
| T09b | (extra) | first F leaf, drop last multiplier entry | 0 | **accepted (`PASS`)**: see note | 390.6 |
| T09c | 9+ | first F leaf, first entry code parity flipped (lower<->upper constraint) | 1 | nonseparating Farkas certificate | 10.9 |
| T10a | 10 | first L leaf, labels_10 made non-injective | 1 | labels_10 injection into 0..10 | 48.5 |
| T10b | 10 | first L leaf, two non-anchor core labels swapped | 1 | local leaf outside certified Lemma 3.1 neighborhood at root 23766, core 0 | 51.6 |
| T11a | 11 | first L leaf, sx flipped (anchor labels untouched) | 1 | rigidity frame anchor mapping | 56.5 |
| T11b | 11+ | first L leaf, sx flipped AND anchor labels swapped consistently | 1 | local leaf outside certified Lemma 3.1 neighborhood at root 23766, core 0 | 49.4 |
| T11c | 11+ | first L leaf, sy flipped | 1 | local leaf outside certified Lemma 3.1 neighborhood at root 23766, core 0 | 49.2 |
| T11d | 11+ | first L leaf, frame index -> (f+1) mod 6 with anchor labels re-mapped | 1 | local leaf outside certified Lemma 3.1 neighborhood at root 23766, core 0 | 48.2 |
| T12a | 12 | first split node cut -> 2U (outside every box) | 1 | split cut outside box at root 2067 | 6.2 |
| T12b | 12+ | first split node idx -> 1 (split an anchor) | 1 | split header | 8.7 |
| T13 | 13 | first nontrivial root replaced by 0 (fake interval leaf) | 1 | unexcluded interval leaf at root 1805, depth 0 | 5.9 |
| T14a | 14 | extra nontrivial key '00' | 1 | extraneous or non-canonical nontrivial keys | 10.1 |
| T14b | 14 | extra nontrivial key '99999' | 1 | extraneous or non-canonical nontrivial keys | 10.1 |
| T14c | 14+ | extra nontrivial key '75790' (one past last root) | 1 | extraneous or non-canonical nontrivial keys | 9.2 |
| T15 | extra | local_frames[2].centers[5][0] += 2 | 1 | frame x center out of +-1 enclosure at 5 | 7.5 |
| T16 | extra | core unit edge [4,5] replaced by inactive pair [4,6] | 1 | inactive pair (4, 5) not strictly inside (1, z_11*) | 6.3 |
| T17 | extra | global_tree.counts.interval += 1 | 1 | count mismatch: {'interval': 281255, 'dual': 467159, 'split': 801250, 'cone': 128574, 'local': 52} != {'int… | 383.0 |
| T18 | extra | global_tree.depth -> 65 | 1 | depth mismatch: 66 != 65 | 381.0 |
| T19 | extra | core_eisenstein_polys[4][0][0] perturbed by 1/96 | 1 | diam edge (1, 4) not exact mod P_11 | 9.3 |
| T20 | extra | first C leaf anchor a -> JSON true (bool-subclass bypass attempt) | 1 | cone anchor index | 19.3 |
| T21 | extra | rattler center x += 0.01 | 1 | rattler disk violates unit sep at core 9 | 5.6 |
| T22 | extra | D_digits_30 lower bound += 1 ulp(1e-30) | 1 | 30-digit D_11* enclosure | 7.6 |
| T23 | extra | global_tree.grid_U -> 2^24 | 1 | grid_U == 2^25 | 7.7 |
| T24 | extra | global_tree.roots -> 75791 | 1 | expected 75,790 Grid B roots, got 75790 | 7.9 |
| T25 | extra | first F leaf, first code -> 2*(11*10+10) (i=j=10) | 1 | Farkas edge indices | 7.6 |
| T26 | extra | local_frames[1].weight_scale -> 10^9 | 1 | Lemma 3.1 pure-integer radius check failed at dir 0 | 7.6 |
| T27 | extra | first C leaf hx -> float (int-typed bypass attempt) | 1 | nonzero integer cone vector | 7.6 |
| T28 | extra | schema string changed | 1 | certificate schema | 3.2 |

**Totals.** 40 mutations were run.

- **39 of 39 genuine corruptions are rejected** with exit code 1, each by the check that targets it. These are 25 variants covering every brief item 1–14, plus 14 extra corruptions (T15–T28), including two attempts to bypass `type(x) is int` (T20 bool, T27 float).
- Tree-level rejections occur at the targeted root:
  - root 1805 for T13;
  - root 2067 for T12a;
  - root 23766 for every `L`-leaf mutation;
  - the first `C`/`F` targets for T06–T09.

**T09b is not a corruption, and accepting it is correct.**
- T09b drops the 6th multiplier entry `[218, 29952479]` of the root-level `F` leaf at root 1805.
- I checked the remaining 5-entry certificate with my own clean-room code, on the contracted root boxes:
  - the remaining 5-entry certificate is still a valid Farkas infeasibility certificate, with margin `minimum − rhs = +262,934,180,785,882,198,111`. The full margin is `+1,211,599,968,597,824,429,460`;
  - dropping any of entries 4, 5 or 6 keeps validity;
  - dropping any of entries 1, 2 or 3 breaks validity.
- The §1.5 soundness argument holds for every nonempty subset of positively weighted constraints. The mutated file is therefore still a correct proof, and the verifier correctly accepts it.
- The brief's item 9 ("`w` altered so `minimum <= rhs`") is covered by T09a and T09c, both rejected with `nonseparating Farkas certificate`.

**Benign controls.** These are positive controls; both are expected to `PASS`, and both do.

| ID | Mutation | Exit | Result | Time (s) |
|---|---|---|---|---|
| B01 | Identical JSON content, re-serialised and re-gzipped (different file bytes) | 0 | `PASS` | 374.0 |
| B02 | First `L` leaf `sx: 1 → true`: probes bool laxness with identical semantics (O2) | 0 | `PASS` | 391.3 |

- B01 shows that the verifier validates content and does not pin bytes.
- B02 confirms observation O2. Bool laxness exists only where the semantics coincide exactly, so it is not a soundness issue.
- Together with the corruption results, these show that the verifier is neither trivially rejecting nor trivially accepting.


---

## 7. Observations (none blocking)

- **O1 (cosmetic).** The receipt fields `rattler_min_*_clearance_gt` are `round(float(x), 9)` of rigorous lower bounds. Rounding to nearest could in principle exceed the true bound by `<= 5e-10`. Here both values round down. They are display-only.
- **O2 (type laxness, harmless).**
  - `sx`, `sy` and the split `axis` use `in (0, 1)`, and interval leaves use `nd == 0`. These accept `True`/`False`/`1.0`/`0.0`.
  - In every case the code's semantics coincide with the canonical integer, or crash (a float `axis` used as an index). So no unsound acceptance is possible.
  - Recommended hardening for a future version: `type(x) is int`.
- **O3.** The verifier does not check non-congruence or `Sym(B_10*)`. The `h(11) = infinity` step is the paper argument of §1.6, which I verified independently. It is short and rigorous: `|Sym| = 1` and the active-degree separation.
- **O4.** Spec 006 §1 says "`|Sym(B_10*)| = 1` or finite `<= 10!`". The exact value is 1, and it was verified.
- **O5 (label offset).** The pocket arc is on core **vertex 3** in the certificate's indexing. The brief's and Audit 006's "vertex 4" uses another labeling; the metrics are identical.
- **O6 (tight radii).** Each Lemma 3.1 radius is within about 4 units of the true-Jacobian limit; the relative integer slack is about `3.7–4.4e-5`. This is correct and exact, but there is little headroom for any future change of centers or weights.
- **O7.** The verifier hard-codes `75790` as the root count. That is consistent here, because the roots are regenerated independently and their number is checked against it.
- **O8 (scope).** Spec 006 claim 3, `h(7) = 1`, `h(8) = infinity`, `h(9) = 1`, relies on Paper 1 and C029. It was not audited here (`[L]`).

**Blocking defects: none.**

---

## 8. Ledger-ready claims and scratch provenance

| ID (proposed) | Tag | Claim | Scope |
|---|---|---|---|
| A007-1 | `[V]` | `D(11) = sqrt(z_11*) = 2.86745450036900335944849276482504976378…`, where `z_11*` is the unique root in `(8.22, 8.23)` of the irreducible `P_11`. | Certificate `7daa2ece…` + verifier `d856fec6…` + §1 reductions; as_of above. |
| A007-2 | `[V]` | `h(11) = infinity`. `p ↦ [B_10* ∪ {p}]` is injective on `B_{1/20}(p_11^cert)`, since `|Sym(B_10*)| = 1` and the rattler has active degree 0 while every core vertex has active degree `>= 3`. | Same. |
| A007-3 | `[V]` | The official verifier replays `PASS` in isolated mode, and the receipt matches except `elapsed_sec`. | `-B -I -S`, CPython 3.14.6. |
| A007-4 | `[V]` | The clean-room replay of 75,790 roots and 877,040 leaves has 0 failures, and every count matches. | `/tmp/audit007_cleanroom.py`. |
| A007-5 | `[V]` | 138/138 optimal traces reach `"L"`. The 10/10 `m = 7` arc configurations reach `"C"`, with valid `m` 7→6 directions. | §5. |
| A007-6 | `[V]` | 39/39 genuine corruptions are rejected. T09b (a redundant multiplier dropped) is correctly accepted and independently confirmed valid. | §6. |

Scratch provenance (Tier 3, not committed; `n_unknown = 0` for every check above):

| File | SHA-256 |
|---|---|
| `/tmp/audit007_cleanroom.py` | `6861bd6e53954968c91af7aecbb18f8111a3adbc819f7e74bf4ecf8b4ee8e327` |
| `/tmp/audit007_tamper.py` | `d5b86756fa069872347718f2b672b7fd98118108161a1afd12955edacdaf47d1` |
| `/tmp/audit007_receipt.json` (official replay receipt) | `f3cd6f012d09885d3b8b50077710ee6c1231941b93f94ff351d7afbe4441423d` |
