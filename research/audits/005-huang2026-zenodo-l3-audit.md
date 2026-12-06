# Audit 005: Independent L3 follow-up audit of the Huang (2026) Zenodo supplements (v1 `supplement.zip`, v2 `lean_ppl083.zip`)

- **as_of:** 2026-12-06T14:23Z
- **Repository state:** `research/cycle30` at `52959e5`.
- **Role:** independent `L3` Verifier (external-artifact audit). This continues Audit 004, which could not retrieve the Zenodo deposits.
- **Regime:**
  - read-only on all repository code, data and specs;
  - all execution happened in disposable copies outside the repository;
  - one Tier-1 artifact (this file);
  - helper scripts are kept as Tier-3, gitignored scratch and are not cited as evidence.
- **Not touched:** `experiments/results/`. No unrestricted `git status` was run; every git command was path-limited.

**Subject.** Two versions under the Zenodo concept DOI `10.5281/zenodo.24812564`:

| Version DOI | File | Size | MD5 | SHA-256 | Hash check |
|---|---|---|---|---|---|
| `10.5281/zenodo.24812565` (v1) | `supplement.zip` | 419,545 B | `2336f250…` | `fa3a0c1261f221f7…` | `[V]` |
| `10.5281/zenodo.24814202` (v2) | `lean_ppl083.zip` | 13,958 B | `f771f79e…` | `1a548647cb364938…` | `[V]` |

**Tag discipline.** `[V]` means checked first-hand in this audit, at the as_of above, within the stated scope. `[L]` means the author's claim, not re-checked. `[U]` means unknown. `[E]` means an estimate.

---

## 0. Verdict summary

| Area | Result |
|---|---|
| **Author verifier replay** | **PASS `[V]`.** `python3 -B -I -S ppl083_verify.py` was run in an isolated copy (CPython 3.14.6, 9.5 s). The receipt `ppl083_verification.json` is **byte-identical** to the shipped one (SHA-256 `f8d429bb…`), with `input_sha256 = d4a1cf9a…eb8f` as stated in the README and the paper. |
| **Generator regeneration** | **Byte-identical `[V]`.** `ppl083_experiments.py`, run in a separate clean copy (15 s, stdlib only), regenerates `ppl083_results.json` with SHA-256 `d4a1cf9a…`. Its embedded C# outputs equal `newton.tsv` and `search.tsv` field-for-field. |
| **Line-by-line soundness of `ppl083_verify.py`** | **No soundness defect found `[V]`.** The checks cover: exact `int`/`Fraction` arithmetic only; outward rounding; the normalization and closed-cell cover; both symmetry reductions; tree exhaustiveness; interval contraction including clamping; Farkas secant and tangent forms with strict separation; and the rigidity-frame error budget (±1 centre slack plus 16Σw gradient error plus 8RΣw curvature). Each inference rule was re-derived by hand (§2). |
| **Clean-room re-verification (auditor-written, no author imports)** | **All 15,873 roots and 27,132 leaves re-verified `[V]`:** 21,032 interval, 6,087 Farkas and 13 rigidity leaves; 11,259 splits; depth 53. My own enumerator and orbit-canonicalization rule reproduce the author's **ordered** root list (SHA-256 `e725a8b4…` for both). All 13 rigidity leaves lie inside the radius certified from the **true algebraic S\*** with the author's weights and *true* gradients: 101195.518, 106338.850 and 162272.214 grid units, against stated radii of 101191, 106334 and 162268. |
| **Soundness stress tests** | **0 failures `[V]`.** (i) S\* non-exclusion: every root box containing a placement of S\* ends only in rigidity leaves, across 12 walks with 0 exclusions; this includes frame-0 points lying exactly on the cell boundary x = U/2. (ii) The author's `propagate` was run on 5,974 random feasible instances with tight thresholds: 0 exclusions. (iii) 3,040 LP-maximized Farkas attacks on feasible boxes: 0 positive margins, 0 accepted. (iv) All 14 invalidating tamper controls fail, with the expected messages. |
| **Theorem 1.1** (D(9) = √z\*, h(9) = 1) | **Upgraded from `[L]` to `[V]`** as a *computer-assisted proof replayed and independently re-verified at L3*. It is **not** formally verified: no Lean statement of the theorem exists (§6). |
| **Corollary 1.2** (n₀ ≥ 10) | **`[V]`.** It follows from Theorem 1.1 `[V]` and from S\* having 0 unit triangles (`[V]` in C026, and re-checked by `real9`). |
| **n = 10..20 boxes** | **All 11 algebraic upper-bound configurations, plus 3 figure reconstructions, `[V]`.** The 10 Newton boxes (n = 10..14, 16..20) and the 3 figure boxes pass my own Krawczyk test; n = 15 is checked exactly in ℚ(t). Active edges are exact, inactive pairs lie strictly in (1, z), and the diameter digits enclose. The n = 15 quintic is exact; n = 12 and 19 fall in the boxes for 5+2√3 and 8+4√3. **These are local existence results and upper bounds only.** Global optimality for n ≥ 10 is `[U]` and is not claimed by the author. |
| **C# solver** | `Newton.cs` performs an exact BigInteger-rational fixed-Jacobian Newton contraction; its outputs for n = 9..15 are re-checked exactly by the Python verifier `[V]`. `Search.cs` is a double-precision heuristic. Its "no improvement for 10 ≤ n ≤ 15" result is **`[L]`**: no .NET toolchain is available on this host, so it was not rebuilt or re-run. The totals in its output files (114,688 starts, 60,147 switches) match the paper `[V]`. |
| **Lean archive (C028)** | **Builds offline `[V]`** with Lean v4.36.0 and the pinned Mathlib `fc4f59e5…` (0 errors, `warningAsError = true`). The `#print axioms` replay is **identical** to the shipped `audit.txt`: only `propext`, `Classical.choice` and `Quot.sound`, and two theorems are axiom-free. There is no `sorry`, `axiom`, `native_decide` or `implemented_by`. **Scope:** the 19 theorems are abstract engine lemmas plus scalar and combinatorial facts. **None states Theorem 1.1, h(9) = 1, Corollary 1.2 or any n ≤ 20 bound**, and several are near-tautological (§6). |

---

## 1. Inputs, provenance and environment

1. **Deposit structure `[V]`.**
   - DataCite lists two versions under concept `…24812564`: `…24812565` and `…24814202`.
   - The **Python certificate lives in v1 (`…24812565`)**.
   - **`…24814202` holds only `lean_ppl083.zip`.**
   - This corrects the working assumption behind C028. The DOI recorded in C027/C028 (`…24814202`) is the Lean-only version; the replayable certificate is its sibling version.
   - Paper §6 names the supplement files and the certificate SHA-256 but no version DOI.
2. **v1 contents `[V]`:**
   - `ppl083_verify.py` (989 lines, SHA-256 `6524ea8a…`);
   - `ppl083_experiments.py` (1,486 lines, `cffd60b0…`);
   - `ppl083_results.json` (1,112,333 B, `d4a1cf9a…`);
   - `ppl083_verification.json` (69,893 B, `f8d429bb…`);
   - `README.md`;
   - `ppl083_solver/`: `Newton.cs`, `Search.cs`, `Search.csproj`, `build.ps1`, `newton.tsv` and `search.tsv`.
3. **v2 contents `[V]`:**
   - `Ppl083.lean`;
   - `Ppl083/{Basic, Polynomial9, ProofEngine, Barriers, Audit}.lean` (667 lines in total);
   - `lakefile.toml`, `lake-manifest.json` and `lean-toolchain` (`v4.36.0`);
   - `verification/audit.txt`, which is UTF-16LE with a BOM and CRLF line endings (a Windows PowerShell redirect);
   - `README.md`.
4. **Both READMEs contain an author contact address. It is deliberately not reproduced here.**
5. **Environment.**
   - Python work used CPython 3.14.6 with the standard library.
   - Auditor-side algebra used sympy and mpmath, with interval arithmetic at 200–220 digits.
   - Lean used the locally installed v4.36.0 toolchain. The local Mathlib build was at the identical revision `fc4f59e5…`, and all eight dependency revisions were identical, so no download occurred.

---

## 2. Line-by-line soundness audit of `ppl083_verify.py`

The verifier reads only `ppl083_results.json` and uses `fractions`, `math.isqrt`, `itertools`, `json` and `hashlib`. **No floating-point value enters any decision `[V]`.**

### 2.1 Arithmetic core (lines 1–124) `[V]`

- **`Box` is a closed rational interval.**
  - `+`, `−` and `×` are exact on endpoints.
  - `/` refuses intervals that contain 0.
  - `square()` clamps to 0 when 0 lies in the interval.
  - `sqrt()` uses `isqrt(⌊lo·2^490⌋)/2^245` as the lower endpoint and `(isqrt(⌊hi·2^490⌋)+1)/2^245` as the upper. That is a floor and a ceiling, so the result encloses the true square root outward.
- **Polynomial utilities.** `rem` does exact rational division. `variations` counts Sturm sign changes and skips zeros.
- **Root naming.** `root_for` requires all of the following:
  - a sign change at the box endpoints;
  - exactly one Sturm root inside the box;
  - exactly one Sturm root in the named outer window ((6.59, 6.61) for n = 9 and (3.12, 3.13) for n = 15).

  This uniquely identifies the root.
- **Irreducibility.** `degree13_test` is Rabin's test for prime degree 13 over F₁₇: x^{17^13} ≡ x (mod P) and gcd(P, x^17 − x) = 1. It is correct, because the Frobenius loop applies 13 powerings of 17 and the gcd is taken at the first iteration.

### 2.2 The S\* certificate `real9` (lines 147–205) `[V]`

- **Coordinates.** They are stored as (X, Y/√(4z−1)) with X, Y ∈ ℚ(z). The squared distance is therefore (4z−1)ΔX² + ΔY², divided by 4z−1.
- **Edge classification.**
  - A pair is **unit** only if (4z−1)ΔX² + ΔY² − (4z−1) ≡ 0 (mod P).
  - It is **far** only if (4z−1)ΔX² + ΔY² − (4z−1)z ≡ 0 (mod P).
  - Any other pair must be strictly inside (1, z) by interval evaluation.
  - Exactness needs only P(z\*) = 0. Irreducibility is not required for soundness here.
- **Audit 004's subtlety #1 does not arise.** That subtlety was that k = √(z(4z−1)) cannot be treated formally. This representation never uses k.
- **Hull.** The hull check requires every non-edge point to lie strictly to the left of every consecutive hull edge.
- **Auditor's own check `[V]`.** I compared the JSON coordinates **exactly in ℚ(z\*)** against my zero-import Audit-004 model of S\*, which is built from my own `g` and `h` polynomials. **All 36 squared distances agree** (all differences reduce to 0 mod P). The JSON S\* is therefore congruent to the S\* certified in C026, with identical labels.

### 2.3 Global reduction: normalization, cells and symmetry (`all_roots`, lines 236–262; `audit_tree`, lines 382–455) `[V]`

I re-derived the chain myself.

1. **Normalization.**
   - Take any 9-point set X with ratio diam/mindist ≤ √z\*.
   - Label a diameter pair 0 and 1, and map them by a similarity to (0,0) and (U,0), with U = 2^25.
   - Then every squared distance lies in [U²/z\*, U²].
   - The verifier uses the weaker bound lo = L = ⌊U²/r.hi⌋ = 170,565,603,220,361.
   - I checked L·z_hi ≤ U² and (L+1)·z_lo > U² with my own z\* enclosure of width 10⁻⁴⁵. So **L = ⌊U²/z\*⌋** and U²/z\* − L = 0.77758….
   - Every other point lies within U of both anchors, so it lies in [0, U] × [−U·√3/2, U·√3/2] ⊂ [0, U] × [−U, U]. That is the 4 × 8 cell grid.
2. **One point per closed cell.**
   - A closed cell of side U/4 has squared diagonal U²/8.
   - The verifier checks U² < 8L, so two distinct points never share a cell.
   - Any choice of a containing cell per point is therefore injective. Boundary points may choose either cell.
3. **Labels.** The 7 non-anchor points are relabelled 2..8 in increasing cell index. This is a free relabelling, so the cover is complete.
4. **y-reflection.**
   - Among the 7 moving points, either at least 4 have y ≥ 0, or at least 4 have y ≤ 0. In the second case, reflect.
   - A point with y = 0 may take the upper cell.
   - Hence the condition "≥ 4 cells with index i mod 8 ≥ 4" loses no configuration.
5. **x-mirror** (x ↦ U − x, which swaps the anchors).
   - If C is a valid cell set for X, then mirror(C) is valid for mirror(X), and the ≥4-upper property is preserved.
   - The rule "skip C when mirror(C) < C" keeps the lexicographic minimum of each pair, so a congruent copy is always enumerated.
   - This argument does not require the cell assignment to be a canonical function of X, so boundary ambiguity is harmless.
6. **Pool and compatibility filters.**
   - Both use the exact interval tests `near ≤ U²` and `far ≥ L` on cell pairs and on cell–anchor pairs.
   - These are necessary conditions only, so they are sound.
   - The bitmask covers every unordered pair.
7. **Tree.**
   - Every root index is visited, and roots absent from `nontrivial` must close as interval leaves at the root.
   - Extraneous keys are rejected.
   - Counts and depth must equal the JSON.
   - The identity leaves = roots + splits holds and is checked.

### 2.4 Interval contraction (`gap`, `reach`, `ceil_sqrt`, `narrow_axis`, `propagate`, lines 222–351) `[V]`

For a pair (p, q) and axis k, the constraint is Δ_k² ∈ [lo − maxΔ_o², hi − minΔ_o²], where o is the other axis.

- **Upper bound.** `upper = ⌈√(hi − ns_o²)⌉` rounds outward, which is sound.
- **Lower bound.**
  - `lower = ⌊√max(0, lo − fs_o²)⌋` rounds the excluded band inward, which is sound.
  - The `max(0, ·)` clamp is a correct no-op when the band is empty.
- **Branch exclusion.**
  - The positive branch Δ ≥ lower is cut only if b − c < lower. The negative branch is cut only if d − a < lower.
  - I proved this is equivalent to the HC4 hull of Δ ∈ [a−d, b−c] ∩ ([−upper, −lower] ∪ [lower, upper]). The case where both branches are empty yields u > v, so the result is empty.
- **Updates.** Simultaneous pair updates (p from the old q and q from the old p) are valid necessary projections.
- **Monotonicity.** Each operator is monotone and contracting, so splitting the *narrowed* box covers all feasible points of the original box.
- **Early exit.** The early `return None` (gap² > hi or reach² < lo) is a necessary-condition failure, so it is sound.
- **Independent stress test `[V]`.** I ran the **author's** `propagate` on 5,974 random feasible 9-point instances.
  - Integer points were drawn at scales 30–10⁶, with random integer boxes around them.
  - lo was set to the **exact** minimum squared distance and hi to the exact maximum (or the next square).
  - **0 instances** were excluded or lost the true point.

### 2.5 Farkas exclusions (`check_farkas`, lines 354–379) `[V]`

- **Pair decoding.** `code//2 = 9i + j` with i < j. Multipliers must be integers with w > 0.
- **Lower constraint** (even code; d² ≥ lo).
  - For t ∈ [a, b], the secant gives t² ≤ (a+b)t − ab, so Σ_d[(a+b)t_d − a b] ≥ lo is necessary.
  - The code adds −w(a+b) to the coefficient and −w(lo + Σab) to the right-hand side.
  - This matches.
- **Upper constraint** (odd code; d² ≤ U²).
  - The midpoint tangent gives t² ≥ (a+b)t − (a+b)²/4. Scaled by 4w this becomes Σ 4w(a+b)t ≤ 4wU² + wΣ(a+b)².
  - This matches. The upper rows are effectively weighted 4w, which is harmless.
- **Box minimization.** The minimum of the summed linear form over the (narrowed) box is computed exactly, coordinate by coordinate.
- **Strictness.** The test `minimum > rhs` is strict, which is the correct direction. The constraints are non-strict and the certificate proves strict infeasibility.
- **Constraint scope.** Every pair, including pairs with an anchor, is a legitimate constraint.
- **LP attack `[V]`.** On 3,040 feasible boxes from §2.4, I maximized (min over the box − rhs) over all multipliers with Σw = 1, using an LP built from the author's linear forms. **The optimum was never positive.** Rounded integer multipliers were then passed to the **author's** `check_farkas`, and **none was accepted**.
- **Generator note.** The generator finds multipliers with a floating-point simplex. This is untrusted search; every certificate is re-checked exactly.

### 2.6 Rigidity frames and the 13 rigidity leaves (`check_frames`, lines 208–219; the `"L"` branch, lines 406–429) `[V]`

**The lemma.** Let X be normalized with the frame anchors at (0,0) and (U,0), and set δ = X − S\*_f (grid units). Define h_e = −(d_e² − d_e\*²) for the 11 unit edges and h_e = d_e² − U² for the 4 non-anchor diameter edges.

- If ratio(X) ≤ √z\*, then all h_e(X) ≤ 0, and h_e(S\*) = 0.
- Expanding exactly, Σ w_e h_e(X) = Σ w_e ∇h_e(S\*)·δ + Σ w_e sign_e |δ_i − δ_j|². The last term is at least −8|δ|∞²Σw.
- For each of the 28 directions ±e_k, the certificate gives Σ w_e ∇h_e ≈ U·unit·(±e_k).
- Taking the direction that attains |δ|∞ gives 0 ≥ |δ|∞(U·unit − residual − 8Σw·|δ|∞), so δ = 0 whenever |δ|∞ is below the radius.

**Error budget in the code.**

- Centres are integers c with |S\*_f − c| ≤ 1, checked with rational enclosures.
- Each gradient entry 2(S_i − S_j) differs from 2(c_i − c_j) by at most 4. There are at most 4 entries per edge, so the total error is 16Σw.
- The code therefore requires **residual(c) + (16 + 8R)Σw < U·unit**.
- The leaf test `max|box − c| + 1 ≤ R` together with |c − S\*| ≤ 1 gives |X − S\*|∞ ≤ R.
- This is exactly right.
- The generator additionally subtracts 2 from the computed radius.

**Frame mapping `[V]`.**

- The frame normalization ((x·v + y·v⊥)/|v|²)·U is a proper similarity sending a ↦ 0 and b ↦ (U, 0).
- `check_frames` requires one frame per diameter edge, in the JSON's `far` order (0,4), (1,7), (2,3), (3,6), (6,7).
- In the leaf, `tag` encodes (frame, sx, sy), with sx: x ↦ U − x and sy: y ↦ −y. `labels` must be a permutation, and its first two entries must be the frame anchors, reversed when sx = 1.
- Every leaf configuration is therefore isometric, after relabelling, to a configuration in the certified neighbourhood. The lemma then forces it to equal S\*.
- **No permutation or reflection case is missing.** The tree covers all configurations, and each rigidity leaf certifies whatever it contains under its own stated isometry. No external case list is needed.

**Independent true-S\* check (auditor) `[V]`.**

- I recomputed the frame coordinates of the **algebraic** S\* from my own exact model, with enclosure width < 2·10⁻¹³⁴ grid units.
- I then recomputed all 28 residuals per frame with the *true* gradients, so no ±1 slack and no 16Σw term was needed. The maximum true residual is 5.69·10⁸, 5.86·10⁸ and 4.55·10⁸, against U·unit = 3.36·10¹⁴.
- The resulting certified radii are **ρ₀ > 101195.518, ρ₁ = ρ₂ > 106338.850 and ρ₃ = ρ₄ > 162272.214** grid units.
- These agree with my Audit-004 LP supremal radii (101195.7, 106339.1, 162272.4), so the author's weights are near-optimal.

**The 13 leaves against the true S\*** (sup-distance in grid units):

| Frame | Tag | Leaves | Sup-distances to true S\* |
|---|---|---|---|
| 0 | sx = 0, sy = 0 | 7 | 80192.2, 83117, 94125, 95482, 97030, 97563, **98967** |
| 1 | sx = 0, sy = 1 | 1 | **93379.5** |
| 3 | sx = 0, sy = 0 | 5 | 83715.9, 108357.0, 136872.0, 142137.0, **150562.5** |

- Every leaf is strictly inside ρ_f. The smallest margin is 2,228 grid units (2.2 %), in frame 0.
- **h(9) = 1 does not depend on how reflections are counted.** S\* is achiral (|Sym| = 2, via the reflection (0 4)(1 2)(3 7)), so congruence classes with and without reflections coincide.

### 2.7 Secondary sections `[V]` (by replay, plus independent checks where marked)

- **`polyP`.** The coefficients equal `EXPECTED_9`, the paper's P, and the Lean `polyP`. The F₁₇ irreducibility and Sturm isolation are checked.
- **Diameter digits.** 2.569236979951405834635090054637 < √z\* < …638 (scale 10³⁰).
- **n ≤ 20.**
  - `verify_packing` performs a Newton/Kantorovich self-map test with a fixed rational inverse and a uniform curvature bound. This is a sound sufficient condition for a unique zero in the box.
  - It also checks: exact contacts via linear-span reduction; strict inactive pairs; an exact triangle-basis frame; and diameter digits.
  - n = 15 uses an exact quintic in ℚ(t). n = 12 and 19 use exact ℚ(√3) substitution.
  - `check_csharp` re-checks the C# centres for n = 9..15 at radius 10⁻²⁶. For n = 10..14 it requires those balls to contain the JSON 10⁻²⁸ boxes.
  - My independent Krawczyk and n = 15 checks are in §5.
- **`arena` and `illustrated`.**
  - These identify the algebraic configurations with independently rounded published coordinates: all scale-free distances must agree within 10⁻⁶, and figure digitizations within 1/2.
  - This is provenance matching only; it carries no proof weight.
- **Lattice threshold 179.**
  - Checked as √(179·√3/(22/7))·(√3 − √2) − 2 − 2/√3 > 0. Using 22/7 > π is conservative.
  - The patch checks for k = 2, 5, 9 (n = 13, 67, 223; triangles 6/96/384 → 0) are exact. This matches Audit 004 / C026.
- **`small`** (n = 2..8). The verifier checks only the witnesses' contact structure. Optimality of the regular-polygon representatives for n ≤ 8 is **cited from the literature (`[L]`)**.

### 2.8 What the verifier does not check

- It does not justify its own inference rules; that is §§2.3–2.6 of this audit.
- It does not check Python's own correctness. The trusted base is CPython big-integer and `Fraction` arithmetic plus `json`.
- It does not check the external statement that the published candidates for n ≥ 10 are optimal. This is neither claimed nor checked.

---

## 3. Replays and negative controls

1. **Author verifier `[V]`.** The run took 9.45 s user time and printed `PASS`, exit 0. The receipt is byte-identical to the shipped receipt:
   - `global_proof = {roots 15873, depth 53, counts {interval 21032, dual 6087, local 13, split 11259}, rigid_leaves_by_frame {0: 7, 1: 1, 3: 5}}`;
   - `radius_grid = [101191, 106334, 106334, 162268, 162268]`.
2. **Generator `[V]`.** `ppl083_experiments.py` (default mode) took 15 s and regenerated `ppl083_results.json` byte-for-byte (`d4a1cf9a…`). Its architecture:
   - exact ℚ(z) field arithmetic (`F`) and interval isolation;
   - `nine_certificate`;
   - `local_frames`: float `solve` proposes weights, which are then rounded and verified exactly;
   - `global_proof`: the same 5-sweep contractor (`contract`), template matching for rigidity leaves, then `dual_cut`, a float simplex proposing integer Farkas multipliers, then a widest-coordinate midpoint split;
   - `certify_configuration`: affine forms by exact elimination, plus a square Newton system;
   - `fifteen()`;
   - frozen arena coordinates (an MinMax Arena snapshot dated 2026-12-03, CC BY 4.0);
   - embedded C# results (`NEWTON_ROWS`, `SEARCH_ROWS`), which equal the TSV files.

   The generator's contractor and the verifier's `propagate` are independently written but semantically identical. The pair order, simultaneous update, 5 sweeps and early stop all match.
3. **Negative controls `[V]`** (auditor-designed; each tampers one item in a fresh copy). Every **invalidating** tamper fails with exit 1 and the matching message:

   | Tamper | Failing check |
   |---|---|
   | L + 1 | safe lower cutoff |
   | Farkas weights set to 1 | nonseparating Farkas certificate |
   | Farkas leaf replaced by an interval leaf | unexcluded interval leaf |
   | interval leaf replaced by an empty Farkas leaf | malformed nonempty node |
   | rigidity tag shifted by one frame | diameter endpoints under matching |
   | two leaf labels swapped | leaf outside rigid neighborhood |
   | radius + 5000 | local separation radius |
   | frame centre + 2 | frame center outside enclosure |
   | nontrivial root deleted | unexcluded interval leaf |
   | split moved outside the box | split coverage |
   | P coefficient changed | nine-point polynomial |
   | n = 10 Newton centre shifted by 10⁻²⁰ | Newton contraction or self-inclusion |
   | `dual` count − 1 | tree exhaustiveness |
   | a unit edge dropped | nine-point edge list |

   Two non-invalidating variants:
   - Moving one split cut by **+1 grid unit** still yields `PASS`. This is correct behaviour: any interior cut is a valid partition, and the verifier re-derives every leaf on the new boxes.
   - One no-op tamper (it targeted a Farkas root) passed, as expected.

   The paper's "ten negative tamper tests" are `[L]`, since the author's own tamper suite is not shipped. Mine supersede them for this audit.

---

## 4. Clean-room verifier (auditor-written; no author code imported)

**Exposure disclosure (I2).**

- I read `ppl083_verify.py` before writing the clean-room code. The clean-room verifier is therefore **independent in implementation but informed in design**.
- For the contractor this was deliberate. Its semantics (5 sweeps, pair order) had to match in order to reproduce the split boxes, and I wrote it in a different form (an HC4 Δ-branch hull).
- The following components are **design-independent**:
  - the S\* model: my zero-import Audit-004 construction in ℚ(z\*) with my own `g` and `h`;
  - the true-gradient radius certificate;
  - the orbit-canonical root selection;
  - the Krawczyk formulation;
  - the sympy n = 15 check.
- Helper scripts are Tier-3 scratch and are not cited as evidence. Their SHA-256 prefixes are `cr_tree.py` `e4bbc9b4…`, `cr_sstar.py` `80688d4a…`, `cr_newton.py` `d77849b2…`, `cr_n15_facts.py` `339f4e9c…`, `prop_test.py` `e8416c91…` and `tamper.py` `e6ad3c23…`.

**Results `[V]`.**

1. **Roots.**
   - My enumerator found 24 valid cells and 30 incompatible valid pairs, giving **63,492** compatible 7-sets.
   - My selection rule: for each set, form its images under {id, x-mirror, y-reflection, both}, keep the images with ≥ 4 upper cells, and select the set if it is the lexicographic minimum of those. This gives **15,873**.
   - The ordered list's SHA-256 is `e725a8b4…`, **identical** to the author's `all_roots` output.
2. **Tree.**
   - Counts are interval 21,032, dual 6,087, local 13 (frames 0/1/3: 7/1/5) and split 11,259, with depth 53. All equal the JSON.
   - The partition identity 27,132 = 15,873 + 11,259 holds.
   - n_unknown = 0: no leaf is unresolved or skipped.
3. **Farkas.**
   - My own linear-form derivation evaluates the maximum of Σ W_e g_e over each box.
   - All 6,087 maxima are strictly negative. The smallest |margin| is 2.73·10¹⁶ in the certificate's integer units.
4. **Rigidity.** All 13 leaves lie inside the **true-S\*** radii of §2.6.
5. **S\* non-exclusion.**
   - I took all 20 placements of S\* (5 diameter frames × sx × sy).
   - For frame 0, I proved exactly in ℚ(z\*) that p5, p6 and p8 are equidistant from p0 and p4, which puts them **exactly on x = U/2**, a cell and split boundary. I branched over every closed-cell choice and every boundary split.
   - Six placements meet the canonical rule. They hit 12 (placement, root) pairs: frame 0 has 4 roots per orientation, and frames 1–4 have 1 each.
   - **All 12 walks end only in rigidity leaves. S\* never leaves the contracted box, and no interval or Farkas exclusion occurs.**
   - This end-to-end test is tight. S\*'s unit edges sit only 0.7776 squared grid units above L, so any wrong-direction rounding would have excluded S\*.

---

## 5. Solver and n ≤ 20 audit

1. **`Newton.cs` `[V]`** (static reading).
   - It uses an exact `BigInteger` rational type and runs 5 Newton passes from the exported seeds, rounding to 10⁻³⁸.
   - It then applies a fixed-Jacobian test at radius 10⁻²⁶: |step| + r²·Σ|A|·Hessian bound < r. This is a valid sufficient condition, of the same form as the Python check.
   - Its outputs (`newton.tsv`) are only seeds for the Python re-check (`check_csharp`). **The C# code is not in the trusted base.**
2. **`Search.cs` `[L]`.**
   - It is a double-precision stochastic local optimizer: 4096 chains × 4 hops per n for n = 9..15, seeded with 710831 + 100000·n + id.
   - It is heuristic. Its only use is the claim that no strictly better configuration was found, and the verifier only checks that each stored search witness is **strictly worse** than the algebraic box.
   - Totals of 114,688 starts and 60,147 switches match the paper `[V]`.
   - `build.ps1` is Windows-only (a .NET 10 runtime plus a `csc.exe` from .NET Framework). It was not rebuilt here because there is no .NET toolchain on this host.
3. **Independent Krawczyk re-verification (auditor) `[V]`.**
   - For each square system, I compute A = J(c)⁻¹ exactly. I then bound |J(x) − J(c)| entry-wise by the exact Hessian magnitudes times r, and test per row: |A f(c)|_i + Σ_m|A_im| Σ_k |ΔJ_mk|·r < r.
   - Results for the 10 Newton-box packings (n = 10..14, 16..20) and the 3 figure reconstructions (n = 11, 16, 17):
     - K(B) ⊂ int B in every case, with a worst row ratio of 5.0·10⁻¹³;
     - the anchor frame is exact;
     - every active edge lies in the exact linear span of the chosen equations;
     - every inactive pair is strictly in (1, z) on the box;
     - the diameter digits enclose √z;
     - unit, diameter and triangle counts equal paper Table 4.
4. **n = 15 `[V]` (sympy).**
   - The quintic 9t⁵ − 99t⁴ + 426t³ − 891t² + 895t − 337 is irreducible and has exactly one root in (3.12, 3.13).
   - D² = 6t³ − 33t² + 58t − 30.
   - The 22 unit and 10 diameter edges are exact mod the quintic, inactive pairs are strict, and D = 3.4696452668722019829… lies in the digits.
5. **n = 12 and 19.** The certified z-boxes contain 5 + 2√3 and 8 + 4√3 (distance 1.1·10⁻⁴¹ and 2.1·10⁻⁴¹ from the centre, against radius 10⁻²⁸) `[V]`. Exact ℚ(√3) substitution was checked by replay and independently in C026.
6. **Facts for n = 9..12** (rigidity and symmetry are numerical, from the certified box centres).
   - Rank uses a float64 SVD; every gap is ≥ 10¹⁴ (smallest nonzero singular value 0.15–0.75, next 10⁻¹⁶).
   - |Sym| counts label permutations that preserve all distances to 10⁻⁹.
   - d_f = 2n − 3 − rank of the unit-plus-diameter rigidity matrix.

   | n | Certified D (truncated) | Unit | Diam | Unit triangles | Rattlers (0 contacts) | d_f | Self-stresses | \|Sym\| | Newton dim |
   |---|---|---|---|---|---|---|---|---|---|
   | 9 | 2.569236979951405834635… | 11 | 5 | 0 | none | 0 | 1 | 2 | — (exact ℚ(z\*)) |
   | 10 | 2.777310779181221175… | 13 | 5 | 2 | none | 0 | 1 | 1 | 13 |
   | 11 | 2.867454500369003359… | 12 | 6 | 1 | **vertex 2** | 2 (core: 0) | 1 | 1 | 5 |
   | 11 (figure) | same interval | 15 | 6 | 3 | none | — | — | — | 5 |
   | 12 | 2.909312911176409464… (D² = 5 + 2√3) | 21 | 6 | 7 | none | 0 | 6 | 6 | 2 |

   The n = 9 row is from C026 and this audit. The other rows are `[V]` numerical at the stated tolerance.

   **Observation.** The certified n = **18** (vertex 9) and n = **20** (vertex 12) representatives also contain a zero-contact rattler. The paper remarks only on n = 11. This does not affect the upper bounds, but these representatives are not unique placements.
7. **Scope.** All n = 10..20 results are **existence and upper bounds** (D(n) ≤ certified value). They make **no global-optimality claim**, and none is verified. h(n) and global D(n) for n ≥ 10 remain `[U]`.

---

## 6. Lean archive audit (v2, `lean_ppl083.zip`)

### 6.1 Environment and build `[V]`

- **Installed toolchains.** `elan toolchain list` shows v4.33.1, v4.35.0 and v4.36.0. The archive pins `leanprover/lean4:v4.36.0`.
- **Package revisions.** The project's existing Mathlib checkout and build are at the identical revision `fc4f59e577fe…`, and the other 8 package revisions are also identical. The archive manifest's root `name` field reads `ppl077`, which is stale but harmless.
- **Build isolation.**
  - I built in a **copy-on-write clone** outside the repository, with git restricted to the `file` protocol.
  - The project's own Mathlib checkout was confirmed unchanged afterwards.
  - Nothing was downloaded, and no project toolchain or cache was modified.
- **`lake build`.**
  - 6,380 jobs and **0 errors** in 30 s; the `Ppl083.*` modules took 1.6–11 s each.
  - The only messages were lake-level hints that imported Mathlib modules "are designed for the module system". These are non-fatal under `warningAsError = true`.
- **Axiom replay.** `lake env lean Ppl083/Audit.lean` reproduces the 19 `#print axioms` lines, **identical** to the shipped `audit.txt` after UTF-16 decoding.
  - 17 theorems depend only on `[propext, Classical.choice, Quot.sound]`.
  - `unitEdge9_triangle_free` and `unit_diam_disjoint` depend on no axioms.
- **Source scan.** `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque` and `set_option` each occur 0 times. Kernel `decide` occurs 6 times: four of the `Barriers` theorems, plus 2× `Nat.Prime 3`.

### 6.2 The 19 theorems: exact content, hypotheses, vacuity and scope `[V]`

| # | Theorem (file) | Exact content | Hidden hypotheses / vacuity | Relation to Thm 1.1 |
|---|---|---|---|---|
| 1 | `normalized_in_box` (Basic) | `NormalizedPacking L P → 0 ≤ x ≤ 1 ∧ −1 ≤ y ≤ 1` for every point. | None; non-vacuous. | Box for the cell grid. |
| 2 | `normalize_from_diameter` (Basic) | ValidPacking 9 d P, d ≤ D and distSq(P0, P1) = d² imply **∃ Q**, NormalizedPacking(1/D²) Q. | **Assumes the diameter is attained at labels (0, 1).** WLOG relabelling is not formalized. **The conclusion is existential only:** it drops the fact that Q is similar to P, which uniqueness (h(9) = 1) needs. | Partial normalization. |
| 3 | `exists_root_polyP` (Polynomial9) | IVT: ∃ z ∈ (zLo, zHi), polyP z = 0. | Proves existence only. No uniqueness (that is Sturm, Python-only), no irreducibility, no link to D(9). | Defines nothing about D(9). |
| 4 | `D9_decimal_bounds` | zLo < z < zHi implies the 30-digit bounds on √z. | Pure arithmetic, conditional on its premise. | Digits only. |
| 5 | `grid_threshold_sound` | z ∈ [zLo, zHi] implies L/U² ≤ 1/z. | Sound; non-vacuous. | Threshold L, but U and L are only real constants. |
| 6 | `square_diag_lt_inv_z` | z ∈ [zLo, zHi] implies 1/8 < 1/z. | Sound. It is the right inequality for one point per cell (the true minimum is 1/z). | Cell size. |
| 7 | `quad_linear_sandwich` (ProofEngine) | For l ≤ t ≤ h: (l+h)t − (l+h)²/4 ≤ t² ≤ (l+h)t − lh. | Correct; exactly the Python forms. | Farkas relaxation rows. |
| 8 | `farkas_infeasible` | If A x ≤ b, w ≥ 0 and Σw b < Σw(Ax) **at the same x**, then False. | **Near-tautological** weak duality at one point. The actual step, minimizing over the box, is **not formalized**. | Logic only. |
| 9 | `unit_edge_linear_bound` | d²(p\*) = L, d²(p\*+h) ≥ L and \|h\|∞ ≤ t imply −2Δp·Δh ≤ 8t². | Correct; non-vacuous. | Lemma 3.1 ingredient. |
| 10 | `diameter_edge_linear_bound` | d²(p\*) = 1 and d²(p\*+h) ≤ 1 imply 2Δp·Δh ≤ 8t². | **The bound on t is unused**: it holds because 2Δp·Δh ≤ −\|Δh\|² ≤ 0. Trivially weak. | Lemma 3.1 ingredient. |
| 11 | `local_rigidity_unique` | Abstract Lemma 3.1 in ℝ^d: ‖h‖∞ = t ≤ R, every a_e·h ≤ 8t², and per ±e_k some w ≥ 0 with ‖±e_k − Σw a_e‖₁ ≤ E and E + 8RΣw < 1, imply h = 0. | **Correct and non-vacuous.** But it is **not instantiated**: Lean contains no S\* coordinates, gradients a_e, weights, frames, or the ±1 / 16Σw slack. | The abstract core of the rigidity leaves only. |
| 12 | `global_cover_sound` | Cover plus (excluded ∨ equivalent) leaves imply every feasible x is equivalent to S\*. | **A tautology** of set-cover logic. Lean has no leaves, cover, `Feas` or `Equiv` instance. | Logic skeleton only. |
| 13 | `unitEdge9_triangle_free` (Barriers) | The Boolean list `unitEdge9` contains no triangle (`decide`). | **About a label list, not geometry.** Its docstring says "of S\*", but Lean has no coordinates showing these are the unit pairs. | Combinatorial. |
| 14 | `unitEdge9_count` | 22 ordered pairs, i.e. 11 edges (`decide`). | Same caveat. | Combinatorial. |
| 15 | `diamEdge9_count` | 10 ordered pairs, i.e. 5 edges. | Same caveat. | Combinatorial. |
| 16 | `unit_diam_disjoint` | The two lists are disjoint. | Same caveat. | Combinatorial. |
| 17 | `lattice_threshold_179` | For real n ≥ 179 and any 0 < piVal < 22/7: √(2√3n/piVal) < √(3√3n/piVal) − 2 − 2/√3. | A scalar inequality with **abstract piVal**; it is instantiable with π. The docstring's "Hence any triangle-free lattice subset…" (the geometric Thm 1.3, including isodiametric and Voronoi steps) is **not formalized**. | Not Thm 1.1. |
| 18 | `affine_rigidity_hex` | ‖Tu‖², ‖Tv‖², ‖T(v−u)‖² ≥ 1 and ‖2k·(·)‖² ≤ (2k)² imply all three equal 1 and Tu·Tv = ½. | Near-trivial: the 2k scaling is cosmetic (it is equivalent to ≤ 1). Prop. 5.1's patch argument is not formalized. | Not Thm 1.1. |
| 19 | `no_rational_equilateral_triangle` | No non-degenerate equilateral triangle in ℚ². | **A genuine, correct proof** (Lagrange identity plus √3 ∉ ℚ by 3-adic descent). The docstring's "Consequently … infimum … equals D_n" is not formalized. | Not Thm 1.1. |

### 6.3 Lean-versus-Python trust boundary `[V]`

- **Lean certifies only:**
  - the abstract soundness of these rules: similarity normalization (with a fixed diameter label), the box, the threshold, the cell size, the secant/tangent sandwich, weak duality at a point, the per-edge quadratic bounds, the abstract positive-spanning rigidity lemma, and cover logic;
  - one root-existence fact;
  - scalar and combinatorial facts.
- **Python only** (now `[V]` by replay plus clean-room in this audit, but **not formally verified**):
  - the S\* algebra, and the irreducibility and uniqueness of z\*;
  - all 36 exact distances;
  - the root enumeration and both symmetry reductions;
  - **interval contraction soundness (`narrow_axis`) — no Lean counterpart exists;**
  - box minimization in Farkas;
  - the instantiated rigidity certificates, including the ±1 centre slack and the 16Σw gradient budget;
  - leaf containment, tree exhaustiveness and every count;
  - all n ≤ 20 Newton boxes.
- **No Lean statement exists for:** Theorem 1.1 (D(9) = √z\*), h(9) = 1, Corollary 1.2, any n ≤ 20 bound, Theorem 1.3 or Prop. 5.1. The v2 README itself states that the leaf replay is done by `ppl083_verify.py`, not Lean. That is consistent with what I found.

---

## 7. Findings and subtleties (numbered)

1. **No soundness defect** was found in the verifier, the certificate, or the logical reduction from Theorem 1.1 to the tree `[V]`.
2. **The DOI split.**
   - The certificate is in `…24812565` (v1), not in `…24814202` (v2, Lean only). Both are versions of `…24812564`.
   - C027/C028's DOI reference should name both versions.
3. **Tightness.** U²/z\* − L = 0.7776 squared grid units. The relaxed threshold is a single integer below the true one, so wrong-direction rounding anywhere would exclude S\*. The S\* non-exclusion test (§4.5) rules this out end-to-end.
4. **Exact boundary degeneracy in frame 0.** p5, p6 and p8 lie on x = U/2 exactly. This is a consequence of S\*'s mirror symmetry and is proven exactly. Closed cells and closed split children handle it; 4 root boxes contain the frame-0 placement.
5. **Rigidity margin.** The tightest leaf, in frame 0, is 98,967 grid units against the true certified ρ₀ > 101,195.5. The margin is about 2.2 %.
6. **The author's rigidity weights are near-optimal.** Their true-gradient radii fall 0.2–0.3 grid units below my Audit-004 LP supremal radii.
7. **The Farkas weighting** effectively gives upper rows weight 4w. This is cosmetic.
8. **Cut placement is not part of the proof.** A ±1 cut shift still verifies (§3). The proof object is robust rather than brittle.
9. **Extra rattlers.** Zero-contact vertices appear in the certified representatives for n = 11 (stated by the author), n = 18 and n = 20 (not remarked on).
10. **Lean scope gap.** The archive formalizes rules, not the theorem. Theorem 2 (`normalize_from_diameter`) loses the similarity relation that uniqueness would need. Theorems 8, 10, 12 and 18 are near-tautological. Docstrings 13–16, 17 and 19 claim more than their statements.
11. **The small-n (≤ 8) optimality inputs** to Table 3 are literature citations `[L]`. They are not used by Corollary 1.2, which needs only n = 9.
12. **Python trust base.** The proof's correctness depends on CPython's big-integer and `Fraction` arithmetic. I replayed it on CPython 3.14.6; the author's run platform is not stated (`[U]`, low risk).

---

## 8. Open `[U]` items (n_unknown = 3)

1. Global optimality, D(n) and h(n) for n ≥ 10. These are not claimed, and remain `[U]`.
2. The C# `Search.cs` "no improvement for 10 ≤ n ≤ 15" result was not re-run (no .NET toolchain on this host), so it stays `[L]`. It carries no proof weight.
3. The author's platform and Python version for the shipped receipt are not stated. The receipt is nonetheless byte-reproducible on CPython 3.14.6.

---

## 9. Verdict updates (sharply separated)

### 9.1 C027: Theorem 1.1, Corollary 1.2, n = 10..20 bounds

| Sub-claim | Old tag | **New tag** | Scope / as_of |
|---|---|---|---|
| **Theorem 1.1a: D(9) = √z\*** (z\* the unique root of P in (6.600978659149820546666837740915, …916)) | `[L]` | **`[V]`** | as_of 2026-12-06T14:23Z. A computer-assisted proof: `ppl083_verify.py` over `ppl083_results.json` (SHA-256 `d4a1cf9a…`), PASS replayed byte-identically. Independent L3 clean-room re-verification of all 15,873 roots and 27,132 leaves, rigidity leaves re-certified against the exact algebraic S\*, hand proofs of every inference rule, property tests, S\* non-exclusion and tamper controls. **Not formally verified (no Lean statement); trusted base is CPython integer/`Fraction` arithmetic.** |
| **Theorem 1.1b: h(9) = 1** (S\* unique up to similarity) | `[L]` | **`[V]`** | Same scope. Independent of the reflection convention, because S\* is achiral. |
| **Corollary 1.2: n₀ ≥ 10** for Erdős #99 | `[L]` | **`[V]`** | Theorem 1.1a `[V]` plus the 0 unit triangles of S\* (C026 `[V]`, re-checked by `real9`). Optimality of S\* suffices; uniqueness is not needed. |
| **n = 10..20 upper bounds D(n) ≤ certified values** (Table 4, including n = 11's two placements and the n = 12/15/19 closed forms) | `[L]` | **`[V]`** | Upper bounds and local existence only. Every Newton box passes my Krawczyk test, and n = 15 is exact. Contacts are exact, inactive pairs strict, digits enclosing. **Global optimality for n ≥ 10: `[U]`** (not claimed). |
| Search "no strict improvement for 10 ≤ n ≤ 15" | `[L]` | `[L]` | Heuristic; C# not re-run here. Its output totals match the paper. |
| Small-n (2 ≤ n ≤ 8) optimal representatives (Table 3) | `[L]` | `[L]` | Literature; only the witnesses' contact structure is checked. |

**Conditional annotations in C027 become unconditional for n = 9.** These are the annotations on C008: n = 9 settled, h(9) = 1, and the sharp interior-degree-3 instance of Paper 1 `three_le_unitNeighbor_card_of_interior`. They now rest on `[V]` Theorem 1.1. The Flagship/PSO/SPS instance statements carry their Audit-004 tags (`[E]`/`[V]`) unchanged. Ledger edits are left to the lead (I7.b, I9.c).

### 9.2 C028: the `lean_ppl083` archive (19 theorems), scope, soundness and trust boundary

| Sub-claim | Old tag | **New tag** | Scope / as_of |
|---|---|---|---|
| Archive retrieved, with presence and contents established | `[U]` | **`[V]`** | as_of 2026-12-06T14:23Z. `lean_ppl083.zip` is the sole file of version `10.5281/zenodo.24814202` (13,958 B, SHA-256 `1a548647…`). |
| Builds | `[U]` | **`[V]`** | Lean v4.36.0 with Mathlib `fc4f59e5…` and all dependency revisions identical. Offline, isolated clone; 0 errors with `warningAsError = true`. |
| Axioms | `[U]` | **`[V]`** | Standard three only; 2 theorems are axiom-free. No `sorry`, `axiom` or `native_decide`. The replay is identical to the shipped `audit.txt`. |
| Soundness of the 19 statements | `[U]` | **`[V]`** | All are proved as stated. Theorems 8, 10, 12 and 18 are near-tautological. Theorem 2 is existential and assumes the diameter label. Theorems 13–16 concern label lists, not geometry. |
| **Scope relative to Theorem 1.1, h(9) = 1, Corollary 1.2 and n ≤ 20** | `[U]` | **`[V]`: none of these is stated or proved in Lean** | Lean formalizes abstract inference rules plus scalar and combinatorial facts. Every instantiation lives only in Python, as listed in §6.3. Python-side correctness is now `[V]` (§9.1), but it is **not formal**. |

---

## 10. Reproduction notes (generic; no local paths)

1. **Replay.** Unzip v1 into an empty directory and run `python3 -B -I -S ppl083_verify.py`. Expect `PASS` and a receipt identical to the shipped one.
2. **Regenerate.** Run `python3 -B -I -S ppl083_experiments.py` in a separate copy. Expect `ppl083_results.json` with SHA-256 `d4a1cf9a…eb8f`.
3. **Lean.**
   - Unzip v2.
   - Provide `.lake/packages` at the manifest revisions, for example as a copy-on-write clone of an existing Mathlib build at `fc4f59e5…`.
   - Run `lake build`, then `lake env lean Ppl083/Audit.lean`.
4. **Clean-room checks.** These are auditor scripts kept as gitignored Tier-3 scratch. Their hashes are listed in §4; they read only the JSON plus the auditor's own ℚ(z\*) model.
