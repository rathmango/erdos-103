# Audit 004: Independent L3 audit of Huang (2026), "The minimum diameter of nine planar points with pairwise distances at least one", and comparison with Project 103

- **as_of:** 2026-12-06T12:01Z
- **Repository state:** `research/cycle29` at `fd6a7d8`.
- **Role:** independent `L3` Verifier (external-paper audit).
- **Regime:**
  - zero-import recomputation from the manuscript source, with no use of the author's code;
  - read-only on all repository code, data and specs;
  - one written artifact (this file).
- **Out of scope (brief rule 5):** follow-up research, hypotheses and next-cycle directions. Gaps are recorded as gaps.

**Subject.**
- Huang (2026), Hexagon preprint `hexagon:2612.00404v1` (version 1, dated 4 December 2026).
- Computational supplement `doi:10.5281/zenodo.24814202`, a version of concept DOI `10.5281/zenodo.24812564`.

---

## 0. Verdict summary

| Area | Result |
|---|---|
| **Prop. 2.1 (exact nine-point configuration S\*)** | **All claims verified `[V]`.** P is irreducible over ℚ, with an independent F₁₇ check. The Sturm count is 6 / 5 at the stated interval endpoints, giving a unique root z\* in I_z. √z\* matches to 50 digits. a ∈ (0.545, 0.546), and the derivative is ≥ 63.13 > 62 on that interval. All 36 squared distances check out: 11 exact unit edges and 5 exact diameter edges (both by identities in ℚ(z\*)), and 20 pairs strictly inside (1, z\*) (rigorous intervals). The hull order (6,2,0,7,3,4,1) is confirmed, p5 and p8 are strict interior points, there are 0 unit triangles, and the unit graph is connected. ‖p5 − p6‖ = 1.0911844313074163631… and \|Sym(S\*)\| = 2. **Prop. 2.1 rigorously establishes D(9) ≤ √z\* = 2.56923697995140583463… `[V]`.** |
| **Lemma 3.1 (ℓ∞ local rigidity)** | **Proof correct `[V]`**: signs, the constant 8t², pinned endpoints and the Hölder step all check. For each of the 5 frames I solved all 28 LPs. The supremal admissible radii are 101195.7/U, 106339.1/U and 162272.4/U, for frames 0, 1–2 and 3–4. Huang's stated radii 101191/U, 106334/U and 162268/U are therefore valid, and **my own rational weights re-certify them rigorously**: max(E + 8RΣw) ≤ 0.99995 < 1 under interval arithmetic. S\* has d_f = 0 and a unique, strictly proper self-stress. |
| **§3.1 initial decomposition** | **The count 15,873 reproduces exactly `[V]`** with an enumerator written from scratch: 24 valid squares, then 63,492 compatible 7-subsets, then 31,746 with ≥ 4 squares in the upper half, then 15,873 after the x = ½ reflection (no x-symmetric subsets). The symmetry reductions and closed-square boundary sharing are sound. L = ⌊U²/z\*⌋ exactly. |
| **§3.2 relaxation (eq. 3)** | **Sound `[V]`** (exact algebraic identities). The integer propagation code, the 27,132-leaf certificate and the Farkas multipliers are **unretrieved, so `[L]`/`[U]`**. |
| **§4 closed forms** | n = 12, 15 and 19 match the stated decimals `[V]`. **An independent n = 19 construction** (unit hexagon plus centre, plus a unit-side 12-gon) gives exactly 36 unit edges, 6 diameter edges and 12 unit triangles at D² = 8 + 4√3 `[V]`. The n = 10–20 Newton boxes are `[L]`. |
| **Thm 1.3, Prop. 5.1, ℚ² barrier** | **All proofs correct `[V]`.** The threshold is exact: n = 179 holds using π < 22/7, and n = 178 fails even with the true π. The shear claims (k = 2, 5, 9 ↔ n = 13, 67, 223; triangles 6/96/384 → 0; squared diameters ×242/241) are confirmed exactly. |
| **Global Thm 1.1 (D₉ = √z\* and uniqueness)** | **`[L]`, not `[V]`.** It rests on the 27,132-leaf Python replay, which was unretrieved: Zenodo was unreachable at as_of. It is not Lean-checked end-to-end, even by the author's own provenance statement (§6). |
| **Project 103 cross-check** | **No conflict found.** Conditional on Thm 1.1 (`[L]`), S\* gives new concrete instances of Paper 1 `three_le_unitNeighbor_card_of_interior` (sharp: both interior degrees equal 3), flagship II.5, III.2, III.3, III.4, PSO T1 and SPS T1–T2. PSO T2–T5 are only vacuous or trivial at n = 9, because every free space F(S\*∖{p}) is the singleton {p}. SPS T3 and T6 are vacuous. SPS T4, T5 and T7 have only degenerate k = 1 instances. |

No mathematical error was found in any checkable part of the paper. Ten subtleties and discrepancies are recorded in §7.

---

## 1. Independence, exposure, inputs and firewall (`I2.c`, `I9.d`)

**Independence.**
- **Huang (2026):** `L3`, fresh with respect to the external work. No author code, certificate or verifier was available or used. Every check below comes from my own scripts, which recompute everything from the manuscript text.
- Per brief rule 1, the scripts were kept in `scratch/` (Tier 3, not committed). They used Python with `sympy`, `mpmath` (outward interval arithmetic) and `numpy` / `scipy` (HiGHS LP).
- **Project 103 comparison:** the same evaluator authored Audits 001–003. Statements of Project 103 theorems are quoted from the hash-pinned sources below. Their registry status is `[L]` (ledger C002).
- I am unexposed to all `I3` debates.

**Inputs** (SHA-256 prefixes, as_of above):

| File | SHA-256 prefix |
|---|---|
| `papers_local/huang_2026/src/paper_erdos99_v2.tex` | `d28264d3…` |
| `papers_local/huang_2026/huang_2612_00404v1.pdf` | `a5ffd6b3…` |
| `papers_local/huang_2612_00404v1.html` | `ea6b717e…` |
| `papers_local/huang_2026/datacite_24814202.json` | `0358409d…` |
| `papers_local/huang_2026/datacite_24812564.json` | `45546a51…` |
| `papers_local/huang_2026/zenodo_status_api.json` | `8c917baf…` |
| `papers_local/zenodo_24814202.json` | `c9c89d27…` |
| `Challenge.lean` | `3804210d…` |
| `Erdos103/Eleven.lean` | `f226bc82…` |
| `Erdos103/PocketSwitchObstructions.lean` | `875fbde9…` |
| `Erdos103/SectorPatchSwitch.lean` | `875ecb6c…` |

Notes on these inputs:
- The HTML record lives at `papers_local/`, **not** at the `papers_local/huang_2026/` path given in the brief.
- `papers_local/zenodo_24814202.json` is an HTTP 504 gateway-timeout body. The adjacent `zenodo_headers.txt` is empty (0 bytes).
- Flagship sources were read via `git show flagship-v1.0.0:<path>`.
- **The TeX is treated as primary.** The PDF text was extracted (`pypdf`) to check consistency. All 22 key literals I checked appear identically in the PDF: counts, radii, L, the shear fractions, digit strings and the certificate SHA prefix. The PDF, like the TeX, never mentions Lean.

**Firewall.**
- I did not open, read, list or `stat` `experiments/results/`, including the sealed holdout. No unrestricted `git status` was run.
- All git calls were path-limited or tag-scoped. `N_CONFIRM` exposure is unchanged.

**Sanitization.** The manuscript and the HTML contain an author e-mail address. It is deliberately not reproduced here.

---

## 2. Part 1, item 1: Proposition 2.1 (exact algebraic S\*)

All items in this section are `[V]`, as_of above. The scope is the exact statements of Prop. 2.1 and Table 1.

### Irreducibility of P

- **Over ℚ:** sympy `factor_list` returns a single degree-13 factor.
- **Independent F₁₇ check** (my own polynomial arithmetic mod 17):
  - X^(17¹³) ≡ X (mod P);
  - gcd(P, X¹⁷ − X) = 1;
  - sympy's factorization mod 17 likewise gives one degree-13 factor.
- **Huang's argument is correct.** Every irreducible factor mod 17 has degree dividing the prime 13, and the gcd condition excludes linear factors. So P is irreducible over F₁₇. Since P is monic, Gauss's lemma lifts this to ℚ.

### Root isolation

- P is squarefree and has exactly 3 real roots: ≈ −11.6218, 0.65489 and 6.60098.
- **Sturm sequence** at the stated I_z endpoints (6.600978659149820546666837740915 and …916): exactly **6 and 5** sign variations, so exactly one root lies in I_z. P(lo) < 0 < P(hi).
- **Values:**
  - z\* = 6.600978659149820546666837740915321977805992582708601878978…
  - √z\* = 2.56923697995140583463509005463711832539531320317159448445…
  - The first 50 digits match Theorem 1.1's string exactly.

### Equation (2) for a

- I refined z\* by exact rational bisection to an enclosure of width < 10⁻¹⁵⁰.
- With z\* in that enclosure, F(a) = (2a²+3a+z)² − s(2a+1)²(1−a²) satisfies:
  - F(0.545) ∈ [−0.0375079, −0.0375079] < 0;
  - F(0.546) ∈ [0.0259631, 0.0259631] > 0;
  - **F′(a) ≥ 63.137 > 62** on [0.545, 0.546] (1000 sub-boxes, interval arithmetic).
- So a\* = 0.54559221565370818155776508126634708616… is unique in that interval.

### Exact algebra

- **a is in ℚ(z\*).** The resultant Res_z(F, P) has degree 52 and factors as degree 13 × degree 39. a\* is a root of the degree-13 factor.
- I then found an explicit polynomial g ∈ ℚ[z] of degree ≤ 12 (coefficients ≤ 14 digits) by PSLQ at 1200 digits, and **verified exactly that F(g(z), z) ≡ 0 (mod P)**. The enclosure g(z\*) ∈ (0.545, 0.546) identifies g(z\*) = a\*.
- **k = √(z\*(4z\*−1)) also lies in ℚ(z\*).** The norm polynomial of t² − z(4z−1) splits as 13 + 13. I found an explicit h ∈ ℚ[z] with **h² ≡ z(4z−1) (mod P) exactly**, and checked h(z\*) > 0.
- All nine coordinates were then computed **exactly** in K = ℚ[z]/(P):
  - b, u, v and w by modular inversion;
  - p_j = (X_j, Y_j/√s) per Table 1.

### The 36 pairwise squared distances

- **Exactly 11 pairs** satisfy ‖p_i − p_j‖² = 1 as an identity in K: (0,2), (0,7), (1,4), (1,5), (1,6), (2,5), (2,6), (3,4), (3,8), (5,8), (7,8). This equals the stated list.
- **Exactly 5 pairs** satisfy ‖p_i − p_j‖² = z\*: (0,4), (1,7), (2,3), (3,6), (6,7). This equals the stated list.
- **The remaining 20 pairs** lie strictly in (1, z\*), by rigorous enclosures of width ≤ 3.5·10⁻¹⁴¹:
  - minimum non-unit distance ‖p5 − p6‖ = 2a\* = **1.0911844313074163631155…**, matching the stated 1.091184431307…; the margin is d² − 1 ≥ 0.19068;
  - maximum non-diameter distance ‖p0 − p3‖ = ‖p4 − p7‖ = 2.4314644745…; the margin is z\* − d² ≥ 0.68896.
- **Coordinates** (30 digits), in Table-1 orientation:

| Point | x | y |
|---|---|---|
| p0, p4 | 1.440342065269430858434029154683 | ∓1.284618489975702917317545027319 |
| p1, p2 | 0.545592215653708181557765081266 | ±0.838050794533408687880017916183 |
| p3, p7 | 2.384780327256104639212463175739 | ±0.955929626009198967491009439778 |
| p5 | 1.091184431307416363115530162533 | 0 |
| p6 | 0 | 0 |
| p8 | 2.091184431307416363115530162533 | 0 |

### Hull, interior, degrees, triangles, symmetry

- **Hull:** all 7 consecutive turns of (6, 2, 0, 7, 3, 4, 1) are strictly counter-clockwise. Every hull edge has all 7 other points strictly on its left. So there are exactly 7 extreme points, and p5, p8 are strictly interior.
- **The only collinear triple** is (5, 6, 8), on the symmetry axis y = 0. This holds by construction and is not contradicted by any claim in the paper.
- **Unit-edge degrees:**

| Point | p0 | p1 | p2 | p3 | p4 | p5 | p6 | p7 | p8 |
|---|---|---|---|---|---|---|---|---|---|
| Unit degree | 2 | 3 | 3 | 2 | 2 | 3 | 2 | 2 | 3 |

  The interior points **p5 and p8 have unit degree exactly 3**. Contact degrees (unit plus diameter edges) are 3 or 4.
- **Unit graph:** connected. **Unit equilateral triangles: 0.**
- **\|Sym(S\*)\| = 2.** All 9! permutations were tested against rigorous distance enclosures. Only the identity and (0 4)(1 2)(3 7), the reflection y ↦ −y, survive, and both are exact in K.

**Conclusion.** Proposition 2.1 exhibits an explicit 9-point set with minimum distance exactly 1 and diameter exactly √z\*. Hence **D(9) ≤ √z\* rigorously `[V]`**. The matching lower bound and uniqueness are the content of the global proof (§4, `[L]`).

---

## 3. Part 1, item 2: Lemma 3.1 (local rigidity)

### Line-by-line proof audit `[V]`

**Unit-edge constraints.**
- In normalized units, the unit edges are the active constraints ‖q_i − q_j‖² ≥ 1/z\*, holding with equality at q\*.
- Expanding gives −2(q_i\* − q_j\*)·δ ≤ ‖δ‖², with δ = h_i − h_j.
- Each component satisfies |δ_x|, |δ_y| ≤ 2t, so ‖δ‖² ≤ (2t)² + (2t)² = **8t²**. The constant is correct and attained.
- When one endpoint is pinned (q0 = (0,0) or q1 = (1,0), so h = 0 there), the bound only improves: ‖δ‖² ≤ 2t².

**Diameter-edge constraints.**
- The active constraint is ‖q_i − q_j‖² ≤ 1, which gives 2(q_i\* − q_j\*)·δ ≤ −‖δ‖² ≤ 0 ≤ 8t².
- So a_e is the outward gradient in both cases: −∇ for struts and +∇ for cables. This is correct.

**Hölder step.**
- (v − Σw_e a_e)·h ≤ ‖v − Σw_e a_e‖₁ ‖h‖_∞ ≤ Et.
- Since w ≥ 0, Σw_e(a_e·h) ≤ 8t²Σw_e.
- Using t ≤ R, this gives t ≤ (E + 8RΣw)t, which forces t = 0.
- Choosing v = ±e_j with v·h = ‖h‖_∞ needs all 28 signed directions, and that is exactly what the lemma requires.

**Scope.** The lemma uses only the 15 active constraints of (eq. norm-cond), as a relaxation. That is sound.

The q0q1 diameter pair is fixed by the normalization. Its constraint is therefore absorbed into the 4 pinned coordinates, which leaves 14 free coordinates and 15 active constraints. This matches the paper.

### Independent LP reconstruction `[V]`

**Construction.**
- For each frame, the chosen diameter edge maps to q0 = (0,0), q1 = (1,0), after scaling by 1/√z\* and rotating.
- The 14 × 15 matrices of columns a_e were assembled from rigorous coordinate enclosures.
- I verified that frame-dependence of the ℓ∞ radius reduces to the 5 diameter edges: endpoint swap and reflection y ↦ −y preserve the ℓ∞ norm.

**Results per frame:**

| Frame (edge) | rank(A) | max over 28 directions v of min Σw (exact representation) | Supremal R = 1/(8W) | LFP supremum (E > 0 allowed) | Stated R | Rigorous re-certification of stated R |
|---|---|---|---|---|---|---|
| 0 (0,4) | 14 | 41.447452 | 101195.7/U | 101195.7/U | 101191/U | PASS, max(E + 8RΣw) ≤ 0.9999535 |
| 1 (1,7) | 14 | 39.442744 | 106339.1/U | 106339.1/U | 106334/U | PASS, ≤ 0.9999525 |
| 2 (2,3) | 14 | 39.442744 | 106339.1/U | 106339.1/U | 106334/U | PASS, ≤ 0.9999525 |
| 3 (3,6) | 14 | 25.847296 | 162272.4/U | 162272.4/U | 162268/U | PASS, ≤ 0.9999726 |
| 4 (6,7) | 14 | 25.847296 | 162272.4/U | 162272.4/U | 162268/U | PASS, ≤ 0.9999726 |

Here U = 2²⁵. Notes on the table:
- **Re-certification method:** the LP weights were rounded to rationals (denominator ≤ 10¹²), and E = ‖v − Σw_e a_e‖₁ was enclosed rigorously.
- **The stated radii lie 4–5 units of 1/U below the exact supremum.** That margin is consistent with rational certificates having small E > 0.
- **The equalities R₁ = R₂ and R₃ = R₄ follow from \|Sym(S\*)\| = 2.** The reflection maps (1,7) ↔ (2,3) and (3,6) ↔ (6,7), and fixes (0,4).

**Infinitesimal rigidity and Stiemke stress `[V]`.**
- The full 16 × 18 rigidity matrix (11 unit plus 5 diameter edges) has rank 15, so **d_f = 18 − 3 − 15 = 0**.
- Its one-dimensional self-stress space is **strictly proper**: all unit edges carry one sign, all diameter edges the opposite sign, and min|ω|/max|ω| = 0.1303.
- In every frame, the 15 columns positively span ℝ¹⁴: rank 14, with a strictly positive kernel vector.
- This is exactly the condition under which the lemma's hypothesis is satisfiable for some R > 0.

---

## 4. Part 1, item 3: §3.1–3.2 domain decomposition and relaxation

### Soundness audit `[V]`

**Normalization.** Rescaling by 1/diam(S) and pinning one diameter pair at (0,0), (1,0) is valid. (eq. norm-cond) captures both strict improvements and ties.

**The uniqueness logic is sound.** Suppose a feasible normalized configuration equals normalized S\*. Its normalized minimum distance is then 1/√z\* ≥ 1/diam(S), which forces diam(S) = √z\*.

**Bounding box.** ‖q‖ ≤ 1 and ‖q − (1,0)‖ ≤ 1 together imply q ∈ [0,1] × [−1,1].

**At most one free point per square.**
- The square diagonal satisfies (√2/4)² = 1/8 < 1/z\* (≈ 0.15149), exactly in rational arithmetic.
- So no closed square can contain two free points. Hence the 7 free points occupy 7 distinct squares, for any assignment of boundary points to adjacent squares.

**Closed-square boundary sharing is harmless.**
- A point on a grid line lies in ≥ 2 closed squares. Any choice gives a valid region, so boundary points produce overlap (double coverage), never gaps.

**Symmetry reductions.**
- **Reflection in y = 0:** squares never straddle y = 0, and 7 is odd. So each assignment has ≥ 4 squares in exactly one half, and the reflection swaps the halves. "WLOG ≥ 4 upper" is therefore valid.
- **Reflection in x = ½:** it swaps q0 ↔ q1, whose labels are interchangeable. It preserves the upper/lower count, so keeping one representative per orbit is valid.
- **Boundary edge cases:**
  - points on y = 0 can be assigned to either the upper or lower square, and the WLOG argument applies to the chosen assignment;
  - points on x = ½ are fixed by the reflection.

**Valid-square filter and pairwise compatibility.** These are necessary conditions, so they are sound.

**Eq. (3) sandwich.**
- **Secant:** (l+h)t − lh − t² = (t − l)(h − t) ≥ 0 on [l, h].
- **Tangent:** t² − ((l+h)t − (l+h)²/4) = (t − (l+h)/2)² ≥ 0.
- **Direction of application:** applying the secant to ≥ L constraints and the tangent to ≤ U² constraints gives *necessary* linear inequalities over the box.
- **Farkas exclusion:** a nonnegative combination whose box-minimum exceeds the combined right-hand side is a valid infeasibility certificate.
- **Threshold relaxation:** replacing 1/z\* by L/U² ≤ 1/z\* only enlarges the feasible set.

### Clean-room enumerator `[V]`

Exact rational arithmetic was used throughout. The 1/z\* comparisons were decided with the certified z\* interval; no comparison was undecidable.

| Stage | Count |
|---|---|
| Valid squares | 24 of 32 |
| Incompatible square pairs (min dist² > 1) | 30 |
| Pairs failing max dist² ≥ 1/z\* | 0 |
| Pairwise-compatible 7-subsets (no symmetry) | **63,492** |
| With ≥ 4 squares in y ≥ 0 | **31,746** (exactly half, as the parity argument predicts) |
| One representative per x = ½ orbit | **15,873**; no x-symmetric subsets |
| Cross-check: orbits of the full reflection group {1, σ_x, σ_y, σ_xσ_y} | 15,873 |

**→ The paper's exact count 15,873 is reproduced. No discrepancy.**

### L `[V]`

- L·z\*_hi ≤ U² holds in exact arithmetic, with U² = 2⁵⁰.
- L = 170,565,603,220,361 = ⌊U²/z\*⌋ exactly; the slack U²/z\* − L ≥ 0.7776, and L + 1 fails.

### Not verifiable here (`[L]`/`[U]`)

- The integer interval-propagation implementation, including its outward rounding.
- The 11,259 bisections, the 21,032 interval exclusions and the 6,087 integer Farkas leaves with their multipliers.
- The 13 rigidity-leaf containments: frames 0/1/3 with 7/1/5 leaves.
- Maximum depth 53, and 0 open leaves.

The accounting identities hold arithmetically `[V]`: 21,032 + 6,087 + 13 = 27,132 = 15,873 + 11,259, which is consistent with binary bisection. Using only frames 0, 1 and 3 is consistent with the y-reflection reduction plus \|Sym(S\*)\| = 2 (`[E]`).

---

## 5. Part 1, items 4–5: §4 closed forms and §5 large-n results

### §4 closed forms

| n | Stated closed form | My value | Agreement with Table 4 |
|---|---|---|---|
| 12 | D² = 5 + 2√3 | √(5+2√3) = 2.9093129111764094646… | 19 digits `[V]` |
| 19 | D² = 8 + 4√3 = 1/sin²(π/12) | 3.8637033051562731470… | 19 digits `[V]` |
| 15 | D² = 6t³ − 33t² + 58t − 30 | D = 3.4696452668722022001… | 19 digits `[V]` |

For n = 15, the quintic 9t⁵ − 99t⁴ + 426t³ − 891t² + 895t − 337 is irreducible over ℚ. A Sturm count gives exactly one root in (3.12, 3.13], namely t\* = 3.1231298798200544972…

**Independent n = 19 construction `[V]`** (exact symbolic arithmetic):
- **Points:** a unit hexagon with its centre (7 points), plus a regular 12-gon of side 1 rotated by π/12, with circumradius 1/(2 sin(π/12)).
- **Result:**
  - minimum distance exactly 1;
  - diameter² exactly 8 + 4√3;
  - **36 unit edges, 6 diameter edges and 12 unit triangles**, which matches Huang's Table 4 row for n = 19 exactly.

**Configurations for n = 10, 11, 13, 14, 16, 17, 18, 20,** the contraction boxes, the second C# Newton check and the local-search statistics are all **`[L]`** (supplement unretrieved). The same holds for the n = 12 and n = 15 *configurations*; only their closed-form values are `[V]`.

**n = 11.**
- Huang's certified value 2.867454500369003359… lies below `Erdos103/Eleven.lean` `minDiam_eleven_le` (1147/400 = 2.8675) by 4.55·10⁻⁵ `[V]`, so the two are consistent.
- The flagship already records Eleven.lean's bound as weaker than the Cantrell / Audet–Fournier–Hansen–Messine value 2.8674545… (flagship tex, n = 11 rows).
- Huang's value is the certified refinement of that literature value. Its certificate is `[L]`.

### Theorem 1.3 proof audit `[V]`, step by step

1. **Partition.** M = {iu + jv : i ≡ j (mod 3)} has index 3. {0, u, v} have coset labels 0, 1, 2, so they form a transversal and translates of {0, u, v} partition Λ into unit triangles (|u| = |v| = |v − u| = 1). Correct.
2. **Completion.** A triangle-free S has ≤ 2 points per partition triangle. Completing the occupied triangles gives |S̃| ≥ 3m/2, with every point within distance 1 of S. Correct.
3. **Voronoi cells.** Each cell has area det(u, v) = √3/2 and circumradius 1/√3 (circumradius of the unit triangle). The union of cells over S̃ has area ≥ 3√3m/4 and diameter ≤ D + 2 + 2/√3. Correct.
4. **Isodiametric inequality.** Area ≤ (π/4)·diam², which gives eq. (5). Correct.
5. **Averaging, eq. (6).** A translate of a disk of area n√3/2 has expected lattice-point count exactly n, so some translate contains ≥ n points. Hence D_n ≤ √(2√3n/π) for every n. Correct.
6. **Threshold.** LB > UB is equivalent to √3n(5 − 2√6)/π > 16/3 + 8/√3, so the exact threshold is n > π·C = 178.6882…
   - With π < 22/7, the sufficient condition 7√3·179·(5 − 2√6) − 22(16/3 + 8/√3) = +0.2938 > 0 holds in exact algebraic arithmetic.
   - n = 178 fails even with the true π (sign negative).
   - So **179 is exactly the threshold this argument yields.**
7. **Second clause.** Apply the argument to S ∩ Λ, which is triangle-free and has diameter ≤ D_n. This gives √m ≤ √(2n/3) + O(1), so m ≤ 2n/3 + O(√n). Correct.

### Proposition 5.1 `[V]`

**Proof.**
- Minimum distance on a unit triangle forces ‖Tu‖, ‖Tv‖, ‖T(v − u)‖ ≥ 1. A unit triangle in Λ always has edge set {±u, ±v, ±(v − u)}.
- The diameter bound on the three corner pairs forces all three norms ≤ 1.
- So the Gram matrix of (Tu, Tv) equals that of (u, v), and T is orthogonal. Correct.

**Shear claims `[V]`, exact rational arithmetic.**
- The shear sends v to v′ = (120/241, 209/241), with 120² + 209² = 241². So |v′| = 1 and |v′ − u|² = 242/241.
- The minimum distance of the whole sheared lattice is 1, with no unit triangles: the only unit vectors are ±u and ±v′.
- The patch with boundary removed except its six corners has n = 3k² − 3k + 7:

| k | n | Unsheared diam² | Sheared diam² | Unit triangles |
|---|---|---|---|---|
| 2 | 13 | 16 | 3872/241 | 6 → 0 |
| 5 | 67 | 100 | 24200/241 | 96 → 0 |
| 9 | 223 | 324 | 78408/241 | 384 → 0 |

  Every stated value is confirmed, and the squared-diameter ratio is exactly 242/241 in each case.

### ℚ² rational-approximation barrier (line 373) `[V]`

- No non-degenerate equilateral triangle has rational vertices: its area would be rational by the shoelace formula, but also r²√3/4 with r² rational.
- Approximate an optimum by S′ ⊂ ℚ² and rescale by its (possibly irrational) minimum distance δ. The result is a similar copy of a triangle-free set, so it is triangle-free, and its diameter tends to D_n.
- Hence inf{diam : triangle-free, min dist ≥ 1} = D_n for all n ≥ 2. The argument is correct and elementary.

---

## 6. Part 1, item 6: scope and reproducibility boundary

**Zenodo status.**
- The archived monitor snapshot (`zenodo_status_api.json`) reports `count_result = 3 monitors down` (Website, Search, Files upload/download), each with `statusClass = danger` `[V]` for the file contents. The snapshot time of 11:40Z comes from the brief and is `[L]`.
- My own single probe at 11:59Z:
  - the record API `zenodo.org/api/records/24814202` timed out after 25 s, with no HTTP status;
  - the control `doi.org/10.5281/zenodo.24814202` answered `302` → `zenodo.org` `[V]`, so the network path works and Zenodo itself was unreachable.
- Per `I6.b`, one failed retrieval is not proof of absence. The archive contents are **`[U]`**.

**DataCite metadata `[V]`** (local copies):
- `10.5281/zenodo.24814202`: Software, "Computational supplement for …", issued 2026-12-04, created and registered 2026-12-04T05:28:21Z, state `findable`, licence CC BY 4.0. It `IsVersionOf` concept DOI `10.5281/zenodo.24812564`.
- The concept DOI was created 2026-12-04T04:43:19Z and `HasVersion` both `…24814202` and `…24812565`.
- **The DataCite description lists:**
  - `ppl083_experiments.py`;
  - `ppl083_verify.py`;
  - `ppl083_results.json` ("15,873-root / 27,132-leaf");
  - `ppl083_verification.json`;
  - `ppl083_solver/` (C#).
- **It does not list `lean_ppl083.zip`.**

**Provenance statement** (Hexagon record HTML `[V]` for its text). It describes two verification levels:
1. A zero-dependency Python verifier, `ppl083_verify.py`, that replays the F₁₇ / Sturm certificates, the 36 distances, all 15,873 regions and 27,132 leaves, the n ≤ 20 Newton boxes and the 179 threshold. It prints PASS, and the author reports 10 tamper tests that FAIL.
2. A Lean 4 + Mathlib formalization, `lean_ppl083.zip`, which "machine-checks 19 core theorems". These cover:
   - normalization;
   - root existence and 30-digit bounds;
   - grid and diagonal soundness;
   - quadratic relaxation;
   - Farkas exclusion;
   - Lemma 3.1;
   - global cover soundness;
   - zero triangles;
   - the n ≥ 179 threshold;
   - Prop. 5.1;
   - the ℚ² barrier.

   It claims "zero-sorry" and standard axioms.

The same page labels the record "Primarily AI-generated text; Human understanding: some parts" and discloses AI assistance for the generator, the verifier, the manuscript and the Lean formalization.

**Status of Theorem 1.1's global optimality and uniqueness.**
- By the provenance's own description, it rests on the **Python replay** of the 27,132-leaf certificate.
- The Lean component covers the engine and structural lemmas, not the leaf-by-leaf certificate. **So Theorem 1.1 is not claimed as Lean-checked end-to-end.**
- Neither the manuscript (TeX or PDF) nor the DataCite description mentions the Lean archive at all. Its presence in the deposit and its content are **`[U]`**.

**Boundary table:**

| Claim | Tag |
|---|---|
| Prop. 2.1 in full, including D(9) ≤ √z\* | `[V]` |
| Lemma 3.1 proof and validity of the five stated radii | `[V]` |
| 15,873-region decomposition; L; eq. (3) | `[V]` |
| n = 12 / 15 / 19 closed-form values; n = 19 configuration | `[V]` |
| Thm 1.3, Prop. 5.1, shear values, ℚ² barrier | `[V]` |
| B&B tree (11,259 / 21,032 / 6,087 / 13; depth 53; 0 open) | `[L]` |
| Certificate SHA `d4a1cf9a…` | `[L]` |
| Verifier PASS and tamper tests | `[L]` |
| **Thm 1.1: D₉ = √z\*, h(9) = 1** | **`[L]`** |
| Cor. 1.2 for n = 9 and "n₀ ≥ 10" | `[L]` (depends on Thm 1.1) |
| n = 10–20 certificates; n = 17 / 18 refinements; C# search | `[L]` |
| Lean archive (19 theorems) | `[U]` (not retrieved; not listed in DataCite) |

---

## 7. Subtleties and discrepancies found

None of these is a mathematical error in a checkable claim.

1. **k ∈ ℚ(z\*).**
   - The manuscript represents coordinates in ℚ[z]/(P) "with k handled via k² = z\*s". I find that k itself lies in ℚ(z\*) (§2).
   - If k is treated as a *formal* quadratic extension, coefficient comparison cannot certify 4 of the 11 unit edges: (0,2), (0,7), (1,4) and (3,4) give A + Bk with B ≠ 0. These identities hold only because k ∈ K.
   - My first exact attempt failed for exactly these edges until k was expressed in K.
   - How `ppl083_verify.py` handles this is `[U]`.
2. **Global optimality is a Python replay, not Lean end-to-end** (§6). The Lean archive is mentioned only on the Hexagon provenance page: not in the TeX, not in the PDF, not in the DataCite description.
3. **The 13 rigidity leaves use only frames 0, 1 and 3.** That is consistent with the symmetry reduction; the leaf-to-frame matching itself is `[L]`.
4. **The stated rigidity radii sit within 5/U of the exact supremum.** They are valid, but the safety margin per frame is ≈ 4.6·10⁻⁵ relative (re-certified rigorously here).
5. **Collinear triple.** S\* contains the exactly collinear triple (p5, p6, p8). Nothing in the paper contradicts this; it is recorded for completeness.
6. **Corollary 1.2 / Erdős #99.** "n₀ ≥ 10" needs only that some *optimal* 9-point set is triangle-free. Optimality is `[L]`. What is `[V]`: S\* itself is triangle-free, and D(9) ≤ √z\*.
7. **Thm 1.3, first clause.** It is conditional on an optimum lying in a single unit triangular lattice. Flagship I.5 (§8.2) implies that no minimiser does so for all sufficiently large n. For n beyond I.5's (ineffective) threshold the clause is therefore vacuous; it has independent content only for 179 ≤ n < N_I.5.
8. **Path discrepancy.** The brief's HTML path differs from the actual location (§1). The local "Zenodo JSON" is a 504 error page.
9. **Version naming.** The source file is named `paper_erdos99_v2.tex` while the record is Hexagon v1. Content consistency with the PDF was checked on 22 key literals (§1). No other difference was assessed.
10. **AI-generated provenance.** The record self-labels as primarily AI-generated, with partial human understanding. This bears on reviewability, not on the verified mathematics above.

---

## 8. Part 2: comparison with Project 103

### 8.1 Priority and timeline facts

| Item | Identifier | Date (UTC) | Tag |
|---|---|---|---|
| Paper 1 v1, v2 | `PALOMAR-2026-11-30-000030` v1 `151464d8`, v2 `8b0e4191` | ID-encoded 2026-11-30 | `[L]` (C002, flagship header) |
| Paper 1 release | tag `v1.2.0` → commit `86b1e4d` | commit 2026-11-30T09:51:47Z; tag 10:02:01Z | `[V]` (git) |
| Flagship release | tag `flagship-v1.0.0` → parentless commit `53fec83` | 2026-12-03T13:54:37Z | `[V]` (git) |
| Flagship registration | `PALOMAR-2026-12-04-000005` v1 | ID-encoded 2026-12-04; ledger C002 as_of 2026-12-04T05:45Z | `[L]` |
| Huang supplement (concept DOI) | `10.5281/zenodo.24812564` | created 2026-12-04T04:43:19Z | `[V]` (DataCite copy) |
| Huang supplement (version DOI) | `10.5281/zenodo.24814202` | created 2026-12-04T05:28:21Z | `[V]` (DataCite copy) |
| Huang preprint | `hexagon:2612.00404v1` | "Dec 04, 2026" (record); manuscript dated 4 December 2026 | `[V]` (local copies) |

**No priority conflict.**
- Huang's main results are the exact D₉ with uniqueness, Erdős #99 at n = 9, and an A₂ lattice threshold.
- Project 103's registered theorems concern Erdős #103 (h(n)) and asymptotic structure.
- The registered statements do not overlap in content (§8.2).

### 8.2 Overlap

| Huang | Project 103 | Relation `[V]` unless noted |
|---|---|---|
| Eq. (6): D_n ≤ √(2√3n/π) for all n | The normalization c_n = √(2√3n/π) − D(n) (`secondOrderDefect`); flagship I.1 (liminf c_n ≥ 1/250) | Huang's bound is the classical averaging bound, c_n ≥ 0 for every n. Flagship I.1 is strictly stronger eventually. Complementary. |
| Thm 1.3: an A₂-contained optimum contains a unit triangle for n ≥ 179; \|S ∩ Λ\| ≤ 2n/3 + O(√n) for triangle-free optima | Paper 1 `eventually_h_eq_top_of_triangularLattice_minimiser`, `eventually_lattice_defect_gt_pow`; flagship I.5 `eventually_uniform_offLattice_ge_three_div_500_sqrt` | **Different conclusions, no conflict.** I.5 (unconditional, eventual): ≥ (3/500)√n points off every unit-separated lattice, so no A₂-contained minimiser exists for large n. Huang gives an *explicit* threshold 179 for his clause, and a *linear* defect n/3 − O(√n), but only for triangle-free optima. I.5 is only √n but holds for all minimisers. |
| n = 19: D² = 8 + 4√3 = 1/sin²(π/12) | Paper 1 `exists_curvedHex_family` (k = 2: n = 1 + 3k(k+1) = 19, diameter 1/sin(π/(6k))) | **Identical upper bound.** My construction (§5) matches both. Optimality at n = 19 remains open in both works (ledger C008; Huang does not claim n ≥ 10 optimality). |
| n = 11: D ≤ 2.867454500369003359… (movable point, multiple placements) | `Eleven.lean` `minDiam_eleven_le`: ≤ 1147/400 | Huang's bound is sharper by 4.55·10⁻⁵ and consistent. The flagship already cites the literature value 2.8674545…. Huang's certificate is `[L]`. His "movable point" remark (multiple placements, same diameter) is noted without inference. |
| n ≤ 8 table | Paper 1 `minDiam_four..eight`, `h_eq_one_of_le_seven`, `h_eight` | **Consistent.** At n = 8, a heptagon-plus-apex placement with 2 unit contacts (1 triangle) is feasible: the apex distances to the 7 vertices are 1, 1, 1.1266, 1.2669, 1.3246, 1.2669, 1.1266, all ≤ D(8) = 2.24698 `[V]`. The centre placement has 0 triangles `[V]`. This is consistent with h(8) = ⊤. |
| Lemma 3.1 (ℓ∞ isolation from positive spanning) | Project 103 d_f / Stiemke certification; flagship III.3 | The same mathematical object (strictly proper self-stress plus infinitesimal rigidity), turned by Huang into a quantitative isolation radius `[E]`. |

### 8.3 Complementarity: conditional instantiation of Project 103 theorems at n = 9

The hypothesis "S\* is a minimiser and h(9) = 1" is **`[L]`**, from Huang's Thm 1.1. All numeric checks are `[V]`.

| Project 103 theorem | Hypotheses at S\* | Conclusion check | New non-trivial instance? |
|---|---|---|---|
| Paper 1 `three_le_unitNeighbor_card_of_interior` (n ≥ 2, h < ⊤, interior p) | p5 and p8 are strictly interior | deg(p5) = deg(p8) = **3**, so 3 ≤ 3 holds | **Yes, and sharp.** At n ≤ 7, the interior points have degree 5 or 6. S\* would be the first known minimiser with h < ⊤ attaining the bound 3 exactly. `h_eq_top_of_interior_deg_le_two` is consistent with this. |
| Flagship II.5 `isConnected_unitGraph_of_h_lt_top` | h(9) < ⊤ | Unit graph connected | Yes: the first instance beyond n ≤ 7. |
| Flagship III.2 `card_unitEdges_sharp_sandwich_of_h_lt_top` | n = 9 ≥ 3, h < ⊤ | 2n − 2πD + 1 = 2.857 ≤ **11** < 3n − (π/(2√3))(1 + 2c₉)D + 1 = 22.963, with c₉ = 0.580988 | Yes, but not tight. The Harborth maximum ⌊3n − √(12n−3)⌋ is 16. |
| Flagship III.4 `hullIsoCard_minimiser_le_twenty_two_of_h_lt_top` | h < ⊤ | hullIsoCard(S\*) = \|Sym(S\*)\| = **2** ≤ 22 | Yes, but slack. |
| Flagship III.3 `exists_sub_blocking_prestress_of_isMinimiser` (unconditional on h) | Minimiser; V = S\* (no rattlers, so the peeling sequence is empty); S = unit edges, C = diameter edges | The explicit strictly proper self-stress (s > 0 on struts, c > 0 on cables, Σ(s − c)(p − q) = 0 at every vertex) is a concrete witness of the conclusion's shape for v = 0. | A concrete instance `[E]`. Only optimality is needed, not uniqueness. |
| PSO T1 `finite_singleVertexFreeSpace_of_h_lt_top` | n = 9 ≥ 3, h < ⊤, p ∈ S\* | **F(S\*∖{p}) = {p} for all 9 vertices** (arrangement vertices at 10⁻³⁵ tolerance plus a 1201 × 1101 grid; each p is isolated because its active normals positively span ℝ²) | Yes, non-vacuous. The finiteness also holds directly here, independently of h(9). |
| PSO T2 (`¬JoinedIn`), T3 (open-segment obstruction) | These need two distinct points of F | F is a singleton | **No: vacuous at n = 9.** Contrast n = 3, where F = {p, mirror(p)}. |
| PSO T4 (d < 1 ∨ d > D), T5 (interior p) | p′ ∈ F forces p′ = p | Trivially d = 0 < 1 (T5 at p5, p8) | **No: trivial only.** |
| SPS T1–T2 (collective free space, \|B\| ≥ 2) | E.g. B = S\*∖{p5, p8}, k = 2 | Finite and disconnected. T2 is non-vacuous only via relabeled tuples, e.g. (p5, p8) versus (p8, p5) | A new n, but not a new *kind* of instance; such instances already exist at n ≤ 7. |
| SPS T3 (strict collective clearance) | Needs S with every S–(A∖S) distance in (1, D) | Always fails, because the unit graph is connected | **No: vacuous.** This is consistent with h(9) = 1. |
| SPS T4, T5, T7 (`IsSectorPatchFamily`) | Bounded exhaustive search over all B ⊆ S\* with \|B\| ≥ 2 (finite stabilizers) and k ≤ 3 | **122 families with k = 1**, all degenerate: each state(true) = σ(S\*), which is congruent. **0 families with k = 2 or k = 3.** \|B\| ≤ 1, where stabilizers are infinite, was not searched: `[U]`. | **No non-degenerate instance.** Under h(9) = 1, T7 reduces to 2^k ≤ M. |
| SPS T6 (C₃-chirality ⇒ h ≥ 2) | Needs a C₃-symmetric minimiser | \|Sym(S\*)\| = 2, with no order-3 element, and h(9) = 1 | **No: vacuous.** |

**Refinement of Audit 003 §1.2** (`I7.b`, recorded here rather than editing Audit 003). Degenerate k = 1 `IsSectorPatchFamily` instances exist for **every** minimiser with n ≥ 3, not only at n = 8 `[E]`. Take B = {b₁, b₂} and σ the reflection in the line b₁b₂, chosen so that it is not a symmetry of A; at n = 9 there are 122 such families. Audit 003's conclusion, that there is no non-degenerate k ≥ 2 instance, is unchanged, and n = 9 confirms it for \|B\| ≥ 2.

**Consistency check of Huang's uniqueness claim against Project 103 theorems `[V]`, a necessary-condition check only.**
- S\* has no rattler: every single-vertex free space is a point.
- d_f = 0, with a strictly proper stress.
- The interior degrees are ≥ 3, and the unit graph is connected.

Any of these failing would have contradicted h(9) < ⊤ through a registered Project 103 theorem. None fails.

### 8.4 Baseline-premise updates for `research/oracle.md` and `research/ledger.md`

These are proposed; none was applied (read-only role). **No conflict** exists with any statement lock (S1–S4), split, exposure counter, or any `[V]` ledger row.

| Target | Proposed update | Tag |
|---|---|---|
| New ledger row | D(9) ≤ √z\* = 2.5692369799514058346…, with z\* the unique root of P in I_z. S\* has 11 unit edges, 5 diameter edges, 0 triangles, \|Sym\| = 2, d_f = 0, a strictly proper stress, and interior degree 3 at both interior points. | `[V]` (this audit, as_of above) |
| New ledger row | External claim (Huang 2026): D(9) = √z\* and h(9) = 1. Certificate unretrieved; Python-replayed, not Lean end-to-end. | `[L]` |
| C008 item (2) ("exact D(n) for every n ≥ 9, including n = 9") | Annotate: n = 9 is externally claimed resolved `[L]`; the upper bound is `[V]`. n ≥ 10 remain open. Curved-hex optimality at n = 19 remains open; Huang certifies only the same upper bound as Paper 1. | `[L]` / `[V]` |
| C008 item (1) ("a single n ≥ 9 with h(n) ≥ 2") | Annotate: n = 9 would not be such an n if Thm 1.1 holds (h(9) = 1). | `[L]` |
| C007 (theorem frontier) | No change. Huang's results are external and not part of Project 103's Lean corpus. | — |
| `research/oracle.md` | No change to statement locks or splits. Optionally reference this audit as the external-claims record. | — |
| n = 11 bookkeeping | Huang's 2.867454500369003359… is an external certified refinement `[L]` of the literature value the flagship already cites. Eleven.lean's 1147/400 stays the project's Lean-checked bound `[L]` (registered). | `[L]` |

### 8.5 Methodological relevance (objective description only)

**Huang's method** is an exact, finite-n, global branch-and-bound in a 14-dimensional normalized space, made of:
- outward-rounded integer interval propagation;
- integer Farkas certificates on secant / tangent relaxations;
- ℓ∞ local-rigidity isolation radii derived from a positive-spanning (strictly proper self-stress) condition.

**Scale.** It is demonstrated at n = 9 only, with 27,132 leaves. The paper makes no claim of scaling to larger n; for n = 10–20 it provides upper-bound certificates only.

**Project 103's results** are asymptotic and structural: lattice and defect bounds, circularity, tensegrity duality and multiplicity conditionals. Its rigidity certification (d_f, Stiemke t\*) tests the same algebraic condition that Lemma 3.1 converts into a quantitative uniqueness radius `[E]`.

**The ℚ² barrier** formalizes an observation relevant to Erdős #99, not #103: near-optimal (approximate) constructions can always be made triangle-free, so triangle statements depend on exact attainment.

---

## 9. Sign-off

- **`[V]` (independently recomputed, as_of 2026-12-06T12:01Z):**
  - every checkable claim of Prop. 2.1, including D(9) ≤ √z\*;
  - the proof of Lemma 3.1, and the validity of all five stated radii (rigorously re-certified with my own rational weights);
  - the exact 15,873 initial-region count, and L = ⌊U²/z\*⌋;
  - the eq. (3) relaxation identities;
  - the n = 12, 15 and 19 closed forms, and an independent n = 19 configuration;
  - Thm 1.3 (threshold exactly 179), Prop. 5.1, the shear values, and the ℚ² barrier.
- **`[L]`:**
  - Thm 1.1's global optimality and uniqueness, together with Cor. 1.2 at n = 9;
  - the 27,132-leaf tree, the verifier PASS and the tamper tests;
  - the n = 10–20 certificates.
- **`[U]`:**
  - the Lean archive `lean_ppl083.zip`: its content, and whether it is in the deposit at all;
  - the Zenodo deposit contents (unreachable at as_of);
  - SPS families with \|B\| ≤ 1.
- **Project 103:**
  - no conflict with any registered theorem or `[V]` ledger row;
  - conditional on `[L]` Thm 1.1, n = 9 yields a sharp instance of Paper 1's interior-degree theorem and first post-n ≤ 7 instances of II.5, III.2, III.4 and PSO T1;
  - PSO T2–T5 and SPS T3–T7 gain no non-trivial instance.
- **Not done:**
  - no repository code, data or spec modified;
  - no holdout access;
  - no use of the author's code;
  - no research directions proposed.
