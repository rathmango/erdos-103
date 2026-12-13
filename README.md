# Project 103 — Erdős Problem #103

**Researcher:** Mingyu Jeong (Independent Researcher, South Korea · [ORCID: 0009-0004-7781-2004](https://orcid.org/0009-0004-7781-2004))

> **Latest Flagship Release (`flagship-v1.0.0`, Cycles 13–27):** *Macroscopic Circularity, Bulk Hexagonal Crystallinity, Tensegrity Rigidity, and Symmetry Obstructions for Erdős Problem #103* (42 pp., 16 curated Lean 4 theorems across 39 post-Paper-1 modules, zero `sorry`).
> - **Preprint (Hexagon):** https://hexagonmath.org/2612.00324
> - **Archival Snapshot (Zenodo):** https://doi.org/10.5281/zenodo.24785509
> - **Code & Release Assets:** [`flagship-v1.0.0`](https://github.com/rathmango/erdos-103/tree/flagship-v1.0.0) · [GitHub Release](https://github.com/rathmango/erdos-103/releases/tag/flagship-v1.0.0)
> - **Palomar Registry (Flagship, Official `high` trust):** [`PALOMAR-2026-12-04-000005`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-04-000005&version=1) *(Companion Paper 1 below: [`PALOMAR-2026-11-30-000030`](https://palomar-registry.org/entry?id=PALOMAR-2026-11-30-000030&version=2))*

> **Exact Results for $n = 10, 11, 12, 13$ (December 2026):** exact minimum diameters $D(n)$ and congruence multiplicities $h(n)$, each with a companion manuscript and a Lean 4 formalization registered in Palomar.
> - **$n = 10, 12, 13$** ($h(n) = 1$; $D(12) = \sqrt{5 + 2\sqrt{3}}$, and $D(10)^2$, $D(13)^2$ are roots of explicit integer polynomials of degree 22 and 18): manuscript [`10.5281/zenodo.25035738`](https://doi.org/10.5281/zenodo.25035738) (Hexagon [`2612.01031`](https://hexagonmath.org/2612.01031); release [`n10-12-13-v1.0.0`](https://github.com/rathmango/erdos-103/releases/tag/n10-12-13-v1.0.0)) · Lean 4 formalization [`PALOMAR-2026-12-13-000036`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-13-000036&version=1) (release [`n10-12-13-lean4-v1.0.0`](https://github.com/rathmango/erdos-103/releases/tag/n10-12-13-lean4-v1.0.0), Zenodo [`10.5281/zenodo.25155444`](https://doi.org/10.5281/zenodo.25155444); sources in [`N101213Release/`](https://github.com/rathmango/erdos-103/tree/06403d798e9a9b3173b6d3bebe5855d03435ef92/N101213Release))
> - **$n = 11$** ($h(11) = \infty$; $D(11)^2$ is a root of $9z^4 - 90z^3 + 132z^2 - 6z + 19$): manuscript [`10.5281/zenodo.24939551`](https://doi.org/10.5281/zenodo.24939551) (release [`n11-v1.0.0`](https://github.com/rathmango/erdos-103/releases/tag/n11-v1.0.0)) · Lean 4 formalization [`PALOMAR-2026-12-09-000040`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-09-000040&version=1) (release [`n11-lean4-v1.0.0`](https://github.com/rathmango/erdos-103/releases/tag/n11-lean4-v1.0.0), Zenodo [`10.5281/zenodo.25014683`](https://doi.org/10.5281/zenodo.25014683); sources in [`N11Gate2/`](https://github.com/rathmango/erdos-103/tree/3c3a4b94cd99eba5737a862827f6433df85dcbf2/N11Gate2))
> - Like the Flagship, these formalizations live on their own tags and pinned commits. The rest of this README describes the `main` branch (`PALOMAR-2026-11-30-000030`).

Independent mathematical research and machine-checked **Lean 4 (`v4.36.0` + Mathlib `v4.36.0`)** formalization around **Erdős Problem #103** (multiplicity $h(n)$ of pairwise incongruent diameter-minimizing unit-separated point sets in $\mathbb{R}^2$), combining **25 verified compared theorems** across **17 `sorry`-free Lean modules (~21,000 lines)** with 90-digit Krawczyk-certified computational benchmarks and companion manuscript [`paper/erdos103_paper.tex`](paper/erdos103_paper.tex).

## Problem Statement

Let $A \subset \mathbb{R}^2$ be a finite set of $n$ points with pairwise Euclidean distance $\ge 1$, and let $D(n) = \mathrm{minDiam}(n)$ be the minimum achievable diameter $\mathrm{diam}(A)$ over all such $n$-point sets.

Let $h(n) \in \mathbb{N}_\infty$ count the number of pairwise **incongruent** (modulo the full planar isometry group $E(2) = O(2) \ltimes \mathbb{R}^2$, including reflections) unit-separated $n$-point sets achieving diameter $D(n)$.

- **Main conjecture (`erdos_103`, open):** $\lim_{n \to \infty} h(n) = \infty$.
- **Weaker open question (`erdos_103.variants.two_le`, open):** $h(n) \ge 2$ for all sufficiently large $n$.

All `v1.0.0` (`PALOMAR-2026-11-30-000030`) problem and planar-lattice definitions (`Plane`, `IsSeparated'`, `separatedSets`, `IsMinimiser`, `Congruent`, `h`, `diamImage`, `minDiam`, and lattice auxiliaries) are preserved verbatim from `v1.0.0`. Among these, `separatedSets`, `IsMinimiser`, `Congruent`, and `h` match Google DeepMind's [`FormalConjectures/ErdosProblems/103.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/103.lean) (with `IsSeparated'` matching `FormalConjecturesForMathlib`'s `Metric.IsSeparated'`) up to the `Plane`/`ℝ²` abbreviation and `Erdos103.IsSeparated'` namespace, whereas `diamImage`, `minDiam`, the planar-lattice definitions, `unitNeighbors`, and `sqSum` are project-defined auxiliaries. All 25 compared theorems are stated self-contained over canonical Mathlib in the single-file specification [`Challenge.lean`](Challenge.lean).

**Status disclaimer:** Erdős Problem #103 itself ($h(n) \to \infty$), its weaker variant $h(n) \ge 2$ for all large $n$, and global optimality at $n = 48, 55, 61, 91$ remain **open**. Every proof under `Erdos103/` and `Solution.lean` is strictly `sorry`-free, contains zero `native_decide`, and depends only on the standard Lean axioms `[propext, Quot.sound, Classical.choice]`.

---

## Verified Compared Theorems (`Challenge.lean` / `Solution.lean` / `comparator.json`)

### Pillar 1 — Exact Small-n Diameters ($n \le 8$), Uniqueness ($n \le 7$) & Sharp Onset at $n = 8$ (9 unconditional theorems)

Covers all exact values of $D(n)$ for $n \le 8$ (classical $n \le 4$; Bateman–Erdős 1951 for $n = 5, 6, 7$, including explicit $n = 7$ uniqueness; Bezdek–Fodor 1999 for $D(8)$), uniqueness $h(n) = 1$ for every $n \le 7$, and infinite multiplicity $h(8) = \infty$, proving unconditionally that **$n = 8$ is the exact onset of non-uniqueness and infinite multiplicity**:

| Theorem | Module | Scope | Mathematical Statement |
| :--- | :--- | :--- | :--- |
| `Erdos103.minDiam_four` | `Erdos103/SmallN.lean` | **Unconditional** | $D(4) = \sqrt{2}$ (unit square; $h(0)=\dots=h(4)=1$ also proved). |
| `Erdos103.minDiam_five` | `Erdos103/BatemanErdos.lean` | **Unconditional** | $D(5) = \frac{1+\sqrt{5}}{2} = \frac{1}{2\sin(\pi/10)}$ (regular pentagon; Bateman–Erdős 1951). |
| `Erdos103.minDiam_six` | `Erdos103/BatemanErdos.lean` | **Unconditional** | $D(6) = \sqrt{\frac{5+\sqrt{5}}{2}} = 2\sin(2\pi/5)$ (centred regular pentagon; Bateman–Erdős 1951). |
| `Erdos103.minDiam_seven` | `Erdos103/BatemanErdos.lean` | **Unconditional** | $D(7) = 2$ (centred regular hexagon; Bateman–Erdős 1951). |
| `Erdos103.minDiam_eight` | `Erdos103/BezdekFodor8.lean` | **Unconditional** | $D(8) = \frac{1}{2\sin(\pi/14)}$ (unit-side regular heptagon + central point; Bezdek–Fodor 1999). |
| `Erdos103.h_eq_one_of_le_seven` | `Erdos103/BatemanErdos.lean` | **Unconditional** | $\forall n \le 7,\ h(n) = 1$ (unique minimiser up to congruence for every $n \le 7$). |
| `Erdos103.h_eight` | `Erdos103/BezdekFodor8.lean` | **Unconditional** | $h(8) = \infty$ (infinitely many pairwise incongruent diameter minimisers at $n = 8$). |
| `Erdos103.least_n_two_le_h` | `Erdos103/BatemanErdos.lean` | **Unconditional** | $\mathrm{IsLeast}\{n \in \mathbb{N} \mid 2 \le h(n)\}\ 8$ (exact onset of non-uniqueness). |
| `Erdos103.least_n_h_eq_top` | `Erdos103/BatemanErdos.lean` | **Unconditional** | $\mathrm{IsLeast}\{n \in \mathbb{N} \mid h(n) = \infty\}\ 8$ (exact onset of infinite multiplicity). |

### Pillar 2 — Original `v1.0.0` Flagships (`PALOMAR-2026-11-30-000030`, 4 theorems — preserved verbatim)

| Theorem | Module | Scope | Mathematical Statement |
| :--- | :--- | :--- | :--- |
| `Erdos103.exists_noncongruent_48_equal_diam_and_two_le_h` | `Erdos103/Twins48.lean` | **Unconditional twins & $D(48) \le D$; conditional $2 \le h(48)$** | Explicit exact algebraic construction proving existence, unit separation, equal diameter $D$, and non-congruence of two 48-point configurations (`config48A` and `config48B`, where `config48B` matches Matt Van Horn's `mm48.gif` to `0.011` RMS outside Lean) with $44.97 < D^2 < 44.99$ and $P(D^2) = 0$ for $P(x) = x^6 - 74x^5 + 1453x^4 - 6944x^3 + 13760x^2 - 12288x + 4096$, proving $D(48) \le D$ unconditionally and $D(48) = D \implies 2 \le h(48)$. *(Local rigidity / `rat = 0` is an external numerical result certified via 90-digit Krawczyk enclosures in `experiments/`, not part of the Lean statement.)* |
| `Erdos103.eventually_not_isMinimiser_of_covolume_gt` | `Erdos103/Lattice.lean` | **Unconditional & non-vacuous** | Any planar lattice $\Lambda = \mathbb{Z}v_1 + \mathbb{Z}v_2$ with $\mathrm{covol}(\Lambda) > \sqrt{3}/2$ contains no isometric copy of an $n$-point minimiser for all sufficiently large $n$. |
| `Erdos103.eventually_h_eq_top_of_triangularLattice_minimiser` | `Erdos103/Bridge.lean` | **Conditional on lattice antecedent** | For all sufficiently large $n$, any $n$-point minimiser congruent to a subset of $A_2$ forces $h(n) = \infty$ (polygon-free Route $\Omega$). |
| `Erdos103.eventually_h_eq_top_of_lattice_minimiser` | `Erdos103/Lattice.lean` | **Conditional on lattice antecedent** | For each fixed unit-separated planar lattice $\Lambda = \mathbb{Z}v_1 + \mathbb{Z}v_2$, for all sufficiently large $n$, any minimiser congruent to a subset of $\Lambda$ forces $\mathrm{covol}(\Lambda) = \sqrt{3}/2$ ($\Lambda \cong A_2$) and $h(n) = \infty$. *(Contrapositively, for each fixed unit-separated planar lattice $\Lambda$ and all sufficiently large $n$ depending on $\Lambda$, $h(n) < \infty$ excludes $\Lambda$-minimisers.)* |

### Pillar 3 — Uniform Covolume Exclusion, Quantitative Lattice Defects & Interior Caging (5 theorems)

| Theorem | Module | Scope | Mathematical Statement |
| :--- | :--- | :--- | :--- |
| `Erdos103.eventually_uniform_not_isMinimiser_of_covolume_ge` | `Erdos103/Lattice.lean` | **Unconditional & non-vacuous** | For every $\eta > 0$, there exists $N(\eta)$ **independent of $(v_1, v_2)$** such that for all $n \ge N(\eta)$, no unit-separated planar lattice with $\mathrm{covol}(\Lambda) \ge \sqrt{3}/2 + \eta$ contains an isometric copy of an $n$-point minimiser. |
| `Erdos103.eventually_lattice_defect_linear_of_covolume_gt` | `Erdos103/DefectBridge.lean` | **Unconditional & non-vacuous** | For every planar lattice $\Lambda$ with $\Delta = \mathrm{covol}(\Lambda) > \sqrt{3}/2$ and $\varepsilon > 0$, eventually every $n$-minimiser places at least $(1 - \frac{\sqrt{3}}{2\Delta} - \varepsilon) n$ points outside every isometric copy of $\Lambda$. |
| `Erdos103.eventually_lattice_defect_gt_pow` | `Erdos103/DefectBridge.lean` | **Conditional on $h(n) < \infty$** | For every unit-separated planar lattice $\Lambda$ and every integer $m \ge 9$, eventually $h(n) < \infty$ forces every $n$-minimiser to place strictly more than $n^{1/m}$ points outside every isometric copy of $\Lambda$. |
| `Erdos103.three_le_unitNeighbor_card_of_interior` | `Erdos103/Caging.lean` | **Conditional on $h(n) < \infty$ ($\forall n \ge 2$)** | Whenever $h(n) < \infty$, every interior point $p \in A \cap \mathrm{int}(\mathrm{conv} A)$ of every $n$-minimiser has at least $3$ unit-distance neighbors in $A$. |
| `Erdos103.h_eq_top_of_interior_deg_le_two` | `Erdos103/Caging.lean` | **Unconditional ($\forall n \ge 2$, contrapositive)** | Contrapositively, any $n$-minimiser containing an interior point with $\le 2$ unit neighbors (including collinear degree-2 bridges) forces $h(n) = \infty$ (infinitely many pairwise incongruent minimisers). |

### Pillar 4 — Constructive Multiplicity Families & CurvedHex `6k`-gon Refutation (7 theorems)

| Theorem | Module | Scope | Mathematical Statement |
| :--- | :--- | :--- | :--- |
| `Erdos103.h_55_eq_top_of_minDiam_eq` | `Erdos103/DiskRelease.lean` | **Conditional on $D(55) = 2\sqrt{13}$** | If $D(55) = 2\sqrt{13}$, then $h(55) = \infty$ (infinitely many pairwise incongruent diameter minimisers, proved via closed half-plane escape at the sub-diametral boundary point `a2Vec (2, 2)` — lying on the supporting hull edge joining `a2Vec (1, 3)` and `a2Vec (3, 1)` — of the centred $A_2$-disk of radius $\sqrt{13}$; the general `a2Disk` family is conditional and known false for $a = 1$ and numerically for $a = 3$). |
| `Erdos103.exists_three_noncongruent_61_equal_diam` | `Erdos103/Triplet61.lean` | **Unconditional** | Explicit algebraic construction of **three** pairwise incongruent unit-separated 61-point configurations (adapted from the Lubachevsky–Graham 24-gon family) all of exact diameter $1/\sin(\pi/24)$, including a `sqSum`-equal non-congruent pair separated by exact squared-distance pair counts (`pairCountSq` at $d^2 = 3 + \sqrt{3}$). |
| `Erdos103.three_le_h_61_of_minDiam_eq` | `Erdos103/Triplet61.lean` | **Conditional on $D(61) = \csc(\pi/24)$** | If $D(61) = 1/\sin(\pi/24)$, then $3 \le h(61)$. |
| `Erdos103.exists_curvedHex_family` | `Erdos103/CurvedHex.lean` | **Unconditional ($\forall k \ge 1$)** | Purely conceptual (zero coordinate tables) construction of $\max(1, (k-1)!/2)$ pairwise incongruent unit-separated configurations at $n = 1 + 3k(k+1)$ sharing the exact diameter $1/\sin(\pi/(6k))$, adapting Lubachevsky–Graham (1997) from equal-disk circle packings to Euclidean diameter minimization. |
| `Erdos103.curvedHex_h_lower_bound` | `Erdos103/CurvedHex.lean` | **Conditional ($\forall k \ge 1$; vacuous for $k \ge 8$)** | If $D(1+3k(k+1)) = 1/\sin(\pi/(6k))$, then $\max(1, (k-1)!/2) \le h(1+3k(k+1))$. |
| `Erdos103.twelve_le_h_91_of_minDiam_eq` | `Erdos103/CurvedHex.lean` | **Conditional on $D(91) = \csc(\pi/30)$** | Specializing $k = 5$ gives $12 \le h(91)$ conditionally on $D(91) = 1/\sin(\pi/30)$ (this equality hypothesis remains open; 1,143 completed trials in the independent Cycle 9 audit reported in `docs/verifications/cycle09_opus_audit.md` — with external run artifacts, distinct from the 32-seed sweep in `experiments/results/cycle09_n91_adversarial.json` — found no smaller diameter). |
| `Erdos103.minDiam_curvedHex_lt_of_eight_le` | `Erdos103/CurvedHex.lean` | **Unconditional ($\forall k \ge 8$)** | **Exact refutation of $6k$-gon diameter optimality for $k \ge 8$:** for every $k \ge 8$ ($n \ge 217$), $D(1+3k(k+1)) < 1/\sin(\pi/(6k))$ strictly — proved via explicit rational-centre $A_2$ disk cuts for $k = 8, 9$ ($n = 217, 271$) and via the lattice-averaging upper bound $\frac{\pi}{4} D(n)^2 \le \frac{\sqrt{3}}{2} n$ (`Erdos103.pi_div_four_mul_minDiam_sq_le` in `Bridge.lean`) with elementary trigonometric inequalities for $k \ge 10$ ($n \ge 331$). *(External numerical witnesses reported in `docs/verifications/` also beat the $6k$-gon diameter at $k = 6, n = 127$ with witness $\mathrm{diam}^2 \approx 130.7855 < \csc^2(\pi/36) \approx 131.6461$ via 90-digit Krawczyk/pocket audit, and at $k = 7, n = 169$ with witness $\mathrm{diam}^2 \approx 175.8139 < \csc^2(\pi/42) \approx 179.0643$ via 50-digit pairwise audit.)* |

### All 17 Verified Modules in `Erdos103/` (strictly `sorry`-free)
- `Defs.lean`, `Minimiser.lean`, `Release.lean`, `Plateau.lean` — Core definitions, compactness existence, `sqSum` congruence invariant, continuous release mechanisms, and the unconditional step-and-saturation dichotomy.
- `SmallN.lean`, `BezdekFodor8.lean`, `BatemanErdos.lean` — Unconditional exact small-n diameters ($n = 0 \dots 8$), uniqueness ($n \le 7$), integral-free $2m$-arc Reinhardt inequality, Stewart opposite-edge bounds, and sharp threshold theorems (`h_eq_one_of_le_seven`, `h_eight`, `least_n_two_le_h`, `least_n_h_eq_top`).
- `Eisenstein.lean`, `BoxBM.lean`, `Bridge.lean`, `Lattice.lean`, `DefectBridge.lean`, `Caging.lean` — Self-contained $\mathbb{Z}[\zeta]$ Euclidean domain, 2D Hadwiger–Ohmann box Brunn–Minkowski, polygon-free Route $\Omega$ lattice bridge, uniform covolume-gap exclusion, quantitative off-lattice defect bounds, and interior degree-3 caging.
- `Twins48.lean`, `DiskRelease.lean`, `Triplet61.lean`, `CurvedHex.lean` — Exact algebraic $n = 48$ non-congruent equal-diameter twin pair (external numerical rigidity certified in `experiments/`), $n = 55$ closed half-plane disk release, $n = 61$ non-congruent triplet, general $6k$-gon polytype family ($\forall k \ge 1$), and $k \ge 8$ $6k$-gon refutation.

---

## Proof Architecture, Related Formalizations & Computational Benchmarks

1. **Integral-Free $2m$-Arc Reinhardt & Universal Inner-Hull Architecture (`BezdekFodor8.lean`, `BatemanErdos.lean`):**
   Proves Reinhardt's perimeter inequality $\mathrm{Perim}(P) \le 2m D \sin(\pi/(2m))$ purely algebraically without `MeasureTheory` or integrals by subdividing $[0, 2\pi)$ into $2m$ signed-antipodal arcs and applying finite Jensen convexity. Combined with the inner-hull shrinking lemma `Erdos103.BezdekFodor8.dist_le_diam_sub_two_div` ($\mathrm{dist}(p_1, p_2) \le D - 2/D$ whenever $p_1, p_2 \in \mathrm{conv}(E)$ lie at distance $\ge 1$ from every $v \in E$, all pairwise distances in $E$ and $\mathrm{dist}(p_1, p_2)$ are $\le D$, and $\sqrt{2} \le D < 9/4$), Stewart opposite-edge/two-point-on-edge bounds (for $n = 7, 8$), exact 4-corner radial gap convexity and 5-step band exclusion (for $n = 6$), and an exact Chebyshev-3 polynomial obstruction (the private lemma `cheb3_lt_ca` in `BatemanErdos.lean`, for $n = 7$), this yields unconditional proofs of Bateman–Erdős ($n = 5, 6, 7$) and Bezdek–Fodor ($n = 8$).
2. **Route $\Omega$, Uniform Covolume-Gap Exclusion & Quantitative Lattice Defects (`Bridge.lean`, `Lattice.lean`, `DefectBridge.lean`):**
   Combines 2D box Brunn–Minkowski (`BoxBM.lean`), Eisenstein norm-shell divisor bounds (`Eisenstein.lean`), an angle-free polar support bound, Gauss basis reduction + strip counting for the uniform covolume-gap threshold $N(\eta)$, and Cramer Gram-matrix concyclic $A_2$ bounds for the $> n^{1/m}$ ($m \ge 9$) quantitative defect obstruction.
3. **Related Formalizations:**
   - `PALOMAR-2026-11-30-000030` v1 (`v1.0.0` of this repository): all `v1.0.0` problem and planar-lattice definitions and all four `v1.0.0` compared theorems are preserved verbatim in `v1.2.0`.
   - [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/103.lean`): upstream definitions of `separatedSets`, `IsMinimiser`, `Congruent`, and `h` (plus `FormalConjecturesForMathlib`'s `Metric.IsSeparated'`) matched up to the `Plane`/`ℝ²` abbreviation and `Erdos103.IsSeparated'` namespace.
   - `PALOMAR-2026-10-16-000010` ([`Naveen18888/Erdos-99-Partial`](https://github.com/Naveen18888/Erdos-99-Partial)): proves partial results on Erdős Problem #99 under $h(n) < \infty$ and independently formalizes the triangular-lattice averaging bound $D(n)^2 \le \frac{2\sqrt{3}}{\pi} n$ (overlapping with our internal lemma `Erdos103.pi_div_four_mul_minDiam_sq_le` in `Bridge.lean`).
4. **90-Digit Certified Benchmarks (`experiments/`):**
   - Contiguous 90-digit Krawczyk/LP census over $n = 2 \dots 50$ against Erich Friedman's archive: $22/49$ ($44.9\%$; $14/17 = 82.4\%$ for $n = 34 \dots 50$) admit free rattlers or releasable zero-stress passengers, while $n = 48$ exhibits externally Krawczyk-certified rattler-free local rigidity alongside its Lean-verified equal-diameter twinning.
   - Higher-n numerical probes (external to Lean; reported in `docs/verifications/`, alongside probe scripts and the 32-seed sweep `experiments/results/cycle09_n91_adversarial.json`): at $n = 53$, a 90-digit Krawczyk-audited witness reported in `docs/verifications/cycle09_opus_audit.md` achieves $\mathrm{diam}^2 = 51.22424119102396$; at $n = 91$ ($k = 5$), the 30-gon diameter $\csc(\pi/30)$ was not beaten across 1,143 completed trials in the independent Cycle 9 audit (`docs/verifications/cycle09_opus_audit.md`, external run artifacts), leaving global optimality $D(91) = \csc(\pi/30)$ open; at $n = 127$ ($k = 6$), a 90-digit Krawczyk/pocket-audited witness reported in `docs/verifications/cycle10_opus_audit.md` achieves $\mathrm{diam}^2 = 130.78549736159060 < \csc^2(\pi/36) \approx 131.6461$ (9 free points, 118-point stressed core); and at $n = 169$ ($k = 7$), a 50-digit pairwise-audited witness reported in `docs/verifications/cycle11_opus_audit.md` achieves $\mathrm{diam}^2 = 175.81389 < \csc^2(\pi/42) \approx 179.06427$ (whereas the formal Lean refutation `minDiam_curvedHex_lt_of_eight_le` holds strictly for $k \ge 8$).

---

## Verification & Reproducibility

```bash
# Fetch pre-built Mathlib v4.36.0 cache and build all targets
lake exe cache get
lake build

# Verify Challenge (25 theorems) vs Solution across all 6 kernels (Linux with bwrap)
lake comparator --config comparator.json --paranoid

# Python computational verification (90-digit Krawczyk & exact n=48 tables)
cd experiments && uv sync && uv run python dissect_n48_twins.py
```

## Provenance, Audit Trail & License

- **Companion Manuscript:** [`paper/erdos103_paper.tex`](paper/erdos103_paper.tex) (with exact TikZ figures [`paper/fig_twinA.tex`](paper/fig_twinA.tex), [`paper/fig_twinB.tex`](paper/fig_twinB.tex), and arXiv bundle [`paper/erdos103_arxiv.tar.gz`](paper/erdos103_arxiv.tar.gz))
- **Research Protocol:** [`AGENTS.md`](AGENTS.md) & [`docs/RESEARCH_PROTOCOL.md`](docs/RESEARCH_PROTOCOL.md)
- **Abduction Debate Logs:** [`docs/debates/`](docs/debates/) (Cycles 1–12)
- **Independent Verification Audits:** [`docs/verifications/`](docs/verifications/) (Cycles 1–12)
- **License:** [Apache-2.0](LICENSE)
