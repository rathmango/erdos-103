# Project 103 — Erdős Problem #103

**Researcher:** Mingyu Jeong ([ORCID: 0009-0004-7781-2004](https://orcid.org/0009-0004-7781-2004))

Independent mathematical research and machine-checked **Lean 4 (`v4.36.0` + Mathlib `v4.36.0`)** formalization around **Erdős Problem #103** (multiplicity $h(n)$ of pairwise incongruent diameter-minimizing unit-separated point sets in $\mathbb{R}^2$), combining **25 verified compared theorems** across **17 `sorry`-free Lean modules (~21,000 lines)** with 90-digit Krawczyk-certified computational benchmarks and companion manuscript [`paper/erdos103_paper.tex`](paper/erdos103_paper.tex).

## Problem Statement

Let $A \subset \mathbb{R}^2$ be a finite set of $n$ points with pairwise Euclidean distance $\ge 1$, and let $D(n) = \operatorname{minDiam}(n)$ be the minimum achievable diameter $\operatorname{diam}(A)$ over all such $n$-point sets.

Let $h(n) \in \mathbb{N}_\infty$ count the number of pairwise **incongruent** (modulo the full planar isometry group $E(2) = O(2) \ltimes \mathbb{R}^2$, including reflections) unit-separated $n$-point sets achieving diameter $D(n)$.

- **Main conjecture (`erdos_103`, open):** $\lim_{n \to \infty} h(n) = \infty$.
- **Weaker open question (`erdos_103.variants.two_le`, open):** $h(n) \ge 2$ for all sufficiently large $n$.

Core definitions (`Plane`, `IsSeparated'`, `separatedSets`, `IsMinimiser`, `Congruent`, `h`, `minDiam`) are preserved verbatim from `v1.0.0` (`PALOMAR-2026-11-30-000030`) and match Google DeepMind's [`FormalConjectures/ErdosProblems/103.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/103.lean) up to the `Plane`/`ℝ²` abbreviation and `Erdos103.IsSeparated'` namespace. All 25 compared theorems are stated self-contained over canonical Mathlib in the single-file specification [`Challenge.lean`](Challenge.lean).

**Status disclaimer:** Erdős Problem #103 itself ($h(n) \to \infty$), its weaker variant $h(n) \ge 2$ for all large $n$, and global optimality at $n = 48, 55, 61, 91$ remain **open**. Every proof under `Erdos103/` and `Solution.lean` is strictly `sorry`-free, contains zero `native_decide`, and depends only on the standard Lean axioms `[propext, Quot.sound, Classical.choice]`.


**Lean 4 releases in this repository.** `Erdos103/` + [`Challenge.lean`](Challenge.lean) (`n ≤ 8` and related results, `PALOMAR-2026-11-30-000030`); [`N11Gate2/`](N11Gate2/) (`n = 11`, `PALOMAR-2026-12-09-000040`); [`N101213Release/`](N101213Release/README.md) (`n = 10, 12, 13`: exact minimum diameters and `h(n) = 1`, integrated release; statements, scope and verification record in [`N101213Release/README.md`](N101213Release/README.md)).

---

## Verified Compared Theorems (`Challenge.lean` / `Solution.lean` / `comparator.json`)

### Pillar 1 — Complete Exact Small-$n$ Classification & Sharp Onset Threshold (`n = 0..8`, 9 unconditional theorems)

Covers all exact values of $D(n)$ and $h(n)$ known to us in published mathematics (Bateman–Erdős 1951 for $n = 5, 6, 7$; Bezdek–Fodor 1999 for $n = 8$) and proves unconditionally that **$n = 8$ is the exact onset of non-uniqueness and infinite multiplicity**:

| Theorem | Module | Scope | Mathematical Statement |
| :--- | :--- | :--- | :--- |
| `Erdos103.minDiam_four` | `Erdos103/SmallN.lean` | **Unconditional** | $D(4) = \sqrt{2}$ (unit square; $h(0)=\dots=h(4)=1$ also proved). |
| `Erdos103.minDiam_five` | `Erdos103/BatemanErdos.lean` | **Unconditional** | $D(5) = \frac{1+\sqrt{5}}{2} = \frac{1}{2\sin(\pi/10)}$ (regular pentagon; Bateman–Erdős 1951). |
| `Erdos103.minDiam_six` | `Erdos103/BatemanErdos.lean` | **Unconditional** | $D(6) = \sqrt{\frac{5+\sqrt{5}}{2}} = 2\sin(2\pi/5)$ (centred regular pentagon; Bateman–Erdős 1951). |
| `Erdos103.minDiam_seven` | `Erdos103/BatemanErdos.lean` | **Unconditional** | $D(7) = 2$ (centred regular hexagon; Bateman–Erdős 1951). |
| `Erdos103.minDiam_eight` | `Erdos103/BezdekFodor8.lean` | **Unconditional** | $D(8) = \frac{1}{2\sin(\pi/14)}$ (unit-side regular heptagon + central point; Bezdek–Fodor 1999). |
| `Erdos103.h_eq_one_of_le_seven` | `Erdos103/BatemanErdos.lean` | **Unconditional** | $\forall n \le 7,\ h(n) = 1$ (unique minimiser up to congruence for every $n \le 7$). |
| `Erdos103.h_eight` | `Erdos103/BezdekFodor8.lean` | **Unconditional** | $h(8) = \infty$ (unconditional continuum of incongruent diameter minimisers at $n = 8$). |
| `Erdos103.least_n_two_le_h` | `Erdos103/BatemanErdos.lean` | **Unconditional** | $\operatorname{IsLeast}\{n \in \mathbb{N} \mid 2 \le h(n)\}\ 8$ (exact onset of non-uniqueness). |
| `Erdos103.least_n_h_eq_top` | `Erdos103/BatemanErdos.lean` | **Unconditional** | $\operatorname{IsLeast}\{n \in \mathbb{N} \mid h(n) = \infty\}\ 8$ (exact onset of infinite multiplicity). |

### Pillar 2 — Original `v1.0.0` Flagships (`PALOMAR-2026-11-30-000030`, 4 theorems — preserved verbatim)

| Theorem | Module | Scope | Mathematical Statement |
| :--- | :--- | :--- | :--- |
| `Erdos103.exists_noncongruent_48_equal_diam_and_two_le_h` | `Erdos103/Twins48.lean` | **Unconditional twins & $D(48) \le D$; conditional $2 \le h(48)$** | Explicit exact algebraic construction of two pairwise incongruent unit-separated 48-point configurations (`config48A` and `config48B`, matching Matt Van Horn's `mm48.gif` to `0.011` RMS) sharing the identical diameter $D$ with $44.97 < D^2 < 44.99$ satisfying $x^6 - 74x^5 + 1453x^4 - 6944x^3 + 13760x^2 - 12288x + 4096 = 0$, proving $D(48) \le D$ unconditionally and $D(48) = D \implies 2 \le h(48)$. *(Local rigidity / `rat = 0` is 90-digit Krawczyk-certified in `experiments/`.)* |
| `Erdos103.eventually_not_isMinimiser_of_covolume_gt` | `Erdos103/Lattice.lean` | **Unconditional & non-vacuous** | Any planar lattice $\Lambda = \mathbb{Z}v_1 + \mathbb{Z}v_2$ with $\operatorname{covol}(\Lambda) > \sqrt{3}/2$ contains no isometric copy of an $n$-point minimiser for all sufficiently large $n$. |
| `Erdos103.eventually_h_eq_top_of_triangularLattice_minimiser` | `Erdos103/Bridge.lean` | **Conditional on lattice antecedent** | For all sufficiently large $n$, any $n$-point minimiser congruent to a subset of $A_2$ forces $h(n) = \infty$ (polygon-free Route $\Omega$). |
| `Erdos103.eventually_h_eq_top_of_lattice_minimiser` | `Erdos103/Lattice.lean` | **Conditional on lattice antecedent** | For *every* unit-separated planar lattice $\Lambda = \mathbb{Z}v_1 + \mathbb{Z}v_2$, for all large $n$, any minimiser congruent to a subset of $\Lambda$ forces $\operatorname{covol}(\Lambda) = \sqrt{3}/2$ ($\Lambda \cong A_2$) and $h(n) = \infty$. *(Contrapositive excludes all lattice minimisers whenever $h(n) < \infty$.)* |

### Pillar 3 — Uniform Covolume Exclusion, Quantitative Lattice Defects & Interior Caging (5 theorems)

| Theorem | Module | Scope | Mathematical Statement |
| :--- | :--- | :--- | :--- |
| `Erdos103.eventually_uniform_not_isMinimiser_of_covolume_ge` | `Erdos103/Lattice.lean` | **Unconditional & non-vacuous** | For every $\eta > 0$, there exists $N(\eta)$ **independent of $(v_1, v_2)$** such that for all $n \ge N(\eta)$, no unit-separated planar lattice with $\operatorname{covol}(\Lambda) \ge \sqrt{3}/2 + \eta$ contains an isometric copy of an $n$-point minimiser. |
| `Erdos103.eventually_lattice_defect_linear_of_covolume_gt` | `Erdos103/DefectBridge.lean` | **Unconditional & non-vacuous** | For every planar lattice $\Lambda$ with $\Delta = \operatorname{covol}(\Lambda) > \sqrt{3}/2$ and $\varepsilon > 0$, eventually every $n$-minimiser places at least $(1 - \frac{\sqrt{3}}{2\Delta} - \varepsilon) n$ points outside every isometric copy of $\Lambda$. |
| `Erdos103.eventually_lattice_defect_gt_pow` | `Erdos103/DefectBridge.lean` | **Conditional on $h(n) < \infty$** | For every unit-separated planar lattice $\Lambda$ and every integer $m \ge 9$, eventually $h(n) < \infty$ forces every $n$-minimiser to place strictly more than $n^{1/m}$ points outside every isometric copy of $\Lambda$. |
| `Erdos103.three_le_unitNeighbor_card_of_interior` | `Erdos103/Caging.lean` | **Unconditional for $n \ge 2$** | Whenever $h(n) < \infty$, every interior point $p \in A \cap \operatorname{int}(\operatorname{conv} A)$ of every $n$-minimiser has at least $3$ unit-distance neighbors in $A$. |
| `Erdos103.h_eq_top_of_interior_deg_le_two` | `Erdos103/Caging.lean` | **Unconditional for $n \ge 2$** | Contrapositively, any $n$-minimiser containing an interior point with $\le 2$ unit neighbors (including collinear degree-2 bridges) forces $h(n) = \infty$. |

### Pillar 4 — Constructive Multiplicity Families & CurvedHex `6k`-gon Refutation (7 theorems)

| Theorem | Module | Scope | Mathematical Statement |
| :--- | :--- | :--- | :--- |
| `Erdos103.h_55_eq_top_of_minDiam_eq` | `Erdos103/DiskRelease.lean` | **Conditional on $D(55) = 2\sqrt{13}$** | If $D(55) = 2\sqrt{13}$, then $h(55) = \infty$ via collinear degree-2 bridge release on the centred $A_2$-disk of radius $\sqrt{13}$ (the general `a2Disk` family is conditional and known false for $a = 1$ and numerically for $a = 3$). |
| `Erdos103.exists_three_noncongruent_61_equal_diam` | `Erdos103/Triplet61.lean` | **Unconditional** | Explicit algebraic construction of **three** pairwise incongruent unit-separated 61-point Lubachevsky–Graham 24-gon configurations all of exact diameter $1/\sin(\pi/24)$, including a `sqSum`-equal non-congruent pair separated by higher unit-graph invariants. |
| `Erdos103.three_le_h_61_of_minDiam_eq` | `Erdos103/Triplet61.lean` | **Conditional on $D(61) = \csc(\pi/24)$** | If $D(61) = 1/\sin(\pi/24)$, then $3 \le h(61)$. |
| `Erdos103.exists_curvedHex_family` | `Erdos103/CurvedHex.lean` | **Unconditional ($\forall k \ge 1$)** | Purely conceptual (zero coordinate tables) construction of $\max(1, (k-1)!/2)$ pairwise incongruent unit-separated configurations at $n = 1 + 3k(k+1)$ sharing the exact diameter $1/\sin(\pi/(6k))$. |
| `Erdos103.curvedHex_h_lower_bound` | `Erdos103/CurvedHex.lean` | **Conditional ($\forall k \ge 1$; vacuous for $k \ge 8$)** | If $D(1+3k(k+1)) = 1/\sin(\pi/(6k))$, then $\max(1, (k-1)!/2) \le h(1+3k(k+1))$. |
| `Erdos103.twelve_le_h_91_of_minDiam_eq` | `Erdos103/CurvedHex.lean` | **Conditional on $D(91) = \csc(\pi/30)$** | Specializing $k = 5$ gives $12 \le h(91)$ conditionally (undefeated across 1,143 independent adversarial trials). |
| `Erdos103.minDiam_curvedHex_lt_of_eight_le` | `Erdos103/CurvedHex.lean` | **Unconditional ($\forall k \ge 8$)** | **Exact refutation of $6k$-gon optimality:** for every $k \ge 8$ ($n \ge 217$), $D(1+3k(k+1)) < 1/\sin(\pi/(6k))$ strictly via rational-centre $A_2$ disk cuts (and numerically refuted at $k = 6, 7$: $n = 127$ certified $D^2 = 130.7855 < 131.646$, $n = 169$ certified $D^2 = 175.8139 < 179.064$). |

### All 17 Verified Modules in `Erdos103/` (strictly `sorry`-free)
- `Defs.lean`, `Minimiser.lean`, `Release.lean`, `Plateau.lean` — Core definitions, compactness existence, `sqSum` congruence invariant, continuous release mechanisms, and the unconditional step-and-saturation dichotomy.
- `SmallN.lean`, `BezdekFodor8.lean`, `BatemanErdos.lean` — Complete unconditional small-$n$ classification ($n = 0 \dots 8$), integral-free $2m$-arc Reinhardt inequality, Stewart opposite-edge bounds, and sharp threshold theorems (`h_eq_one_of_le_seven`, `h_eight`, `least_n_two_le_h`, `least_n_h_eq_top`).
- `Eisenstein.lean`, `BoxBM.lean`, `Bridge.lean`, `Lattice.lean`, `DefectBridge.lean`, `Caging.lean` — Self-contained $\mathbb{Z}[\zeta]$ Euclidean domain, 2D Hadwiger–Ohmann box Brunn–Minkowski, polygon-free Route $\Omega$ lattice bridge, uniform covolume-gap exclusion, quantitative off-lattice defect bounds, and interior degree-3 caging.
- `Twins48.lean`, `DiskRelease.lean`, `Triplet61.lean`, `CurvedHex.lean` — Exact algebraic $n = 48$ rigid twin pair, $n = 55$ collinear bridge release, $n = 61$ non-congruent triplet, general $6k$-gon polytype family ($\forall k \ge 1$), and $k \ge 8$ $6k$-gon refutation.

---

## Proof Architecture, Related Formalizations & Computational Benchmarks

1. **Integral-Free $2m$-Arc Reinhardt & Universal Inner-Hull Architecture (`BezdekFodor8.lean`, `BatemanErdos.lean`):**
   Proves Reinhardt's perimeter inequality $\operatorname{Perim}(P) \le 2m D \sin(\pi/(2m))$ purely algebraically without `MeasureTheory` or integrals by subdividing $[0, 2\pi)$ into $2m$ signed-antipodal arcs and applying finite Jensen convexity. Combined with the universal inner-hull shrinking bound $\operatorname{dist}(p_1, p_2) \le D - 2/D$, Stewart opposite-edge inequalities, exact 4-corner radial gap convexity, and an exact Chebyshev-3 polynomial kill for $n = 7$, this yields unconditional proofs of Bateman–Erdős ($n = 5, 6, 7$) and Bezdek–Fodor ($n = 8$).
2. **Route $\Omega$, Uniform Covolume-Gap Exclusion & Quantitative Lattice Defects (`Bridge.lean`, `Lattice.lean`, `DefectBridge.lean`):**
   Combines 2D box Brunn–Minkowski (`BoxBM.lean`), Eisenstein norm-shell divisor bounds (`Eisenstein.lean`), an angle-free polar support bound, Gauss basis reduction + strip counting for the uniform covolume-gap threshold $N(\eta)$, and Cramer Gram-matrix concyclic $A_2$ bounds for the $> n^{1/m}$ ($m \ge 9$) quantitative defect obstruction.
3. **Related Formalizations:**
   - `PALOMAR-2026-11-30-000030` v1 (`v1.0.0` of this repository): all core definitions and all four v1.0.0 compared theorems are preserved verbatim in `v1.2.0`.
   - [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/103.lean`): upstream conjecture definitions matched up to the `Plane`/`ℝ²` abbreviation and `Erdos103.IsSeparated'` namespace.
   - `PALOMAR-2026-10-16-000010` ([`Naveen18888/Erdos-99-Partial`](https://github.com/Naveen18888/Erdos-99-Partial)): proves partial results on Erdős Problem #99 under $h(n) < \infty$ and independently formalizes the triangular-lattice averaging bound $D(n)^2 \le \frac{2\sqrt{3}}{\pi} n$ (overlapping with our internal lemma `pi_div_four_mul_minDiam_sq_le`).
4. **90-Digit Certified Benchmarks (`experiments/`):**
   - Contiguous 90-digit Krawczyk/LP census over $n = 2 \dots 50$ against Erich Friedman's archive: $22/49$ ($44.9\%$; $14/17 = 82.4\%$ for $n = 34 \dots 50$) admit free rattlers or releasable zero-stress passengers, while $n = 48$ exhibits rattler-free equal-diameter twinning.
   - Higher-$n$ adversarial probes: $n = 53$ certified $D^2 = 51.22424119102396$; $n = 91$ 30-gon family ($12$ exact polytypes in $\mathbb{Z}[\zeta_{30}]$) undefeated across 1,143 independent trials; $n = 127$ ($k = 6$) 36-gon beaten with certified $D^2 = 130.78549736159060$ (9 free points, 118-point rigid core) and $n = 169$ ($k = 7$) 42-gon beaten at $D^2 = 175.8139$, empirically confirming the $k = 5 \to 6$ curved-hexagon phase transition proved unconditionally for all $k \ge 8$.

---

## Verification & Reproducibility

```bash
# Fetch pre-built Mathlib v4.36.0 cache and build all targets
lake exe cache get
lake build

# Verify Challenge (25 theorems) vs Solution across all 6 Comparator --paranoid checks (Linux with bwrap)
lake comparator --config comparator.json --paranoid

# Python computational verification (90-digit Krawczyk & exact n=48 tables)
cd experiments && uv sync && uv run python dissect_n48_twins.py
```

## Provenance, Audit Trail & License

- **Companion Manuscript:** [`paper/erdos103_paper.tex`](paper/erdos103_paper.tex) (with exact TikZ figures [`paper/fig_twinA.tex`](paper/fig_twinA.tex), [`paper/fig_twinB.tex`](paper/fig_twinB.tex), and arXiv bundle [`paper/erdos103_arxiv.tar.gz`](paper/erdos103_arxiv.tar.gz))
- **Research Protocol:** [`AGENTS.md`](AGENTS.md) & [`docs/RESEARCH_PROTOCOL.md`](docs/RESEARCH_PROTOCOL.md)
- **Abduction Debate Logs:** [`docs/debates/`](docs/debates/) (Cycles 1–12)
- **Independent Verification Audits:** [`docs/verifications/`](docs/verifications/) (Cycles 1–12 and Gate 2B `n = 11`)
- **License:** [Apache-2.0](LICENSE)

---

## Unconditional `n = 11` Formalization (`N11Gate2/comparator_n11.json`)

In addition to the `v1.2.0` 25-theorem entry (`comparator.json`), this branch includes an independent Lean 4 (`v4.36.0` + Mathlib) formalization under [`N11Gate2/`](N11Gate2/) (`240` `sorry`-free proof modules + pure-Mathlib [`N11Gate2/N11FullChallenge.lean`](N11Gate2/N11FullChallenge.lean) with 2 intentional statement `sorry`s, metadata [`N11Gate2/formalization.yaml`](N11Gate2/formalization.yaml)) proving two unconditional theorems for Erdős Problem #103 at $n = 11$ (formalizing the exact-diameter and infinite-multiplicity conclusions of Theorems 1.1 and 1.3 of companion manuscript [`paper_n11/main.tex`](paper_n11/main.tex), Zenodo DOI `10.5281/zenodo.24939551`):

- **`N11Gate2.erdos103_minDiam_11`:** $D(11) = \operatorname{Erdos103.minDiam}\ 11 = \sqrt{z}$, where $z \ge 8$ is the unique real root in $[8, \infty)$ of $9z^4 - 90z^3 + 132z^2 - 6z + 19 = 0$, isolated to $[8.2222953116864506, 8.2222953116864507]$ ($D(11) \approx 2.86745450036900336$).
- **`N11Gate2.erdos103_h_11`:** $\operatorname{Erdos103.h}\ 11 = \top$ (in $\mathbb{N}_\infty$: infinitely many pairwise non-congruent unit-separated $11$-point diameter minimisers in $\mathbb{R}^2$, proved via an explicit $\mathbb{Q}(z)[\sqrt{3}]$ $10$-point core plus a certified vertical segment of movable $11$th points separated by strict monotonicity of `sqSum`).

The lower bound executes $2{,}759{,}420$ non-zero $60$-bit branch-and-bound, active-cone, and integer Farkas instructions packed into unbounded `Nat` literals across a prefix tree covering all canonical Grid B root regions by pure kernel reduction (`0` `native_decide`, standard axioms `[propext, Quot.sound, Classical.choice]` only), verified locally via `lake comparator --config N11Gate2/comparator_n11.json --paranoid`. Global structural uniqueness of the $10$-point core (Theorem 1.2 of `paper_n11/main.tex`), trivial core symmetry and continuum cardinality in Theorem 1.3, and the $n = 11$ case of Erdős Problem #99 (Corollary 1.4) are not included in this Lean entry.
