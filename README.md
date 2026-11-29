# Project 103 — Erdős Problem #103

**Researcher:** Mingyu Jeong ([ORCID: 0009-0004-7781-2004](https://orcid.org/0009-0004-7781-2004))

Independent mathematical research and machine-checked **Lean 4 (`v4.36.0` + Mathlib `v4.36.0`)** formalization around **Erdős Problem #103** (multiplicity of pairwise incongruent diameter-minimizing unit-separated point sets in $\mathbb{R}^2$), combining exact algebraic/geometric proofs with a 90-digit Krawczyk-certified benchmark census over $n = 2 \dots 50$ and companion manuscript [`paper/erdos103_paper.tex`](paper/erdos103_paper.tex).

## Problem Statement

Let $A \subset \mathbb{R}^2$ be a finite set of $n$ points with pairwise Euclidean distance $\ge 1$, and let $D(n) = \operatorname{minDiam}(n)$ be the minimum achievable diameter $\operatorname{diam}(A)$ over all such $n$-point sets.

Let $h(n) \in \mathbb{N}_\infty$ count the number of pairwise **incongruent** (modulo the full planar isometry group $E(2) = O(2) \ltimes \mathbb{R}^2$, including reflections) unit-separated $n$-point sets achieving diameter $D(n)$.

- **Main conjecture (`erdos_103`, open):** $\lim_{n \to \infty} h(n) = \infty$.
- **Weaker open question (`erdos_103.variants.two_le`, open):** $h(n) \ge 2$ for all sufficiently large $n$.

Core definitions (`Plane`, `IsSeparated'`, `separatedSets`, `IsMinimiser`, `Congruent`, `h`) match Google DeepMind's [`FormalConjectures/ErdosProblems/103.lean`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/103.lean) up to the `Plane`/`ℝ²` abbreviation and `Erdos103.IsSeparated'` namespace, and are restated self-contained over canonical Mathlib in [`Challenge.lean`](Challenge.lean).

**Status disclaimer:** Erdős Problem #103 itself ($h(n) \to \infty$) and global optimality of $D_{48}$ at $n = 48$ remain **open**. All proofs in `Erdos103/` and `Solution.lean` are strictly `sorry`-free and depend only on the standard Lean axioms `[propext, Quot.sound, Classical.choice]`.

---

## Verified Compared Theorems (`Challenge.lean` / `Solution.lean` / `comparator.json`)

| Theorem | Module | Status / Scope | Mathematical Statement |
| :--- | :--- | :--- | :--- |
| `Erdos103.exists_noncongruent_48_equal_diam_and_two_le_h` | `Erdos103/Twins48.lean` | **Unconditional twin existence & $D(48)$ upper bound; conditional $2 \le h(48)$** | Explicit exact algebraic construction of two pairwise incongruent unit-separated 48-point configurations (`config48A` and `config48B`, where `config48B` matches Matt Van Horn's `mm48.gif` to image precision) sharing the exact same diameter $D$ with $44.97 < D^2 < 44.99$ satisfying the irreducible sextic $x^6 - 74x^5 + 1453x^4 - 6944x^3 + 13760x^2 - 12288x + 4096 = 0$, proving $D(48) \le D$ unconditionally and $D(48) = D \implies 2 \le h(48)$. *(Local rigidity / `rat = 0` is numerically certified in `experiments/`, not formalized in Lean.)* |
| `Erdos103.eventually_not_isMinimiser_of_covolume_gt` | `Erdos103/Lattice.lean` | **Unconditional & non-vacuous** | Any planar lattice $\Lambda = \mathbb{Z}v_1 + \mathbb{Z}v_2$ with $\operatorname{covol}(\Lambda) > \sqrt{3}/2$ contains no isometric copy of an $n$-point diameter minimiser for all sufficiently large $n$. |
| `Erdos103.eventually_h_eq_top_of_triangularLattice_minimiser` | `Erdos103/Bridge.lean` | **Conditional on lattice antecedent** | **Triangular-Lattice Minimiser Bridge Theorem** (motivated by Erdős's `[Er94b]` discussion of minimisers and the triangular lattice, proved via polygon-free Route $\Omega$): for all sufficiently large $n$, if an $n$-point minimiser is congruent to a subset of $A_2$, then $h(n) = \infty$. |
| `Erdos103.eventually_h_eq_top_of_lattice_minimiser` | `Erdos103/Lattice.lean` | **Conditional on lattice antecedent** | **General Unit-Separated Planar Lattice Dichotomy:** for *every* unit-separated planar lattice $\Lambda = \mathbb{Z}v_1 + \mathbb{Z}v_2$ (full rank proved via Dirichlet pigeonhole), for all sufficiently large $n$, any $n$-point minimiser congruent to a subset of $\Lambda$ forces $\operatorname{covol}(\Lambda) = \sqrt{3}/2$ ($\Lambda \cong A_2$) and $h(n) = \infty$. *(Antecedent is not known to hold for arbitrarily large $n$; contrapositive rules out all lattice minimisers whenever $h(n) < \infty$.)* |

### Supporting Verified Modules in `Erdos103/` (all `sorry`-free)
- `Erdos103/Defs.lean` & `Erdos103/Minimiser.lean` — Core definitions, compactness existence of minimisers, `minDiam`, monotonicity, and elementary square-grid upper bound $D(n) \le \sqrt{2n}$.
- `Erdos103/Release.lean` — `sqSum` congruence invariant, continuous release mechanisms, frontier diametral-partner theorem, and unconditional degree-$\le 1$ plateau theorem.
- `Erdos103/Plateau.lean` — Unconditional step-and-saturation dichotomy (`step_saturation_or_multiplicity`, `eventually_strict_step_and_saturated_of_bounded_h`; note the plateau multiplicity bound becomes nontrivial for $n \ge 2640$, and no plateau $D(n) = D(n+1)$ is known for $n \ge 4$).
- `Erdos103/SmallN.lean` — Exact small-$n$ baselines ($h(0) = h(1) = h(2) = h(3) = h(4) = 1$, $D(4) = \sqrt{2}$) and the $n = 8$ regular heptagon + free central rattler continuum witness (`minDiam_eight_le`, `h_eight_eq_top_of_minDiam_eq`, which combines with Bezdek–Fodor 1999 to give $h(8) = \infty$).
- `Erdos103/Eisenstein.lean` — Self-contained `EuclideanDomain` formalization of $\mathbb{Z}[\zeta]$, uniform representation bound $r_{A_2}(M) \le 6\tau(M)$, and elementary divisor bound $r_{A_2}(M)^9 \le C \cdot M$.
- `Erdos103/BoxBM.lean` — Self-contained 2D Hadwiger–Ohmann open-box Brunn–Minkowski inequality and central symmetral volume bound $\operatorname{vol}(\tfrac{1}{2}(U - U)) \ge |S|$.

---

## Proof Architecture, Related Formalizations & Computational Census

1. **Exact Algebraic Certificate for the $n = 48$ Non-Congruent Twins (`Twins48.lean`):**
   Both `config48A` (ours, `sqSum ≈ 32726.64`, triangle components `[3,3,3,30]`) and `config48B` (matching Matt Van Horn's November 2026 published figure `mm48.gif` to `0.011` units RMS, `sqSum ≈ 32700.04`, triangle component `[36]`) are $C_3$-symmetric realizations over the exact 6-basis $(1, \sqrt{3}, c, s, \sqrt{3}c, \sqrt{3}s)/6$ with $(16c^3 - 11c - 3) + (4c^2 - 2c - 2)\sqrt{3} = 0$. All 93 unit struts and all 12 cables hold as exact polynomial identities; all 1,023 inactive pairs and the strict `sqSum` separation (`sqSum B < sqSum A`) are certified via sound integer-interval arithmetic in Lean's kernel (`decide`, zero `native_decide` / `Lean.ofReduceBool`). Numerically (outside Lean), Krawczyk/LP certification confirms both configurations are strict isolated rigid local minimisers (`rat = 0`, rank `93/93`, 19 unit triangles, 27 unit rhombi).
2. **Route $\Omega$ (Polygon-Free Lattice Bridge, `Bridge.lean` & `Lattice.lean`):**
   Avoids Pick's theorem, polygon triangulation, and angle sorting by combining (a) parallelogram injectivity into Eisenstein norm shells (`Eisenstein.lean`), (b) an exact lattice-averaging area bound $(\pi/4) D(n)^2 \le (\sqrt{3}/2) n$ (`pi_div_four_mul_minDiam_sq_le`), (c) 2D box Brunn–Minkowski (`BoxBM.lean`), (d) an angle-free polar support bound via Jordan's inequality forcing $M = D^2 \le 144^2 k^8$ ($k = |\operatorname{ext}(\operatorname{conv} X)|$), and (e) Dirichlet pigeonhole + 2D Hermite–Minkowski basis reduction (`Lattice.lean`).
3. **Related Formalizations:**
   - [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures) (`FormalConjectures/ErdosProblems/103.lean`): upstream conjecture statement matched up to the `Plane`/`ℝ²` abbreviation and `Erdos103.IsSeparated'` namespace.
   - `PALOMAR-2026-10-16-000010` ([`Naveen18888/Erdos-99-Partial`](https://github.com/Naveen18888/Erdos-99-Partial)): proves partial results on Erdős Problem #99 under $h(n) < \infty$ and independently establishes the triangular-lattice averaging upper bound $D(n)^2 \le \frac{2\sqrt{3}}{\pi} n$, overlapping with our internal lemma `pi_div_four_mul_minDiam_sq_le` in `Erdos103/Bridge.lean`.
4. **90-Digit Certified Benchmark Census ($n = 2 \dots 50$, `experiments/`):**
   Complete contiguous census across $n = 2 \dots 50$ compared against Erich Friedman's archive ([*Minimizing the Ratio of Maximum to Minimum Distance*](https://erich-friedman.github.io/packing/maxmin/)), with 90-digit Krawczyk local-minimiser certificates (`experiments/probe_n43_50.py`), positive pocket-inradius verification (`experiments/pocket_inradius.py`, including joint independent balls enforcing both pairwise $\ge 1$ and $\le D$ for coupled rattler pairs at $n = 28$ and $n = 49$), and exact symbolic dissection (`experiments/dissect_n48_twins.py`). Across $n = 2 \dots 50$, $22/49$ ($44.9\%$) benchmark configurations — $18$ with strictly free rattlers and $4$ ($n = 28, 44, 45, 50$) with releasable zero-stress passengers — exhibit continuous multiplicity (conditional on global optimality of those benchmark configurations; $14/17 = 82.4\%$ for $n = 34 \dots 50$), while $n = 48$ exhibits, to our knowledge within this literature benchmark, the first rattler-free non-congruent equal-diameter twin pair.

---

## Verification & Reproducibility

```bash
# Fetch pre-built Mathlib v4.36.0 cache and build all targets
lake exe cache get
lake build

# Verify Challenge vs Solution against comparator.json (Linux with bwrap)
lake comparator --config comparator.json --paranoid

# Python computational verification (90-digit Krawczyk & exact n=48 tables)
cd experiments && uv sync && uv run python dissect_n48_twins.py
```

## Provenance, Audit Trail & License

- **Companion Manuscript:** [`paper/erdos103_paper.tex`](paper/erdos103_paper.tex) (with exact TikZ figures [`paper/fig_twinA.tex`](paper/fig_twinA.tex), [`paper/fig_twinB.tex`](paper/fig_twinB.tex), and arXiv bundle [`paper/erdos103_arxiv.tar.gz`](paper/erdos103_arxiv.tar.gz))
- **Research Protocol:** [`AGENTS.md`](AGENTS.md) & [`docs/RESEARCH_PROTOCOL.md`](docs/RESEARCH_PROTOCOL.md)
- **Abduction Debate Logs:** [`docs/debates/`](docs/debates/)
- **Independent Verification Audits:** [`docs/verifications/`](docs/verifications/)
- **License:** [Apache-2.0](LICENSE)
