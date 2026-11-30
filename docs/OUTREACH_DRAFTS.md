# Scholarly Outreach & Community Notification Drafts (Project 103)

> **Release & Registration Tracking (`v1.0.0`, pinned commit `151464d8b74e12284ff6d11a2a4de154be4bcd6c`):**
> - **GitHub Release:** `https://github.com/rathmango/erdos-103/releases/tag/v1.0.0`
> - **Zenodo Permanent DOI:** `10.5281/zenodo.24666420` (`https://zenodo.org/records/24666420`)
> - **Palomar Registry Submission:** `3m8vdbbu38rf` (in mechanical verification)
> - **arXiv `math.MG` Endorsement Code:** `L746GG` (`https://arxiv.org/auth/endorse?x=L746GG`, pending submission `8446263`)
>
> **Note:** None of the correspondence below is sent automatically without Mingyu Jeong's explicit approval.

---

## 1. Correspondence to Erich Friedman (and via him, Matt Van Horn) — Benchmark Table & `n = 48` Exact Algebraic Twin Pair

**To:** `erichfriedman68@gmail.com` (Erich Friedman, verified on `https://erich-friedman.github.io/home/index.html`)  
**Subject:** Exact algebraic solution and non-congruent equal-diameter twin for n = 48 (Minimizing the Ratio of Maximum to Minimum Distance)

Dear Prof. Friedman (and Matt Van Horn),

I have been working on Erdős Problem #103 (multiplicity $h(n)$ of incongruent minimum-diameter unit-separated $n$-point sets in $\mathbb{R}^2$), using Erich's Packing Center page (*Minimizing the Ratio of Maximum to Minimum Distance*, `https://erich-friedman.github.io/packing/maxmin/`) as our primary benchmark across $n = 2 \dots 50$.

While cross-checking our local-optimization solutions for $n = 43 \dots 50$ against Matt Van Horn's November 2026 records, we noticed something interesting at **$n = 48$**:

- Both our solution (`Twin A`) and the configuration matching `mm48.gif` (`Twin B`) achieve the **exact same algebraic diameter** $D_{48} \approx 6.706838914477303\ldots$, where $D_{48}^2 \approx 44.98168822474708\ldots$ is the largest real root of the irreducible sextic
  $$x^6 - 74x^5 + 1453x^4 - 6944x^3 + 13760x^2 - 12288x + 4096 = 0$$
  (equivalently $x^3 - (37 + 6\sqrt{3})x^2 + (96 + 8\sqrt{3})x - 64 = 0$ over $\mathbb{Q}(\sqrt{3})$).
- Both are $C_3$-symmetric, rattler-free (`rat = 0`), Krawczyk-certified strict isolated local minimisers with **93 unit struts**, **12 diametral cables**, **19 unit triangles**, and **27 unit rhombi**.
- However, they are **not congruent** (even allowing reflections):
  - **Twin A:** ordered sum of squared pairwise distances $\sum_{i,j} d_{ij}^2 \approx 32726.6417$, unit-triangle graph component sizes `[3, 3, 3, 30]`.
  - **Twin B (matching `mm48.gif`):** $\sum_{i,j} d_{ij}^2 \approx 32700.0449$, unit-triangle graph component size `[36]`.
- Geometrically, both share the exact same 24-point frame (the $D_3$-symmetric 21-vertex outer shell plus the central unit equilateral triangle), while the remaining 24 intermediate points undergo a coupled rhombus-buffer shear of uniform Euclidean length $\delta \approx 0.2982$. Every coordinate of all 48 points in both twins lies in the exact 6-basis $\frac{1}{6}\mathbb{Z}[1, \sqrt{3}, c, s, \sqrt{3}c, \sqrt{3}s]$ where $c = \cos\theta^* \approx 0.95553746$ satisfies $(16c^3 - 11c - 3) + (4c^2 - 2c - 2)\sqrt{3} = 0$ and $s = \sqrt{1 - c^2}$.

We have formalized the exact coordinate realization, equal sextic diameter, `minDiam 48 <= D48`, and non-congruence (`¬ Congruent TwinA TwinB`, implying $h(48) \ge 2$ if $D_{48}$ is globally optimal) in Lean 4 (`v4.36.0`, zero `sorry`, verified across Lean's kernel plus `lean4lean`, `nanoda`, `con-leche`, and `con-ron`).

- **Repository & companion manuscript:** `https://github.com/rathmango/erdos-103` (release `v1.0.0`, commit SHA `151464d8b74e12284ff6d11a2a4de154be4bcd6c`)
- **Zenodo Archive (DOI):** `https://doi.org/10.5281/zenodo.24666420`

If this exact sextic or the non-congruent twin pair is of interest for the packing archive, I would be delighted to share exact coordinate tables and high-resolution plots (and we are also preparing a certified extension beyond $n = 50$ for a follow-up update). Thank you both for maintaining such a valuable benchmark collection.

Best regards,  
Mingyu Jeong  
ORCID: 0009-0004-7781-2004

---

## 2. Comment Draft for `erdosproblems.com/103` (Strictly Factual, Zero Overclaiming)

> **Status note:** Erdős Problem #103 ($h(n) \to \infty$, and even $h(n) \ge 2$ for all sufficiently large $n$) remains **open**.

I would like to share a companion manuscript and machine-checked Lean 4 (`v4.36.0` + Mathlib) formalization proving several structural and constructive results around Problem #103:

- **Repository (`v1.0.0`, commit `151464d8b74e12284ff6d11a2a4de154be4bcd6c`):** `https://github.com/rathmango/erdos-103`
- **Zenodo Archive (DOI):** `https://doi.org/10.5281/zenodo.24666420` *(Palomar Registry submission `3m8vdbbu38rf` currently in mechanical verification)*

1. **Exact Algebraic Non-Congruent Equal-Diameter Pair at $n = 48$ (`Erdos103/Twins48.lean`):**
   We construct two pairwise incongruent (modulo full $E(2)$, including reflections) unit-separated 48-point configurations sharing the exact same diameter $D_{48} \approx 6.70683891\ldots$, where $D_{48}^2$ is the largest real root of the irreducible sextic $x^6 - 74x^5 + 1453x^4 - 6944x^3 + 13760x^2 - 12288x + 4096 = 0$. One twin matches Matt Van Horn's November 2026 record figure `mm48.gif` on Erich Friedman's packing page; the second is a distinct realization obtained by a coupled 24-vertex rhombus-buffer shear preserving the 21-vertex outer shell and central triangle (and all 93 unit struts and 12 cables, while changing the unit-triangle graph components from `[36]` to `[3, 3, 3, 30]` and $\sum_{i,j} d_{ij}^2$ from $32700.04$ to $32726.64$). Numerically (90-digit Krawczyk/LP certification), both twins are strict isolated rigid local minimisers with zero rattlers (`rat = 0`). Formally in Lean 4, we certify $D(48) \le D_{48}$, non-congruence, and the conditional implication $D(48) = D_{48} \implies h(48) \ge 2$.
2. **Unconditional Lattice Covolume Exclusion (`Erdos103/Lattice.lean`):**
   For any planar lattice $\Lambda = \mathbb{Z}v_1 + \mathbb{Z}v_2$ with $\operatorname{covol}(\Lambda) > \sqrt{3}/2$, no $n$-point diameter minimiser is congruent to a subset of $\Lambda$ for all sufficiently large $n$.
3. **Planar Lattice Minimiser Dichotomy (`Erdos103/Bridge.lean`, `Erdos103/Lattice.lean`):**
   For each fixed unit-separated planar lattice $\Lambda = \mathbb{Z}v_1 + \mathbb{Z}v_2$ (full rank proved via Dirichlet pigeonhole), for all sufficiently large $n \ge N_0(\Lambda)$, if an $n$-point diameter minimiser is congruent to a subset of $\Lambda$, then $\operatorname{covol}(\Lambda) = \sqrt{3}/2$ ($\Lambda \cong A_2$) and $h(n) = \infty$. (Whether large-$n$ minimisers can ever lie in a planar lattice remains unknown; equivalently, for each fixed unit-separated planar lattice $\Lambda$, whenever $h(n) < \infty$ for $n \ge N_0(\Lambda)$, no minimiser lies in $\Lambda$.) The Lean proof avoids Pick's theorem and polygon triangulation via a self-contained 2D Hadwiger–Ohmann box Brunn–Minkowski inequality, an angle-free polar support bound, and Eisenstein integer divisor bounds.
4. **90-Digit Certified Census ($n = 2 \dots 50$):**
   Across the benchmark records for $n = 2 \dots 50$, 22/49 (44.9%) — and 14/17 (82.4%) in $n = 34 \dots 50$ — exhibit either strictly free rattlers (18 cases) or releasable zero-stress passengers (4 cases: $n = 28, 44, 45, 50$), with positive joint pocket radii verified at 90 digits, while $n = 48$ exhibits discrete equal-diameter twinning without rattlers.

---

## 3. arXiv `math.MG` Endorsement Request Draft (Endorsement Code `L746GG`)

**Subject:** arXiv `math.MG` endorsement request — Lean 4 verified manuscript on Erdős Problem #103 (Zenodo DOI `10.5281/zenodo.24666420`)

Dear Prof. [Name],

I am an independent researcher (ORCID `0009-0004-7781-2004`) preparing my first arXiv submission in `math.MG` (Metric Geometry) on Erdős Problem #103 (multiplicity $h(n)$ of incongruent minimum-diameter unit-separated $n$-point sets in $\mathbb{R}^2$), and I would be very grateful if you might consider endorsing me for `math.MG`.

The manuscript and its complete Lean 4 (`v4.36.0` + Mathlib, zero `sorry`) formalization are publicly archived so you can inspect the full paper and machine-checked proofs directly:

- **Zenodo Archive (PDF + Source + Lean 4):** `https://doi.org/10.5281/zenodo.24666420`
- **GitHub Release (`v1.0.0`, commit `151464d8b74e12284ff6d11a2a4de154be4bcd6c`):** `https://github.com/rathmango/erdos-103/releases/tag/v1.0.0`
- **Palomar Registry (6-kernel Lean 4 verification):** `[PALOMAR_ID_HERE]`

In brief, the manuscript proves (and formalizes in Lean 4 without `sorry`):
1. An unconditional lattice covolume exclusion ($\operatorname{covol}(\Lambda) > \sqrt{3}/2$) and a fixed-lattice minimiser dichotomy ($\Lambda$ unit-separated $\implies$ for all sufficiently large $n \ge N_0(\Lambda)$, any minimiser in $\Lambda$ forces $\Lambda \cong A_2$ and $h(n) = \infty$), via a self-contained 2D box Brunn–Minkowski proof and Eisenstein divisor bounds.
2. An explicit algebraic non-congruent equal-diameter rigid twin pair at $n = 48$ (exact irreducible sextic diameter $D_{48}^2 \approx 44.9817$, proving $D(48) = D_{48} \implies h(48) \ge 2$), accompanied by a 90-digit Krawczyk/LP census across $n = 2 \dots 50$.

If you find the work appropriate for `math.MG`, my arXiv endorsement link is:
- **Endorsement URL:** `https://arxiv.org/auth/endorse?x=L746GG` (Code: `L746GG`)

Thank you very much for your time and consideration.

Sincerely,  
Mingyu Jeong  
ORCID: 0009-0004-7781-2004
