# Scholarly Outreach & Community Notification Drafts (Project 103)

> **Release & Registration Tracking (`v1.0.0`, pinned commit `151464d8b74e12284ff6d11a2a4de154be4bcd6c`):**
> - **GitHub Release:** `https://github.com/rathmango/erdos-103/releases/tag/v1.0.0`
> - **Zenodo Permanent DOI:** `10.5281/zenodo.24666420` (`https://zenodo.org/records/24666420`)
> - **Palomar Registry (Official Permanent Record):** `PALOMAR-2026-11-30-000030` v1 (`https://palomar-registry.org/entry?id=PALOMAR-2026-11-30-000030&version=1`)
> - **arXiv `math.MG` Endorsement Code:** `L746GG` (`https://arxiv.org/auth/endorse?x=L746GG`, pending submission `8446263`)
>
> **Note:** None of the correspondence below is sent automatically without Mingyu Jeong's explicit approval.

---

## 1. Correspondence to Erich Friedman (and via him, Matt Van Horn) — Benchmark Table & `n = 48` Exact Algebraic Twin Pair

**To:** `erichfriedman68@gmail.com` (Erich Friedman, verified on `https://erich-friedman.github.io/home/index.html`)  
**Subject:** A non-congruent equal-diameter twin and exact sextic for n = 48 (maxmin packing)

Dear Prof. Friedman (and Matt Van Horn),

Apologies for the cold email—I just wanted to share a neat curiosity we ran into while studying your Packing Center page on minimizing the ratio of maximum to minimum distance. I'm Mingyu Jeong, a software engineer in Seoul (previously at Speak, an OpenAI Startup Fund-backed AI company, from 2021 to 2025), and I've been exploring Erdős Problem #103 using your n = 2..50 table as our benchmark.

While cross-checking Matt Van Horn's November 2026 records, we noticed that at n = 48 there are actually two non-congruent (even allowing reflections), rattler-free configurations attaining the exact same algebraic diameter D₄₈ ≈ 6.70683891..., where D₄₈² is the largest root of the irreducible sextic x⁶ − 74x⁵ + 1453x⁴ − 6944x³ + 13760x² − 12288x + 4096 = 0. One twin matches mm48.gif, while the second comes from a coupled 24-vertex rhombus-buffer shear preserving the 21-vertex outer shell and central triangle—keeping all 93 unit struts and 12 cables, but changing the ordered sum of squared distances from 32700.04 to 32726.64 (and the unit-triangle graph components from [36] to [3, 3, 3, 30]).

We formalized the exact algebraic realization and non-congruence proof in Lean 4 (zero sorry's) and archived the manuscript and code on Zenodo (https://doi.org/10.5281/zenodo.24666420) and GitHub (https://github.com/rathmango/erdos-103/releases/tag/v1.0.0). If the exact sextic or the twin pair is of any interest for the packing archive, I'd be delighted to send over exact coordinate tables or plots. Thank you both so much for maintaining such a wonderful collection over the years!

Best regards,  
Mingyu Jeong  
Seoul, South Korea  
GitHub: https://github.com/rathmango/erdos-103  
ORCID: 0009-0004-7781-2004

---

## 2. Comment Draft for `erdosproblems.com/103` (Strictly Factual, Zero Overclaiming)

> **Status note:** Erdős Problem #103 ($h(n) \to \infty$, and even $h(n) \ge 2$ for all sufficiently large $n$) remains **open**.

I would like to share a companion manuscript and machine-checked Lean 4 (`v4.36.0` + Mathlib) formalization proving several structural and constructive results around Problem #103:

- **Repository (`v1.0.0`, commit `151464d8b74e12284ff6d11a2a4de154be4bcd6c`):** `https://github.com/rathmango/erdos-103`
- **Zenodo Archive (DOI):** `https://doi.org/10.5281/zenodo.24666420`
- **Palomar Registry (6-Kernel Lean 4 Verification):** `PALOMAR-2026-11-30-000030` v1 (`https://palomar-registry.org/entry?id=PALOMAR-2026-11-30-000030&version=1`)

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

**Recommended Primary Recipient:** `fodorf@math.u-szeged.hu` (Prof. Ferenc Fodor, University of Szeged — coauthor of András Bezdek & Ferenc Fodor, *Minimal diameter of certain sets in the plane*, JCTA 85(1), 1999, 105–111; active arXiv `math.MG` author, e.g. `arXiv:2508.21392`)  
*(Note: Do **not** attribute the 1999 JCTA `n = 8` paper to Prof. Károly Bezdek — the coauthor is his brother **András Bezdek**!)*  
**Subject:** Quick question / arXiv math.MG endorsement request (Erdős Problem #103)

Dear Prof. Fodor,

Apologies for writing out of the blue. My name is Mingyu Jeong, and I'm a software engineer based in Seoul. I spent 2021–2025 at Speak, an AI company backed by the OpenAI Startup Fund, and lately I've been spending my time exploring how numerical optimization and formal proof assistants like Lean 4 can be applied to classic problems in discrete geometry.

I got hooked on Erdős Problem #103 after reading your 1999 paper with András Bezdek on the n = 8 case. Of course the main conjectures (h(n) → ∞ and even h(n) ≥ 2 for large n) remain wide open, but I put together a short manuscript recording a couple of concrete results: a fixed-lattice minimiser exclusion and A₂ dichotomy proved via a self-contained 2D box Brunn–Minkowski argument, and an explicit non-congruent equal-diameter rigid twin pair at n = 48 (sharing the same irreducible sextic diameter) alongside a 90-digit census across n = 2..50.

Because I'm writing from outside academia, and did use AI tools together with numerical solvers during exploration and formalization, I made sure every theorem in the paper is completely formalized and machine-checked in Lean 4 (with no sorry's) so that nothing depends on taking an unknown author's word for it. The result is officially registered on the Palomar Registry (PALOMAR-2026-11-30-000030, independently checked across Lean and external kernels: https://palomar-registry.org/entry?id=PALOMAR-2026-11-30-000030&version=1), and the PDF and full Lean 4 codebase are archived on Zenodo (https://doi.org/10.5281/zenodo.24666420) and GitHub (https://github.com/rathmango/erdos-103/releases/tag/v1.0.0).

I'm hoping to post the manuscript to math.MG, which requires an endorsement for first-time authors. If you ever have a few spare minutes to glance at the paper and feel it belongs in math.MG, my endorsement link is https://arxiv.org/auth/endorse?x=L746GG (code: L746GG). I completely understand if you're busy or prefer not to; either way, thank you for your 1999 paper, which was a real joy to read.

Warm regards,  
Mingyu Jeong  
Seoul, South Korea  
GitHub: https://github.com/rathmango/erdos-103  
ORCID: 0009-0004-7781-2004
