# Scholarly Outreach & Community Notification Drafts (Project 103 — `v1.2.0`)

> **Release & Registration Tracking:**
> - **`v1.0.0` (Published Baseline, commit `151464d8b74e12284ff6d11a2a4de154be4bcd6c`):**
>   - GitHub Release: `https://github.com/rathmango/erdos-103/releases/tag/v1.0.0`
>   - Zenodo Permanent DOI: `10.5281/zenodo.24666420` (`https://zenodo.org/records/24666420`)
>   - Palomar Registry: `PALOMAR-2026-11-30-000030` v1 (`https://palomar-registry.org/entry?id=PALOMAR-2026-11-30-000030&version=1`)
> - **`v1.2.0` (Published on GitHub & Zenodo, commit `86b1e4d3d7377eb5f2dea60b41db69d76f5481ac`):**
>   - GitHub Release: `https://github.com/rathmango/erdos-103/releases/tag/v1.2.0`
>   - Zenodo Permanent DOI (`v1.2.0`): `10.5281/zenodo.24679838` (`https://zenodo.org/records/24679838`; concept DOI `10.5281/zenodo.24666419`)
>   - Palomar Registry (`v2`, pending final submit/build): `PALOMAR-2026-11-30-000030` v2 (`https://palomar-registry.org/entry?id=PALOMAR-2026-11-30-000030&version=2`, v1 live at `version=1`)
>   - Single-file pure-Mathlib `Challenge.lean` with **25 compared flagship theorems** across **17 `sorry`-free modules** (all 4 `v1.0.0` statements preserved verbatim), including **unconditional** `∀ n ≤ 7, h n = 1`, `h 8 = ⊤`, `IsLeast {n | 2 ≤ h n} 8`, `IsLeast {n | h n = ⊤} 8`, uniform covolume-gap exclusion, quantitative lattice defects, interior degree-3 caging, and the general Lubachevsky–Graham `6k`-gon family + unconditional `k ≥ 8` refutation.
> - **arXiv `math.MG` Endorsement Code:** `L746GG` (`https://arxiv.org/auth/endorse?x=L746GG`, pending submission `8446263`)
>
> **Note:** None of the correspondence below is sent automatically without Mingyu Jeong's explicit approval. Do **not** email `kbezdek@ucalgary.ca` (the coauthor of the 1999 JCTA `n = 8` paper is **András Bezdek**, not Károly Bezdek).

---

## 1. arXiv `math.MG` Endorsement Request Draft (Primary Recipient: Prof. Ferenc Fodor)

**To:** `fodorf@math.u-szeged.hu` (Prof. Ferenc Fodor, University of Szeged — coauthor of András Bezdek & Ferenc Fodor, *Minimal diameter of certain sets in the plane*, JCTA 85(1), 1999, 105–111; active arXiv `math.MG` author, e.g. `arXiv:2508.21392`)  
**Subject:** Lean 4 formalization of Bezdek–Fodor (1999) + Bateman–Erdős (1951) and arXiv math.MG endorsement request (`L746GG`)

Dear Prof. Fodor,

Apologies for writing out of the blue. My name is Mingyu Jeong, and I am a software engineer based in Seoul (2021–2025 at Speak, an OpenAI Startup Fund-backed AI company). Lately I have been exploring how numerical optimization and formal proof assistants like Lean 4 can be applied to classic problems in discrete geometry.

I got hooked on Erdős Problem #103 after reading your 1999 JCTA paper with András Bezdek on the $n = 8$ case. While Erdős Problem #103 itself ($h(n) \to \infty$, and even $h(n) \ge 2$ for large $n$) remains wide open, I recently completed a machine-checked Lean 4 (`v4.36.0` + Mathlib, zero `sorry`) formalization and companion manuscript covering four clusters of results:

1. **Complete unconditional small-$n$ classification and sharp onset threshold ($n \le 8$):** Unconditional Lean 4 formalizations of Bateman–Erdős (1951) for $n = 5, 6, 7$ and your 1999 theorem with András Bezdek for $n = 8$ ($D(8) = \frac{1}{2\sin(\pi/14)}$), proved via an integral-free $2m$-arc Reinhardt inequality and Stewart opposite-edge bounds. Together with free-point release, this gives unconditional machine-checked proofs of $\forall n \le 7,\, h(n) = 1$, $h(8) = \infty$, and $\min\{n \in \mathbb{N} \mid h(n) \ge 2\} = \min\{n \in \mathbb{N} \mid h(n) = \infty\} = 8$ (`least_n_two_le_h`, `least_n_h_eq_top`).
2. **Planar lattice obstructions & interior caging:** Unconditional uniform covolume-gap exclusion ($\operatorname{covol}(\Lambda) \ge \sqrt{3}/2 + \eta$), unconditional $\Omega(n)$ off-lattice defects for $\operatorname{covol}(\Lambda) > \sqrt{3}/2$, quantitative $> n^{1/m}$ ($m \ge 9$) off-lattice defect bounds for every unit-separated planar lattice when $h(n) < \infty$, and an interior minimum-degree $\ge 3$ caging theorem.
3. **Exact algebraic $n = 48$ non-congruent rigid twins:** Two pairwise incongruent unit-separated 48-point sets sharing the same irreducible sextic diameter $D_{48}^2 \approx 44.981688\dots$ (with one twin matching Matt Van Horn's `mm48.gif`), certified algebraically in Lean and locally rigid (`rat = 0`) via 90-digit Krawczyk enclosures.
4. **Lubachevsky–Graham $6k$-gon families & $k \ge 8$ refutation:** An unconditional conceptual construction of $\max(1, (k-1)!/2)$ pairwise incongruent $6k$-gon configurations at $n = 1 + 3k(k+1)$ of exact diameter $1/\sin(\pi/(6k))$ (giving $3 \le h(61)$ and $12 \le h(91)$ conditionally), together with an unconditional proof that $D(1 + 3k(k+1)) < 1/\sin(\pi/(6k))$ for every $k \ge 8$ ($n \ge 217$).

Because I am writing from outside academia and used AI tools alongside numerical solvers during exploration and formalization, I made sure all 25 flagship theorems are completely formalized in Lean 4 against a self-contained pure-Mathlib `Challenge.lean` specification and checked across Lean's kernel (paranoid and default modes) plus four independent re-implementations (`lean4lean`, `nanoda`, `con-leche`, and `con-ron`). The project is registered on the Palomar Registry (`PALOMAR-2026-11-30-000030`: `https://palomar-registry.org/entry?id=PALOMAR-2026-11-30-000030&version=2`) and archived on Zenodo (`https://doi.org/10.5281/zenodo.24679838`) and GitHub (`https://github.com/rathmango/erdos-103/releases/tag/v1.2.0`).

I am hoping to post the companion manuscript to `math.MG`, which requires an endorsement for first-time authors. If you ever have a few spare minutes to glance at the manuscript and feel it belongs in `math.MG`, my endorsement link is `https://arxiv.org/auth/endorse?x=L746GG` (code: `L746GG`). I completely understand if you are busy or prefer not to; either way, thank you for your 1999 paper with András Bezdek, which was a real joy to study and formalize.

Warm regards,  
Mingyu Jeong  
Seoul, South Korea  
GitHub: https://github.com/rathmango/erdos-103  
ORCID: 0009-0004-7781-2004

---

## 2. Correspondence to Erich Friedman (and via him, Matt Van Horn) — Benchmark Table, `n = 48` Exact Twins & `k = 5, 6, 7` Updates

**To:** `erichfriedman68@gmail.com` (Erich Friedman, verified on `https://erich-friedman.github.io/home/index.html`)  
**Subject:** Exact sextic & non-congruent twin at n = 48 (plus Lean 4 formalization of n <= 8 and 6k-gon families)

Dear Prof. Friedman (and Matt Van Horn),

Apologies for the cold email—I just wanted to share a few concrete findings we ran into while using your Packing Center page on minimizing the ratio of maximum to minimum distance as our benchmark for Erdős Problem #103. I'm Mingyu Jeong, a software engineer in Seoul (previously at Speak from 2021 to 2025).

While cross-checking Matt Van Horn's November 2026 records, we noticed that at $n = 48$ there are actually two pairwise incongruent (even allowing reflections), rattler-free configurations attaining the exact same algebraic diameter $D_{48} \approx 6.70683891\ldots$, where $D_{48}^2$ is the largest root of the irreducible sextic $x^6 - 74x^5 + 1453x^4 - 6944x^3 + 13760x^2 - 12288x + 4096 = 0$. One twin matches `mm48.gif` (to $0.011$ units RMS), while the second comes from a coupled 24-vertex rhombus-buffer shear preserving the 21-vertex outer shell and central triangle—keeping all 93 unit struts and 12 cables, while changing the ordered sum of squared distances from $32700.04$ to $32726.64$ (and the unit-triangle graph components from `[36]` to `[3, 3, 3, 30]`).

We also completed a full Lean 4 formalization (zero `sorry`s, verified across six Lean kernels) covering:
- exact diameters and uniqueness for all $n \le 7$ plus unconditional $D(8) = \frac{1}{2\sin(\pi/14)}$ and $h(8) = \infty$,
- the exact algebraic $n = 48$ twin pair,
- the $n = 61$ 24-gon triplet (including a `sqSum`-equal non-congruent pair) and the general Lubachevsky–Graham $6k$-gon family of $\max(1, (k-1)!/2)$ pairwise incongruent realizations at $n = 1 + 3k(k+1)$ (with an unconditional proof that $6k$-gons are strictly suboptimal for all $k \ge 8$, and 90-digit certified beating configurations at $k = 6, n = 127$ [$D^2 = 130.7855$] and $k = 7, n = 169$ [$D^2 = 175.8139$], while $k = 5, n = 91$ remains undefeated across 1,143 trials).

The manuscript and full Lean 4 + Python verification codebase are archived on GitHub (`https://github.com/rathmango/erdos-103/releases/tag/v1.2.0`) and Zenodo (`https://doi.org/10.5281/zenodo.24679838`). If the exact $n = 48$ sextic, twin pair, or coordinate tables are of any interest for the packing archive, I would be delighted to send them over. Thank you both for maintaining such a wonderful collection!

Best regards,  
Mingyu Jeong  
Seoul, South Korea  
GitHub: https://github.com/rathmango/erdos-103  
ORCID: 0009-0004-7781-2004

---

## 3. Comment Draft for `erdosproblems.com/103` (Strictly Factual, Zero Overclaiming)

> **Status note:** Erdős Problem #103 ($h(n) \to \infty$, and even $h(n) \ge 2$ for all sufficiently large $n$) remains **open**.

I would like to share a companion manuscript and machine-checked Lean 4 (`v4.36.0` + Mathlib) formalization (`v1.2.0`, 25 compared theorems in a single-file Mathlib-only `Challenge.lean`, verified across 6 Lean kernels) proving several exact small-$n$, structural, and constructive results around Problem #103:

- **Repository (`v1.2.0`):** `https://github.com/rathmango/erdos-103/releases/tag/v1.2.0`
- **Zenodo Archive (DOI):** `https://doi.org/10.5281/zenodo.24679838`
- **Palomar Registry (6-Kernel Lean 4 Verification):** `PALOMAR-2026-11-30-000030` (`https://palomar-registry.org/entry?id=PALOMAR-2026-11-30-000030&version=2`)

1. **Complete Unconditional Small-$n$ Classification & Sharp Onset Threshold ($n \le 8$, `Erdos103/SmallN.lean`, `Erdos103/BatemanErdos.lean`, `Erdos103/BezdekFodor8.lean`):**
   Unconditional Lean 4 formalization of Bateman–Erdős (1951) for $n = 5, 6, 7$ and Bezdek–Fodor (1999) for $n = 8$, establishing exact values of $D(n)$ for every $n \le 8$, $\forall n \le 7,\, h(n) = 1$, $h(8) = \infty$, and $\min\{n \in \mathbb{N} \mid h(n) \ge 2\} = \min\{n \in \mathbb{N} \mid h(n) = \infty\} = 8$ (`least_n_two_le_h`, `least_n_h_eq_top`).
2. **Exact Algebraic Non-Congruent Equal-Diameter Twins at $n = 48$ (`Erdos103/Twins48.lean`):**
   Two pairwise incongruent unit-separated 48-point configurations sharing the identical sextic diameter $D_{48}^2 \approx 44.981688\dots$ (one matching Matt Van Horn's `mm48.gif`), certifying $D(48) \le D_{48}$ unconditionally and $D(48) = D_{48} \implies h(48) \ge 2$ conditionally (both twins locally rigid with `rat = 0` via 90-digit Krawczyk certification outside Lean).
3. **Planar Lattice Obstructions, Quantitative Defects & Interior Caging (`Erdos103/Bridge.lean`, `Erdos103/Lattice.lean`, `Erdos103/DefectBridge.lean`, `Erdos103/Caging.lean`):**
   Unconditional uniform covolume-gap exclusion ($\operatorname{covol}(\Lambda) \ge \sqrt{3}/2 + \eta$ with $N(\eta)$ independent of basis), unconditional $\Omega(n)$ off-lattice defects for $\operatorname{covol}(\Lambda) > \sqrt{3}/2$, quantitative $> n^{1/m}$ ($\forall m \ge 9$) off-lattice defects for every unit-separated lattice whenever $h(n) < \infty$, and interior minimum-degree $\ge 3$ caging (any interior point of unit-degree $\le 2$ forces $h(n) = \infty$).
4. **Constructive Multiplicity Families & $6k$-gon Refutation (`Erdos103/DiskRelease.lean`, `Erdos103/Triplet61.lean`, `Erdos103/CurvedHex.lean`):**
   Conditional $h(55) = \infty$ at $D(55) = 2\sqrt{13}$; unconditional $n = 61$ triplet at $D = 1/\sin(\pi/24)$ (with a `sqSum`-equal non-congruent pair); general unconditional Lubachevsky–Graham $6k$-gon family of $\max(1, (k-1)!/2)$ pairwise incongruent sets at $n = 1 + 3k(k+1)$ of diameter $1/\sin(\pi/(6k))$ (giving $12 \le h(91)$ conditionally at $k = 5$); and an **unconditional refutation** $D(1+3k(k+1)) < 1/\sin(\pi/(6k))$ for all $k \ge 8$ ($n \ge 217$), complemented by 90-digit numerical refutations at $k = 6$ ($n = 127$) and $k = 7$ ($n = 169$).
