# Cycle 30 Editorial Abduction Debate — Abstract, arXiv/DCG Compliance, & Palomar Separation (`paper_n11`)

- **Date:** 2026-12-07
- **Protocol:** Strict Two-Stage Blind Cross-Family Abduction & Anonymized Seeded-Shuffle Cross-Examination (`Carbon High` + `Astra High`, `0`-tool brief-only isolation)
- **Primary Guidelines Audited Verbatim:**
  - arXiv: `https://info.arxiv.org/help/prep.html`
  - *Discrete & Computational Geometry* (Springer Nature journal 454): `https://link.springer.com/journal/454/submission-guidelines`
  - Palomar Registry: `https://palomar-registry.org/how-to-submit`, `https://palomar-registry.org/about`

---

## 1. Raw Verified Facts Supplied in Phase 1 (Zero-Anchoring Baseline)

- Manuscript (`paper_n11/main.tex`, 19 pages, 4 figures, 5 tables) settling $n = 11$ of Erdős Problem #103 (Theorems 1.1–1.3, Corollary 1.4) via a bit-frozen exact integer/rational branch-and-bound certificate (`22,946,705` B gzipped, `75,790` canonical Grid B roots, `877,040` leaves) and a `695`-line zero-float pure-Python stdlib verifier (`verify_n11_certificate.py`), independently cold-audited (`7/7` passes).
- Objective baseline measurements before editing:
  - Locked title (`T3-Astra`): 16 words, 131 chars.
  - Incumbent LaTeX abstract: **253 whitespace tokens** (`256` dash/tilde-split) vs DCG's explicit **150 to 250 words** limit; uses undefined `\Omega(D(11))`, `$p_{11}^{\mathrm{cert}}$`, `$(v_7, v_8, v_9)$`, `Grid B`, unexplained `active degree`, and unspecified external reference `"Huang's n=9 preprint"`; omits Erdős Problem #103 while naming Erdős Problem #99.
  - Incumbent arXiv abstract: **255 words**, **1,680 / 1,920 chars**, ASCII-only, leaves `E(2)` undefined, uses un-delimited pseudo-TeX (`B_{1/20}(p_11^cert)`, `Pbar(B_10*)`), and `ARXIV_METADATA.txt` omits `MSC-class:`.
  - Keywords: `main.tex` lists 6 (meets DCG's 4–6 rule); `pub.toml`/`.zenodo.json` list 7 (extra `discrete geometry`).
  - `main.tex` includes an AI assistance disclosure in Section 7.3, but lacks DCG's mandatory `"Statements and Declarations"` section (Funding, Competing Interests, Data and Code Availability).
- Incumbent baseline was placed on strictly equal footing with drafting new candidates.

---

## 2. Phase 1 Independent Proposals & Cryptographic Seeded-Shuffle Keymap

- **Shuffle Seed:** `17821381843215077713`
- **Blind Ballot Mapping:**
  - `Option-1` (`Carbon Proposal 2`): 213 LaTeX tokens (`219` split) / 223 arXiv words, 1,506 chars (zero-backslash plain ASCII).
  - `Option-2` (`Carbon Proposal 1`): 239 LaTeX tokens (`243` split) / 240 arXiv words, 1,743 chars (clean `$ ... $` MathJax).
  - `Option-3` (`Incumbent Baseline`): 253 LaTeX tokens (`256` split) / 255 arXiv words, 1,680 chars (un-delimited pseudo-TeX).
  - `Option-4` (`Astra Proposal 1`): 159 LaTeX tokens (`159` split) / 91 arXiv words, 577 chars (plain ASCII).

---

## 3. Phase 2 Anonymized Non-Author Cross-Examination Summary

- **Incumbent (`Option-3`) — UNANIMOUS `REJECT AS-IS`:**
  - Both critics independently flagged DCG 250-word overrun (`253`/`256`), undefined symbols (`\Omega(D(11))`, `$p_{11}^{\mathrm{cert}}$`, `$(v_7,v_8,v_9)$`, `Grid B`, arXiv `E(2)`), unspecified external reference (`"Huang's n=9 preprint"`), omission of Erdős Problem #103, missing `MSC-class`, and broken un-delimited pseudo-TeX on arXiv.
- **`Option-4` (Astra Proposal 1) — `REJECT AS-IS` (by non-author Carbon):**
  - Praised for clean self-contained prose and zero undefined symbols, but flagged for: (i) perilously thin margin above DCG's 150-word floor (~154 prose words); (ii) arXiv abstract omitting both `Euclidean` and `including reflections` ($E(2)$ vs $SE(2)$); (iii) dropping trivial symmetry, active-degree-$\le 2$ injectivity, 30-digit exact enclosure, proof mechanisms, and zero-float guarantee; (iv) imprecise `"eleven-point instance of Erdos Problem #103"` phrasing; and (v) spending abstract space on a negative Lean disclaimer better kept in Section 1.
- **`Option-1` & `Option-2` (Carbon Proposals 1–2) — `REVISE_MINOR` (by non-author Astra), `Option-1` chosen as best base:**
  - Praised for clear geometry-first hierarchy, inline feasible-region definition, and exact mechanism naming (`Option-2`), while catching four concrete refinements:
    1. Delete `"from prior literature"` + small-$n$ sequence from the abstract (still an unspecified external reference under DCG's rule; keep fully cited in §1.2 and Table 1) and remove imprecise `"toward"` Erdős #103.
    2. Remove `"Eisenstein coordinates"` parenthetical and `"three-line"` proof-length phrasing from the abstract (keep exact $\frac{1}{96}\mathbb{Z}[z_{11}^*]$ coordinates in Theorem 1.2 & Table 4).
    3. Fix `"trivial symmetry; hence"` compression so the contact-graph argument explicitly accounts for core preservation before applying trivial $E(2)$-symmetry, and state **continuum cardinality** explicitly alongside $h(11) = \infty$.
    4. Keep named proof mechanisms (scale-free anchor active-cone pruning, integer Farkas certificates, pure-integer subcore rigidity across six diameter frames) + standalone exact integer/rational zero-float Python verifier, while moving root/leaf telemetry (`75,790`/`877,040`) and non-Lean disclaimer to Section 1/Section 7.

---

## 4. Converged Synthesis & Decision

1. **Locked Title (`T3-Astra`):** **UNANIMOUS KEEP VERBATIM** (zero objective editorial defects).
2. **Converged Final Abstract (`221` LaTeX whitespace tokens / `225` dash-split / `181` prose-only words — dead center of DCG's 150–250 word window):**
   - Incorporates all 4 Phase-2 synthesis refinements above; zero undefined symbols; zero unspecified external references; names both Erdős Problem #103 and Erdős Problem #99 with explicit asymptotic non-resolution; preserves exact quartic, 30-digit enclosure, unconditional core presence, trivial $E(2)$-symmetry + $\le 2$-contact injectivity + radius-$1/20$ open disk, continuum cardinality, universal unit equilateral triangle, 3 named mechanisms, and zero-float exact Python verifier.
3. **Dual-Channel SSOT Metadata (`pub-protocol` natively supports `metadata.arxiv_abstract` + separate `metadata.description`):**
   - `ARXIV_METADATA.txt`: clean `$ ... $` inline MathJax + `Erd\H{o}s` (`1,614` / `1,920` chars, `100%` ASCII-only, zero custom macros).
   - `.zenodo.json`: identical-meaning clean UTF-8 plain text (`1,532` chars, `Erdős`, zero raw TeX backslashes).
   - `Comments`: `19 pages, 4 figures, 5 tables; standalone exact Python stdlib verifier included as ancillary file` (re-check pagination after adding `Statements and Declarations`).
   - `MSC 2020`: `Primary 52C10; Secondary 52C15, 52A40, 90C26` in `main.tex`, and `MSC-class: 52C10 (Primary) 52C15, 52A40, 90C26 (Secondary)` for arXiv submission.
   - `Keywords`: synchronize to 6 keywords across `main.tex`, `pub.toml`, and `.zenodo.json` (meeting DCG's 4–6 rule).
4. **DCG Mandatory `Statements and Declarations`:**
   - Unanimously flagged as a hard DCG submission requirement before References (`Funding`, `Competing Interests`, `Data and Code Availability`, plus cross-reference to Section 7.3 AI disclosure). Author confirmation of truthful Funding and Competing Interests statements is required before committing.
5. **Palomar Separation:** Unanimously separate current exact-CAP release from future Lean 4 / Palomar work (evaluated in full detail in `cycle30_n11_lean4_palomar_abduction_debate.md`).
