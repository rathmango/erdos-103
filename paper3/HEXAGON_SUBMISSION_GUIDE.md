# Hexagon Publication Submission Guide — Paper 3 (`paper3-v3.0.0`)

> **Important:** Do **not** submit externally until the independent adversarial audit completes and the author approves publication.

## 1. Submission Overview

- **Title:** Two-Sided Bulk Hexagonal Crystallinity, Micro-Gap-Immune Contact Planarity, Symmetry and Topological Rigidity Obstructions, and Exponential Pocket-Switch Multiplicity for Erdős Problem #103
- **Author:** Mingyu Jeong (`ORCID: 0009-0004-7781-2004`)
- **Series Positioning:** Standalone Paper 3 of Project 103 (`110` new Lean 4 theorems across Cycles 21–25 as distinct comparator targets and statements from Paper 1's `25` theorems and Paper 2's `54` theorems, building on verified lemmas from both; `189` distinct compared theorems across Papers 1–3).
- **Open-Problem Disclosure (Mandatory Front-Matter Statement):** Erdős Problem #103 (`lim_{n -> infty} h(n) = infty`), `limsup_{n -> infty} h(n) >= 2`, eventual `h(n) >= 2`, and exact values of `D(n)` for all `n >= 9` remain unconditionally open; no numerical configuration at `n >= 9` is claimed to be a global diameter minimiser.

## 2. Artifacts to Upload / Reference

1. **Primary Manuscript PDF:** `paper3/erdos103_paper3.pdf` (15 pages, 3 TikZ figures, 2 tables)
2. **LaTeX Source Archive:** `paper3/erdos103_paper3_arxiv.tar.gz`
3. **Formalization Specification & Verification Manifests:**
   - `ChallengePaper3.lean` (self-contained Mathlib-only specification of all 110 theorems)
   - `SolutionPaper3.lean` (`0` `sorry`, `0` warnings)
   - `comparator_paper3.json` (six-kernel-check `lake comparator --paranoid` PASS)
   - `formalization_paper3.yaml` (Palomar `v0.4` source-based mixed-provenance metadata)
4. **Structured Metadata Payload:** `paper3/hexagon_metadata.json`
5. **Checksums:** `paper3/SHA256SUMS.txt`

## 3. Verification Summary for Hexagon Reviewers

- **Toolchain:** `leanprover/lean4:v4.36.0` + Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Six-Kernel-Check Paranoid Replay (`lake comparator --config comparator_paper3.json --paranoid`):** Accepted by Lean 4 paranoid mode, `lean4lean` (`57,451` declarations), `nanoda`, `con-leche` (`57,450` declarations `--verified`), `con-ron` (`57,450` declarations `--verified`), and Lean 4 default mode using strictly `[propext, Quot.sound, Classical.choice]`.
- **Holdout Accounting:** `confirm_peeks = 1` preserved (`N_CONFIRM` untouched across Cycles 21–25).
