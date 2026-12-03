# Paper 2 — Standalone Palomar Registration & arXiv Release Guide (`release/paper2-c20`)

## Scope & Independence from Paper 1 (`PALOMAR-2026-11-30-000030`)
- **Paper 1 (`PALOMAR-2026-11-30-000030`, `v1.2.0`, `main` frozen @ `86b1e4d3`):** 17 Lean modules (~21k lines), 25 theorems (`n ≤ 8`, `n = 48` twins, `v1.0.0` lattice dichotomy, `CurvedHex` + `k ≥ 8` refutation). Linked to Zenodo `10.5281/zenodo.24679838`.
- **Paper 2 (Complete Cycle 13–20 Release Anchored at Audited Commit `71e6677`):** 17 **brand-new** `sorry`-free Lean modules (`39,317` lines in `Erdos103/*.lean`, Cycles 13–20), **54 flagship comparator targets** (no repeated comparator targets from Paper 1's 25 theorems; `minDiam_curvedHex_lt_of_six_le` and `Paper2.not_isMinimiser_curvedHex_of_six_le` extend Paper 1's `k ≥ 8` refutation by calling `CurvedHex.lean:2503` at `CurvedHexComplete.lean:817` alongside rigorous minimum-diameter certificates for `n = 127, 169`; upgrades the earlier Cycle 18 31-theorem draft `10.5281/zenodo.24734483` with full Cycle 19–20 formalizations and 100-digit empirical audits).
- **Palomar `v0.4` Source-Based Provenance & Multiplicity Alignment:** Because the 54 compared theorems combine 17 theorems that independently prove or adapt classical results (Reinhardt 1922; Oler 1961 / Folkman–Graham 1969 / Groemer 1960; Hurwitz 1902 / Bonnesen–Fenchel 1934; Hopf–Pannwitz 1934; Schürmann 2002; Lubachevsky–Graham 1997; Connelly–Whiteley 1996; Donev et al. 2004) with 37 original quantitative, structural, and refutation theorems of Paper 2, `paper2/formalization.yaml` (and its byte-identical root mirror `formalization_paper2.yaml`) uses source-based provenance (`type: "paper"` + `relationship: "other"` on `paper2/erdos103_paper2.tex` and substantive `independently-proves` / `adapts` relationships on formalized/adapted prior literature). Throughout `ChallengePaper2.lean` and metadata, `h n = ⊤` in `ℕ∞` denotes infinitely many pairwise incongruent `n`-point diameter minimisers (not continuum cardinality), and `h n < ⊤` denotes finitely many congruence classes.
- **Palomar Independent Config Path:** Submitting `comparator_config_path = "comparator_paper2.json"` and `formalization_metadata_path = "paper2/formalization.yaml"` (with NO `existing_id`) registers Paper 2 cleanly as a standalone Palomar entry while keeping `PALOMAR-2026-11-30-000030` (`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, `paper/*`) 100% untouched.

## Package Contents
- `ChallengePaper2.lean` — single-file Mathlib-only specification of all 54 flagship theorems.
- `SolutionPaper2.lean` — thin `Erdos103.Paper2` wrappers importing `Erdos103` (zero `sorry`, zero warnings).
- `comparator_paper2.json` — 54-theorem Comparator manifest (`propext`, `Quot.sound`, `Classical.choice` only).
- `paper2/formalization.yaml` & `formalization_paper2.yaml` — byte-identical Palomar `v0.4` source-based provenance metadata and per-theorem audit manifest.
- `paper2/erdos103_paper2.tex` & `paper2/erdos103_paper2.pdf` — publication-quality LaTeX manuscript and compiled PDF (`math.MG`, `math.CO`, `math.OC`).
- `paper2/erdos103_paper2_arxiv.tar.gz` — deterministic standalone arXiv source archive (compiles cleanly via `pdflatex`).
- `paper2/erdos103_paper2_repro_bundle.tar.gz`, `paper2/REPRODUCIBILITY.md`, `paper2/SHA256SUMS.txt`, and `CITATION.cff` — reproducibility documentation and SHA-256 checksums.

## Local Verification Gates Completed
1. `lake build Erdos103 Solution SolutionPaper2` — exit `0` and **strictly `0` warnings** across the entire proof corpus; `lake build ChallengePaper2` — exit `0` with strictly the 54 expected `declaration uses 'sorry'` specification-stub warnings.
2. `#print axioms` on all 54 theorems in `comparator_paper2.json` — strictly `[propext, Classical.choice, Quot.sound]`.
3. `lake comparator --config comparator_paper2.json --paranoid --inadvisably-no-sandbox` — exit `0` across all **6 kernels** (`lean4` paranoid, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, and `lean4` default).
4. **Protected Boundary Checks:**
   - `git diff 71e6677 -- Erdos103/ Erdos103.lean Challenge.lean Solution.lean comparator.json formalization.yaml paper/` is **empty** (frozen Cycle 20 Lean corpus and Paper 1 artifacts untouched).
   - `git diff e293d70 -- Erdos103/ Erdos103.lean Challenge.lean Solution.lean comparator.json formalization.yaml paper/ SolutionPaper2.lean comparator_paper2.json docs/ experiments/` is **empty** (preserving the public session-ID sanitization of `docs/` and `experiments/` applied in `c11888b`).

## Post-Audit Release Steps (Requires Explicit User Approval — DO NOT Execute Automatically)
1. **After independent preflight audit and explicit user approval, push branch/tag to GitHub:**
   ```bash
   git push -u origin release/paper2-c20
   ```
2. **Palomar Registry Submission (NEW entry — do NOT pass `existing_id`):**
   - **Repository:** `https://github.com/rathmango/erdos-103`
   - **Commit SHA:** exact 40-character HEAD SHA of `release/paper2-c20` (`git rev-parse HEAD` after user-approved push)
   - **Options JSON:**
     ```json
     {
       "comparator_config_path": "comparator_paper2.json",
       "formalization_metadata_path": "paper2/formalization.yaml",
       "authorization_relationship": "I am a responsible author or maintainer"
     }
     ```
3. **arXiv Submission (`math.MG`, cross-list `math.CO`, `math.OC`):**
   - Upload `paper2/erdos103_paper2_arxiv.tar.gz`.
