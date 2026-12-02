# Paper 2 — Standalone Palomar Registration & arXiv Release Guide (`release/paper2-c18`)

## Why a Brand-New Independent Palomar Registration (Not `v3` of `PALOMAR-2026-11-30-000030`)
- **Paper 1 (`PALOMAR-2026-11-30-000030`, `v1.2.0`, `main` frozen @ `86b1e4d3`):** 17 Lean modules (~21k lines), 25 theorems (`n ≤ 8`, `n = 48` twins, `v1.0.0` lattice dichotomy, `CurvedHex` + `k ≥ 8` refutation). Linked to Zenodo `10.5281/zenodo.24679838` and arXiv `8446263`.
- **Paper 2 (NEW Palomar Registration, `release/paper2-c18`):** 12 **brand-new** `sorry`-free Lean modules (`32,218` lines, Cycles 13–18), **31 strictly disjoint theorems** (zero overlap with Paper 1's 25 theorems!).
- **Palomar Native Multi-Registration Rule:** Palomar keys registration identity by `repo + NUL + project_path_or_empty + NUL + comparator_config_path`. Submitting `comparator_config_path = "comparator_paper2.json"` and `formalization_metadata_path = "formalization_paper2.yaml"` (with NO `existing_id`) issues a **brand-new independent `PALOMAR-2026-12-...` registration ID** while keeping `PALOMAR-2026-11-30-000030` (`comparator.json` / `formalization.yaml` / `main`) 100% untouched!

## Package Contents (Frozen on `release/paper2-c18`)
- `ChallengePaper2.lean` — single-file Mathlib-only specification of all 31 new flagship theorems.
- `SolutionPaper2.lean` — `module; public import Erdos103`.
- `comparator_paper2.json` — 31-theorem Comparator manifest (`propext`, `Quot.sound`, `Classical.choice` only).
- `formalization_paper2.yaml` — Palomar v0.4 metadata with complete citations and per-theorem audit manifest.
- `paper2/erdos103_paper2.tex` & `paper2/erdos103_paper2_arxiv.tar.gz` — standalone arXiv manuscript (`math.MG`, `math.CO`, `math.OC`).

## Preflight Gates Completed Before User Registration
1. `lake build Erdos103 ChallengePaper2 SolutionPaper2` — 0 errors, 0 warnings.
2. `lake comparator --config comparator_paper2.json --paranoid --inadvisably-no-sandbox` — PASS across all **6 kernels** (`lean4`, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`).
3. Independent **Claude Opus `xhigh`** preflight audit of `ChallengePaper2.lean`, `comparator_paper2.json`, `formalization_paper2.yaml`, `paper2/erdos103_paper2.tex`, and `assay` hygiene.
4. `git diff main..release/paper2-c18 -- Challenge.lean Solution.lean comparator.json formalization.yaml` is **empty** (Paper 1 files 100% untouched).

## Exact Registration Steps (Wait for User Approval Before Push/Tag/Submit!)
1. **Push frozen branch & optional tag to GitHub (requires user approval):**
   ```bash
   git push -u origin release/paper2-c18
   # Optional GitHub release tag (mints a versioned Zenodo DOI if desired):
   git tag -a paper2-v1.0.0 release/paper2-c18 -m "Paper 2 (Cycles 13-18): Sharp Oler, Unconditional Lattice Exclusion, Plateau Elimination, and Localized Second-Order Tensegrity"
   git push origin paper2-v1.0.0
   ```
   *(Alternative if a completely separate Zenodo Concept DOI is desired: push `release/paper2-c18` to a dedicated repo `rathmango/erdos-103-paper2`.)*
2. **Palomar Registry Submission (NEW entry — do NOT pass `existing_id`!):**
   - **Repository:** `https://github.com/rathmango/erdos-103`
   - **Commit SHA:** exact 40-character HEAD SHA of `release/paper2-c18` (obtain via `git rev-parse release/paper2-c18` after pushing; verify it matches the preflight-verified commit reported in the release summary)
   - **Options JSON:**
     ```json
     {
       "comparator_config_path": "comparator_paper2.json",
       "formalization_metadata_path": "formalization_paper2.yaml",
       "authorization_relationship": "I am a responsible author or maintainer"
     }
     ```
   - *(Note: Wait until Palomar Registry confirms API credits are restored on Lean Zulip `#Palomar > API credits` before clicking submit, OR check Palomar status first so the automated review does not stall on API credits.)*
3. **arXiv Upload (`math.MG`, cross-list `math.CO`, `math.OC`):**
   - Upload `paper2/erdos103_paper2_arxiv.tar.gz` (standalone single-file `.tex`, zero external images required; compiles cleanly with standard `pdflatex`).
   - Update footnote/BibTeX with the new Palomar ID once issued.
