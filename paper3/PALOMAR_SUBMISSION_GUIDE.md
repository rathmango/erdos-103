# Paper 3 — Standalone Palomar Registration & arXiv Release Guide (`rathmango/release-paper3-c25`)

## Scope & Relationship to Companion Papers 1 & 2

- **Paper 1 (`PALOMAR-2026-11-30-000030`, `v1.2.0`, `main` frozen @ `86b1e4d3`, Zenodo `10.5281/zenodo.24679838`):** 17 Lean modules, **25 theorems** (`Challenge.lean` / `Solution.lean`).
- **Paper 2 (`paper2-v2.0.0`, `release/paper2-c20` anchored @ `71e6677`, Zenodo `10.5281/zenodo.24742542`):** 17 new Lean modules (`39,317` lines, Cycles 13–20), **54 theorems** (`ChallengePaper2.lean` / `SolutionPaper2.lean`).
- **Paper 3 (`paper3-v3.0.0`, `rathmango/release-paper3-c25` anchored @ audited Cycle 25 commit `e7c36b6105aa24f94154033eb0f5fb4ac41b06e4`):** **15 new `sorry`-free Lean 4 modules** (`15,720` new lines across Cycles 21–25; `49` `sorry`-free `Erdos103/*.lean` modules total), **110 distinct comparator targets and statements** (`0` exact-name, basename, or kernel-transparency type matches against Paper 1's 25 theorems and Paper 2's 54 theorems, while building on verified results from both companion packages).
- **Palomar Independent Config Path:** Submitting `comparator_config_path = "comparator_paper3.json"` and `formalization_metadata_path = "formalization_paper3.yaml"` (with **NO** `existing_id`) registers Paper 3 cleanly as a standalone third Palomar entry while keeping `PALOMAR-2026-11-30-000030` (`Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, `paper/*`) 100% untouched.

## Package Contents

- `ChallengePaper3.lean` — single-file Mathlib-only specification of all 110 flagship theorems (`65` root `Erdos103.*` declarations + `45` `Erdos103.Paper3.*` declarations).
- `SolutionPaper3.lean` — thin `Erdos103.Paper3` definitional wrappers importing `Erdos103` (`0` `sorry`, `0` warnings).
- `comparator_paper3.json` — 110-theorem Comparator manifest (`["propext", "Quot.sound", "Classical.choice"]` only).
- `formalization_paper3.yaml` (and byte-identical mirror `paper3/formalization.yaml`) — Palomar `v0.4` source-based mixed-provenance metadata (`type: "paper"` on `paper3/erdos103_paper3.tex`, with `formalizes` / `adapts` / `independently-proves` relationships on prior published works and Companion Papers 1 & 2, and `background` on contextual sources) and complete theorem-by-theorem audit manifest covering all 15 Cycles 21–25 modules.
- `paper3/erdos103_paper3.tex` & `paper3/erdos103_paper3.pdf` — 15-page publication-quality LaTeX manuscript and compiled PDF (`math.MG`, `math.CO`, `math.OC`; 0 warnings, 0 Overfull/Underfull boxes, 25/25 bibitems cited; `h n = ⊤` consistently documented as infinitely many pairwise incongruent diameter minimisers).
- `paper3/erdos103_paper3_arxiv.tar.gz` — deterministic standalone arXiv source archive (verified via clean 3-pass `pdflatex` compilation).
- `paper3/erdos103_paper3_repro_bundle.tar.gz`, `paper3/REPRODUCIBILITY.md`, `paper3/GITHUB_ZENODO_ORCID_GUIDE.md`, `paper3/zenodo_metadata.json`, `paper3/HEXAGON_SUBMISSION_GUIDE.md`, `paper3/hexagon_metadata.json`, `paper3/SHA256SUMS.txt`, and `CITATION.cff` (`version: "3.0.0"`).

## Local Verification Gates Completed

1. `lake build Erdos103 Solution ChallengePaper3 SolutionPaper3` — exit `0`, `0` warnings on `Erdos103`, `Solution`, and `SolutionPaper3` (and exactly the 110 expected `sorry` warnings on `ChallengePaper3`).
2. `#print axioms` on all 110 theorems in `comparator_paper3.json` — exact set `[propext, Classical.choice, Quot.sound]` across all 110 targets.
3. `lake comparator --config comparator_paper3.json --paranoid --inadvisably-no-sandbox` — exit `0` (`Your solution is okay!`) across all **six kernel checks**:
   - `Lean paranoid kernel accepts the solution`
   - `lean4lean kernel accepts the solution` (`checked 57451 declarations`)
   - `nanoda kernel accepts the solution`
   - `con-leche kernel accepts the solution` (`accepted 57450 declarations (--verified)`)
   - `con-ron kernel accepts the solution` (`accepted 57450 declarations (--verified)`)
   - `Lean default kernel accepts the solution`
4. `git diff --exit-code e7c36b6105aa24f94154033eb0f5fb4ac41b06e4 HEAD -- Erdos103/ Erdos103.lean Challenge.lean Solution.lean comparator.json formalization.yaml paper/ docs/ experiments/` exits `0` with `0` lines.

## Post-Audit Release Steps (Requires Independent Adversarial Audit & Explicit User Approval — DO NOT Execute Automatically)

> **Holdout & Hygiene Firewall Prerequisite:** The Cycle 19 confirmation holdout archive `experiments/results/cycle19_witnesses_and_coords.json.gz` is tracked in local git history from Cycle 19 (`confirm_peeks = 1`), and internal `docs/` ledgers contain session orchestration metadata. Before pushing to a **public** GitHub remote while `N_CONFIRM` remains sealed, build `<SANITIZED_PUBLIC_COMMIT>` from an explicit reviewed inclusion allowlist (preserving `LICENSE`, all 49 `Erdos103/*.lean` modules, `Challenge.lean`, `Solution.lean`, `ChallengePaper3.lean`, `SolutionPaper3.lean`, top-level Lake/Palomar manifests, and `paper3/*`, while excluding both `experiments/results/cycle19_witnesses_and_coords.json.gz` and unsanitized internal `docs/` files). Both shipped archives (`paper3/erdos103_paper3_arxiv.tar.gz` and `paper3/erdos103_paper3_repro_bundle.tar.gz`) already exclude them.

1. **After independent adversarial audit, sanitized public commit preparation, and explicit user approval, run a fail-closed check of `<SANITIZED_PUBLIC_COMMIT>`'s required public files and reachable tree/history before creating any tag, then pin `paper3-v3.0.0` explicitly to `<SANITIZED_PUBLIC_COMMIT>` (never bare local `HEAD`), verify the peeled tag target, and push:**
   ```bash
   (
     set -euo pipefail
     PUBLIC_SHA=$(git rev-parse --verify '<SANITIZED_PUBLIC_COMMIT>^{commit}')
     TREE_FILES=$(git ls-tree -r --name-only "$PUBLIC_SHA^{tree}")
     HIST_OBJS=$(git rev-list --objects "$PUBLIC_SHA")
     for req in \
       LICENSE Erdos103.lean Challenge.lean Solution.lean \
       ChallengePaper3.lean SolutionPaper3.lean comparator_paper3.json \
       formalization_paper3.yaml paper3/formalization.yaml CITATION.cff \
       lakefile.toml lake-manifest.json lean-toolchain paper3/erdos103_paper3.pdf; do
       if ! grep -Fxq "$req" <<<"$TREE_FILES"; then
         echo "BLOCKED: missing required public file $req" >&2
         exit 1
       fi
     done
     if ! grep -Eq '^Erdos103/.+\.lean$' <<<"$TREE_FILES"; then
       echo 'BLOCKED: missing Erdos103/*.lean modules' >&2
       exit 1
     fi
     if grep -Fq 'cycle19_witnesses_and_coords.json.gz' <<<"$TREE_FILES"$'\n'"$HIST_OBJS"; then
       echo 'BLOCKED: holdout detected' >&2
       exit 1
     fi
     if grep -Eq '(^| )docs(/|$)' <<<"$TREE_FILES"$'\n'"$HIST_OBJS"; then
       echo 'BLOCKED: internal docs/ detected' >&2
       exit 1
     fi
     git tag -a paper3-v3.0.0 "$PUBLIC_SHA" \
       -m "Paper 3 (Cycles 21-25): 110 Lean 4 theorems + empirical audits"
     TAG_SHA=$(git rev-parse --verify 'paper3-v3.0.0^{commit}')
     [ "$TAG_SHA" = "$PUBLIC_SHA" ]
     git push -u origin "$PUBLIC_SHA:refs/heads/<sanitized-public-paper3-branch>"
     git push origin paper3-v3.0.0
   )
   ```
2. **Palomar Registry Submission (NEW entry — do NOT pass `existing_id`):**
   - **Repository:** `https://github.com/rathmango/erdos-103`
   - **Commit SHA:** exact 40-character public commit SHA (`git rev-parse paper3-v3.0.0^{commit}`)
   - **Options JSON:**
     ```json
     {
       "comparator_config_path": "comparator_paper3.json",
       "formalization_metadata_path": "formalization_paper3.yaml",
       "authorization_relationship": "I am a responsible author or maintainer"
     }
     ```
3. **arXiv Submission (`math.MG`, cross-list `math.CO`, `math.OC`):**
   - Upload `paper3/erdos103_paper3_arxiv.tar.gz`.
   - Comments field: `15 pages, 3 figures, 2 tables; accompanied by 110 machine-checked Lean 4 (v4.36.0 + Mathlib) theorems verified across 6 kernel checks (distinct comparator targets from Companion Papers 1 and 2).`
