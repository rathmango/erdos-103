# GitHub Release, Zenodo DOI Versioning, and ORCID Sync Guide — Paper 3 (`paper3-v3.0.0`)

> **Important:** Do **not** execute external pushes or depositions until the independent adversarial audit passes and the author explicitly approves publication.

## 1. Holdout-Safe Public GitHub Release (`paper3-v3.0.0`)

1. **Holdout & Hygiene Firewall Check (Mandatory Before Tagging or Public Push):**
   Because `experiments/results/cycle19_witnesses_and_coords.json.gz` is tracked in local git history from Cycle 19 (`confirm_peeks = 1`) and internal `docs/` files record session orchestration metadata, pushing `rathmango/release-paper3-c25` verbatim or tagging local `HEAD` would expose restricted paths. While `N_CONFIRM` remains sealed, prepare `<SANITIZED_PUBLIC_COMMIT>` from an explicit reviewed inclusion allowlist (never a single-path denylist), or export a committed public source archive directly from `<SANITIZED_PUBLIC_COMMIT>`:
   ```bash
   git archive --format=tar.gz --output=erdos-103-paper3-public-source.tar.gz \
     <SANITIZED_PUBLIC_COMMIT> \
     LICENSE Erdos103 Erdos103.lean Challenge.lean Solution.lean \
     ChallengePaper3.lean SolutionPaper3.lean \
     comparator_paper3.json formalization_paper3.yaml \
     lakefile.toml lake-manifest.json lean-toolchain CITATION.cff paper3
   ```
2. Verify `<SANITIZED_PUBLIC_COMMIT>`'s reachable tree (both required public files and absence of restricted paths) and object history **before** creating any local tag, then pin `paper3-v3.0.0` explicitly to that verified commit (never bare `HEAD`), verify the peeled tag target, and only then push:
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
       -m "Project 103 — Paper 3 (Cycles 21-25, 110 Lean 4 theorems)"
     TAG_SHA=$(git rev-parse --verify 'paper3-v3.0.0^{commit}')
     [ "$TAG_SHA" = "$PUBLIC_SHA" ]
     git push -u origin "$PUBLIC_SHA:refs/heads/<sanitized-public-paper3-branch>"
     git push origin paper3-v3.0.0
   )
   ```
3. Create a GitHub Release from tag `paper3-v3.0.0` titled:
   `Paper 3 (v3.0.0): Two-Sided Bulk Hexagonal Crystallinity, Micro-Gap-Immune Contact Planarity, Symmetry/Topological Rigidity, and Exponential Pocket-Switch Multiplicity for Erdős Problem #103`
4. Attach the verified Paper 3 release artifacts (none of which contain holdout data):
   - `paper3/erdos103_paper3.pdf`
   - `paper3/erdos103_paper3_arxiv.tar.gz`
   - `paper3/erdos103_paper3_repro_bundle.tar.gz`
   - `paper3/formalization.yaml`
   - `paper3/SHA256SUMS.txt`

## 2. Zenodo New-Version Deposition (Concept DOI `10.5281/zenodo.24666419`)

Zenodo supports two distinct ingestion mechanisms with different schemas:

1. **GitHub–Zenodo Automatic Webhook (`CITATION.cff` / root `.zenodo.json`):**
   - When triggered by a GitHub Release, Zenodo's webhook ingests root `CITATION.cff` (`version: "3.0.0"`) unless overridden by a root `.zenodo.json` (which uses Zenodo's unwrapped legacy GitHub schema and does **not** automatically read `paper3/zenodo_metadata.json`). Note also that a GitHub webhook archives the full tagged repository tree, so use it only on a holdout-sanitized public tag.
2. **Zenodo Deposit REST API (`PUT /api/deposit/depositions/:id`) or Web Deposit Editor (`paper3/zenodo_metadata.json`):**
   - Create a new version draft from the existing record family (`10.5281/zenodo.24666419`) via Zenodo's native **New version** action (`POST /api/deposit/depositions/:id/actions/newversion`), which links the concept DOI automatically (do **not** send `isVersionOf` inside `related_identifiers`, as Zenodo's legacy deposit vocabulary rejects `isVersionOf`).
   - Upload the standalone Paper 3 artifacts (`erdos103_paper3.pdf`, `erdos103_paper3_arxiv.tar.gz`, `erdos103_paper3_repro_bundle.tar.gz`, `formalization.yaml`, `SHA256SUMS.txt`) and submit the wrapped `{"metadata": ...}` payload in `paper3/zenodo_metadata.json`:
     - **Creator:** Mingyu Jeong (`ORCID: 0009-0004-7781-2004`)
     - **Version:** `paper3-v3.0.0`
     - **License:** `Apache-2.0`
     - **Related Identifiers (Deposit REST / Web Form):**
       - Companion Paper 1: `10.5281/zenodo.24679838` (`references`, Palomar `PALOMAR-2026-11-30-000030`)
       - Companion Paper 2: `10.5281/zenodo.24742542` (`references`, `paper2-v2.0.0`)
       - Public software repository: `https://github.com/rathmango/erdos-103/tree/paper3-v3.0.0` (`isSupplementedBy`, indicating this publication is supplemented by the repository)

## 3. ORCID Record Verification (`0009-0004-7781-2004`)

1. Ensure Zenodo–ORCID auto-update is authorized on `https://orcid.org/0009-0004-7781-2004` so the minted Paper 3 version DOI appears automatically under **Works**.
2. Once the standalone Palomar ID and arXiv identifier are assigned, add both external identifiers to the Zenodo record and ORCID work entry.
