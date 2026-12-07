# Decision 011: Adopt `pub-protocol v0.1.0` in Two-Zone Clean-Room Mode for the Standalone `n = 11` DCG Manuscript

- Date (UTC): 2026-12-07T01:55Z
- Debate Log: `research/debates/006-cycle30-pub-protocol-adoption-abduction.md`
- Companion Verified Proof Scope: Audits 007 & 008 (`C035`–`C040` `[V]`)

## Decision

Install `pub-protocol v0.1.0` in its isolated virtual environment (`PYTHON_BIN=/opt/homebrew/bin/python3`, leaving `assay-protocol` and `palomar-preflight` untouched) and govern the standalone `n = 11` DCG/arXiv/Zenodo manuscript via the **Two-Zone `pub-protocol` Clean-Room Pipeline**:

1. **Zone 1 (In-Repo Drafting Subdirectory `paper_n11/`):**
   - Author manuscript, TikZ vector figures, classic BibTeX `.bib` + `.bib.lock.json`, and `paper_n11/pub.toml` (`unit_id = "erdos103-n11"`, `adapter = "generic_latex"`, `release_class = "paper"`, `export_mode = "clean-room-repo"`, `tier = 2`) with `[ssot.outputs]` scoped inside `paper_n11/` so Paper 1's root `CITATION.cff`, `formalization.yaml`, `README.md`, `Challenge.lean`, and `paper/` remain 100% untouched.
   - Read-only `assay` seal (`research/seals/007-cycle30-n11-paper-constants.seal.json`) feeds all exact `Decimal` directional macros (`generated/pub_macros.tex`), enforcing zero raw floats inside `% pub:claim-scope-start..end` and `<= 1920`-char arXiv abstract hypothesis parity.
   - Atomic pre-commit TeX build: `SOURCE_DATE_EPOCH=0 FORCE_SOURCE_DATE=1 tectonic --keep-logs --keep-intermediates` (classic BibTeX, zero `biber`, zero `gs`/EPS) guarantees fresh-build provenance for `main.pdf`, `main.log`, and `main.bbl` while matching `generic_latex`'s sanitized `tectonic` SHA-256 check (`sha_match: True` empirically verified).
2. **Zone 2 (Orphan Sibling Clean-Room Release Repository via `pub export`):**
   - `export_mode = "clean-room-repo"` materializes an allowlist-only orphan-history repository anchored by `.pub.provenance.json` (zero ancestor history, zero holdout/agent-doc exposure, zero automated `git rm`).
   - Run full `pub check --stage release` (`A0..A4`: TeX PDF SHA-256 parity, SSOT drift, claim parity, `qa_pdf` log/ink/page checks, `.bib.lock.json`, upstream SHA-256 provenance), blind `L3` manuscript audit (`pub audit-prep` / `pub audit-validate --require-cold --save`), and `convergence.py` materiality latching (blocking defects only, complete-snapshot final verification).
3. **Split Archival Packaging (Bit-Frozen `n = 11` Proof Artifacts):**
   - **Zenodo / Clean-Room Archive (`pub stage`):** includes the full paper + bit-frozen `proofs/n11_exact/n11_certificate.json.gz` (`22.95 MB`, SHA `7daa2ece...`) + `verify_n11_certificate.py` (`d856fec6...`) + `n11_verification_receipt.json` (`8b0d04b9...`), with extracted-copy SHA-256 + `python3 -B -I -S` replay check.
   - **arXiv Source Tarball (`mtime=0`):** deterministic allowlist tarball containing ONLY `paper_n11/` TeX + `.bbl` + `generated/pub_macros.tex` + vector figures + `anc/verify_n11_certificate.py` + Zenodo DOI/SHA-256 manifest (`< 1 MB`, avoiding arXiv's `85.93 MB` `.gz` decompression blowup).
