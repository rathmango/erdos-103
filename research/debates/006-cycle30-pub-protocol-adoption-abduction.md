# Debate 006: Blind Cross-Family Abduction on `pub-protocol` Adoption & Release QA Architecture

- Date (UTC): 2026-12-07T01:55Z
- Protocol: Two-stage blind cross-family abduction (`abduction-protocol` + `AGENTS.md` Rule 1), Mode `SEARCH`
- Phase-1 Brief Lint: `abduction_tool.py lint-brief --domain systems` -> `0 violations`
- Pooling & Anonymization: `abduction_tool.py pool` -> `POOL_CLEAN`, `seed = 327764104`, `4` cards, `0` redactions
- Unblinding Key (`scratch/cycle30_d006_p2_keymap.json`):
  - **Generator A (Carbon High):** authored `Card-2`, `Card-4`; critiqued `Card-1`, `Card-3`
  - **Generator B (Astra High):** authored `Card-1`, `Card-3`; critiqued `Card-2`, `Card-4`
- Round Workers: both Phase-1/2 generators operated under `0`-tool isolation and were cleanly released after Phase 2.

---

## 1. Phase-1 Unanchored Blueprints (Unblinded)

| Card | Author | Adoption Mode | Core Design |
|---|---|---|---|
| **Card-1** | Astra High | Full `pub-protocol` (`clean-room-repo`) | Tier `0 -> 2`, `generic_latex` with bounded log-retention adjustment, separate independent certificate-replay gate, isolated L3, convergence latch. |
| **Card-2** | Carbon High | Two-Zone `pub-protocol` (`paper_n11/` -> orphan `clean-room-repo`) | Draft in `paper_n11/` (`tier 0 -> 1`), export orphan `clean-room-repo` (`tier 2`, `generic_latex`), atomic `SOURCE_DATE_EPOCH=0 tectonic --keep-logs`, `.pub.provenance.json` lock on `22.95 MB` cert + `695`-line verifier, split Zenodo/arXiv packaging. |
| **Card-3** | Astra High | No `pub-protocol`; minimal release-local governance | Fresh allowlist release repo with bespoke local manifest, log-retaining Tectonic build, primary-source bib lock, explicit replay & L3 ledger. |
| **Card-4** | Carbon High | No `pub-protocol`; in-workspace Python `3.14` gate (`paper_n11/verify_release.py`) | Zero-install `~200`-line stdlib SSOT/QA/split-archive script inside `paper_n11/` with hard 2-round diff-scoped L3 latch. |

---

## 2. Phase-2 Non-Author Checkable Critiques

- **Astra High critiquing `Card-2` & `Card-4`:**
  - `Card-2` -> `SURVIVES` conditional on **fresh-build `.log` provenance** (ensuring committed `main.log` matches the actual `main.tex` + `main.pdf` built under `tectonic`, not a stale prior log), isolated output paths, and decoupling baseline release from optional bonus audits *(already settled by Audit 008 `PASS [V]`)*.
  - `Card-4` -> `SURVIVES` conditional on NOT hard-restricting Round 2 to Round-1 edited lines (a local TeX edit can break downstream pagination or abstract parity outside the diff!) and binding L3 approval to an immutable snapshot rather than a mutable working tree. Also notes one framework friction point does not prove a fresh bespoke `~200`-line gate is safer than tested `pub-protocol` validators.
- **Carbon High critiquing `Card-1` & `Card-3`:**
  - `Card-1` -> `BLOCKED` on patching `generic_latex` to pass mutable temp logs across `A0..A4` snapshot boundaries (prefer atomic committed `.log` + identical PDF SHA-256 verification), plus missing `tectonic --keep-intermediates` for `.bbl` retention and missing **split arXiv vs Zenodo packaging** (bundling `22.95 MB` `.json.gz` into arXiv risks `85.93 MB` AutoTeX decompression failure!).
  - `Card-3` -> `SURVIVES` only after building and negative-testing bespoke QA scripts (paying dual-repo overhead while discarding `pub-protocol`'s already-tested `Decimal` SSOT, raw-float ban, `<=1920`-char abstract parity, `pdftoppm` QA, and `convergence.py`!).

---

## 3. Empirical 0-Budget Discriminator Verification on `pub-protocol v0.1.0`

All three technical discriminators independently nominated by both generators were checked directly against `pub-protocol` source and this host's `tectonic 0.17.0_1`:
1. **Sanitized-env `tectonic` PDF SHA-256 parity & `.log` emission (`PASS`):** `generic_latex.py` preserves `HOME` in `_SAFE_TEX_ENV_KEYS`. Running `SOURCE_DATE_EPOCH=0 FORCE_SOURCE_DATE=1 tectonic --keep-logs m.tex` vs `tectonic m.tex` under the exact sanitized environment exited `0` on both passes with **`sha_match: True`** and a complete `2,268`-byte `m.log`!
2. **Zero collision with Paper 1 root files (`PASS`):** `ssot.py` lines `694–768` natively support `[ssot.outputs]` custom relative paths and `ssot.targets` subsets (e.g., placing all derived files under `paper_n11/` or the exported clean-room root, leaving Paper 1's root `CITATION.cff`, `formalization.yaml`, `README.md`, and `paper/` 100% untouched!).
3. **Zero ancestor-history conflict (`PASS`):** `dag.py` lines `739–764` skip `scan_repo_history_hygiene` on upstream history when `export_mode = "clean-room-repo"` and instead run `verify_upstream_provenance` against `.pub.provenance.json`.

---

## 4. Converged Synthesis (`Two-Zone pub-protocol Clean-Room Pipeline`)

Because `pub-protocol v0.1.0` passed **`3/3` host/topology discriminators unpatched** while already providing battle-tested `Decimal` SSOT, raw-float claim-scope scanning, `<=1920`-char abstract & hypothesis parity, `.bib.lock.json`, `pdftoppm`/`.log` physical QA, `convergence.py`, and orphan clean-room export, **adopting `pub-protocol v0.1.0` in Two-Zone Clean-Room Mode strictly dominates writing unverified bespoke QA scripts**, provided we enforce all four Phase-2 safeguards:
1. **Atomic Build Wrapper:** Generate `main.pdf`, `main.log`, and `main.bbl` atomically in a single clean pass (`SOURCE_DATE_EPOCH=0 FORCE_SOURCE_DATE=1 tectonic --keep-logs --keep-intermediates main.tex`, classic BibTeX, zero `biber`, zero `gs`/EPS, pure TikZ/PDF vector figures) right before committing each snapshot, closing Astra High's stale-log provenance attack.
2. **Strict Paper-1 & Holdout Isolation:** Draft under `paper_n11/` with custom `[ssot.outputs]` and `export_mode = "clean-room-repo"`; never touch Paper 1's root files or research git history.
3. **Split arXiv vs Zenodo Packaging:** Zenodo / clean-room repo bundles the bit-frozen `22.95 MB` `n11_certificate.json.gz` + `695`-line `verify_n11_certificate.py` + receipt (`< 50 MiB`); arXiv tarball bundles ONLY `paper_n11/` TeX + `.bbl` + `generated/pub_macros.tex` + vector figures + `anc/verify_n11_certificate.py` + Zenodo DOI/SHA-256 manifest (`< 1 MB`, avoiding `85.93 MB` unpacked arXiv blowup).
4. **Explicit Independent Certificate Lock + Full-Snapshot Cold `L3` Sign-Off:** Pin the bit-frozen certificate/verifier SHA-256s in a read-only `assay` seal feeding `pub_macros.tex`, verify extracted packaged copies byte-for-byte, and run cold `L3` sign-off on the complete immutable release snapshot (never diff-blind Round 2).
