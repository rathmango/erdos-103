# Debate 010: Independent Publication & Zenodo Release Architecture for `n = 10, 12, 13`

- **Date (UTC):** 2026-12-10
- **Protocol:** `AGENTS.md` Rule 1 (Strict Two-Stage Zero-Anchoring Abduction) & `assay` I3
- **Abduction Partner:** Fresh, uncontaminated Orca `antigravity` Carbon High worker (`--keep-open`)
- **Pinned Research Commit:** `10b6848` (`research/103-gpu`, post-`L3 xhigh` Audit `022` `VERDICT: PASS [V]`, `0` blockers)

---

## 1. Raw Verified Facts Sent in Stage 1 (Zero Lead-Proposed Options)

Only raw verified observations, proved theorem data, primary literature status, user freeze constraints, and `pub-protocol v0.1.0` mechanics were supplied to Stage 1:

1. **User-Approved Option 4 Freeze Scope (`2026-12-10`):** Freeze `n = 10, 12, 13` (`C068`–`C070` `[V]`, Audit `022`). Add zero new mathematical results; hold all $n \ge 14$, GPU, and Lean 4 work; keep frozen `paper_n11/`, `proofs/n11_exact/`, `Erdos103/`, `N11Gate2/`, and prior seals 100% untouched; clearly disclose overlap and dependency with companion `paper_n11`; never claim asymptotic Erdős #103 or #99 is solved; assert unit-triangle `#K_3` claims strictly within proved scope (especially continuum $n = 8, 11$); credit Hanchu Huang (Dec 2026) and prior candidate discoverers; stop at Human Gate before any external Zenodo/arXiv upload. User-supplied tentative (non-final) working title string: `"Exact Minimum Diameters and Unique Optimal Configurations of Ten, Twelve, and Thirteen Unit-Separated Planar Points"`.
2. **Verified Mathematical & Computational Facts (`C068`–`C070` `[V]`, Audit `022`):**
   - `n = 12`: $P_{12}(z) = z^2 - 10z + 13$ (deg 2, irreducible mod 5), $z_{12}^* = 5 + 2\sqrt{3}$, $D(12) = \sqrt{5 + 2\sqrt{3}}$, exact $\mathbb{Q}(\sqrt{3})$ realization, $h(12) = 1$, $|\operatorname{Sym}_{E(2)}(S_{12}^*)| = 6$ ($D_3$), 9 hull / 3 interior, 21 unit / 6 diam / 39 inactive ($d^2 \in [2, 4+2\sqrt{3}]$), min active degree 4, $z_0 = 0$, 7 unit $K_3$'s; `4x8` Grid B ($U = 2^{25}$, margin $6.60\%$), 75,114 $V_4$ `min_lex` roots, 89,824 leaves (`85,651` I / `456` C / `3,712` F / `5` L on `[5,0,0,0,0,0]`, $R_f = 1/100$), `0.309 MiB` gz, Python `-B -I -S` `10.0 s`, C++ O3 `5.27/6.95 MiB` RSS.
   - `n = 10`: monic deg-22 $P_{10}(z)$ (irreducible mod 5, 6 real roots, unique in bracket), $z_{10}^* \approx 7.713455164$, $D(10) \approx 2.777310779$, `17x17` Frame-0 rational Krawczyk ($\le 10^{-35}$) + square-root-free quadratic frame propagation + Kronecker RUR in $\mathbb{Q}[z]/(P_{10}(z))$, $h(10) = 1$ modulo $E(2)$, chiral $|\operatorname{Sym}_{E(2)}(S_{10}^*)| = 1$ (2 $SE(2)$ enantiomorphs), 8 hull / 2 interior, 13 unit / 5 diam / 27 inactive, min active degree 3, $z_0 = 0$, 2 unit $K_3$'s; `4x8` Grid B ($U = 2^{25}$, margin $14.88\%$), 61,726 $V_4$ `min_lex` roots, 328,224 leaves (`156,446` I / `42,142` C / `129,623` F / `13` L on `[3,3,1,4,2]`, $R_f = 1/500$), `6.524 MiB` gz, Python `76.4 s`, C++ O3 `6.48/9.59 MiB` RSS.
   - `n = 13`: monic deg-18 $P_{13}(z)$ (irreducible mod 23, 4 real roots, unique in bracket), $z_{13}^* \approx 9.930035789$, $D(13) \approx 3.151195930$, `7x7` symmetry-reduced Eisenstein Krawczyk + 25-edge polynomial-span echelon proof inside `23x23` Frame-0 Krawczyk + square-root-free quadratic frame propagation + Kronecker RUR in $\mathbb{Q}[z]/(P_{13}(z))$, $h(13) = 1$, $|\operatorname{Sym}_{E(2)}(S_{13}^*)| = 2$ ($\mathbb{Z}_2$ reflection), 9 hull / 4 interior, 19 unit / 6 diam / 53 inactive, min active degree 3, $z_0 = 0$, 2 unit $K_3$'s; `4x9` grid ($U = 9 \cdot 2^{25}$, margin $0.393\%$), 4,534,920 cliques -> 1,133,982 $V_4$ `min_lex` -> 132,528 post-2-sweep FBBT roots, 1,357,092 leaves (`893,895` I / `77,345` C / `385,829` F / `23` L on `[9,7,0,0,7,0]`, $R_f = 1/400$), `29.661 MiB` gz, Python `632.8 s`, C++ O3 `8.41/13.72 MiB` RSS.
   - Audit `022`: `175/175` attacking tampers rejected across all 5 verification modes (960 runs, 0 UBSan errors), `0/68` Huang false exclusions, independent third clean-room replay `0` failures, 8 non-blocking nits.
3. **Primary Literature & Companion `paper_n11/` Status:** Bateman–Erdős (1951), Bezdek–Fodor (1999, $n=8$ $\#K_3 \in \{0,1\}$), Jeong (2026, Lean 4 $n \le 8$, `10.5281/zenodo.24679838`), Friedman archive (Rechenberg 2006 for $n=12$; Cantrell Feb 2009 for $n=9,10,11,13$), Audet–Fournier–Hansen–Messine (2010, `10.1007/s11590-010-0185-y`), Huang (4 Dec 2026, `hexagon:2612.00404v1`, Zenodo `10.5281/zenodo.24812564`), frozen companion `paper_n11/` (Dec 7, 2026, prepared for *DCG*, no public DOI yet; proved $D(11)$, rigid $B_{10}^*$, $h(11) = \infty$, $\#K_3 \ge 1$ with 1 on open disk and 3 at $p_H$).
4. **`pub-protocol v0.1.0` Constraints:** Tier 2 `generic_latex` (`tectonic`, `pdftoppm`, `pdfinfo`), `export_mode = "clean-room-repo"`, SSOT unidirectional build, `.bib.lock.json`, blind cold L3 audit, total compressed certificates `36.494 MiB` (`< 50 MiB` per blob).

---

## 2. Independent Partner-Originated Stage 1 Outputs (Carbon High)

Carbon High independently generated five sets of competing proposals and mechanical catches:

1. **Title Candidates (`T0`–`T4`):**
   - Critiqued `T0` (tentative title) as SSOT-clean and discoverable, but slightly enumerative without signaling why `{10, 12, 13}` unify around rigid congruence uniqueness or qualifying $E(2)$ vs $SE(2)$ for chiral $n = 10$.
   - Proposed `T1` (*"Minimum Diameters of Ten, Twelve, and Thirteen Unit-Separated Planar Points: Exact Algebraic Realizations and Congruence Uniqueness"*), `T2` (chirality/rigidity framing — warned chirality only holds for $n = 10$), `T3` (computational/methodological *Math. Comp.* framing), and `T4` (landscape-completion framing — flagged high L3 overclaim risk due to external/unpublished dependencies).
2. **Venue & Citation Positioning (`V1`–`V4`, `B1`–`B2`):**
   - Flagged a **major editorial risk for `V2` (*DCG*)**: submitting `n = 10, 12, 13` to *DCG* days after frozen `paper_n11` invites an editorial merge/update request that violates the hard freeze constraint.
   - Proposed **`V1` (*Mathematics of Computation*, AMS)** as clean thematic split (`DCG` = qualitative $n=11$ continuum/core; `Math. Comp.` = high-degree deg-22/18 Kronecker RUR + dual zero-float exact verification).
   - Identified `bib_check.py`'s strict `doi`/`eprint` + recognized-source/signed-waiver lock and proposed `B1` (formal `@misc{Jeong2026n11}` with signed waiver + repo `eprint`, plus completely self-contained internal proofs of cone pruning and $z_0 = 0 \implies k = 0$ so zero logical proof dependency exists on unpublished `paper_n11`).
3. **Manuscript Architectures (`A1`–`A3`):**
   - Proposed `A1` (Unified Locks $\to$ $\mathbb{Q}(\sqrt{3})$ Warmup $n=12$ $\to$ High-Degree RUR/Krawczyk $n=10,13$ $\to$ Geometry/Chirality/$S_{10}^* \not\cong B_{10}^*$/Global Censuses & $2 \le n \le 13$ Synthesis $\to$ Dual Verifiers/TCB $\to$ Appendices A–C) over `A2` (strict numerical order) and `A3` (method-vs-theorem split).
   - Observed all coefficients of $P_{10}$ ($\le 3.45 \times 10^7$) and $P_{13}$ ($\le 9.80 \times 10^7$) fit verbatim in 3–4 line main-body displays, while Kronecker RUR numerators should stay bound via SHA-256 to the bit-frozen certificates rather than dumped as 400+ table rows.
4. **Claim-Hygiene & Structural Catches:**
   - **Symmetry-orbit explanation of frame-hit zeros:** `[5,0,0,0,0,0]` ($n=12$, $D_3$ transitive on 6 diameter edges), `[9,7,0,0,7,0]` ($n=13$, $\mathbb{Z}_2$ splits 6 diameter edges into 3 orbits), `[3,3,1,4,2]` ($n=10$, chiral $C_1$ leaves 5 distinct orbits).
   - **Non-hereditary core contrast:** $S_{10}^* \not\cong B_{10}^*$ (both $|\operatorname{Sym}| = 1$, yet distinct degree, contact counts, hull size, and $\#K_3$).
   - **Dimensional homogeneity:** Spec 008's $R_f \in \{1/100, 1/500, 1/400\}$ is in unit-diameter `[0,1]` scale (unlike `paper_n11`'s `[0,U]` integer scale).
   - **Audit 022 verifier bit-freeze (`N1`/`N3` vs `N2`):** Identified `cert_engine.cpp`'s 5 sibling `.hpp` headers (`gpu_certified/cpp/{exact_bigint,exact_kernel,highs_solver,json_arena}.hpp` + `gpu_certified/phase0/g1_int128_common.hpp`) and `gate0_n12_n10_n13_feasibility.json`.
5. **Anticipated Blind L3 Failure Modes (`FM-1`–`FM-8`):**
   - Alphabetic-only `_TEX_MACRO_RE = ^[A-Za-z]+$` (no digits in macro names); `arxiv_abstract <= 1920` chars with verbatim hypothesis tokens; `GenericLatexAdapter`'s strict L3 JSON keys (`outcome`, `checked_sections`, `primary_source_verified`); deterministic TikZ vector figures to prevent `ERR_DERIVED_FILE_DRIFT` on `committed_pdf_sha256`; two-tier Zenodo (`36.494 MiB` full certificates) vs lightweight arXiv tarball split.

---

## 3. Stage 2 Cross-Challenge & Converged Synthesis

### Lead Cross-Challenges Presented in Stage 2
1. Proposed hybrid title **`T1'`** (*"Exact Minimum Diameters of Ten, Twelve, and Thirteen Unit-Separated Planar Points: Algebraic Realizations and Congruence Uniqueness"*) placing *"Exact"* first and dropping the redundant second *"Exact"*, tested head-to-head against `T1` and `T0`.
2. Proposed omitting unverified `Daróczy-Kiss (2005)` from `references.bib` (secondary author-initial/title discrepancy between `G.` vs `E.` Daróczy-Kiss).
3. Proposed keeping Main Theorem 1.1 in numerical order `(a) n=10, (b) n=12, (c) n=13` inside §1 while retaining Architecture `A1`'s algebraic ladder (`§3 n=12 warmup -> §4 n=10,13 RUR/Krawczyk`), and verifying primary-source reflection symmetry of $S_9^*$ for exact chirality wording.
4. Proposed Option `N3` (100% bit-frozen Audit 022 files + portable stdlib `paper_n10_12_13/reproduce_verify.py`).
5. Requested mechanical verification of `pub export` / `[clean_room] source_repo` / `pub stage` / `assay lint --git-history` boundaries.

### Converged Stage 2 Verdict & Four Mechanical Locks (Carbon High + Lead Agreed)
1. **Title:** Converged on **`T1'`** as primary recommended title, with **`T0`** (user tentative title) documented as runner-up for the Human Gate report.
2. **Venue & Bibliography:** Converged on ***Mathematics of Computation* (AMS)** + arXiv (`math.MG` primary, `math.CO` secondary) + Zenodo; cite companion `paper_n11` via Option `B1` (`@misc{Jeong2026n11}` + signed waiver in `.bib.lock.json`) with 100% self-contained internal proofs in §2; **omit Daróczy-Kiss (2005)** from `references.bib`.
3. **Architecture & Chirality:** Converged on **`A1` with numerical-order Theorem 1.1**. Primary check on `papers_local/huang_2026/zenodo_v1/ppl083_results.json` (`nine.coordinates` over $\mathbb{Q}[z]/(P_9(z))$) and `Erdos103/BatemanErdos.lean` verified exact reflection symmetry of every unique minimizer for $2 \le n \le 7$ and $n = 9$, locking the airtight statement that $S_{10}^*$ is the smallest *unique* optimal configuration ($h(n) = 1$) that is chiral (noting $n = 8$ already contains chiral placements inside its $h(8) = \infty$ continuum).
4. **Bit-Freeze `N3` + Pre-Scan:** All 17 Audit-022 allowlist files pre-scanned with `0` hits against `pub` email/forbidden-pattern rules and `assay lint --strict-repo`.
5. **Four Mandatory Mechanical Locks:**
   - **Lock M1 (`[clean_room] source_repo`):** Set `source_repo = "../103-gpu"` and export to sibling directory `../erdos103-n10-12-13-clean-room` (never `/tmp` and never `"../erdos-103"`).
   - **Lock M2 (Out-of-Tree Temp Verification):** `reproduce_verify.py` must run C++ compilation and fresh `--receipt` emission strictly inside `tempfile.TemporaryDirectory()`, comparing all mathematical/hash/count fields (`tol = 0`, ignoring `elapsed_ms`) against bit-frozen receipts without mutating any tracked file.
   - **Lock M3 (Seal-Direct Hashing):** Verify SHA-256 directly against read-only `research/seals/009-spec008-n10-12-13-paper-constants.seal.json` (no drifting tracked `MANIFEST_SHA256.txt`).
   - **Lock M4 (Staged Archive Paths & Lint Hygiene):** `pub stage` writes deterministic `mtime=0` full Zenodo `.zip`/`.tar.gz` archives under gitignored `../erdos103-n10-12-13-clean-room/.pub-state/erdos103-n10-12-13/staged/`; write the separate lightweight `mtime=0` arXiv tarball inside the same gitignored `staged/` directory; use human-readable AI model family names in tracked prose/commits for `assay lint --git-history --strict-repo`.

---

## Execution Declaration (`AGENTS.md` §1.5)

Execution owner: Carbon High (swarm) — programmatic Seal `009` generation, `paper_n10_12_13/` charter/SSOT/bibliography/lockfile, four deterministic TikZ vector figures, *Mathematics of Computation*-grade `main.tex` & `main.pdf`, portable `reproduce_verify.py`, and draft DAG verification (`pub check --stage draft`), followed by Coordinator clean-room export, blind independent `L3 xhigh` audit, and `pub stage` Human Gate package.
