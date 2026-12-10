<!-- Archived verbatim (with local workspace/scratch paths and session IDs sanitized for assay I7 compliance) from independent blind cold L3 xhigh sign-off audit (primary verifier: Claude Opus xhigh) on clean-room tree afc0775dda5fccbe26eb0d4aeb54afdcf6ebe9ae (HEAD d157a8a704d572d2febd8facd6eb2c58da2098ff, upstream source_repo_commit 26b80bf94a9b80a0ba5742130fe41758e6b57d9e). -->

# Cold L3 Final Sign-Off — erdos103-n10-12-13 clean-room release

- **Verifier:** `claude-opus-xhigh-l3-final-cold` (independent blind cold Orca session, primary Claude Opus xhigh)
- **Audited repository:** `<clean-room-repo>`
- **Pinned HEAD / tree (verified):** `d157a8a704d572d2febd8facd6eb2c58da2098ff` / `afc0775dda5fccbe26eb0d4aeb54afdcf6ebe9ae`
- **Mode:** blind, cold, primary sources only. No files under the upstream `research/debates/`, `research/decisions/`, `research/audits/`, `experiments/`, or any earlier `/tmp/l3_*` directory were opened. No tracked file in the clean-room or upstream repository was modified. All scratch work lives in `<l3-scratch>/`.
- **Date:** 2026-12-10

## Verdict

**OUTCOME: PASS. 0 blocking issues, 11 non-blocking notes.**

All seven mandatory passes pass. I re-derived every headline mathematical claim (polynomials, irreducibility, root isolation, 30- and 12-digit enclosures, exact Q(√3) coordinates, contact graphs, symmetry groups, #K3, inactive gaps, Lemma 2.4 slacks, clique censuses). The two independent verifiers accept all three certificates at `tol = 0` on this host. The non-exclusion check and the 8-class tamper suite pass. The PDF rebuilds byte-for-byte from the tracked sources. The clean-room working tree was unchanged by every reproduction command. The non-blocking notes are wording, cosmetic, host-dependent-measurement and documentation items. None affects a theorem, a proof step, or a certified constant.

---

## Pass 00 — derivation-composition: PASS

Read in full and re-derived by hand or exact arithmetic:

- **Lock 1 (grid normalization, Lemma 2.1).** I checked the diameter-anchor normalization to the integer grid (`U = 2^25` on the 4×8 grid, `U = 9·2^25` on the 4×9 grid) and the cutoff `L_n = floor(U²/z*)`. I checked the cell-exclusivity criterion Δx²+Δy² < L_n, the `ymax = 7/8` bound, and the 4×9 corner geometry (5317/5184, 65/648). I checked full-orbit V4 `min_lex` canonicalization and the orbit–stabilizer identity N1+2N2+4N4 = |C_k|.
- **Prop. 2.2 (interval/Farkas exclusion), Lemma 2.3 (anchor active cone), Lemma 2.4 (interval-tolerant local rigidity, q_e ∈ {8,2,0}), Thm 2.5 (zero-rattler global soundness, argmax-z0 argument).** I re-derived each inequality and matched it line by line against `verify_farkas_flat`, `verify_cone_flat`, `verify_local_flat`, and `verify_global_tree_exact` in `gpu_certified/phase1/verify_exact_cert.py`. In the integer 5-sweep FBBT (`propagate_5sweep_flat`) and the n=13 2-sweep pre-filter (`sweep_row_2sweep_flat`), outward rounding is correct: lower trims use ⌊√·⌋ and upper trims use ⌈√·⌉.
- **Lock 3, high-degree pipeline (Sec. 4).** I checked:
  - Rabin irreducibility, Sturm isolation and rational Krawczyk (17×17 at radius 1e-36 for n=10; 7×7 Eisenstein at 1e-38 plus 23×23 Frame-0 at 1e-30 for n=13).
  - The Eisenstein span echelon proof (25 edges) and the Kronecker RUR in Q[z]/(P_n).
  - The square-root-free quadratic frame propagation Ψ_f.
  - The C++ verifier B (`paper_n10_12_13/verify_exact_cert_streaming.cpp`), which mirrors these semantics with pure-integer `isqrt64_exact`.
- **Composition.** Locks 1–4 compose into Theorems 1.1/1.2 and Corollary 1.3 as stated. The trusted base (Table 3) lists exactly the pen-and-paper lemmas plus either verifier. The B&B search, HiGHS, PSLQ/LLL and the receipt `theorem` strings are correctly placed outside the trusted base.

Independent exact re-derivations (scripts in `<l3-scratch>/scripts/`):

| Check | Result |
|---|---|
| P10, P13 coefficients in main.tex vs certificate | identical |
| Rabin irreducibility (P10 mod 5, P12 mod 5, P13 mod 23) | irreducible |
| Sturm chain lengths / real-root counts | 23/19/3; 6/4/2 real roots |
| Unique root in coarse brackets (7.71,7.72), (9.93,9.94) and certificate brackets | yes; certificate bracket widths 1.19e-34 (n=10) and 2e-38 (n=13) |
| 30-digit and 12-digit D(n) enclosures (Thm 1.1, README, abstract, Table 2) | exact floor/+1 roundings of the certified brackets |
| Seal 50-digit z_lo / z_hi | floor/ceil of the certified brackets |
| `L_n = floor(U²/z*)` for n = 10, 12, 13 | matches certificate and seal |
| n=12 exact Q(√3) coordinates (Table 4) vs certificate | identical; 21 unit + 6 diameter edges; all \|Δ\|² exactly 1 or 5+2√3 |
| n=12 inactive squared distances | {2, 3, 2+√3, 4+√3, 4+2√3}, so gaps d²−1 ≥ 1 and D²−d² ≥ 1 exactly |
| n=12 symmetry | reflection (0 6)(1 3)(2 7)(4 8)(5 9) and rotation (0 2 3)(1 7 6)(4 8 11)(5 9 10); group order 6 = D3, transitive on the 6 diameter edges |
| n=12 Frame-0 = (w_k−w_0)/(w_11−w_0) | lies in ((1/26)Z[√3])², matches Table 4 |
| n=10 / n=13 colored contact-graph automorphisms | n=10 trivial (C1); n=13 exactly {id, (0 2)(3 4)(6 9)(7 8)(11 12)} (Z2) |
| n=13 reflection, exact | σ preserves all 78 squared-distance polynomials identically in Q[z]/(P13); v1, v5, v10 exactly collinear |
| #K3 | n=10: (2,3,5),(2,5,8); n=12: 7 listed triangles; n=13: (3,6,7),(4,8,9) |
| n=10/13 inactive gaps (seal) | n=10 min/max 1.5569343/7.6547191 (gaps 0.556934/0.058736); n=13 1.1421877/9.1387657 (0.142187/0.791270) |
| Chirality witness det(q4−q7, q5−q7) at n=10 | −0.1001 < −0.09 (nonzero, so chiral) |

## Pass 01 — dimensions-units: PASS

- Grid units are consistent throughout: integer U, squared-distance cutoffs L_n in U², R_f in Frame-0 units, and W_scale = 10^12 in Table 6.
- Squared diameters are distinguished from diameters everywhere: z* = D². Margins 14.8808 %, 6.5973 % and 0.39316 % were recomputed exactly; 1/z13 = 0.1007046.
- MiB conversions in the seal are internally consistent: raw 121.42 MiB and compressed 36.494 MiB = 6.524 + 0.309 + 29.661.
- Lemma 2.4 LHS_v = E_v + (R_f/W_scale)·Σ q_e w_{v,e} is dimensionless. I reproduced all 17 rows of Table 6 exactly: anchors, R_f, ⌈max LHS⌉, ⌊min slack⌋ and ⌊R_max⌋. max E_v ≈ 1e-11 ≤ 1e-9. Q0_sym width is 7.38e-38.

## Pass 02 — table-prose consistency: PASS (2 wording notes)

- **Table 1 (B&B census).** Every entry for n = 10, 12, 13 matches the certificates and seal.
  - Independent clique enumeration: n=10 has 28 valid cells, 54 incompatible pairs, 246,246 cliques and 61,726 canonical. n=12 has 299,728 / 75,114. n=13 has 30 cells, 30 incompatible pairs, 4,534,920 / 1,133,982, with orbit sizes {2: 504, 4: 1,133,478}, 1,008 σ_y-fixed cliques and 0 σ_x / σ_xσ_y-fixed cliques.
  - Leaf identities hold, e.g. 156446+129623+42142+13 = 328224 and depth-0 + nontrivial roots + internal splits = total leaves for every n (including the cited n=11 column: 71841+3949+801250 = 877040).
  - "L" hit vectors sum to 13 / 5 / 23. Section 6 totals are 1,775,140 leaves and 269,368 roots.
  - The prose ratios 3.7× / 9.8× / 95.35 % are correct.
- **Table 2 (landscape).** 12-digit lower truncations for n ≤ 8 recomputed: √2, φ, √((5+√5)/2), 2 and 1/(2 sin(π/14)). Degrees 1,1,1,2,2,1,3,13,22,4,2,18. h(n), symmetry groups and #K3 are consistent with the text and the cited sources.
- **Tables 4–6** match the certificates exactly. The Table 5 12-digit enclosures contain the Krawczyk boxes and are exact outward roundings. Edge lists, neighbour lists, degrees and hull/interior roles all match.
- **Table 3 and Sec. 6.2 vs harness and seal.** The following are consistent with `reproduce_verify.py` and Seal 009:
  - 12 sealed files plus 3 raw-JSON digests;
  - 68 = 4·(5+6+6) placements and 0/68 false exclusions;
  - 69 mutants, 345 rejections and 15 controls, 360 runs in total;
  - 15 tol=0 parity fields per certificate.
- **Macros and metadata.** All 155 `pub_macros.tex` constants trace to Seal 009 with the declared directional rounding, and no macro is undefined. The receipts equal the seal. The verifier line and byte counts match (1993 / 79,205 and 2921 / 128,151). ARXIV_METADATA reads "29 pages; 4 figures, 6 tables", and the PDF has 29 pages, 4 figures and 6 tables. `pub.toml`, `.zenodo.json`, `CITATION.cff` and `ORCID_WORKS_RECORD.bib` agree on title, version (1.0.0), license (Apache-2.0), author and ORCID. The `.zenodo.json` description equals `pub.toml` `metadata.description`.
- **Figures.** All three TikZ panels of Fig. 1 were checked against the certificates. Coordinates reproduce exactly 13U+5D, 21U+6D and 19U+6D edges: unit edges are within 1e-6 of 1, diameters within 1e-6 of D(n), and no other pair falls within 1e-5 of either. The numbers in Figs. 2–4 are consistent with the text.
- Notes N1 and N3 below are prose and formatting imprecisions. Neither changes any value.

## Pass 03 — citation fidelity: PASS (1 note)

- `references.bib` has 9 entries, `.bib.lock.json` has 9 entries and `main.bbl` has 9 `\bibitem`s. Every key is cited at least once; nothing is uncited or dangling. A fresh rebuild regenerates `main.bbl` byte-identically.
- I checked each entry against its primary registry:
  - Crossref: Audet–Fournier–Hansen–Messine, *Optim. Lett.* 4(4):585–595 (2010); Bateman–Erdős, *AMM* 58(5):306–314 (1951); Bezdek–Fodor, *JCTA* 85(1):105–111 (1999); Lubachevsky–Graham, *DCG* 18(2):179–194 (1997). Titles, authors, volumes, issues, pages and DOIs all match.
  - zbMATH: Zbl 0815.11002 is Erdős, "Some problems in number theory, combinatorics and combinatorial geometry", *Math. Pannonica* 5(2):261–269 (1994), which matches.
  - DataCite: Huang supplement concept DOI 10.5281/zenodo.24812564, with versions …565 and …4202 as cited. Jeong 2026 is 10.5281/zenodo.24679838 (v1.2.0, Palomar entry PALOMAR-2026-11-30-000030), which matches.
  - Hexagon: `https://hexagonmath.org/2612.00404v1` resolves (HTTP 200) to "The minimum diameter of nine planar points with pairwise distances at least one".
- **`Jeong2026n11`.** The entry carries a signed waiver (no DOI yet). The text uses it only for context: the Table 1/2 columns, Remark 1.4, the Sec. 5.3 synthesis and the open-problem discussion. The manuscript (§1 and README "Scope boundary") states explicitly that no proof of Theorems 1.1–1.2 or Corollary 1.3 depends on it. I confirmed this independence in the code: neither verifier reads any n=11 artifact.
- The citation contexts are appropriate. Lubachevsky–Graham is cited for the term "rattlers", Audet et al. and Huang for the n=14 upper bound, and Erdős 1994 for Problems #99 and #103.
- See note N7: the companion n=11 manuscript is not on the default branch of the cited repository URL.

## Pass 04 — scope-honesty synthesis: PASS

- **Title** is identical across main.tex, pub.toml, ARXIV_METADATA, .zenodo.json, CITATION.cff, ORCID record and the PDF Info dictionary. It claims only n ∈ {10, 12, 13}.
- **Abstract.** The arXiv abstract is 1,773 characters (≤ 1,920), and `pub.toml` equals `ARXIV_METADATA.txt` byte-for-byte. Every hypothesis appears in main.tex, pub.toml, ARXIV_METADATA and .zenodo.json: planar points, pairwise distance ≥ 1, minimal Euclidean diameter, and congruence modulo the full E(2) including reflections. All claims tokens in `pub.toml` appear in both abstracts.
- **#K3 across 2 ≤ n ≤ 13** is stated honestly:
  - n=8 is given as {0,1} with the configuration explained (cited);
  - n=11 is given as "≥ 1 (1 on disk; 3 at p_H)", and Table 3 lists the exact characterization of #K3 at uncertified n=11 boundary corners as not claimed;
  - n = 10, 12, 13 are certified (2, 7, 2 in every optimizer).
  The text explicitly says that whether #K3 ≥ 1 holds for all n ≥ 10, and Problem #99, remain open.
- **Non-claims** appear in Table 3 ("Explicitly Not Claimed"), §6 open problems, README and the abstract: no Lean 4 formalization of the n ∈ {10,12,13} trees, no D(n) or h(n) for n ≥ 14, and no asymptotic resolution of Erdős #99 or #103.
- **Metadata disclosure.** The receipt and certificate `theorem` strings and `elapsed_ms` are disclosed as uncertified or non-proof metadata in Table 3, Appendix C and the README.
- **AI disclosure** (p. 25 and the Statements section) names the assistants and their roles and states that the author takes responsibility. Funding and competing-interest statements are present.
- **Synthesis.** The claim "D(n) and h(n) known for all 2 ≤ n ≤ 13" is correctly attributed: n ≤ 9 to prior work, n = 11 to the companion manuscript, and n = 10, 12, 13 to this paper.

## core_math_manuscript: PASS

- **Theorem 1.1** (a–c): exact D(n), minimal polynomials, enclosures and h(n) = 1.
- **Theorem 1.2**: Sym_E(2) = C1 / D3 / Z2, contact graphs and K3 counts.
- **Corollary 1.3**: SE(2) chirality, h_SE(2)(10) = 2, and the #K3 statements.
- **Remark 1.4**: S10* ≇ B10*, which follows from the differing diameters, edge counts and hull counts.

Each of these follows from Sections 2–5 together with the certificates, and I re-derived each from primary data (Pass 00 table). The proofs of global soundness (Thm 2.5) and local uniqueness (Lemma 2.4) are complete and correctly instantiated. Verifier A matches the paper's inequalities exactly. Verifier B was reviewed for semantic equivalence and its pure-integer square root.

## core_reproducibility_hygiene: PASS (3 notes)

**Provenance and seal**

- HEAD and tree match the pinned SHAs.
- `.pub.provenance.json` lists 33/33 projected files with matching SHA-256; its upstream commit is `26b80bf…`. The only tracked file outside `.pub.lock.toml` is `.pub.provenance.json` itself.
- Seal 009: 12/12 entries match, plus 3/3 raw-JSON digests.

**Reproduction commands.** `git status --porcelain` read `?? .pub-state/` before, between and after both commands, both by default and with `--untracked-files=all`. No `__pycache__` or `.pyc` files and no ignored residue were left behind.

1. `python3 paper_n10_12_13/reproduce_verify.py --sizes 12,10 --non-exclusion --tamper-suite` returned **OVERALL PASS** (EXIT 0, 237 s, parent max RSS 1.00 GB):
   - Python n=12: 89,824 leaves, 10.54 s, 82.25 MiB;
   - C++ 18 threads n=12: 1.44 s, 6.00 MiB;
   - Python n=10: 328,224 leaves, 83.39 s, 381.05 MiB;
   - C++ n=10: 3.98 s, 8.88 MiB;
   - non-exclusion n=12: 24/24 (1 root, margin 51,322);
   - non-exclusion n=10: 20/20 (5 roots, margin 1,242);
   - tamper: 23/23 mutants (8/8 classes) × 2 modes rejected for each n; controls accepted; 0 crashes.
2. `python3 paper_n10_12_13/reproduce_verify.py --sizes 13 --skip-python --non-exclusion --tamper-suite` returned **OVERALL PASS** (EXIT 0, 348 s, parent max RSS 3.89 GB):
   - C++ 18 threads n=13: 1,357,092 leaves, 44.19 s, 14.05 MiB;
   - non-exclusion: 24/24 (3 roots, margin 33,233);
   - tamper: 23/23 rejected.
3. Additional Python Verifier A replay of n=13: `python3 -B -I -S gpu_certified/phase1/verify_exact_cert.py proofs/n13_exact/n13_certificate.json.gz --receipt /tmp/...` printed **PASS** (EXIT 0, 734.37 s, max RSS 1,564,229,632 B ≈ 1,491.8 MiB; the seal records 552.37 s and 1,540.58 MiB on the reference host). My receipt equals the shipped `proofs/n13_exact/n13_verification_receipt.json` on all 32 non-timing fields, ignoring `theorem` and `elapsed_ms`. `git status --porcelain` afterwards still read `?? .pub-state/`. Verifier A has therefore now accepted all three certificates on this host, and Verifier B has accepted all three as well.

**Deterministic PDF rebuild.** I extracted `paper_n10_12_13/` with `git archive` into `<l3-scratch>/rebuild/paper`, deleted `main.pdf`, `main.bbl` and `main.log`, and ran `SOURCE_DATE_EPOCH=0 FORCE_SOURCE_DATE=1 tectonic --keep-logs --keep-intermediates main.tex`. It exited 0. The rebuilt **`main.pdf` is byte-identical** to the tracked file (SHA-256 `6b900506…0f29`, 361,336 B), as are **`main.bbl` and `main.log`**. The log has no undefined references, no multiply-defined labels and no overfull boxes.

**PDF visual QA.** I rendered all 29 letter-size pages with `pdftoppm -png -r 150` into `<l3-scratch>/pdf_pages/` and inspected these pages:

- p1: title and abstract;
- p2–3: Thm 1.1 polynomial displays;
- p4: Fig. 1;
- p8: Fig. 2;
- p13: Fig. 3;
- p19: Fig. 4;
- p20: Table 1;
- p21: Table 2;
- p23: Table 3;
- p25: Table 4;
- p26: Tables 5–6;
- p27: Appendix C;
- p28–29: references and final page.

None shows clipping, overflow or overlapping text. Cosmetic items are listed as N4 and N10.

**Leak scan** (34 tracked files, the decompressed certificates, the PDF text and PDF strings):

- zero hits for `<home>/`, `/home/`, `gmail` or the private e-mail;
- PDF Info: Author "Mingyu Jeong", Creator "LaTeX with hyperref", no custom metadata;
- clean-room commit identity: `pub-protocol <pub-protocol@local.invalid>`;
- no audit, debate, decision, wave or blocker state in any tracked file. The only `L3` hits are TikZ node names and LaTeX3 lines in `main.log`.

---

## Non-blocking notes

- **N1 (wording, main.tex:283).** The text says "yielding N₂ = 504 σ_y-invariant 11-cliques". Under the paper's own orbit–stabilizer identity (line 290: N₁+2N₂+4N₄ = |C_k|), N₂ = 504 counts size-2 V4-orbits. The number of σ_y-invariant 11-cliques is 2N₂ = 1,008; I enumerated them independently. Suggested wording: "N₂ = 504 two-element V4-orbits (1,008 σ_y-invariant 11-cliques)". All census totals are unaffected (4·1,133,478 + 2·504 = 4,534,920; 504 + 1,133,478 = 1,133,982).
- **N2 (host-dependent measurement, §6.1 Verifier B).** The text states RSS "≤ 13.95 MiB across 1–18 threads" (`\PubConstCppMaxRss`). This run measured 14.05 MiB for C++ -O3 at 18 threads on n=13. Timings also vary by host (Python n=10 took 83.39 s here vs 63.42 s sealed). These are performance measurements, not mathematical claims. Consider phrasing them as "≈ 14 MiB on the reference host".
- **N3 (formatting, Table 1).** Thousands separators are inconsistent. The cited n=9 and n=11 columns use commas (63,492; 303,160) but the n=10/12/13 columns and the n=11 total-leaves cell (877040) do not.
- **N4 (cosmetic, Fig. 1(c)).** The dashed reflection axis runs through the v₁ label. The label stays legible.
- **N5 (code clarity).** The sealed header `gpu_certified/cpp/exact_kernel.hpp`, which Verifier B includes, contains code that Verifier B never calls:
  - a `double`-seeded integer square root with exact integer correction (the proof path uses `g1::isqrt64_exact` instead);
  - an n=11 routine, `verify_n11_core_and_frames`, whose header comment refers to `proofs/n11_exact/verify_n11_certificate.py`, a file that is not in the clean-room tree.

  In `verify_exact_cert_streaming.cpp` itself, `double` appears only in the wall-clock timer. So neither item contradicts "zero floating-point proof decisions" or the claim that the proofs are independent of n=11. A short comment would help future auditors.
- **N6 (reproduction coverage).** I re-executed the default modes:
  - Python and C++ -O3 at 18 threads for n=10 and n=12;
  - C++ for n=13, plus the separate Python n=13 replay;
  - non-exclusion 68/68;
  - tamper suite at 23 mutants × (2, 2, 1) modes.
  I did not re-run the full 5-mode / UBSan / 1–18-thread battery (360 runs, UBSan RSS 24.48 MiB). Those figures are accepted on the basis of Seal 009's internal consistency (69/345/15/360) and the harness code.
- **N7 (citation accessibility).** `Jeong2026n11` points to `https://github.com/rathmango/erdos-103`. That repository's default branch (`main`) does not contain `paper_n11/`: the GitHub API returns 404. The manuscript does exist at tag `n11-v1.0.0` and on branch `research/103-gpu`. Consider pinning the reference URL to the tag. The `.bib.lock.json` waiver covers the missing DOI.
- **N8 (README consistency).** `paper_n10_12_13/README.md` says "All 12 zero-HiGHS verification files are cryptographically sealed" but its SHA table has 8 rows: 3 .gz certificates, 3 raw JSON files and 2 verifiers. It omits the 3 receipts and 4 C++ headers that complete Seal 009's 12 entries. All digests shown are correct.
- **N9 (internal identifier).** The project-internal label "Spec 008" appears in comments and error strings of the sealed verifiers and in the schema ID `erdos103_spec008_exact_certificate_v1`. It is benign and exposes no governance state, but readers have no referent for it. Changing it would require re-sealing, so leave it as is or add a gloss in Appendix C.
- **N10 (layout).** Table 3 sits alone on a float page (p. 23) with large vertical whitespace. This is acceptable and purely cosmetic.
- **N11 (wording, §5.3 item 1).** "Multiplicity alternates h(7)=1, h(8)=∞, h(9)=1, h(10)=1, …" includes consecutive 1s, so "alternates" is loose. "Oscillates" (the heading's own word) fits better.

Each note is filed in the JSON under the materiality categories `nit`, `style` or `formatting_preference`, with severity `non_blocking`. None falls in a blocking category.

## Machine validation

I ran `pub --repo . --manifest paper_n10_12_13/pub.toml --json audit-validate .pub-state/erdos103-n10-12-13/l3_final_cold_signoff.json --require-cold` without `--save`, so it was a read-only check. It returned `passed: true`, `outcome: pass`, `blocking_issues: []` and `diagnostics: []`. Afterwards the clean-room HEAD and tree were unchanged (`d157a8a…` / `afc0775d…`) and `git status --porcelain` still read `?? .pub-state/`.

## Artifacts

- JSON verdict: `<clean-room-repo>/.pub-state/erdos103-n10-12-13/l3_final_cold_signoff.json`
- Scratch (scripts, logs, renders, rebuild): `<l3-scratch>/`
