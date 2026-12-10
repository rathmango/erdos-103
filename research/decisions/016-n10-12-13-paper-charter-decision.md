# Decision 016: Publication Charter & Clean-Room Zenodo Release Design for `n = 10, 12, 13`

- **Date (UTC):** 2026-12-10
- **Source Debate:** [010-n10-12-13-paper-and-zenodo-abduction.md](../debates/010-n10-12-13-paper-and-zenodo-abduction.md) (Converged Stage 2)
- **User Authorization:** Option 4 approved (`2026-12-10 08:53 KST`) — freeze verified `n = 10, 12, 13` (`C068`–`C070` `[V]`, Audit `022`), zero new math, hold $n \ge 14$ / GPU / Lean 4, keep `paper_n11/` & frozen `n = 11` artifacts untouched, stop at Human Gate before any external upload.

---

## Converged Decisions

1. **Publication Unit & Title:**
   - **Unit ID / Directory:** `unit_id = "erdos103-n10-12-13"` in `paper_n10_12_13/` (`tier = 2`, `adapter = "generic_latex"`, `release_class = "paper"`, `export_mode = "clean-room-repo"`). Root `.pub.lock.toml` and `paper_n11/` remain 100% untouched.
   - **Recommended Title (`T1'`):** *Exact Minimum Diameters of Ten, Twelve, and Thirteen Unit-Separated Planar Points: Algebraic Realizations and Congruence Uniqueness* (with user's tentative title `T0` recorded as runner-up in the Human Gate report for final user sign-off).
2. **Venue & Archival Targets:**
   - **Primary Journal Target:** *Mathematics of Computation* (AMS) — clean thematic separation from companion frozen `paper_n11` (*Discrete & Computational Geometry*).
   - **Preprint & Permanent Archive:** arXiv (`math.MG` primary, `math.CO` secondary) + Zenodo archival deposit (full `36.494 MiB` certificate trio + dual verifiers + reproduction harness), stopped at Human Gate 2 (`pub stage`, zero external upload).
3. **Manuscript Architecture (`A1` with Numerical-Order Main Theorem 1.1):**
   - **§1 Introduction & Main Results:** Theorem 1.1 in numerical order `(a) n = 10`, `(b) n = 12`, `(c) n = 13` (full monic minimal polynomials $P_{10}, P_{12}, P_{13}$ verbatim); Theorem 1.2 (symmetry groups $C_1, D_3, \mathbb{Z}_2$, $E(2)$ vs $SE(2)$ chirality at $n = 10$, non-hereditary contrast $S_{10}^* \not\cong B_{10}^*$); Corollary 1.3 (exact `#K_3` counts `2, 7, 2` and strict $2 \le n \le 13$ Erdős #99 table preserving `n = 8: {0, 1}` and `n = 11: >= 1 (1 on open disk, 3 at p_H)` with explicit asymptotic non-claims); transparent attribution to Bateman–Erdős (1951), Bezdek–Fodor (1999), Rechenberg (2006) & Cantrell (2009) via Friedman's archive, AFHM (2010), Jeong (2026 Lean 4 $n \le 8$), Huang (Dec 2026), and companion `paper_n11` (`Jeong2026n11` with signed `.bib.lock.json` waiver; Daróczy-Kiss 2005 omitted for lack of primary-source consistency).
   - **§2 Unified Global Certification Framework (Locks 1, 2, 4 & $z_0 = 0$):** Self-contained proofs of diameter normalization, $4 \times 8$ vs $4 \times 9$ cell-exclusivity grids, parity-safe full-orbit $V_4$ `min_lex` + exact 2-sweep FBBT, integer interval/Farkas/scale-free cone leaves, $z_0(S_n^*) = 0 \implies k = 0$ global soundness (zero logical dependency on unpublished `paper_n11`), and unit-diameter `[0,1]`-scale interval-tolerant Lemma 3.1 ($q_e \in \{8, 2, 0\}$).
   - **§3 Exact Closed-Form Warmup ($n = 12$):** Pure $\mathbb{Q}(\sqrt{3})$ coordinates, outer-radical cancellation, $D_3$ symmetry transitivity, exact inactive bounds $d^2 \in [2, 4 + 2\sqrt{3}]$.
   - **§4 High-Degree Single-Root Algebraic Certification ($n = 10$ deg 22 and $n = 13$ deg 18):** Rabin mod-$p$ irreducibility ($p = 5, 23$), Sturm isolation, Frame-0 rational Krawczyk (`17x17` for $n=10$; `7x7` Eisenstein lift + 25-edge polynomial-span echelon proof inside `23x23` Frame-0 Krawczyk for $n=13$), Kronecker RUR in $\mathbb{Q}[z]/(P_n(z))$ inside $Q_0^*$, and square-root-free quadratic frame propagation proving single-root congruence uniqueness ($h(n) = 1$).
   - **§5 Geometry, Chirality, $S_{10}^* \not\cong B_{10}^*$, Global Censuses, and Symmetry-Orbit Frame Hits:** Comparative geometric/combinatorial analysis, full B&B censuses, explanation of `[5,0,0,0,0,0]` / `[3,3,1,4,2]` / `[9,7,0,0,7,0]` via symmetry orbits on diameter edges, and $2 \le n \le 13$ synthesis.
   - **§6 Dual Independent Verifiers, Trusted Computing Base, Tamper Audits, and Open Problems.**
   - **Appendices A–C:** Exact $\mathbb{Q}(\sqrt{3})$ table for $S_{12}^*$; full contact-graph adjacency tables, certified Frame-0 coordinate enclosures, and frame-slack tables for $S_{10}^*, S_{12}^*, S_{13}^*$; certificate schema `erdos103_spec008_exact_certificate_v1` and SHA-256 provenance.
4. **Vector Figures (4 Deterministic Programmatic TikZ Figures):**
   - `fig_minimizers_triptych.tex`, `fig_n10_chirality_and_b10_contrast.tex`, `fig_grid_4x8_vs_4x9_fbbt.tex`, `fig_locks_verification_dag.tex`.
5. **Bit-Freeze & Clean-Room Packaging Locks (`N3`, `M1`–`M4`):**
   - Keep all 17 Audit-022 proof/verifier files 100% byte-frozen at commit `10b6848`.
   - Generate read-only paper-constants seal `research/seals/009-spec008-n10-12-13-paper-constants.seal.json` programmatically (zero IEEE floats, alphabetic-only `\PubConst...` macros).
   - Ship portable stdlib `paper_n10_12_13/reproduce_verify.py` hashing directly against Seal `009` and compiling/comparing fresh receipts strictly inside `tempfile.TemporaryDirectory()` (`git status` stays clean).
   - Set `[clean_room] source_repo = "../103-gpu"` and export clean-room orphan repo to `../erdos103-n10-12-13-clean-room`; run cold release DAG, blind clean-room `L3 xhigh` audit, and `pub stage` (writing full Zenodo `.zip`/`.tar.gz` + separate lightweight `mtime=0` arXiv tarball under gitignored `.pub-state/erdos103-n10-12-13/staged/`), stopping before Gate 2 (`pub publish`).

---

## Execution Declaration (`AGENTS.md` §1.5)

Execution owner: Carbon High (swarm) — Seal `009` generation, `paper_n10_12_13/` charter/SSOT/bibliography/lockfile, four deterministic TikZ vector figures, *Mathematics of Computation*-grade `main.tex` & `main.pdf`, portable `reproduce_verify.py`, and draft verification (`pub check --stage draft`), followed by Coordinator clean-room export, blind independent `L3 xhigh` audit, and `pub stage` Human Gate package.
