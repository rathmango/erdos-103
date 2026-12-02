# Paper 2 & Standalone Palomar Registration — Independent Preflight Audit

- **Target:** `release/paper2-c18` @ `d85e96173bd52b5ae1388845942956b71c950371` (parent: frozen Cycle 18 `08ebd98`).
- **Role:** Independent Verifier (Claude Opus), read-only. No repository file was modified (`git status` is clean). Build and comparator logs are in my session scratchpad.
- **as_of:** 2026-12-02. Toolchain `leanprover/lean4:v4.36.0`, Mathlib `v4.36.0`.

## Verdict: **PASS WITH MINOR PRE-REGISTRATION EDITS**

The formal package is sound. It builds cleanly, the 6-kernel comparator passes, it is disjoint from Paper 1, and the YAML matches the comparator exactly. What remains is a small set of documentation and citation edits, listed in §6 as **R1–R4** (required) and **O1–O9** (recommended). None of them changes a theorem statement.

| # | Check | Verdict |
|---|---|---|
| 1 | 6-kernel comparator & disjointness | **PASS** |
| 2 | `ChallengePaper2` / `SolutionPaper2` faithfulness & reviewability | **PASS WITH NOTES** (R3: disclose the `perim_le` hypothesis) |
| 3 | `formalization_paper2.yaml` schema & mechanics | **PASS WITH NOTES** (R1: wrong first author on one citation) |
| 4 | Manuscript, tarball & caveats | **PASS WITH NOTES** (R1, R2, R4) |
| 5 | Hygiene & readiness | **PASS WITH NOTES** (the SHA placeholder is expected; no leaks) |

---

## 1. 6-Kernel Comparator & Disjointness — PASS `[V]`

- **Diff scope.** `git diff 08ebd98..d85e961 --stat` touches exactly `lakefile.toml` (+8: two `lean_lib` entries), `ChallengePaper2.lean`, `SolutionPaper2.lean`, `comparator_paper2.json`, `formalization_paper2.yaml` and `paper2/{PALOMAR_SUBMISSION_GUIDE.md, erdos103_paper2.tex, erdos103_paper2_arxiv.tar.gz}`.
  - Zero changes to `Erdos103/*`, `Erdos103.lean`, `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, `experiments/` and `docs/`.
  - `git diff main..d85e961` on `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`, `LICENSE`, `lean-toolchain` and `lake-manifest.json` is empty, so the Paper 1 registration files are untouched.
- **Modules.** Relative to `main` (Paper 1 freeze `86b1e4d`, 17 modules), exactly **12 new modules** are added and none is modified:
  - `Eleven`, `HullDefectScaling`, `LatticeSecondOrder`, `PlateauCollapse`, `PlateauElimination`, `SecondOrderBounds`, `SharpOler`, `Tensegrity`, `Tensegrity2`, `Tensegrity2Local`, `UnifiedCaging`, `VoronoiPacking`.
  - They total **32,218 lines**, exactly as claimed.
- **Theorem disjointness.** `comparator.json` (25 names) and `comparator_paper2.json` (31 names) have **zero overlap**, and the Paper 2 list has no duplicates.
- **Build.** `lake build ChallengePaper2 SolutionPaper2` exits 0. The only warnings are the 31 expected `declaration uses 'sorry'` from `ChallengePaper2.lean`; `SolutionPaper2` produces no warnings.
- **Comparator.** `lake comparator --config comparator_paper2.json --paranoid --inadvisably-no-sandbox` exits **0** ("Your solution is okay!", 4 min 09 s).
  - All six kernel checks accept: Lean paranoid, `lean4lean`, `nanoda`, `con-leche` (53,298 declarations), `con-ron` (53,298 declarations), and Lean default.
  - Permitted axioms are exactly `[propext, Quot.sound, Classical.choice]`, and the comparator enforces that.

## 2. `ChallengePaper2.lean` / `SolutionPaper2.lean` — PASS WITH NOTES

- **Challenge file `[V]`.**
  - Imports Mathlib only (14 `public import Mathlib.*`); zero `Erdos103.*` imports.
  - 31 theorems with exactly **31 `sorry`s, all in proofs**. The 32nd textual hit is the docstring phrase "sorry-free". No `sorry` appears in any definition.
  - The core definitions (`Plane`, `IsSeparated'`, `separatedSets`, `IsMinimiser`, `Congruent`, `h`, `diamImage`, `minDiam`, `a2Vec`, `a2Lattice`, `IsTriangularLatticeSubset`, `planarLattice`, `covolume`, `IsLatticeSubset`, `diamHull`, `IsUnitSaturated`) match `Erdos103/Defs.lean` and Paper 1 verbatim.
  - The additional definitions (`unitNeighbors`, `diamPartners`, `incidentUnitEdges`, `diamEdges`, `BezdekFodor8.extremePts`, `BezdekFodor8.cyclicNext`, `IsRattlerPeelingSequence`, `Paper2.det2`) are certified identical to the solution's by the comparator.
- **Solution file `[V]`.**
  - `module; public import Erdos103` plus 7 wrappers. Zero `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `set_option`, `implemented_by` and `extern`.
  - Each wrapper's statement is the comparator-checked Challenge statement, and its proof calls the underlying `Erdos103.*` theorem directly.
  - Six wrappers unfold `secondOrderDefect` / `configSecondOrderDefect` into the explicit expression, which is definitionally equal and not weakened.
  - `Paper2.card_le_sharp_oler` unpacks `CyclicPoly` into its 8 fields and spells out `polyArea` and `polyPerim`. I checked against `VoronoiPacking.polyArea` and `polyPerim` that this is a faithful restatement.
- **Reviewer-risk finding (R3, required as a disclosure).** `Paper2.card_le_sharp_oler` carries `perim_le` as a **hypothesis**: Σ edge lengths ≤ 2mD·sin(π/2m) whenever every pairwise distance between extreme points is ≤ D. This is the Reinhardt perimeter bound inherited from the `CyclicPoly` structure.
  - It is true for every CCW convex enumeration; `BezdekFodor8.exists_cyclicPoly` builds enumerations that satisfy all eight hypotheses via `reinhardt_of_edge_angles`. So the theorem is non-vacuous and mathematically equivalent to Oler.
  - **As stated**, however, it is Oler's inequality *plus an extra, nontrivial geometric hypothesis*. An automated fidelity reviewer is likely to flag this, especially because `formalization_paper2.yaml` (`fidelity.divergences`) calls Pillar 1 "100% unconditional" and the tex says "Then unconditionally".
  - `perim_le` cannot be discharged inside `SolutionPaper2` without new Erdos103 lemmas: the edge-angle construction needs a `CyclicOrder` with polar data, or `cyclicPoly_edge_angles_public`, which itself takes a `CyclicPoly`.
  - **Minimal fix (required):** add one sentence each to the Challenge docstring, `fidelity.divergences`, and the tex Theorem 1.1 or a remark, stating that the compared statement includes the always-satisfiable Reinhardt perimeter hypothesis inherited from `CyclicPoly` and discharged for the canonical hull enumeration by `BezdekFodor8.exists_cyclicPoly`.
  - **Optional upgrade (O1):** add a 32nd companion theorem: for unit-separated A with `3 ≤ (extremePts A).card`, there exists an enumeration v satisfying all fields such that `|A| ≤ …`. Its proof is three lines (`exists_cyclicPoly` + `SharpOler.card_le_sharp_oler`) and needs no change to `Erdos103/*`. It gives a hypothesis-free Oler statement, at the cost of renumbering 31 → 32 everywhere.
- **Cosmetic.** The repeated `Nat.lt_of_lt_of_le (by decide : 0 < 3) hm` proof terms inside the statement are clutter, but harmless. At most they would draw an editorial nit; not worth changing before submission.

## 3. `formalization_paper2.yaml` — PASS WITH NOTES `[V]`

- **Parsing.** PyYAML 6.0.2 parses it. Its top-level keys are identical to Paper 1's v0.4 file (`version, project, classification, sources, related_formalizations, status, automation, fidelity, review`).
- **License.** `project.license = "Apache-2.0"` matches the root `LICENSE` (Apache License 2.0).
- **Main results.** All 31 `status.main_results[].declaration` entries match `comparator_paper2.json["theorem_names"]` **in exact name and order**.
  - Every entry has `comparator_config: "comparator_paper2.json"`, `sorry_count: 0` and the three standard axioms.
  - Every `file` actually declares that theorem (7 entries in `SolutionPaper2.lean`, 24 in the correct `Erdos103/*.lean` modules).
- **Related formalizations.** The entry for `PALOMAR-2026-11-30-000030` correctly distinguishes Paper 1 (25 theorems; v1.2.0 / Zenodo 10.5281/zenodo.24679838) as `independent`, and `formal-conjectures` as `adapts`.
- **Citations** (primary-source check this session, plus memory):
  - ✓ Oler, *An inequality in the geometry of numbers*, Acta Math. 105 (1961) 19–48.
  - ✓ Folkman–Graham, Canad. Math. Bull. 12 (1969) 745–752.
  - ✓ Groemer, Math. Z. 73 (1960) 285–294.
  - ✓ Schürmann, *On extremal finite packings*, DCG 28 (2002) 389–403.
  - ✓ Connelly–Whiteley, SIAM J. Discrete Math. 9(3) (1996) 453–491.
  - ✓ Donev–Torquato–Stillinger–Connelly, J. Appl. Phys. 95 (2004) 989–999.
  - ✓ Torquato–Stillinger, J. Phys. Chem. B 105 (2001) 11849–11853.
  - ✓ Erdős, Math. Pannon. 5(2) (1994) 261–269.
  - ✗ **R1:** *Minimal N-point diameters and f-best-packing constants in Rᵈ* is by **A. V. Bondarenko**, D. P. Hardin and E. B. Saff, Proc. Amer. Math. Soc. **142** (2014) **981–988**, arXiv:1204.4403. It is **not** "Sergiy V. Borodachov" (AMS record verified). The misattribution has propagated since Cycle 17, including earlier verifier reports and the docstrings of frozen `SecondOrderBounds.lean`.
  - `[U]` The specific claim that this paper "establishes 0 ≤ c_n ≤ 2" was not verified this session. Check the exact statement or soften it to "cf. [BHS14] for bounds on D_d(N)".
- **Minor (O2).**
  - `status.scope` and `fidelity` say "Theorems carrying h n < top are unconditionally non-vacuous at n in {3..7}". That is true for the n-indexed ones (`4 ≤ n` / `3 ≤ n` ones within 3..7), but not meaningful for `eventually_lattice_defect_gt_pow_five`, whose `h n < ⊤` sits inside an eventually-statement. Add "(except the eventual statement …)".
  - "Pillar 1 … 100% unconditional" must be qualified per R3.

## 4. Manuscript & Tarball — PASS WITH NOTES

- **Tarball / LaTeX `[V]`.**
  - `tar -tzf` shows a single file, `erdos103_paper2.tex` (32,691 B), byte-identical to `paper2/erdos103_paper2.tex`.
  - The source is pure ASCII. `\begin`/`\end` environments balance, all `\ref`/`\eqref` targets exist, all `\cite` keys have `\bibitem`s with none unused, and braces balance.
  - `pdflatex` is not installed locally, so compilation itself was not tested `[U]`. Run one `pdflatex` pass before uploading.
- **Theorem statements vs Lean `[V]`.** Theorems 1.1–1.7 match the Challenge/Lean statements, including the constants 2/√3, 1/2, 1, √3/2 + 3/(16 D(n)), 11/10, 10⁻⁵, 36|E|⁴, 576|E_diam|⁴, m ≥ 5, 1147/400 and 5 ≤ |E| ≤ 8. Also confirmed against the sources:
  - the n = 2 sharpness wording, attached only to 2B.1(a);
  - the `hnontriv` disjunction of the rattler lift;
  - the armchair construction (R ≥ 25,000; (2π/√3)R² + 16/(10⁵√3)·R);
  - the lattice collapse 4500·|S|^(−1/6) for |S| ≥ 2;
  - "covolume 0" appears only in part (3), where set-separation allows it. That is correct.
- **Empirical numbers vs `cycle18_h5_h4_audit.json`, `cycle18_c16_506_kick2_polished.json` and my Part B re-verification `[V]`:**
  - The seal disclosure (dbd0855; hashes 845d4f52…35be / 8bfb91fa…fc5b; 69/71 regression) is correct.
  - Tier-A table c_n values, S₁/E⁺, ε_max and monotonicity flags are correct for all rows **except R4a**: the C16 506 row shows S₁/E⁺ as "unknown", but Stage 2 succeeded there with **491 / 19**. Only the witness LP was `solver_unknown`.
  - 71 / 63 / 39 / 32 / 23 / 11 / 3 are all correct. c₅₀₆ = 0.248470776298486 (+0.007746) matches the archived JSON (rescaled 0.24847077629848613).
  - Part 3B 108/108, the N_gate winners (8/3/9/6 rattlers; n = 121 certified release ✓) and H4-Death are correct.
- **The 12 Part B §5 caveats:**

  | # | Caveat | Status |
  |---|---|---|
  | 1 | Effective seal `dbd0855` disclosed | ✓ |
  | 2 | `[V]`/`[E]` scope; E⁺ ±1 fragility | ✓ |
  | 3 | 506 / 4-of-6 post-hoc diagnostic marked outside the sealed counts | ✓ |
  | 4 | `infeasible_all_solvers` = 3 "not determinate rigidity" | ✓ |
  | 5 | [U] #8 near-miss | ✓ (wording fix R4b below) |
  | 6 | Provenance: 506 coordinates now archived ✓; certificate vectors not persisted (only hashes) | not disclosed (O5) |
  | 7 | H4-Death scoped `[E]` "best-of-6 … without claiming global minimality" | ✓ |
  | 8 | Descriptive jammed runs 91/73/97 listed | ✓, but the jammed n = 91 `curved_hex_ctrl` control (same c_n) and n = 91's N_exp exposure are not mentioned (O6) |
  | 9 | N_gate exposure "committed-archive [V]" | ✓ |
  | 10 | Part A docstring/hygiene notes applied in `08ebd98` | ✓ |
  | 11 | Oracle disclosure (n > 220 float pre-screen with rigorous margin; brute-force re-verification) | missing (O7) |
  | 12 | Supplemental 902 kept outside Tier A | ✓ |

- **R4b (wording).** "matching q(t) = κ*(1 + 1/D²) to 7 significant digits at n = 697 (…) and at n = 217 (…)" overstates n = 217.
  - The 7-digit match holds at **n = 697 only**, using the verifier's re-optimized κ* = 0.0017014. The sealed κ_best = 0.0015451 agrees with its own q to about 10⁻⁴ relative.
  - At n = 217, q(10⁻⁵) = 0.0025382 versus prediction 0.0025345, i.e. 0.15%.
  - Rephrase, e.g. "to 7 significant digits at n = 697 and within 0.2% at n = 217".
- **R2.** The bibitem `Schurmann2006` has the wrong title. Doc. Math. 11 (2006) 393–406 is Schürmann, *On packing spheres into containers (about Kepler's finite sphere packing problem)* (verified). Its content is containers in d ≥ 2, so the sentence "Non-lattice optimality … proved by Schürmann [2002, 2006], answering a question of Erdős" should cite 2006 as "see also".
- **R1** (tex side): the bibitem `BHS2014` author and pages, and the two in-text "Borodachov–Hardin–Saff" mentions (Remark 1.2 and the "Relation to prior work" remark).
- **Minor (O3).** The "3 zero-rattler `curved_hex_0` controls" are the C15 `curved_hex_0` runs at n = 127, 217 and 331. Calling them "controls" is loose (`r3_ctrl_*` are the labelled controls); say "`curved_hex_0` runs".

## 5. Hygiene & Readiness — PASS WITH NOTES `[V]`

- **Leaks.** No dispatch/session/task IDs, `structworker` handles, absolute `/Users`, `/private/tmp` or `file:///` paths, `.gemini` paths, or e-mail addresses appear in `ChallengePaper2.lean`, `SolutionPaper2.lean`, `comparator_paper2.json`, `formalization_paper2.yaml` or `paper2/*`. The only SHAs are the intentional seal identifiers in the tex (`dbd0855`, `f970933`, hash prefixes) and Paper 1's `86b1e4d3` in the guide.
- **Placeholder.** `PALOMAR_SUBMISSION_GUIDE.md` keeps the expected `<exact 40-char SHA>` placeholder. Fill it with the **final** commit after the R-edits, not `d85e961`.
- **Branch-wide, outside the Paper 2 files (O8).** The pushed branch also carries `docs/RESEARCH_PROTOCOL.md` (3 dispatch/terminal IDs), `docs/BRIDGE_THEOREM_PROOF.md` and early debate logs (IDs), and `docs/debates/cycle13_abduction_debate.md` (5 absolute `file:///Users/…` links). Paper 1 already published the same kind of material, so this does not block registration. Run `assay lint --git-history` and consider sanitizing before the push.
- **Provenance (O9).** `experiments/results/cycle18_c16_506_kick2_polished.json` gives `provenance.source_base_config = experiments/results/cycle16_large_n_results.json`. **That file does not exist**; the correct source is `cycle16_h5_scaling.json`, n = 506, `a2_disk_06`. Its `verifier_reproduction` also names a scratch script outside the repo (I7.c). Correct this in a follow-up commit, or add an erratum line in the tex; not blocking for Palomar.
- **`[L]`, not verified.** The guide's claim that Palomar keys a registration by `repo + NUL + project_path + NUL + comparator_config_path`. Confirm with Palomar documentation before relying on "no existing_id ⇒ new ID".
- **CI.** `.github/workflows/palomar-preflight.yml` only exercises `comparator.json` on `main`. That is fine: Palomar runs its own pipeline. Optionally add a `workflow_dispatch` variant with `comparator_config_path: "comparator_paper2.json"`.

## 6. Exact Edit List

**Required before registration.** These are docs/citations only; no statement changes.

- **R1.** Fix the BHS citation everywhere in the Paper 2 package: `formalization_paper2.yaml` sources entry and the tex `\bibitem{BHS2014}` (and ideally the key name). It should read **A. V. Bondarenko, D. P. Hardin, E. B. Saff**, Proc. Amer. Math. Soc. 142 (2014) 981–988, arXiv:1204.4403. Fix the in-text "Borodachov–Hardin–Saff" mentions too, and verify or soften the "0 ≤ c_n ≤ 2" attribution. (The frozen `SecondOrderBounds.lean` docstrings keep the old name; log an erratum for a later cycle.)
- **R2.** Fix the `Schurmann2006` bibitem title to *On packing spheres into containers (about Kepler's finite sphere packing problem)* and adjust its role ("see also").
- **R3.** Disclose the `perim_le` (Reinhardt) hypothesis of `Paper2.card_le_sharp_oler` in the Challenge docstring, YAML `fidelity.divergences`/`scope`, and the tex. Qualify "100% unconditional" / "Then unconditionally" accordingly.
- **R4.** In the tex, (a) correct the 506 row to S₁/E⁺ = 491 / 19, and (b) reword the "7 significant digits" sentence so it does not cover n = 217.
- **After the edits:**
  - rebuild `paper2/erdos103_paper2_arxiv.tar.gz`;
  - re-run `lake comparator --config comparator_paper2.json --paranoid` (docstring edits cannot change statements, but the rerun is cheap at about 4 min);
  - run one `pdflatex` pass;
  - record the final 40-character SHA in the guide.

**Recommended (non-blocking):**
- O1: the hypothesis-free companion Oler theorem.
- O2: YAML non-vacuity wording.
- O3: the "curved_hex_0 controls" wording.
- O4: optionally simplify `Nat.lt_of_lt_of_le` clutter. Low value.
- O5: one sentence noting that certificate vectors are reproducible but not persisted.
- O6: mention the jammed n = 91 control and that n = 91 is in N_exp.
- O7: an oracle-disclosure sentence (n > 220 float pre-screen plus brute-force re-verification).
- O8: branch-wide `assay lint` sanitization.
- O9: fix the polished-JSON provenance.

**Sources checked this session:**
- AMS, Proc. AMS 142(03): https://www.ams.org/journals/proc/2014-142-03/S0002-9939-2013-11657-6
- arXiv 1204.4403: https://arxiv.org/pdf/1204.4403
- Doc. Math. 11 (2006): https://emis.muni.cz/journals/DMJDMV/vol-11/14.html
- arXiv math/0506200: https://arxiv.org/abs/math/0506200
