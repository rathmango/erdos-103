# Audit advisories and documentation errata

The eight independent L3 audits of this formalization (`research/audits/024` … `031`) found
**0 blockers** and **74 non-blocking advisories**:

| Audit | 024 | 025 | 026 | 027 | 028 | 029 | 030 | 031 |
| :-- | --: | --: | --: | --: | --: | --: | --: | --: |
| Advisories | 12 | 10 | 8 | 8 | 9 | 10 | 10 | 7 |

None of them affects soundness or the compared statements. They fall into five groups:

* documentation, 11;
* code hygiene, 22;
* reproduction tooling and platform, 15;
* interface notes for later milestones, 17;
* audit procedure, 9.

This release does not edit any audited Lean source or audited document, so that the released
files are byte-identical to the audited ones (see `SHA256SUMS`). The documentation errata
are therefore recorded here instead.

## 1. Documentation errata (still present in the released files)

| ID | Location | What the text says | Correct reading |
| :-- | :-- | :-- | :-- |
| 027-ADV-1 | `N13Cert/Candidate.lean:159`, `:170` | "The 13 unit edges …", "The 5 diameter edges …" | `S13` has **19** unit edges and **6** diameter edges (`unitEdges13`, `diamEdges13` in `N13Cert/Data.lean`). The theorems quantify over these lists, so only the docstrings are wrong |
| 027-ADV-1 | `N13Cert/Tamper.lean:11` | `gen_n13_12_13/n13_lock4_diff.py` | The script is `gen_n10_12_13/n13_lock4_diff.py` |
| 031-1 | `N101213RootSound/Inst13.lean:13-14` | "The root layer of `n = 13` has `root_sweep = 1` (narrowing sequences, ISA 6.3)" | The `n = 13` slice uses the core-table root layer (`root_sweep = 2`, ISA §6.5–6.6). Its root-layer theorem is `N101213CoreRootSound.n13_rootLayer`. The same earlier plan is described in `N101213RootSound/README_M3c_root.md:384,395` |
| 026-ADV-1 | `N10Cert/README_M4a.md:440` | `enclosureCheck10_true` depends on `[propext]` | It depends on `[propext, Classical.choice, Quot.sound]` (re-checked for this release). All three are standard axioms |
| 029-A1 | `gen_n10_12_13/ISA.md` §3, §4.1 | a word is `< 2^60`; a key is `4k` naturals of 32 bits | The Lean decoder does not reduce the top field of a box or key modulo `2^32` (`N101213VM/Basic.lean:240-252`), and it does not reduce the third word of a 180-bit block modulo `2^60` (`N101213VM/VM.lean:707-711`). An oversized word is rejected by the payload-width checks. An oversized key field decodes to a coordinate `≥ 2^32` instead of being rejected. Soundness holds for any decoded box (audit 029, A1) |
| 029-A2 | `gen_n10_12_13/ISA.md` §4.5 | `DELEGATE` compares "all `4n` naturals" | The Lean VM compares all 16 point slots (64 naturals) with `stateEq` (`N101213VM/VM.lean:345`). Slots `≥ n` are never modified, so this check is at least as strict as the ISA's |
| 029-A3 | `gen_n10_12_13/results/n12_b1000_emulate.json` | no `scope` and `roots_covered` keys | The file predates these two keys of `emulate.py`. Regenerating it gives `"scope": "full"`, `"roots_covered": 75114`, and every other key is equal except timing (audit 029). Six other early `*_emulate.json` files lack the same two keys |
| 024-5 | `N101213Core/README_M2.md:412` | `hSact` is "an extra explicit hypothesis …, i.e. `z0(S*) = 0`" | `hSact` asks only that every candidate vertex has an active (unit or diameter) partner. This is deliberately weaker than the paper's "minimum active degree ≥ 3", and the global soundness theorem uses nothing more |
| 024-10 | `N101213Core/README_M2.md:429-432` | describes `GridEquiv` and `IsFrameOf` | The paper's "isometric `V₄`-image" corresponds to `GridEquiv` together with `Admissible`. `FrameIdentified` and `GridEquiv` are statements about distance matrices; congruence of point sets is recovered in `N101213Core/Congruence.lean` |

Three further documentation advisories were already resolved before this release:

* 025-ADV-1 was fixed in commit `8c8989e`.
* 028-1 and 028-2 are answered by `N101213RootSound/README_M3c_root.md` §7–8 and
  `N101213CoreRootSound/README_M5c_root.md`.

## 2. Other notes for readers of the sources

* **Generated auxiliaries and macros.** Lean generates `unsafe` and `partial` auxiliary
  constants for the inductive types (`*.ctorIdx._impl`, `*._unsafe_rec`). No source file in
  the closure contains `unsafe`, and no theorem refers to these constants (audits 030-A2, 031-3). The
  macro `hex_pack!` acts at elaboration time only: it turns the packed word literals of the
  generated shards into `Nat` literals (031-4).
* **Benchmark challenges.** `N10Replay/Bench/`, `N12Replay/Bench/` and `N13Replay/Bench/`
  contain comparator benchmarks from the development milestones. Their `Challenge.lean` files
  contain the comparator's `sorry` placeholder. They are not imported by any final theorem or
  by `N101213Release/Solution.lean` (031-6).
* **Import breadth.** `N10Final` and `N12Final` import library roots, so their import
  closures contain the tamper-test modules and the instances for other sizes (029-A8, 030-A3).
  This affects build time only.
* **Long lines.** Some lines exceed 120 characters, all in the frozen `Erdos103/` files
  outside the closure, in one generated tamper file, and in markdown tables (029-A6, 030-A1,
  024-12, 026-ADV-2).
* **Internal references.** Docstrings that cite "Decision 017" or "Decision 018" refer to
  `research/decisions/017-lean4-n10-12-13-formalization-architecture.md` and
  `research/decisions/018-lean4-n10-12-13-covering-tree-regeneration.md`. Audit reports that
  cite `0xx-l3-scratch/<Name>.lean` refer to `<Name>.lean.txt`
  (`research/audits/SCRATCH_LEAN_FILES.md`).
* **Reproduction.** `lake comparator` sandboxes with `bwrap`, which is Linux-only. On macOS it
  must run with `--inadvisably-no-sandbox` (029-A7, 030-A6). The covering-tree search in
  `regen.py`/`coretable.py` needs `highspy` and `numpy`. The auditors did not rerun that
  search, but they reproduced every later step byte for byte (030-A4, 031-5). `emulate.py`
  writes `roots.bin` and `trace_*` files into the build directory it reads (030-A5).
* **Statements not ported.** The reference verifier's Rabin irreducibility test, its Sturm
  counts, its Krawczyk steps and its degree bound on `NX_i` are not ported to Lean. The Lean
  statements do not need them (027-ADV-6). Lean proves that `L13 ≤ U13²/z13` but not that
  `L13` is maximal, which soundness does not need (027-ADV-5).

The full text of every advisory is in the audit reports.

## 3. Reading notes added at release (not audit advisories)

The first two notes come from a wording review of the release documents, and the third from the
Palomar Registry's editorial review. They are not among the 74 audit advisories, and none of
them changes any statement or proof.

* **Lemma numbering.** In the manuscript released on Zenodo (`10.5281/zenodo.25035738`), the
  local-rigidity lemma is **Lemma 2.4** (*Unit-scale interval-tolerant local rigidity*). The
  Lean sources call it "Lemma 3.1": the files `N101213Core/Lemma31.lean`, `Lemma31Int.lean`,
  `Lemma31Fast.lean`, names such as `Frame31`, and docstrings and comments in `N101213Core`,
  `N101213Sound`, `N1{0,2,3}Cert` (for example `N101213Core/Lemma31.lean:88`, "paper, proof
  of Lemma 3.1(a)") and in `N10Final.lean`, `N13Final.lean`. The milestone READMEs, the audit
  reports 024–031 and the paper's TeX label `lem:lemma31` use the same name. It comes from
  Lemma 3.1 of Huang (2026), the `ℓ∞` local-rigidity lemma for `n = 9`, which Lemma 2.4 adapts.
  Read every reference to "Lemma 3.1" of the paper in these files as manuscript Lemma 2.4. The
  only other numbered references to the paper in the proof libraries are to Theorem 1.1,
  Theorem 1.2 and Corollary 1.3, which match the manuscript; equations are cited by their TeX
  labels (for example "paper eq. (farkas…)").
* **Checker count.** `lake comparator --paranoid` runs six checks with five checker
  implementations. Lean's own kernel runs twice (the `leanchecker-paranoid` build and the
  default `leanchecker`), and `lean4lean`, `nanoda`, `con-leche` and `con-ron` run once each.
  `con-ron` is a Rust port of `con-leche`, so those two are not independent of each other. The
  phrase "six-kernel" in `docs/verifications/n10_12_13_lean4_comparator_paranoid.json` and in
  `docs/verifications/palomar_preflight_n10_12_13_mechanical.json`, and "six kernels" or "6/6
  kernels" in the audit reports and the research ledger, mean these six checks. Those records
  are left unchanged.
* **Attribution of the candidate configurations (Palomar review warning).** The editorial review
  of `PALOMAR-2026-12-13-000036` v1 (outcome `neutral`) warned about two sentences in
  `formalization.yaml`. The abstract says: "This confirms global optimality and uniqueness of
  the candidate configurations credited to Ingo Rechenberg (n = 12, 2006) and David Cantrell
  (n = 10, 13, 2009)". The note on Friedman's archive says that the compared theorems prove
  "that these candidate diameters are the exact global minima and that the minimizers are unique
  up to isometry". Correct reading: the compared theorems prove the exact value of `D(n)` and
  `h(n) = 1`. They do not identify the certified minimizer with the historical point sets. For
  `n = 10` and `n = 13`, read the candidates credited to Cantrell as numerical benchmarks that
  match the proved values, as the manuscript's introduction does ("candidate point packings
  matching the optimal diameters proved here were discovered numerically"). Version 1 keeps
  this wording; `formalization.yaml` was corrected afterwards for a new version of the entry.
