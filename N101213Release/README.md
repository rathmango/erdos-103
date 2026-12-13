# Erdős Problem #103 at n = 10, 12, 13: Lean 4 formalization (integrated release)

This directory is the single release entry point for the Lean 4 formalization of the main
theorem of the companion manuscript

> Mingyu Jeong, *Exact Minimum Diameters of Ten, Twelve, and Thirteen Unit-Separated Planar
> Points: Algebraic Realizations and Congruence Uniqueness* (`paper_n10_12_13/main.tex`; Zenodo
> `10.5281/zenodo.25035738`; Hexagon `hexagon:2612.01031`).

The release covers the three sizes together. For each `n ∈ {10, 12, 13}` it proves, with no
`sorry`, no `native_decide` and only the standard axioms `propext`, `Classical.choice`,
`Quot.sound`:

* the exact minimum diameter `Erdos103.minDiam n`, and
* congruence uniqueness `Erdos103.h n = 1` (minimisers are unique up to planar isometry,
  reflections included).

| File | Purpose |
| :-- | :-- |
| `Challenge.lean` | The five compared statements over Mathlib alone (each proof is `sorry`), with the core definitions restated verbatim |
| `Solution.lean` | Proofs of the same five statements from the final theorems `N10Final`, `N12Final`, `N13Final` |
| `comparator_n10_12_13.json` | `lake comparator` configuration (five theorems, standard axioms only) |
| `formalization.yaml` | Palomar Registry metadata (schema v0.4) |
| `README.md` | This document: statements, scope, verification record, reproduction |
| `ADVISORIES.md` | Non-blocking audit advisories, documentation errata and reading notes (lemma numbering, checker count) |
| `SHA256SUMS` | Hashes of the release files and documents, the final theorem files, the toolchain pins and every proof library |

## 1. The compared theorems

The definitions `Erdos103.Plane`, `IsSeparated'`, `separatedSets`, `IsMinimiser`, `Congruent`,
`h`, `diamImage`, `minDiam` in `Challenge.lean` are copied verbatim from the earlier Palomar
entries `PALOMAR-2026-11-30-000030` (`Challenge.lean`) and `PALOMAR-2026-12-09-000040`
(`N11Gate2/N11FullChallenge.lean`). The solution side takes them from `Erdos103/Defs.lean`,
which is unchanged. They restate `google-deepmind/formal-conjectures`
(`FormalConjectures/ErdosProblems/103.lean`) up to the `Plane`/`ℝ²` abbreviation and the
`Erdos103.IsSeparated'` namespace. `Erdos103.minDiam n` is the infimum of the diameters of
`n`-point subsets of `ℝ²` with pairwise distances `≥ 1`. `Erdos103.h n : ℕ∞` is the largest number
of pairwise non-congruent minimisers, where congruence is any isometry `Plane ≃ᵢ Plane`.

Write `P₁₀` and `P₁₃` for the following polynomials, which appear written out in full in the statements:

```
P₁₀(z) = z^22 - 16 z^21 + 83 z^20 - 132 z^19 + 240 z^18 - 8260 z^17 + 72477 z^16 - 328324 z^15
         + 971449 z^14 - 2184966 z^13 + 4394183 z^12 - 8779564 z^11 + 16603299 z^10
         - 26716230 z^9 + 34351525 z^8 - 34449092 z^7 + 26633235 z^6 - 15671358 z^5
         + 6869635 z^4 - 2160096 z^3 + 456488 z^2 - 57530 z + 3241
P₁₃(z) = z^18 - 22 z^17 + 182 z^16 - 882 z^15 + 2638 z^14 + 2513 z^13 + 8477 z^12 - 498360 z^11
         + 1369615 z^10 + 3837571 z^9 - 19128796 z^8 + 12844442 z^7 + 45552497 z^6
         - 97943616 z^5 + 79165406 z^4 - 30073926 z^3 + 5748313 z^2 - 1191972 z + 218439
```

| Compared theorem | Statement (informal) | Proof term in `Solution.lean` |
| :-- | :-- | :-- |
| `N101213Release.erdos103_n10` | `∃ z, P₁₀(z) = 0 ∧ 7.71 ≤ z ≤ 7.72 ∧ (z is the only root of P₁₀ in [7.71, 7.72]) ∧ minDiam 10 = √z`, and `h 10 = 1` | `N10Final.n10_main` |
| `N101213Release.erdos103_n10_seal` | the same with the bracket `[L₁₀, H₁₀]` (below) | `N10Final.n10_main_seal` (bracket ends rewritten from `mkRat` to decimals) |
| `N101213Release.erdos103_n12` | `minDiam 12 = √(5 + 2√3) ∧ h 12 = 1` | `N12Final.n12_main` |
| `N101213Release.erdos103_n13` | `∃ z, P₁₃(z) = 0 ∧ 9.93 ≤ z ≤ 9.94 ∧ (z is the only root of P₁₃ in [9.93, 9.94]) ∧ minDiam 13 = √z`, and `h 13 = 1` | `N13Final.n13_main` |
| `N101213Release.erdos103_n13_seal` | the same with the bracket `[L₁₃, H₁₃]` (below) | `N13Final.n13_main_seal` (as above) |

The brackets of the `_seal` forms have endpoints written to 50 decimals (in Lean as
`(numerator : ℝ) / 10 ^ 50`):

```
L₁₀ = 7.71345516415620188759045662664676161537345489159702
H₁₀ = 7.71345516415620188759045662664676173436823603049299
L₁₃ = 9.93003578877303090506449538089586082833212207330992
H₁₃ = 9.93003578877303090506449538089586082835212207330993
```

These are the `z_lo`/`z_hi` constants of the paper's sealed constant table
(`research/seals/009-spec008-n10-12-13-paper-constants.seal.json`). The final theorems
`N10Final.n10_main_existsUnique` and `N13Final.n13_main_existsUnique` restate the same facts with
`∃!`. They are not among the compared theorems.

## 2. Correspondence with the paper and scope

The paper's main results are Theorem 1.1 (`thm:main-diameters`, exact minimum diameters and
congruence uniqueness), Theorem 1.2 (`thm:sym-chirality`, symmetry groups and chirality) and
Corollary 1.3 (`cor:erdos99`, unit equilateral triangle counts). The Lean release formalizes
the minimum-diameter and congruence-uniqueness content of Theorem 1.1. It does **not** formalize
Theorem 1.2 or Corollary 1.3.

| Paper claim | Lean | Status |
| :-- | :-- | :-- |
| Thm 1.1: `D(n) = √z_n*` with `z_n*` the unique real root of `P_n` in `(7.71, 7.72)` (`n = 10`) and `(9.93, 9.94)` (`n = 13`) | `erdos103_n10`, `erdos103_n13` (closed brackets, uniqueness on the closed bracket) | **Formalized** |
| Thm 1.1(b): `D(12) = √(5 + 2√3)` | `erdos103_n12` | **Formalized** |
| Thm 1.1: `h(10) = h(12) = h(13) = 1` (uniqueness modulo `E(2)`, reflections included) | `Erdos103.h n = 1` in all five theorems (`Congruent` quantifies over all isometries `Plane ≃ᵢ Plane`) | **Formalized** |
| Thm 1.1: an optimal configuration `S_n*` exists | implied by `h n = 1` (`h n ≥ 1` needs a minimiser) | **Formalized (implicitly)** |
| Thm 1.1: `P₁₀`, `P₁₃` are monic with the stated integer coefficients | the polynomials are written out in the statements | **Formalized** |
| Thm 1.1: 30-digit enclosures of `z_n*` | `erdos103_n10_seal`, `erdos103_n13_seal`: the brackets (widths `≈ 1.19·10⁻³⁴` and `≈ 2.0·10⁻³⁸`) lie inside the paper's 30-digit intervals. For `n = 12`, `z = 5 + 2√3` is exact | **Formalized** |
| Thm 1.1: 30-digit enclosures of `D(n)` | not stated. They follow from the `z` enclosures by monotonicity of `√`, but that step is not in Lean | Not formalized |
| Thm 1.1: `P₁₀`, `P₁₃` irreducible over `ℚ`; `P₁₀` has 6 and `P₁₃` has 4 real roots in total | not stated | Not formalized |
| Thm 1.1(b): exact realization of `S₁₂*` in `ℚ(√3)²` | used inside the proof (`N12Cert`), not part of the compared statements | Not stated |
| Thm 1.1: certificate sizes (canonical roots and leaves) | not stated. The Lean proof replays its own regenerated covering programs (§3) and does not rely on the paper's certificate files | Not stated |
| Thm 1.2: symmetry groups `C₁`, `D₃`, `ℤ₂`, chirality of `S₁₀*`, `h_{SE(2)}(n)` | — | **Not formalized** |
| Cor 1.3: unit equilateral triangle counts `#K₃ = 2, 7, 2` (Erdős Problem #99 instances) | — | **Not formalized** |

Also outside the scope: Erdős Problem #103 itself (`h(n) → ∞`), all other `n`, and the
remarks and computational claims of the paper (verifier resource figures, FBBT statistics).

## 3. Proof structure

For each `n` the final theorem combines two parts.

1. **Certified algebra and global soundness, conditional on a cover.** These are `N12Cert`,
   `N10Cert` and `N13Cert` on top of `N101213Core`. They contain the exact candidate
   configuration and the root `z` (interval arithmetic and a rational univariate
   representation for `n = 10, 13`), the local-rigidity frames of the manuscript's Lemma 2.4
   (see *Naming* below), and `n{10,12,13}_conditional : Cover_n → (statement)`.
   `N101213Core` also reuses the basic minimiser lemmas of the `n ≤ 8` entry
   (`Erdos103/Minimiser.lean`: existence of minimisers, `IsMinimiser.diam_eq`,
   `minDiam_le_of_mem`, `one_le_h`), unchanged. `Cover_n` says that every canonical root
   region of the branch-and-bound search is closed.
2. **The cover, by kernel evaluation.** A Nat-only replay VM (`N101213VM`, with the core-table
   extension `N101213CoreVM` for `n = 13`) runs a generated replay program (`N12Replay`,
   `N10Replay`, `N13Replay`) inside the Lean kernel. The `Bool`-valued checkers are evaluated
   by `decide +kernel`, with no `native_decide`. Soundness libraries (`N101213RootSound`, `N101213Sound`,
   `N101213CoreSound`, `N101213CoreRootSound`, `N13Bridge`) prove that acceptance of the
   program implies `Cover_n`.

**Naming.** The local-rigidity lemma is Lemma 2.4 (*Unit-scale interval-tolerant local
rigidity*) of the manuscript released on Zenodo (`10.5281/zenodo.25035738`). The Lean sources
call it "Lemma 3.1": the files `N101213Core/Lemma31.lean`, `Lemma31Int.lean` and
`Lemma31Fast.lean`, names such as `Frame31`, and docstrings such as "paper, proof of
Lemma 3.1(a)". The audit reports and the paper's TeX label `lem:lemma31` use the same name. It
comes from Lemma 3.1 of Huang (2026), the `ℓ∞` local-rigidity lemma for `n = 9`, which the
manuscript's Lemma 2.4 adapts and which the `n = 11` entry (`N11Gate2/Lemma31.lean`) also uses.
Wherever the Lean sources or the audit reports for this release refer to "Lemma 3.1" of the
paper, they mean manuscript Lemma 2.4. The audited Lean files are not renamed (§5).

| `n` | Replay program | Final theorem |
| :-- | :-- | :-- |
| 12 | `N12Replay`: 3,403,557 words, 76,211 chunks | `N12Final.n12_main` |
| 10 | `N10Replay`: 1,172,129 words, 62,102 chunks | `N10Final.n10_main`, `_existsUnique`, `_seal` |
| 13 | `N13Replay`: 3,459,325 words (25,861 tree chunks, 3,125 core bodies) | `N13Final.n13_main`, `_existsUnique`, `_seal` |

The replay programs are data. Soundness does not depend on how they were produced: the kernel
checks `ProgramAccepted` (resp. `CoreProgramAccepted`) by evaluation, and the soundness
theorems are proved for every accepted program. The programs were produced by the generator in
`gen_n10_12_13/` (ISA specification `gen_n10_12_13/ISA.md`, reference semantics
`gpu_certified/phase1/verify_exact_cert.py`) from covering trees re-derived for this purpose.
They are not the paper's certificate files.

## 4. Verification record

### 4.1 Axioms

`#print axioms` for each of the five compared theorems, and for every final theorem
(`N10Final.n10_main`, `_existsUnique`, `_seal`, `N12Final.n12_main`, `N13Final.n13_main`,
`_existsUnique`, `_seal`), gives exactly `[propext, Classical.choice, Quot.sound]`. Sweeps of
every theorem in the import closures found no other axiom. They used `Lean.collectAxioms` over
all constants of the project modules: 10,789 theorems in the `n = 12` closure (audit 029),
22,044 constants in the `n = 13` closure (audit 031). No `sorry`, `admit` or `native_decide`
occurs in the closure.

### 4.2 Independent audits

Each milestone was audited by an independent L3 verifier (Claude Opus 5.5, `xhigh` reasoning
effort). Each auditor worked in a physically separate workspace and saw none of the design
debates or decisions. The reports are archived verbatim in `research/audits/`.

| Audit | Scope | Verdict |
| :-- | :-- | :-- |
| 024 | `N101213Core` (M2): boxes, interval/cone/Farkas/local-leaf rules, local-rigidity lemma (Lean `Lemma31`, manuscript Lemma 2.4), global soundness | PASS, 0 blockers, 12 advisories |
| 025 | `N12Cert` + `N101213Core` box rules (M3a) | PASS, 0 blockers, 10 advisories |
| 026 | `N10Cert` + `N101213Core/{LPoly,QIvArith,RUR}` (M4a) | PASS, 0 blockers, 8 advisories |
| 027 | `N13Cert` (M5a) | PASS, 0 blockers, 8 advisories |
| 028 | V4 root cover and root-layer DFS rules (M3b) | PASS, 0 blockers, 9 advisories |
| 029 | `n = 12` slice: `N101213VM`, `N12Replay`, `N101213RootSound`, `N101213Sound`, `N12Final` | PASS, 0 blockers, 10 advisories |
| 030 | `n = 10` slice: `Env10`, `N10Replay`, `n = 10` soundness instances, `N10Final` | PASS, 0 blockers, 10 advisories |
| 031 | `n = 13` slice: `Env13`, `CoreClosure`, `N13Bridge`, `N101213CoreVM`, `N13Replay`, `N101213CoreSound`, `N101213CoreRootSound`, `N13Final` | PASS, 0 blockers, 7 advisories |

Checks in the slice audits 029–031 included the following:

* a clean build and an axiom sweep;
* statement fidelity against the canonical definitions, including the coefficients of `P₁₀` and
  `P₁₃` checked in exact arithmetic, with a Sturm count;
* `leanchecker-paranoid` replay of the full kernel export of each final theorem: 246 MB for
  `n = 12` and 300 MB for `n = 13`, all accepted;
* `lake comparator` with a challenge file written by the auditor, accepted, with altered
  statements rejected (e.g. `h 12 = 2`, a changed constant term of `P₁₀`);
* byte-identical regeneration of the shipped replay shards from the generator builds;
* tamper tests, in which altered programs, tables and statements were all rejected.

`N101213Release/Solution.lean` is new in this release. It only restates the five audited final
theorems: with `P₁₀`, `P₁₃` unfolded, and with the `mkRat` bracket constants rewritten to
decimals by `norm_num`. It is checked by the kernel and by the comparator run below.

### 4.3 Comparator

`lake comparator --config N101213Release/comparator_n10_12_13.json --paranoid` checks that the
Solution proves exactly the Challenge statements over the same definitions, with permitted axioms
only. It re-checks the exported proof six times, with five checker implementations:

* Lean's own kernel, twice: the `leanchecker-paranoid` build ("Lean paranoid kernel" in the
  comparator output) and the default `leanchecker` ("Lean default kernel");
* the four other checkers bundled with the Lean toolchain: `lean4lean` (Mario Carneiro; a
  reimplementation of the kernel in Lean), `nanoda` (Chris Bailey; Rust), `con-leche` (Lean FRO;
  Lean) and `con-ron` (Lean FRO; Rust).

`con-ron` is a port of `con-leche`: the code is separate but the design is shared, so these two
are not independent of each other. All six checks accepted. The receipt for this release is
`docs/verifications/n10_12_13_lean4_comparator_paranoid.json`. It lists the six checks under
the comparator's labels. In the receipt and in the Stage A report, "six-kernel" means these six
checks. The run was local, on macOS with `--inadvisably-no-sandbox`, because `bwrap` needs
Linux. Official Palomar CI runs the same check under `bwrap`.

### 4.4 Palomar pre-flight

* Stage A (mechanical): `docs/verifications/palomar_preflight_n10_12_13_mechanical.json`. It
  ran the unmodified Palomar checker `palomar_local_check.py` through a wrapper whose only
  change is to lift the checker's 30-minute (1800 s) limit on the `lake build` and
  `lake comparator` subprocesses. The comparator re-checks the full kernel export of three
  proofs and needs longer than that. Inside Stage A the comparator ran with Lean's default
  kernel only (`--no-paranoid`, as for the `n = 11` entry). The six-check run is §4.3.
* Stage B (independent editorial review, PalomarPolicy passes 0–6):
  `docs/verifications/palomar_preflight_n10_12_13_review.json` (outcome `neutral`, commit
  `694df80`). Later commits change no Lean file, comparator configuration or build file. They
  change documentation and records only: the fix for the review's one warning (reuse of
  `Erdos103/Minimiser.lean`), and the wording of the lemma numbering and of the checker count.

These are local pre-submission checks. The registry entry is §4.5.

### 4.5 Palomar Registry entry

Registered as [`PALOMAR-2026-12-13-000036`](https://palomar-registry.org/entry?id=PALOMAR-2026-12-13-000036&version=1)
version 1 on 2026-12-13, trust level `high`, at commit
`06403d798e9a9b3173b6d3bebe5855d03435ef92`. The commit is the one this package was submitted
from; later commits change documentation and records only. The registry's official run
(PalomarSubmission run 48903566047) re-checked the five theorems with `con-ron --verified` and
`nanoda`. Its editorial review has outcome `neutral` and one warning, about the attribution
sentence in the abstract of `formalization.yaml`. The correct reading is in `ADVISORIES.md` §3.
The archival release is tag `n10-12-13-lean4-v1.0.0` (Zenodo DOI `10.5281/zenodo.25155444`). It
adds only `.zenodo.json` and `CITATION.cff` to the registered commit.

## 5. Documentation notes from the audits

The audits reported no blockers. Their non-blocking advisories that concern documentation are
listed in `N101213Release/ADVISORIES.md`, with the correct reading of each. This release does
not edit any audited Lean source, so that the released files are byte-identical to the audited
ones.

## 6. Reproduction

**Environment.**

* Lean toolchain `leanprover/lean4:v4.36.0` (`lean-toolchain`).
* Mathlib `v4.36.0`, rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`; all dependency revisions
  are pinned in `lake-manifest.json`.
* The development and audit runs used macOS 26.6 on arm64. The checks are platform-independent;
  only the comparator sandbox (`bwrap`) is Linux-only.

**Check the proof.**

```sh
git clone https://github.com/rathmango/erdos-103 && cd erdos-103
git checkout <release commit>
lake exe cache get                                           # Mathlib build cache
lake build N101213Release.Challenge N101213Release.Solution  # 5 `sorry` warnings, Challenge only
cat > Axioms.lean <<'EOF'
import N101213Release.Solution
#print axioms N101213Release.erdos103_n10
#print axioms N101213Release.erdos103_n10_seal
#print axioms N101213Release.erdos103_n12
#print axioms N101213Release.erdos103_n13
#print axioms N101213Release.erdos103_n13_seal
EOF
lake env lean Axioms.lean                                    # [propext, Classical.choice, Quot.sound] ×5
lake comparator --config N101213Release/comparator_n10_12_13.json --paranoid
                                                             # Linux; on macOS add --inadvisably-no-sandbox
```

**Regenerate the replay programs (optional).** This step is not needed to check the proof. The
shipped shards `N10Replay/`, `N12Replay/`, `N13Replay/` are output of
`gen_n10_12_13/emit_lean.py` applied to generator builds, and those builds came from
`compile.py`/`regen.py` (`coretable.py` for `n = 13`; these need `highspy` and `numpy`) and
`rechunk.py`. `emulate.py` is an independent Python emulator of the ISA. `regen_check.py`
replays a build against the reference verifier `gpu_certified/phase1/verify_exact_cert.py`.

**Frozen artifacts.** This release does not change the manuscript `paper_n10_12_13/`, the
certificates `proofs/n{10,12,13}_exact/`, the seals `research/seals/007…009`, the `n ≤ 8`
library `Erdos103/`, or the `n = 11` artifacts `N11Gate2/`, `paper_n11/`, `proofs/n11_exact/`.
Since the paper release tag `n10-12-13-v1.0.0`, the only change under these paths is the line
in `paper_n10_12_13/README.md` that adds the Hexagon preprint link (commit `b5a3672`, before
the Lean work).

**File hashes (SHA-256).** See `N101213Release/SHA256SUMS`. It covers the release files, the
core definitions, the final theorem files, the toolchain pins, one aggregate hash for each
library directory, and the release documents (`README.md`, `ADVISORIES.md`,
`formalization.yaml`).
