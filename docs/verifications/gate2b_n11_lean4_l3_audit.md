# Gate 2B — Independent L3 Audit: unconditional Lean 4 formalization of Erdős Problem #103 at n = 11

- **Auditor:** Claude Opus (independent L3 verifier, Orca task `task_00af9e5c776f`, dispatch `ctx_ae801daf4ab6`)
- **Date:** 2026-12-09 (KST)
- **Tree audited:** `research/n11-lean4-gate1` @ `e1b531b` plus an uncommitted working tree (98 untracked files,
  96 deletions, 6 modifications). Every source file named below is pinned by sha256 prefix in §9.
- **Method:** read-only. I used Python, git, grep and file inspection only. No `lake` command was run, because a
  final post-edit six-kernel `lake comparator --paranoid` was running on `.lake/` in the background (PID 32000,
  started 08:33 KST). I deliberately did not read the pipeline's own audit specification
  (`g2b_l3_final_audit_spec.md`), so that my conclusions stay independent of it.

> **Turn 2 closure (2026-12-09, at commit `64b292aef672ba09a862d8d0aeefa05f37bb3ee7`): final verdict GO.**
> I independently confirmed that conditions C1, C2 and C3 are closed. See §12. Sections 0–11 are kept unchanged
> as the Turn 1 record, except for the C1 row in §1 and a new pin row in §9.

## 0. Verdict (Turn 1 record; superseded by §12)

**CONDITIONAL GO.**

The Lean development is sound and complete:
- Both compared statements are faithful transcriptions of the intended theorems.
- The solution's import closure contains no `sorry`, no custom axiom and no native evaluation.
- The exported environment uses only `propext`, `Quot.sound` and `Classical.choice`.
- All six kernels accepted the full development in the Step-3 run.

Every hard threshold is met. The open items are about release readiness, not mathematical or kernel soundness.

**Conditions before a Palomar submission (blocking for submission, not for soundness):**

1. **C1. The final paranoid comparator must finish green.** The comparator now running on the *current*
   `N11FullChallenge.lean` must finish with `rc = 0`, the line `Your solution is okay!`, and all six kernels
   accepted. The accepted Step-3 run used the challenge file as it stood before the 07:44 edit; its sorry warnings
   pointed to lines 19 and 28, whereas the current file has them at lines 93 and 106. Status at 08:50 KST: past
   `leanchecker-paranoid` and inside `lean4lean`; no receipt yet. **A short Turn-2 read-only follow-up is
   required to record this receipt.**
2. **C2. Rename the metadata file.** It must be `N11Gate2/formalization.yaml`, not
   `N11Gate2/formalization_n11.yaml`. PalomarSubmission
   (`scripts/verify_submission.py:1459`, pin `351a8fde`) rejects any metadata path whose basename is not
   `formalization.yaml`. The local Stage-A pre-flight does not enforce the basename, which is why it passed.
   After renaming, update every reference to the old name.
3. **C3. Commit the whole entry and re-run Stage A at that commit.** This covers `N11Gate2/`, `lakefile.toml`, the
   deleted Gate 1 / Gate 1.5 files, and the `docs/verifications` reports that the metadata cites. Palomar reviews an
   immutable commit. Today the entire n = 11 entry is untracked.

## 1. Threshold scorecard

| Check | Threshold | Measured | Result |
|---|---|---|---|
| Lean files under `N11Gate2/` | — | 241 (227 `G2C*` cell files + 14 infrastructure) | info |
| `N11Gate2/` bytes | — | 55,403,170 B = 52.837 MiB | info |
| Active repo `.lean` bytes (non-ignored) | ≤ 60.0 MiB | 302 files, 60,233,273 B = **57.443 MiB** | PASS |
| Max lines per file | ≤ 10,000 | **9,400** (`G2C4L21.lean`) | PASS |
| Max columns (`N11Gate2/`) | ≤ 120 | **116** (`G2C4P32.lean:2177`); 0 lines over 120 | PASS |
| `module` header | all files | 241 / 241 in `N11Gate2/`; all 302 active repo files | PASS |
| Packed VM words | = 2,759,420 | **2,759,420** non-zero 60-bit words in 83,623 literals, 0 overflow | PASS |
| W_max per kernel `rfl` unit | ≤ 1,200 | **1,146** (`G2C0P12.lean`, `g2c0_p12_t_2`); 0 units > 1,200 | PASS |
| Forbidden tokens in code | 0 | **0** (`sorry`/`admit` outside challenge, `axiom`, `native_decide`, `ofReduceBool`, `ofReduceNat`, `implemented_by`, `extern`, `unsafe`, `set_option`) | PASS |
| Cold build | ≤ 10 min | **5.48 min** (328.65 s), rc 0, peak RSS 1.44 GiB, no warnings in the log | PASS |
| `.ndjson` export | ≤ 185 MiB | **181.17 MiB** (189,971,015 B; 2,707,232 lines) | PASS |
| Export axioms | ⊆ {propext, Quot.sound, Classical.choice} | exactly those 3; no `sorryAx` and no `ofReduce*` | PASS |
| Both targets in export | yes | `N11Gate2.erdos103_minDiam_11`, `N11Gate2.erdos103_h_11` | PASS |
| leanchecker (paranoid) j1 | ≤ 25 min, ≤ 3.00 GiB | max **14.23 min** (9.69 / 14.23 / 10.86); **0.396 GiB** | PASS |
| nanoda j4 | ≤ 8 min, ≤ 3.80 GiB | max **1.58 min** (1.58 / 1.34 / 1.34); **1.881 GiB** | PASS |
| lean4lean j1 | ≤ 45 min | **10.43 min**, 0.367 GiB | PASS |
| con-leche j4 / con-ron j4 / con-ron j16 | (memory) | 4.0 min, 0.537 GiB / 6.55 min, 0.84 GiB / **1.451 GiB** ≤ 5.50 | PASS |
| Comparator `--paranoid` (pre-edit challenge) | rc 0, "okay", ≤ 5.50 GiB | rc 0, `Your solution is okay!`, 6/6 kernels, **40.51 min**, **2.772 GiB** | PASS |
| Comparator `--paranoid` (current challenge) | rc 0, "okay", ≤ 5.50 GiB | Turn 2: rc 0, `Your solution is okay!`, 6/6 kernels, **41.15 min**, **2.79 GiB** (§12) | **PASS (C1 closed)** |
| Frozen-release firewall | 0 bytes | **0 B** diff in `paper_n11/`, `proofs/n11_exact/`, `Challenge.lean`, `Solution.lean`, `Erdos103.lean`, `comparator.json`, `formalization.yaml`, `Erdos103/` | PASS |

## 2. Statement fidelity (`N11Gate2/N11FullChallenge.lean`)

- **Imports are Mathlib-only.** The file has 8 `public import` lines, all from `Mathlib.*`:
  `Analysis.InnerProductSpace.PiL2`, `Analysis.Real.Sqrt`, `Data.ENat.Lattice`, `Order.Bounds.Defs`,
  `Order.ConditionallyCompleteLattice.Basic`, `Topology.MetricSpace.Bounded`, `Topology.MetricSpace.Isometry` and
  `Topology.MetricSpace.MetricSeparated`. There are no project imports.
- **The 8 core definitions are byte-identical** to frozen `Challenge.lean` and `Erdos103/Defs.lean`: 1,762 bytes
  including docstrings, under namespace `Erdos103`. They are `Plane`, `IsSeparated'`, `separatedSets`,
  `diamImage`, `minDiam`, `IsMinimiser`, `Congruent` and `h`, so the compared statements use the canonical
  definitions without modification.
- **`erdos103_minDiam_11`.** There exists a real z such that:
  - 9z⁴ − 90z³ + 132z² − 6z + 19 = 0 and 8 ≤ z;
  - z is the unique such root on [8, ∞);
  - 8.2222953116864506 ≤ z ≤ 8.2222953116864507;
  - `Erdos103.minDiam 11 = Real.sqrt z`.

  **Independent check:**
  - The root in [8, ∞) is z\* = 8.222295311686450687…, inside the stated bracket.
  - p(8) = −797, and p′ > 0 on [8, ∞), so the root there is unique.
  - √z\* = 2.867454500369003359…, matching the metadata's D(11) ≈ 2.86745450036900336.
  - The conjunction is not vacuous: existence, uniqueness and the bracket are all stated, and the `minDiam`
    equation is about the canonical `Erdos103.minDiam`.
- **`erdos103_h_11`:** `Erdos103.h 11 = ⊤`. The canonical `h n` is a supremum in `ℕ∞`, taken over finite
  families of minimisers that are pairwise non-congruent, of the family's cardinality. So `⊤` means such families
  exist of every finite size, i.e. there are infinitely many pairwise non-congruent minimisers. This agrees with
  the manuscript's Theorem 1.3.
- **Effective-domain checks:**
  - `diamImage 11` is non-empty (the witness exists) and bounded below by 0, so `sInf` is meaningful.
  - The `Metric.diam` of a finite set is finite, so the `minDiam` value is not a junk default.
  - `h` is an `iSup` over a non-empty index (the empty family qualifies). `⊤` is genuinely the
    unbounded case and not a junk value of an empty supremum.
- **The comparator config matches the targets:** `N11Gate2/comparator_n11.json` names challenge
  `N11Gate2.N11FullChallenge`, solution `N11Gate2.N11FullSolution`, theorems `N11Gate2.erdos103_minDiam_11` and
  `N11Gate2.erdos103_h_11`, `definition_names: []`, and permitted axioms `propext`, `Quot.sound` and
  `Classical.choice`.
- **The solution file is direct:** `N11FullSolution.lean` proves both theorems as
  `(erdos103_n11_of_prefixCovered prefix_root_covered).1` and `.2`.

## 3. Soundness chain audit

### 3.1 VM (`VM.lean`, 1,310 lines)

**Note N-1 is remediated.** The `hex_pack!` macro now validates its input:
- an empty literal list is impossible, because the syntax is `str,+`;
- any non-hex character is rejected;
- any literal with no digits is rejected.

It elaborates to a single `nat_lit`, so its result is a closed numeral the kernel evaluates by GMP-accelerated
`Nat` reduction. No elaboration-time trust is extended to the macro output: the kernel re-checks every `rfl`.

**Instruction format and dispatch:**
- Words are 60 bits wide, packed into 360-bit (`blk`) or 2,880-bit (`big`) `Nat` literals inside `Code360`
  trees.
- Opcodes: 0 A3, 1 SPLIT_CUT, 2 DELEGATE, 3 EMPTY (with E_STEP), 4 FARKAS_TERM, 5 FARKAS_FINISH, 6 CONE1,
  7 LOCAL.
- The all-zero word is a NOP: `vmStep vm 0 = vm`.
- A VM whose `ok` flag is false is absorbing.
- A word issued while `active = false` fails.

**Acceptance (`vmAccepted`, line 1170)** requires the exact final shape `⟨true, false, _, [], [], _, false⟩`:
`ok` set, no longer active, both stacks empty, and no pending Farkas accumulator. A certificate cannot leave
obligations open.

**Fast paths:** every one (via `Bool.rec` and structure recursors) has a proved equation to its slow
specification, for example `execA3Fast_eq_execA3`. The soundness proofs reason about the specifications, and the
kernel `rfl` runs on the fast forms, so nothing about the fast forms is trusted.

### 3.2 Soundness lemmas (`VMSoundnessBase.lean`, 1,076 lines; `VMSoundness.lean`, 1,042 lines)

**`Admissible11 sStar P`** (`VMSoundnessBase.lean:70`) packages four conditions:
- separation ≥ `sStar` ≥ L11;
- diam² ≤ U2;
- `ConeOptimal`;
- `LocalFramesRefuted`.

The scale and normalisation are consistent:
- U = 2²⁵, U2 = 2⁵⁰ and L11 = 136932555224861.
- L11 / U2 = 0.12162054050511717 < 1/z\* = 0.12162054050511754, so every configuration that would beat D11
  normalises into the admissible region with a strict margin.
- The anchors are P0 = (2U, 2U) and P1 = (3U, 2U).

**The chain**, from one instruction to one box:
1. `VMInv` (line 467).
2. `vmStep_sound` (line 682): one instruction preserves the invariant under any admissible `P`.
3. `runWord180…2880_sound` and then `runCode360S_sound` (line 768).
4. `verifyChunk360_sound` (line 830).
5. `boxCovered_sound` (line 854): the inductive `BoxCovered` (`VM.lean:1278`), including its dependency
   constructors, yields `False` for any admissible `P` inside the box.

**Farkas leaves:** `execFarkasTermFast_inv` and `farkasFinishT_sound` reduce integer Farkas certificates to an
infeasibility contradiction over ℝ.

**`coneOptimal_of_diamCount_min`** (line 877) derives the cone-optimality hypothesis from minimality of
(diameter, diameter-pair count). It is used by the compactness step in §3.4.

### 3.3 Grid B prefix tree (`GridBData.lean`, `GridBBridge.lean`, `N11Root.lean`)

- `checkRaw32Sound` and `checkV8TablesSound` are `Bool` table checks proved by kernel `rfl`.
- `compatMaskV8` is a fully populated table. An early grep of mine hid the numeric match arms, so it looked
  empty; re-reading the source refuted that false alarm.
- The `PrefixCovered` inductive (`GridBData.lean:346`) has constructors `branchEq`, `prunedMirror`,
  `prunedUpperB` and `prunedCountB`, and `verifyPrefix_covered` (line 385) bridges it from the computable
  verifier.
- **`prefix_root_covered`** (`N11Root.lean:16`) stitches all 28 root cells. In order:
  - 5 active cells (0, 2, 4, 6, 8), each discharged by its `G2C*` covered lemma;
  - 5 `prunedMirror` cells (1, 3, 5, 7, 9), each closed by `rfl`, interleaved with the active cells;
  - 10 `prunedUpperB` cells;
  - 8 `prunedCountB` cells.

  5 + 5 + 10 + 8 = 28. I checked the stitch order against the `PrefixChildrenCovered.cons` spine.
- **`admissible11_refuted_of_prefixCovered`** (`GridBBridge.lean:915`):
  - Every point k = 2..10 of an admissible configuration lands in a unique Grid B cell v0(t) < 28, by
    `lens_gridB_assign`.
  - v0 is injective.
  - The covered prefix tree then refutes every such assignment.

### 3.4 Global bridge, witness and multiplicity

**`GlobalBridge.lean`:**
- `exists_admissible11_of_minDiam_lt_D11` (line 108): from `minDiam 11 < D11`, compactness (Tychonoff on the
  normalised box) yields a (diam, diamCount)-minimiser.
  - `coneOptimal_of_diamCount_min` makes it cone-optimal.
  - `localFramesRefuted_of_strict_sStar` (`Lemma31.lean:1018`, hypothesis U2/z11 < sStar) supplies the local
    frames.
  - Together these produce an `Admissible11` configuration.
- `minDiam_11_eq_D11_of_prefixCovered` (line 367) combines that with `minDiam_11_le_D11` by `le_antisymm`.
- `minDiam_11_closed_form_of_prefixCovered` (line 401) rewrites D11 as `Real.sqrt z` with the quartic and
  bracket conjuncts.

**`CoreAlgebra.lean` / `CoreData.lean`:**
- The 10-point core `corePtR` is given in Eisenstein coordinates over ℚ(z)[√3], with denominator 192, and
  `witnessPtR` adds the 11th point.
- `minDiam_11_le_D11` (line 703) is the upper bound.
- The witness constants are CORE_BOX_SCALE = 10⁶, RATTLER_X = 451103 and RATTLER_Y = 950717. These match the
  manuscript's p_cert = (451103, 950717)/10⁶.

**`Multiplicity11.lean`:**
- The rattler is the vertical segment x = 451103/10⁶, y ∈ [950717, 995717]/10⁶.
- `rattlerSet_isMinimiser` shows each segment point gives a minimiser.
- `sqSum_eq_of_congruent` shows the sum of squared pairwise distances is a congruence invariant.
- `sqSum_rattlerSet_strictMono` shows that sum is strictly monotone along the segment.
- Hence the segment injects into congruence classes, and `h_11_eq_top_of_minDiam_eq` concludes
  `Erdos103.h 11 = ⊤`.
- This is a different route from the manuscript's open disk plus contact-graph argument; the metadata's
  `fidelity.divergences` states the difference accurately.

**Shadow definitions:** `M1MathlibHeader.lean` defines shadow copies `N11Gate2.Plane`, `IsSeparated'`,
`separatedSets`, `diamImage` and `minDiam`. Intermediate theorems are stated against `N11Gate2.minDiam`, and the
final theorems bridge to `Erdos103.minDiam` by definitional equality. The kernel checks that bridge, and the
comparator compares the final statements against the Mathlib-only challenge, so the shadow copies cannot weaken
the result. This is noted only for reviewer clarity (N-6).

### 3.5 Import closure

- The import closure of `N11FullSolution` contains **240 `N11Gate2` modules** plus `Erdos103.Defs` and Mathlib.
- The only `N11Gate2` file outside the closure is `N11FullChallenge.lean`, which is the comparator's challenge
  input.
- There are no dangling modules and no unaudited side libraries. The `lakefile.toml` now declares the
  `Erdos103`, `Challenge`, `Solution` and `N11Gate2` libraries; the Gate 1 and Gate 1.5 libraries were removed.

## 4. Hygiene scans

**Forbidden tokens:** over the 241 `N11Gate2` files there are **zero** code occurrences of `sorry`, `admit`,
`axiom`, `native_decide`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `implemented_by`, `extern`, `unsafe` or
`set_option`. Comments and docstrings were stripped before matching. The only code `sorry`s are the two intended
placeholders in `N11FullChallenge.lean`, at lines 100 and 107 (declarations start at lines 93 and 106). The only
metaprogramming is the `hex_pack!` macro.

**Repo-wide `module` header:** all 302 active `.lean` files begin with `module` once comments are skipped. Twelve
`Erdos103/*` files have the copyright block before `module`, which is legal. The 8 files without a header all
live in git-ignored `papers_local/` and `scratch/`.

**Repo size:**
- The non-ignored working tree totals 106.73 MiB.
- The Lean footprint is 57.44 MiB.
- The rest is pre-existing `experiments/` (24.49 MiB) and the frozen `proofs/n11_exact/n11_certificate.json.gz`
  (21.88 MiB).

These are not build inputs and the 60 MiB Lean threshold does not cover them, but a reviewer cloning the repo
downloads them. Note only (N-10).

**Columns:** repo-wide, the widest line (182 columns) is in frozen `Erdos103/GlobalRigidityAndHullSharp.lean:16`.
The 120-column gate applies to `N11Gate2/`, where the maximum is 116.

## 5. Word count and per-unit load (independent parser)

I re-parsed every `Code360` literal (`blk`/`big` `nat_lit` / `hex_pack!`) in the 227 cell files:
- **83,623 literals** and **2,759,420 non-zero 60-bit words**, exactly matching the receipt.
- Zero literals overflow their declared width.

Per kernel `rfl` unit there are **5,811 units**:
- 3,909 chunk units;
- 1,586 inline prefix units;
- 316 batch units.

**W_max = 1,146** (`G2C0P12.lean`, `g2c0_p12_t_2`). No unit exceeds 1,200, and 160 units exceed 700.

**Cosmetic defect N-4:** 106 files carry a docstring claiming `W_max <= 700`. Three of them are false:
- `G2C0Prefix.lean`: 769;
- `G2C4Prefix.lean`: 786;
- `G2C8Prefix.lean`: 1,135.

The binding gate (≤ 1,200) holds everywhere.

## 6. Export (`g2b_v2_full100_both.ndjson`)

**Size:** 189,971,015 B = 181.17 MiB, with 2,707,232 lines.

**Declaration records: 39,990.**

| Kind | Count |
|---|---|
| Theorems | 21,053 |
| Definitions | 18,285 |
| Inductives | 643 |
| Quotients | 4 |
| Axioms | 3 |
| Opaques | 2 |

Theorems plus definitions total 39,338, matching the receipt's `n_decls`.

**What the records contain:**
- **Axioms:** exactly `propext`, `Quot.sound` and `Classical.choice`.
- **Opaques:** `String.Internal.append` and `Lean.opaqueId`, both from Lean core; neither is an axiom of the
  development.
- **Absent:** `sorryAx`, `Lean.ofReduceBool` and `Lean.ofReduceNat` do not appear.
- **Safety:** every definition is safe.
- **Targets:** both target theorems are present.

## 7. Receipts

- **Step 2** (`g2b_v2_step2.json`):
  - Cleaned `.lake/build/{lib/lean,ir}/N11Gate2` before building, with Mathlib cached.
  - Cold build: rc 0, 328.65 s wall, 1,182 s user, peak RSS 1.44 GiB, and the word "warning" does not occur in
    the build log.
  - Export: 31.8 s, recorded as clean.
- **Step 3 suite** (`g2b_v2_step3_suite.json`): the per-kernel measurements are in §1.
  - The `leanchecker-paranoid` runs used the real `leanchecker-paranoid --from-export` binary. Its stdout says
    "default kernel"; that is a wording quirk of the tool, not a wrong kernel (N-8).
  - nanoda reports 41,379 declarations and one **pretty-printer** error, "Unable to print axioms". It is not a
    type-checking failure, and the comparator's own nanoda leg accepted (N-9).
  - The full comparator `--paranoid` run returned rc 0 and `Your solution is okay!` in 40.51 min with peak RSS
    2.772 GiB, with all six kernels accepting: Lean paranoid, Lean default, lean4lean, nanoda, con-leche and
    con-ron.
  - That run predates the 07:44 edit of `N11FullChallenge.lean`, which inserted the expanded header and verbatim
    definitions. Hence condition C1.
- **Mechanical pre-flight** (`docs/verifications/palomar_preflight_n11_mechanical.json`):
  - status pass, checked_at 2026-12-08T22:48:59Z, after the challenge edit;
  - its file hashes match the current files;
  - the comparator leg ran the Lean default kernel only with `--inadvisably-no-sandbox` and returned
    `Your solution is okay!`, with sorry warnings at lines 93 and 106;
  - it recorded warnings for the dirty tree and the disabled sandbox.
- **Final paranoid comparator** (`g2b_run_final_paranoid.py`, which writes
  `g2b_v2_final_comparator_paranoid.json`):
  - started 08:33 KST with `--inadvisably-no-sandbox`;
  - by 08:44 it was past `leanchecker-paranoid` and inside `lean4lean` (PID 36846);
  - still running at 08:50 with no receipt.

  **→ Turn-2 follow-up (read-only):** read the receipt and confirm rc = 0, `Your solution is okay!`, six kernels
  accepted, wall time, and peak RSS ≤ 5.50 GiB.

## 8. Defects and notes

**Blocking for submission:** C1–C3 in §0.

**Non-blocking notes (metadata and documentation accuracy):**

- **N-1** (`hex_pack!` input validation, carried over from Gate 2A.2): **remediated** (§3.1).
- **N-2:** `fidelity.divergences` cites `N11Gate2/Witness11.lean`, which does not exist. The witness lives in
  `CoreAlgebra.lean` and `CoreData.lean`.
- **N-3:** The description and `status.scope` say "241 sorry-free modules". Accurately, it is **240 sorry-free
  proof modules plus a Mathlib-only challenge module with 2 intentional `sorry`s**.
- **N-4:** The `W_max <= 700` docstrings are wrong in 3 prefix files (§5).
- **N-5:** "64-bit virtual machine" in the description and `tool_setup` should read "60-bit instruction words
  packed into unbounded `Nat` literals".
- **N-6:** The `M1MathlibHeader` shadow definitions bridge by definitional equality (§3.4). This is harmless, but
  a one-line mention in the metadata would help reviewers.
- **N-7:** The `N11FullChallenge` module docstring is titled "Continuum Multiplicity", while the Lean theorem
  proves `h 11 = ⊤` via a one-parameter segment, not a 2-D continuum. This is consistent but slightly loose
  wording.
- **N-8:** The `leanchecker-paranoid` stdout label "default kernel" (§7).
- **N-9:** The nanoda pretty-printer message (§7).
- **N-10:** The 106.7 MiB working tree versus the 57.4 MiB Lean footprint (§4).
- **N-11:** `fidelity.divergences` refers to "Corollary 1.3 (Erdős Problem #99 at n = 11)". In
  `paper_n11/main.tex`, `corollary` shares the per-section theorem counter after Theorems 1.1–1.3, so it is
  **Corollary 1.4**.
- **N-12:** `review.reviewers` credits the independent reviewer with a "six-kernel benchmark". The kernel runs
  were executed by the development pipeline, and this audit checked their receipts. Restate it as, for example,
  "independent L3 soundness audit of the six-kernel receipts".
- **N-13:** `README.md` describes only the v1.2.0 25-theorem entry. Add an n = 11 section before release.
- **N-14:** Every comparator run used `--inadvisably-no-sandbox`, which is a macOS limitation. Palomar re-runs
  its own comparator, so this does not affect the submission.

## 9. File pins (sha256, first 16 hex characters)

| File | sha256 | Lines |
|---|---|---|
| `N11FullChallenge.lean` | `01b2fc6e713070d1` | 111 |
| `N11FullSolution.lean` | `c68d53a6d78ee8d3` | — |
| `comparator_n11.json` | `6accdb6c33ea31f1` | — |
| `formalization_n11.yaml` (Turn 1; since renamed) | `09312657ca5b5e97` | — |
| `formalization.yaml` (Turn 2, at `64b292a`) | `a91cbf2b31671f57` | 234 |
| `VM.lean` | `176662b0929e714a` | 1,310 |
| `VMSoundnessBase.lean` | `6f622b4a2376f6c1` | 1,076 |
| `VMSoundness.lean` | `6aa38de3114ce48e` | 1,042 |
| `GridBData.lean` | `2a6d06519b24602c` | 505 |
| `GridBBridge.lean` | `5c43a9dfe442ec4a` | 1,193 |
| `GlobalBridge.lean` | `4282c975e8061b17` | 421 |
| `N11Root.lean` | `d615745c0d36864b` | 51 |
| `Multiplicity11.lean` | `8e8fdae2f7e8159d` | 455 |
| `CoreAlgebra.lean` | `fd534937f05ee4dc` | 751 |
| `Lemma31.lean` | `1faccdc079ed632e` | 1,540 |
| `M1MathlibHeader.lean` | `57b87a9dbc142f69` | — |

No proof source changed after 02:33 KST, and the build artefacts date from about 05:57. The only later edit is
the challenge file at 07:44, which is not part of the solution's import closure.

## 10. Turn-2 follow-up

1. Read `g2b_v2_final_comparator_paranoid.json` (read-only) once PID 32000 exits. Record rc, the ok message, the
   per-kernel acceptance lines, wall time and RSS. Expected wall time is about 40 min, finishing around 09:15 KST.
2. Optionally, after the comparator finishes, run one `lake env lean` spot check of `#print axioms` for both
   targets against the current challenge. This is not required: the export already pins the axioms.
3. No other `lake` action is needed for this audit.

## 11. Stage B cross-reference

The independent local Palomar Stage B review (PalomarPolicy `4edd8c6c`, rubric v10) is saved to
`docs/verifications/palomar_preflight_n11_review.json`.

**Validator result:** `validate_review_json.py --mechanical …` reports `valid: true`, outcome `revision_required`,
exit code 2. Exit code 2 is the validator's code for a valid review whose outcome blocks the gate.

**Per-check outcomes:**

| Check | Outcome |
|---|---|
| classification | neutral |
| metadata | **warning** |
| statement_alignment | neutral |
| definition_fidelity | neutral, trust level `high` |
| literature_notability | neutral |
| proof_account | neutral |

**The metadata warning:** the review metadata (`review.reviewers` and `review.notes`) misattributes the six-kernel
runs to the independent reviewer, and it points to `docs/verifications` reports that are not at any committed
revision. The single requested change fixes both. It overlaps with N-12 and C3 above.

The basename rule (C2) is a hard mechanical intake requirement. Under Palomar's materiality policy it is therefore
recorded only as a private note, not as an editorial finding.

## 12. Turn 2 closure (2026-12-09)

**Scope and method.** Read-only, as in Turn 1: Python, git, grep and file inspection only; no `lake` command
was run. The tree is commit `64b292aef672ba09a862d8d0aeefa05f37bb3ee7` on `research/n11-lean4-gate1`. Its only
working-tree change is `docs/verifications/palomar_preflight_n11_mechanical.json`, which Stage A rewrote after
the commit.

### 12.1 C1: final six-kernel comparator — CLOSED

Receipt: `docs/verifications/gate2b_n11_comparator_paranoid.json`.

**Authenticity.** The receipt is byte-identical (sha256 `02707bd22be0c976`) to the pipeline's original output,
`g2b_v2_final_comparator_paranoid.json`, written 09:14 KST. In Turn 1 I observed the process that produced it
(PID 32000) directly. Its command line was:

```
lake comparator --paranoid --inadvisably-no-sandbox --config=N11Gate2/comparator_n11.json
```

**Result.**
- `rc = 0` and `ok_msg = true`.
- Wall time 2,468.8 s = **41.15 min**. Peak RSS 2,995,847,168 B = **2.79 GiB**, within the 5.50 GiB limit.
- Every kernel accepted, in this order:

| Kernel | Declarations reported |
|---|---|
| Lean paranoid | — |
| lean4lean | 39,993 checked |
| nanoda | — |
| con-leche | 39,992 accepted (`--verified`) |
| con-ron | 39,992 accepted (`--verified`) |
| Lean default | — |

- The run ends with `Your solution is okay!`, and `stderr` is empty.

**The run covered the current challenge.**
- Its only `sorry` warnings are at `N11FullChallenge.lean:93:15` and `106:15`, which are the current declaration
  lines. The Turn 1 pre-edit run reported lines 19 and 28 instead.
- The newest `.lean` modification time in `N11Gate2/` is 07:44:21. That is before the run started at 08:33, and no
  `.lean` file was modified after the start.
- All 15 Turn 1 sha256 pins in §9 still match, and so do the totals: 241 files, 55,403,170 B.
- `git diff HEAD -- '*.lean'` is empty, and all 241 `N11Gate2` `.lean` files are tracked.
- I re-ran my word-count parser: still exactly **2,759,420** words.

**The solution has no warnings.** In this receipt, Lake replays the cached solution build (5,507 jobs) and prints
no `⚠` line for any of its modules. Lake re-prints the warnings of replayed modules, as the challenge's replay shows.
This independently supports the metadata's "zero warnings" claim for the 240-module solution closure.

### 12.2 C2: metadata basename — CLOSED

- `N11Gate2/formalization.yaml` exists: sha256 `a91cbf2b31671f57`, 234 lines, tracked at `64b292a`.
- `N11Gate2/formalization_n11.yaml` is gone.
- Apart from historical Turn 1 text in this report and in the Turn 1 review JSON, no reference to the old name
  remains.
- The PalomarSubmission basename rule (`verify_submission.py:1459`) is now satisfied.
- The comparator path only has to end in `.json` (`verify_submission.py:1608`), so `N11Gate2/comparator_n11.json`
  is acceptable.

**Submission note (non-blocking).** The submission form must set two options explicitly:
- `formalization_metadata_path = N11Gate2/formalization.yaml`. Without it, the default is the repository-root
  `formalization.yaml`, which is the frozen v1.2.0 entry.
- `comparator_config_path = N11Gate2/comparator_n11.json`. Palomar requires this field explicitly.

**Metadata content re-checked against the sources.** Every Turn 1 note that touches the metadata is fixed:

| Note | Fix in the metadata |
|---|---|
| N-2 | Points to `CoreAlgebra.lean` / `CoreData.lean` instead of the nonexistent `Witness11.lean`. |
| N-3 | "240 sorry-free proof modules plus the Mathlib-only Challenge with 2 intentional statement sorrys". |
| N-5 | "60-bit instruction words packed into unbounded Nat literals". |
| N-6 | Mentions the `M1MathlibHeader` bridge by definitional equality. |
| N-11 | Cites Corollary 1.4. |
| N-12 | The six-kernel and benchmark runs are attributed to the development pipeline; the independent reviewer is credited with the soundness and receipt audit plus the local 7-pass review. |
| N-13 | `README.md` gained an n = 11 section that accurately states both theorems, the scope exclusions and the comparator config. |

The account now also names the lower-bound reduction (`GlobalBridge.lean`, `Lemma31.lean`).

### 12.3 C3: commit, Stage A and firewall — CLOSED

**Commit `64b292a`.**
- It adds 102 files, deletes 96 and modifies 7.
- It contains all of `N11Gate2/` (241 `.lean` files plus `comparator_n11.json` and `formalization.yaml`),
  `lakefile.toml`, `README.md`, the cycle-30 debate log, and these reports:
  - `gate2b_n11_comparator_paranoid.json`
  - `gate2b_n11_lean4_unconditional.md`
  - the Turn 1 version of this report
  - the Turn 1 Stage B JSON
  - the earlier mechanical JSON

**Stage A** (`docs/verifications/palomar_preflight_n11_mechanical.json`, working-tree version).
- Status `pass`, checked at 2026-12-09T00:16:32Z.
- Source: commit `64b292aef672ba09a862d8d0aeefa05f37bb3ee7`, `dirty: false`.
- Formalization path `N11Gate2/formalization.yaml`, `valid: true`.
- The sha256 values recorded for the challenge (`01b2fc6e`), solution (`c68d53a6`), comparator (`6accdb6c`),
  metadata (`a91cbf2b`) and lakefile (`59a1f09f`) all match the committed files.
- Repository hygiene: 631 files, 0 compiled artefacts, 0 LFS files.
- Lean sources: 302 files checked, 0 issues.
- Its comparator leg ran the Lean default kernel only (`--inadvisably-no-sandbox`): rc 0, `Your solution is
  okay!`.
- Axiom audit: both targets use exactly {propext, Classical.choice, Quot.sound}.
- Its only warning concerns the disabled sandbox on macOS.

**Frozen firewall.** The diff is **0 B** both for `e1b531b..64b292a` and for `HEAD..worktree`. It was measured over
`paper_n11/`, `proofs/n11_exact/`, `Challenge.lean`, `Solution.lean`, `Erdos103.lean`, `comparator.json`,
`formalization.yaml` and `Erdos103/`. The only other entry is an ignored, untracked `proofs/n11_exact/.DS_Store`,
which is never published.

**Summary document.** I cross-checked `docs/verifications/gate2b_n11_lean4_unconditional.md` against the receipts.
All thresholds and measurements it states match the receipts. For example, con-ron at j16 took 2.01 min with
1.451 GiB RSS, and the challenge's widest line is 102 characters. The only exception is the Gate 2A VM-speedup
factors, which I did not audit and which no metadata claim depends on.

### 12.4 Final verdict

**GO.** All hard thresholds pass, the six-kernel paranoid comparator accepts the exact committed sources, and
C1–C3 are closed.

**Remaining non-blocking notes:**
- **N-4:** three prefix cell files still carry a wrong "W_max <= 700" docstring: `G2C0Prefix` (769),
  `G2C4Prefix` (786) and `G2C8Prefix` (1,135). This is cosmetic, inside solution modules; fixing it would mean
  touching `.lean` files and re-running the comparator, so leaving it is reasonable.
- **N-7:** the challenge module is still titled "Continuum Multiplicity".
- **N-8, N-9, N-10, N-14:** informational, unchanged.
- **New:**
  - `docs/verifications/palomar_preflight_n11_mechanical.json` was rewritten after `64b292a`, and so were this
    report and the Stage B JSON in Turn 2. Commit them in a docs-only follow-up so that the pinned copies match
    the final verdict.
  - Two wording points: the metadata's "verbatim" match to formal-conjectures is qualified precisely only in
    `related_formalizations` ("up to the Plane/R^2 abbreviation and namespace"), and `README.md` says "strictly
    sorry-free" before mentioning the challenge. Both are non-material.

**Stage B Turn 2 re-review:** `docs/verifications/palomar_preflight_n11_review.json` → outcome **neutral**.
The Turn 1 metadata finding is resolved, and no new finding is material. The validator result is recorded in the
Orca completion message.
