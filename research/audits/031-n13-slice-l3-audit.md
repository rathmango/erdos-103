<!-- Archived verbatim (local packet/scratch paths sanitized) from the independent debate-isolated L3 xhigh audit (Claude Opus 5.5 xhigh, separate Orca folder workspace) of the n = 13 slice (N101213VM/Env13, CoreClosure, Refute/CoreBody, N13Bridge, N101213CoreVM, N13Replay, N101213CoreSound, N101213CoreRootSound, N101213RootSound/Inst13, N13Final.n13_main) at research commit 86c4bc2. Auditor scratch sources and logs are in 031-l3-scratch/ (exports, regenerated shards and builds omitted). -->

# L3 Report — n = 13 slice (Erdős #103, `N13Final`), Round 1

Auditor: Independent L3 Verifier (Claude Opus 5.5, effort xhigh), Round 1.
Packet: `<l3-packet>` (the only data read; the Lean toolchain binaries were run from
`~/.elan/toolchains/leanprover--lean4---v4.36.0`). No web access. Date: 2026-12-11.

L3_VERDICT: PASS

BLOCKERS: 0

## 1. Summary

| Pass | Result |
|---|---|
| 1 Mechanical | clean build `N13Final` (5468 jobs, 0 warnings); no forbidden tokens in the 152-file closure; axioms of all three theorems = `[propext, Classical.choice, Quot.sound]`; environment-wide `collectAxioms` sweep over 22,044 constants: union = the same three; lines ≤ 120, files ≤ 8,953 lines; 177/177 audited blobs match; statement fidelity confirmed (full names, `Erdos103.minDiam` / `Erdos103.h` from `Erdos103.Defs`, P13 = certificate = paper, brackets consistent) |
| 2 Kernel replay | `leanchecker-paranoid` on the full export of the three theorems (300 MB): `Lean default kernel accepts the solution`, EXIT 0; `lake comparator` with the auditor's own challenge (verbatim `Erdos103/Defs.lean` definitions, P13 from the certificate coefficients, seal bracket from the seal file): `Your solution is okay!`, EXIT 0; 3/3 negative challenges rejected for the right reason |
| 3 Provenance | `emit_lean env` byte-identical to `Env13.lean`; `emulate` ACCEPT on a hash-checked copy (identical to the record except timing); `rechunk` → `emulate` → `rechunk_diff` → `regen_check` all PASS and identical to the records; `emit_lean shards` byte-identical to every generated file of `N13Replay/` |
| 4 VM fidelity | `N101213CoreVM` matches ISA §4.10 / §6.5 / §6.6 on everything soundness uses; the deviations (Lean accepts what the ISA rejects) are listed under Pass 4 and none is needed by the soundness proof |
| 5 Soundness chain | every link read; every hypothesis discharged by a kernel-checked theorem; no vacuity (non-vacuity witnesses exist and build) |
| 6 Adversarial | authors' tamper set rerun: 21/21 rejected, 3/3 controls accepted, each copy differs in exactly the stated entry; 51 auditor Lean cases (core bodies, cells, point bound, segments, env scalars, pool tables, frame tables, cutoff, brackets, tree sizes) plus 5 emulator runs on mutated streams — every mutation rejected, every control accepted, emulator agrees wherever it applies |

## 2. BLOCKERS

None.

## 3. ADVISORIES (non-blocking)

1. **Stale docstring** — `N101213RootSound/Inst13.lean:13-14` says "The root layer of `n = 13` has
   `root_sweep = 1` … no instance of `programAccepted_leaves` is stated for `n = 13`". The slice uses
   the core-table layer `root_sweep = 2` (`build/n13_regen/env.json`: `"root_sweep": 2`; ISA §6.5),
   through `N101213CoreRootSound.n13_rootLayer` (`N101213CoreRootSound/Inst13.lean:36`). Documentation
   only; the file is in `PREVIOUSLY_AUDITED_BLOBS.txt`. Fix: update the comment when the file is next
   touched.
2. **ISA checks that the Lean VM does not enforce** (all sound; see Pass 4): mask equality of `CTRL/CORE`
   only decides consumption; `cresume` does not re-apply the pruning rules; the hold rule and
   "stream fully consumed" are not used by the soundness proof (exhaustion at `q = 0` is);
   upper/unused bits of some words are not validated; `imgSel` maps every `t ∉ {0,1,2}` to `g3`;
   stored tree sizes are checked but not needed. Lean is the reference semantics; ISA-level
   strictness is the emulator's business.
3. **Compiler-generated `unsafe`/`partial` constants**: 12 `*.ctorIdx._impl` (`unsafe`) and 15
   `*._unsafe_rec` (`partial`) exist in the closure environment. They are compiler auxiliaries, not
   source-level `unsafe`/`partial`, are not referenced by the three theorems, and the axiom sweep is
   clean.
4. **`macro_rules`** (`hex_pack!`, `N101213VM/Basic.lean`, previously audited) is used to elaborate
   the packed literals of the generated shards. It is elaboration-time only; the kernel replay of the
   export (Pass 2) checks the resulting terms.
5. **Origin of `build/n13_regen`** (`coretable.py` / `regen.py`, highspy + numpy, not installed here)
   is not reproducible in this packet. Everything downstream of it is reproduced exactly. It does not
   matter for soundness (Pass 3 (f)).
6. **Outside the closure**: `Erdos103/*` files outside the closure have lines > 120 characters; the
   only `sorry` in the packet is the comparator placeholder `N13Replay/Bench/Challenge.lean:24`, which
   is not imported by the default build.
7. **Previously audited but in scope**: `N101213VM/Env13.lean` and `N101213RootSound/Inst13.lean` are
   in `PREVIOUSLY_AUDITED_BLOBS.txt`; both were re-checked here (byte-identical regeneration of
   `Env13.lean`; every `RootTablesOK` clause by `decide +kernel`, and mutated in Pass 6).

## 4. Pass details, commands and key outputs

All commands were run from the packet root. `TC=~/.elan/toolchains/leanprover--lean4---v4.36.0/bin`.
Host: Apple M5 Pro, CPython 3.14.6, Lean 4.36.0, Mathlib v4.36.0 (prebuilt).

### Pass 1 — Mechanical

- `lake build Mathlib --no-build` → `All targets up-to-date (18249 jobs).` (before and after every build).
- `LEAN_NUM_THREADS=6 /usr/bin/time -l lake build N13Final` → `Build completed successfully (5468 jobs).`,
  EXIT 0, 0 warnings, 0 errors (log `l3_scratch/build1.log`); 299.85 s wall, 1502.80 s user,
  max RSS 2.80 GB. A second `lake build N13Final` is a no-op.
- `python3 l3_scratch/blobcheck.py PREVIOUSLY_AUDITED_BLOBS.txt` (git blob SHA-1 of every listed
  file) → 177/177 OK. Every `.lean` file of the packet (280) is either in that list or in
  `n13s_changed_files.txt`; all `Erdos103/*` files (including `Defs.lean`) are unchanged.
- Import closure of `N13Final` (`l3_scratch/closure.py` → `closure_files.txt`): 152 project files.
- `python3 l3_scratch/scan.py` (comments and strings stripped; tokens `sorry`, `admit`, `axiom`,
  `opaque`, `unsafe`, `partial`, `native_decide`, `decide_native`, `ofReduceBool`, `reduceBool`,
  `implemented_by`, `implementedBy`, `extern`, `set_option`, `debug.skipKernelTC`, `macro_rules`, `elab`,
  `run_cmd`, `run_elab`, `#eval`, `initialize`, `builtin_initialize`, `Classical.ofNonempty`):
  closure → no forbidden token (only `macro_rules` for `hex_pack!`, Advisory 4); max line 120
  (`N13Replay/C0.lean:150`); max file 8,953 lines (`N13Replay/P5.lean`); `N13Replay.Bench.*` not in
  the closure. Whole packet → the only `sorry` is `N13Replay/Bench/Challenge.lean:24`.
- `lake env lean l3_scratch/Axioms.lean` (log `l3_scratch/axioms.out`):
  ```
  'N13Final.n13_main' depends on axioms: [propext, Classical.choice, Quot.sound]
  'N13Final.n13_main_existsUnique' depends on axioms: [propext, Classical.choice, Quot.sound]
  'N13Final.n13_main_seal' depends on axioms: [propext, Classical.choice, Quot.sound]
  'N13Replay.n13_program_accepted' does not depend on any axioms
  project modules: 152, constants: 22044, theorems: 13468
  axiom union: [Quot.sound, Classical.choice, propext]
  constants with other axioms: 0 []
  axiom decls: [], opaque decls: 0 []
  ```
- Statement fidelity (`l3_scratch/Fidelity.lean`, `pp.fullNames`): the statements mention only
  `N13Cert.P13`, `N13Cert.zSealLo/Hi`, `Erdos103.minDiam`, `Erdos103.h`, `Real.sqrt`, `Set.Icc` and
  numerals. `Erdos103.minDiam` and `Erdos103.h` are declared in module `Erdos103.Defs`;
  `minDiam n = sInf (diamImage n)`, `h n = ⨆` over finite sets of pairwise non-congruent minimisers.
- P13 (`l3_scratch/p13check.py`, exact rational arithmetic): the Lean expression
  (`N13Cert/Root.lean:39`), `P13c`, the certificate's
  `core_algebra.minimal_polynomial.coefficients_lo_to_hi` and the paper's eq:p13 are identical (degree
  18, monic). `P(9.93) < 0 < P(9.94)`; Sturm: exactly one root in (9.93, 9.94], four real roots in all;
  `z13 ≈ 9.930035788773030905064495380895860828…`. Seal 009 `z_lo/z_hi`, `z_exact30_*`, `z_exact12_*`
  equal `zSealLo/Hi`, `zSeal30*`, `zSeal12*`; each seal bracket has a sign change, lies inside
  [9.93, 9.94] and contains the root; tight ⊂ cert bracket; `U13 = 9·2^25`,
  `L13 = ⌊U13²/z13⌋`, `L13·zCertHi ≤ U13²`.

### Pass 2 — Independent kernel replay

- Export: `lake env $TC/leanexport N13Final -- N13Final.n13_main N13Final.n13_main_existsUnique
  N13Final.n13_main_seal > l3_scratch/n13final.ndjson` → EXIT 0, 300,461,601 bytes (56.6 s, 3.2 GB RSS).
  Contents (parsed): the three target theorems; 34,046 theorems in all; axioms exactly `propext`,
  `Quot.sound`, `Classical.choice`; the 4 built-in `Quot` declarations; 2 `opaque` constants, both from
  Lean core (`String.Internal.append`, `Lean.opaqueId`), which are not axioms.
- Replay: `$TC/leanchecker-paranoid --from-export l3_scratch/n13final.ndjson` (single run, nothing else
  replaying) → stdout `Lean default kernel accepts the solution`, EXIT 0; 2,191.37 s wall,
  1,443.81 s user, max RSS 2.43 GB (logs `l3_scratch/paranoid.out/.err`).
- Comparator with my own challenge (`l3_scratch/chal/gen_chal.py`): the definitions block of
  `Erdos103/Defs.lean` (copied verbatim; `Plane`, `IsSeparated'`, `separatedSets`, `IsMinimiser`,
  `Congruent`, `h`, `diamImage`, `minDiam`), `N13Cert.P13` generated from the certificate's
  `coefficients_lo_to_hi` (not from the Lean source), `zSealLo/Hi` generated from seal 009's decimal
  `z_lo/z_hi`, and the three statements with `sorry`. Compiled with
  `lake env lean -o l3_scratch/chal/build/L3Chal.olean l3_scratch/chal/L3Chal.lean`, exported with
  `leanexport L3Chal -- <3 theorems> <kernel-literal builtins: Nat, Nat.zero, Nat.succ, Nat.add … Nat.log2,
  String, String.mk, String.ofList, Char, Char.ofNat, List, List.nil, List.cons, Bool, Bool.true,
  Bool.false, Eq, Eq.refl>`; config `l3_scratch/chal/comparator_l3.json` (3 theorem names, no
  definition holes, permitted axioms `propext`, `Quot.sound`, `Classical.choice`). Command:
  `lake comparator --config l3_scratch/chal/comparator_l3.json --challenge-from-export
  l3_scratch/chal/<C>.ndjson --solution-from-export l3_scratch/n13final_cmp.ndjson
  --inadvisably-no-sandbox` (macOS has no `bwrap`). `n13final_cmp.ndjson` is the same solution export
  with the same builtin roots added (`lake env $TC/leanexport N13Final -- <3 theorems> <builtins>`,
  300,462,641 bytes, 45 s).

  | challenge | change | comparator |
  |---|---|---|
  | `L3Chal` | none | rc 0: `Running Lean default kernel on solution` / `Lean default kernel accepts the solution` / `Your solution is okay!` (1,176.74 s wall, 2.06 GB RSS) |
  | `L3ChalBadCoef` | constant coefficient of P13 + 1 | rc 1, `Const does not match between challenge and target 'N13Cert.P13'` |
  | `L3ChalBadMinDiam` | `sInf` → `sSup` in `minDiam` | rc 1, `Const does not match between challenge and target 'Erdos103.minDiam'` |
  | `L3ChalBadRange` | 9.93 → 9.92 in the statements | rc 1, `Challenge and solution theorem statement do not match: 'N13Final.n13_main'` |

  (Attempts without the builtin roots were refused with `Const not found in challenge 'String.mk'`
  and then `Const not found in solution 'String.mk'`, as expected; each negative control was run against
  both solution exports with the same result.)

### Pass 3 — Program provenance

- `shasum -a 256 -c BUILD_N13_REGEN.sha256` → 197/197 OK on `build/n13_regen` and on the copy
  `build/n13_l3a` (all runs below used copies; the shipped directory is untouched, re-checked at the end).
- `gen_n10_12_13/results/` was backed up (`l3_scratch/results_backup/`, `l3_scratch/results.sha256`,
  52 files) and restored after every generator run; final check 52/52 OK.
- (a) `python3 -B -I gen_n10_12_13/emit_lean.py env --n 13 --tag _l3a --out l3_scratch/env/Env13.lean`
  → byte-identical to `N101213VM/Env13.lean`. `env13` is in any case validated in Lean by
  `rootTablesOK13`, `chunkTables13` and `env13_L`. (Compiling `env.json` from the certificate was not
  done; optional.)
- (b) `python3 -B -I gen_n10_12_13/emulate.py --n 13 --tag _l3a --jobs 6` → `"verdict": "ACCEPT"`,
  scope full, `roots_covered` 24,992, 0 problems; 3,125 cores, all referenced; 25,072 chunks,
  3,095,170 tree words; 3,458,536 total words; root SHA `f9c2f5d2…4fb7d7`. Identical to the recorded
  `n13_regen_emulate.json` except the timing field.
- (c) `rechunk.py --src-tag _l3a --tag _regen_b1000 --budget 1000` → PASS, 25,861 chunks, 3,095,959
  tree words, 869 peeled, `tree_sha256 589eade0…`; `emulate.py --tag _regen_b1000` → ACCEPT,
  3,459,325 words, same root SHA; `rechunk_diff.py --a _l3a --b _regen_b1000` → PASS (D1–D6 true);
  `regen_check.py --tag _regen_b1000` → PASS (reference verifier accepts: farkas 43,998, cone 4,159,
  local 8; core table 3,125 cores, 187,293 words, `ref_ok_F` 1,475). Each JSON is identical to the
  packet's record except source/tag names and timings.
- (d) `emit_lean.py shards --n 13 --tag _regen_b1000 --out l3_scratch/regen/N13Replay` → 69 files,
  max 8,954 lines, 62,854,239 bytes. `diff -rq l3_scratch/regen/N13Replay N13Replay` → only
  `Bench/`, `README_M5b.md`, `comparator_n13_m5b.json` (hand-written, packet only); every shard,
  `Tab`, `Pool`, `Top`, `shards.json` and the root `N13Replay.lean` are byte-identical. Counts agree
  with the spec: 313 core groups, 3,702 segment theorems, 869 peeled chunks.
- (e) Files read per step (from the code): `emit_lean env` reads `build/env.json`; `emulate` reads
  `env.json`, `root.bin`, `cores.bin`, `chunks_*.bin` (writes `roots.bin`, `trace_*.txt` into the build
  and `results/n13{tag}_emulate.json`); `rechunk` reads the source `env.json`, `chunks_*.bin`,
  `sidecar_*.txt` and copies `env.json`, `root.bin`, `cores.bin`, `subset.json` (imports `regen_core`,
  `regen`, `m0index`); `rechunk_diff` reads both builds and both `_emulate.json`; `regen_check` reads the
  build, its `_emulate.json`, `gpu_certified/phase1/verify_exact_cert.py` and
  `proofs/n13_exact/n13_certificate.json.gz`; `emit_lean shards` reads the build via the emulator
  readers; `emit_lean check/tamper` also read `N101213VM/Env13.lean`, `VM.lean`, the `_emulate.json`
  and `trace_*.txt`.
- (f) **What is established about `build/n13_regen`.** Established: its 197 files match
  `BUILD_N13_REGEN.sha256`; the emulator accepts it; it re-chunks deterministically into the shipped
  `N13Replay/` byte-for-byte; the reference verifier (`regen_check`) accepts it. Not established: that
  `coretable.py` / `regen.py` (highspy, numpy; not installed) produce exactly these bytes. **This does
  not matter for soundness**: `n13_main` uses the data only through `N13Replay.n13_program_accepted :
  CoreProgramAccepted env13 coreTab`, which the kernel checks by evaluation, and
  `n13_rootLayer` / `coreClosed13_of_coreOK` hold for an arbitrary core table and stream; `env13` is
  validated by kernel theorems against `grid13` and the `N13Cert` frames. Wrong or adversarial data
  can only make the kernel check fail (Pass 6), never prove a false statement.

### Pass 4 — VM fidelity (`N101213CoreVM` vs ISA §4.10, §6.5, §6.6)

Read in full: `N101213CoreVM/Body.lean`, `Table.lean`, `Root.lean`. Matches the ISA on:
`CTRL/CORE` layout (low 5 bits 26, `t@5(2)`, `id@7(20)`, `mask@27(30)`; `Table.lean:105-122`); core body
ops (`coreStep`, `Body.lean:84`: NOP on word 0; run state: NARROW, EMPTY, FTERM, SPLIT, everything
else fails; far state: FTERM, FFIN, everything else fails; `done`/`fail` fail on a nonzero word);
the core box has `q + 2` points, anchors in slots 0–1, cells from slot 2 (`coreState`, `Body.lean:192`);
`1 ≤ q ≤ k`, cells a sorted sub-list of the pool with full record equality (`coreCellsOk`,
`cellsIn`, `Body.lean:173-200`); the point bound `q + 2` in NARROW/EMPTY/SPLIT (`geo.n`) and in FTERM
(`i < j < q + 2`, `execFTermQ`, `Body.lean:41-57`, with the size's `n = 13` used only to decode the edge
code); closure test `g_t(C) ⊆ P ∪ {v}` (`coreClose`, `Table.lean:111`); positions `16·pack + depth`,
segments `(p, h, q, h', items)`, items `close w` / `leaf w deps code`, last segment demands exhaustion
(`csegDone`, `Root.lean:243`), chain from `(0, 0)` (`CRootCovered`, `Root.lean:276`).

Places where Lean accepts something the ISA rejects, and why soundness does not need them:

1. `coreMatch` (`Table.lean:105`): the mask equality only decides *whether* a word is consumed at a
   child; a consumed word must still pass `coreClose` with a refuted core. `coreProgramAccepted_leaves`
   is proved for an arbitrary `tab` (any `tm`).
2. `cresume` (`Root.lean:149-183`) rebuilds the stack from the digits of `p` without re-applying the
   count and symmetry pruning; it is only used at a position `q` that the previous segment reached as
   a genuine event (`csegDone` demands `last = q`), and `runCSeg_sound` carries `PrefOK` for it.
3. The hold rule (`holdOk`, `Root.lean:200`) and "every word consumed" are not used by the soundness
   proof (`runClose_pos` / `runLeaf_pos` case-split them away); what is used is that each leaf event
   has an accepted chunk and that the last segment ends in an exhausted search.
4. Unused / upper bits of some words are not validated (e.g. `id` is read mod 2^20, `t` mod 4); the
   Lean decoding is the semantics that is proved sound.
5. `imgSel` (`Table.lean:86`) treats every `t ∉ {0,1,2}` as `g3`; `t < 4` by construction and each
   choice is one of the four images.
6. Stored tree sizes (`treeSized`) are checked but not needed: any core returned by `CoreTree.get` is a
   leaf of the tree, and every leaf is refuted (`TreeRefuted`).
7. Fuel (`WALK_FUEL`, `fuel` of `runCoreCode`): exhaustion fails, so it can only reject.

Essential checks (confirmed by mutation, Pass 6): the point bound `q + 2` (A4a/A4b are accepted if the bound
is 13 and rejected with the real bound `q + 2`), the cell-list checks, the image test, the id lookup,
and full chunk acceptance on each leaf.

### Pass 5 — Soundness chain

`N13Final.lean:42-67`: `cover13 := cover13_of_rootLayer (fun P avail hvis hcard =>
(n13_rootLayer n13_program_accepted P avail hvis hcard).imp id (fun ⟨_, _, hok, hgt, hsub⟩ =>
coreClosed13_of_coreOK hok hgt hsub))`; `n13_main := n13_conditional cover13` (and the `∃!` / seal
variants likewise).

- `N13Replay.n13_program_accepted : CoreProgramAccepted env13 coreTab` — kernel evaluation of 313
  core groups (`TreeRefuted`), 3,702 segments and 869 peeled chunks; no axioms.
- `N101213CoreRootSound.n13_rootLayer` (`N101213CoreRootSound/Inst13.lean:36`) — for any `tab` with
  `CoreProgramAccepted env13 tab`, every `Visit … 11 (range 30) P avail` with `P.card = 11` has
  `LeafAccepted13 P` or a core with `coreOK env13 core = true`, `gt = id ∨ gt ∈ poolMaps grid13` and
  `(cells.map idx).toFinset.image gt ⊆ P`. From `coreProgramAccepted_leaves grid13_wf rootTablesOK13`
  (`cRootCovered_sound`, `runCSeg_sound`, `coreProgramAccepted_paths`). `rootTablesOK13`: every clause
  by `decide +kernel`.
- `N101213CoreSound.coreClosed13_of_coreOK` (`N101213CoreSound/Inst13.lean:36`) — `coreOK` ⇒
  `CoreRefuted grid13 (cells)` (`coreRefuted_of_coreOK` via `GoodR`, `goodR_vmStep`,
  `coreRefuted_of_stEmpty` with `env13.geo.L ≤ grid13.L` from `env13_L`) ⇒ `CoreClosed13 P`.
- `N13Bridge.cover13_of_rootLayer` (`N13Bridge/Cover13.lean:81`) — `LeafAccepted13` ⇒ `BoxClosed` by
  chunk soundness with `chunkTables13 : ChunkTablesOK env13 U13 z13 S13`; `CoreClosed13` ⇒ `BoxClosed` by
  `boxClosed_of_core_finset` (`N101213Core/CoreClosure.lean`: `Admissible.restrict` keeps the two
  anchors and an injective selection; `map_rho1/2/3` transport by `flipX` with anchor swap / `flipY`;
  `cellBox_rho`) ⇒ `Cover13` via `cover13_of_visit`.
- `N13Cert.n13_conditional` (previously audited) — `Cover13` ⇒ the three statements.

Every hypothesis is discharged by a named kernel-checked theorem; no `Prop` hypothesis is assumed.
Non-vacuity: `N101213CoreRootSound.exists_leaf_or_core13` (search states with `|P| = 11` exist),
`N101213CoreSound.NonVacuity` (`core0_ok`, `core0_refuted`, three rejected copies) and
`N13Bridge.Tamper13` (mutated `env13` rejected) build cleanly
(`LEAN_NUM_THREADS=6 lake build N13Bridge.Tamper13 N101213CoreSound.NonVacuity` →
`Build completed successfully (5307 jobs).`, 0 warnings). `CoreRefuted` is not vacuous: it quantifies
over all `s ≥ g.L` and all admissible configurations, and the box `coreBox g C` contains genuine
configurations (the cells are boxes of the root grid).

### Pass 6 — Adversarial

**Authors' tamper set.** `LEAN_NUM_THREADS=6 python3 -B -I gen_n10_12_13/emit_lean.py tamper --n 13
--tag _regen_b1000 --run` → EXIT 0, `"verdict": "PASS"`: 21/21 mutations rejected by Lean (each "Tactic
`decide` proved that the proposition … is false"), 3/3 controls accepted, emulator agrees where
applicable; identical to the recorded `n13_regen_b1000_tamper.json` except `lean_seconds`. Each copy in
`scratch/tamper_n13_regen_b1000/` was diffed against its control (`l3_scratch/tamper_items2.py`,
`tamper_cores.py`, words decoded numerically): each differs in exactly the stated entry
(`core_wrong_mask`: mask bit 31; `core_wrong_id`: id+1; `core_id_out_of_range`: id 3125;
`core_wrong_gt`: t 1→0; `core_dropped/swapped/repeated`: item sequence only; `tree_word`: NARROW
k+2^17 in one leaf chunk; `leaf_peek_wrong`: peek word → 0; `leaf_dropped`; `segment_*`: `p`/`h`/`q`/`h'`
only; `core_body_word`: word 1 k+1; `core_body_dropped_word`: last word dropped;
`core_body_ctrl_word`: word 0 → 0x31a; `core_cell_replaced`: pl19 → pl2, re-sorted;
`core_cells_unsorted`; `core_cell_record_altered`: pl19 `w` 2048 → 4096; `table_wrong_size`: size 1 → 2).

**Auditor cases** (all files in `l3_scratch/adv/`, outside the default build; each case states the real
check with one mutated object, closed by `decide +kernel`; command `LEAN_NUM_THREADS=6 lake env lean
l3_scratch/adv/<File>.lean`; emulator verdicts via its `run_chunk` / root-only runs on copies).

*Core bodies and cells* (`AdvCore.lean`, core 39: cells (3,12,15,20), 18 words; statement
`coreOK env13 X = true`):

| case | mutation | Lean | emulator |
|---|---|---|---|
| ctrl_core39 | auditor re-encoding | accepted | ACCEPT |
| A1 | bit 20 of word 0 flipped | rejected | REJECT |
| A1b | FTERM weight w+1 (legitimate slack) | accepted | ACCEPT |
| A1c | FTERM weight 2^27 → 1 | rejected | REJECT |
| A1d | NARROW k+1 | rejected | REJECT |
| A2 | cell 15 → 16 | rejected | REJECT |
| A3 | cells reordered | rejected | REJECT |
| A4a | body EMPTY on slot q+2 (an unused slot, box zero) | rejected | REJECT |
| A4a_ctrl | EMPTY on the pair (anchor 0, cell 1), which is feasible | rejected | REJECT |
| A4b | FTERM upper on slot q+2 + FFIN | rejected | REJECT |
| A4c/A4d/A4e | LOCAL / CONE / DELEGATE in a body | rejected | REJECT |
| A4f | 12 cells (> k) | rejected | REJECT |
| A4g | empty cell list | rejected | REJECT |
| A4a_bound13 / A4b_bound13 | same bodies, point bound 13 instead of q+2 | **accepted** | — |

The last row shows the point bound `q + 2` is what stops a body from "refuting" with the zero boxes of
unused slots.

*Segments* (`AdvSeg.lean`, statement `csegOK env13 coreTab 0 0 619167491076507 13546508716605499 X =
true`, `s0`: 59 items, 38 closes):

| case | mutation | Lean | emulator (root-only on a copy) |
|---|---|---|---|
| ctrl_s0 | auditor re-nesting | accepted | — |
| A5 | first CORE id 0 → 1 | rejected | REJECT (`n13_l3a5`) |
| A6a / A6b | t 0 → 1 / 0 → 3 | rejected | REJECT (`n13_l3a6a/b`) |
| A7a | close items 0 and 1 swapped | rejected | REJECT (`n13_l3a7a`) |
| A7b | close item 0 moved behind leaf item 8 | rejected | REJECT (`n13_l3a7b`) |
| A8 | chunks of leaves 8 and 13 exchanged | rejected | — |
| A8b | leaf 8 carries the chunk of leaf 13 | rejected | — |

*Environment, frames, cutoff, brackets, tree* (`AdvEnv.lean`; each case stated as `P` and as `¬P`,
both by `decide +kernel`, exactly one elaborates):

| case | statement | result |
|---|---|---|
| E0 (3 controls) | `U_eq`, `g1_eq`, `box_eq` clauses on `env13` | P |
| E1 | U+1 with U2, S, SU consistent: `wfScalars` / `U_eq` / `chunkTablesCheck` | P / ¬P / ¬P |
| E2 | pool cell 5 `g1` doubled: `g1_eq` clause | ¬P |
| E3 | boxes of pool cells 5 and 6 exchanged: `box_eq` clause | ¬P |
| F0 | `chunkTablesCheck env13 U13 Fs13` (control) | P |
| F1 / F2 | frame 3, t11, entry 7: y0 − 1 / y0 − U/100 (outward) | ¬P / ¬P |
| F3 | same entry y0 + 1 (inward, control) | P |
| F4 | same entry x1 + 1 (outward) | ¬P |
| F5 | last frame dropped | ¬P |
| C0 | `L13·zCertHi ≤ U13²` (control) | P |
| C1 | `(L13+1)·zCertHi ≤ U13²`, `(L13+1)·zCertLo ≤ U13²` | ¬P, ¬P |
| C2 | `env13.geo.L − 1 = L13` | ¬P |
| B0 / B4 | `Bracket13 zSealLo zSealHi`, `Bracket13 9.9300357 9.9300358` (controls) | P / P |
| B1 / B2 / B3 | lo above root / hi below root / lo = 9.92 | ¬P / ¬P / ¬P |
| T0 | `Nat.beq 16 cr0_15.size` (control) | P |
| T1 / T2 | `treeSized (node 17 cr0_15 cr16_32)` / `Nat.beq 17 cr0_15.size` | ¬P / ¬P |

The frame tables and the cutoff are tight: one unit outward (or `L13 + 1`) is rejected, one unit
inward is accepted.

Emulator runs on the mutated streams: `python3 -B -I gen_n10_12_13/emulate.py --n 13 --tag _l3a5
--root-only --jobs 2` (and `_l3a6a`, `_l3a6b`, `_l3a7a`, `_l3a7b`) → all `REJECT` ("CORE: image of the
core is not inside the prefix" for A5/A6a/A6b; "segment words left over" for A7a/A7b). Their result
files were moved to `l3_scratch/myresults/`; `results/` re-verified 52/52.

## 5. Files written by this audit

`l3_scratch/` (all scripts, logs, exports, adversarial files), `.lake/build`, new build copies
`gen_n10_12_13/build/n13_l3a`, `n13_regen_b1000`, `n13_l3a5`, `n13_l3a6a`, `n13_l3a6b`, `n13_l3a7a`,
`n13_l3a7b`, `scratch/tamper_n13_regen_b1000/` (authors' tamper script) and this report. No packet file
was modified; `gen_n10_12_13/results/` was restored (52/52 sha256 OK) and the shipped
`build/n13_regen` still matches `BUILD_N13_REGEN.sha256` (197/197).

Timings and memory figures above are informational only (shared host).
