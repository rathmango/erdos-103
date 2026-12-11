# M5b: kernel replay of `n = 13` with the core-table root layer (`N101213CoreVM`, `N13Replay`)

Branch `rathmango/m5b-n13replay`, base `research/n10-12-13-lean4` at `88bf08a`.
Input build: `gen_n10_12_13/build/n13_regen_b1000` (copied read-only from the M0b worktree;
`root_sweep = 2`, emulator verdict ACCEPT, root-list SHA-256
`f9c2f5d2639b0eaab59d9162c9d840278dd5d272d14bf105727c9cb7cb4fb7d7`).

**What this milestone is.** A Lean 4 virtual machine for the core-table root layer of ISA
4.10 / 6.5, a segmented layout of that layer (new ISA 6.6), and the whole `n = 13` program
replayed by the Lean kernel:

```lean
theorem N13Replay.n13_program_accepted : CoreProgramAccepted env13 coreTab
```

`#print axioms N13Replay.n13_program_accepted`: "does not depend on any axioms".

**What it is not.** No soundness statement is proved here (the task excludes it). The theorem
says that a Boolean checker, written as Lean definitions, accepts the emitted data. That this
acceptance implies anything about point configurations is the work of a later milestone;
section 9 lists what that proof needs. Nothing here is a claim about Erdős Problem #103.

## 1. Gates

All timings were taken on a shared host (18 cores: 6 performance, 12 efficiency; 46–48 users
logged in; 1-minute load between 12.8 and 86.5 during the comparator run). Nothing was done
to quiet it. Every time below is an upper bound for an idle host.

| gate | threshold | measured | verdict |
|---|---|---|---|
| kernel acceptance with no axioms | accepted, no axioms | `lake build N101213CoreVM N13Replay` succeeds; `#print axioms N13Replay.n13_program_accepted`: "does not depend on any axioms"; `lake comparator --paranoid`: rc 0, "Your solution is okay!", all six kernels accept (`leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `leanchecker`) | **PASS** |
| comparator peak RSS | ≤ 5.5 GiB | **2.062 GiB** (2,111.5 MiB, `con-leche`); sum over the process tree, sampled once per second: 2,158.8 MiB | **PASS** |
| `leanchecker-paranoid`, 1 thread, per word over the whole export | ≤ 0.62 ms/word | per program word (3,459,325): **0.526 ms wall / 0.449 ms CPU** inside the comparator (1,819.8 s / 1,552.1 s), **0.504 ms wall / 0.466 ms CPU** standalone (1,742.45 s / 1,612.74 s, load 37 → 30). Per tree word only (3,095,959): 0.588 / 0.501 and 0.563 / 0.521 | **PASS** (both runs, both divisors) |
| comparator wall time | ≤ 120 min (loaded upper bound) | **104.9 min** (6,293.67 s wall, 11,206 s CPU), load 26.8 at the start, 41.2 at the end, 12.8 … 86.5 in between | **PASS** |
| total `n = 13` word-equivalents | ≤ 5.0 M | **3.86 M** (median of three paired rounds; worst round 3.95 M): 3,095,959 tree words + 570,036 for the root layer + 195,830 for the core table. Cross-check on the whole export: 4.01 M (section 7.5) | **PASS** |

Other results (no threshold in the task):

| item | result |
|---|---|
| differential check (section 5.1) | PASS; root-list SHA-256 equal to `emulate.py --n 13` |
| tamper (section 5.2) | 21 of 21 mutations rejected by Lean, 3 of 3 controls accepted |
| cold `lake build N101213CoreVM N13Replay` | 890.4 s wall, 1,403.5 s CPU, peak RSS 988 MiB (largest process), load 24.8 → 10.5 |
| `nanoda`, 4 threads, whole export | 388.6 s wall, 1,269.3 s CPU, **2,270 MiB**, load 29.8 → 44.5 |
| `.ndjson` of the whole program | 106,298,750 bytes (101.4 MiB) |
| root layer alone | 195.6 s CPU = 570,036 word-equivalents: **1.35 per visited prefix**; **3.81 per `CORE` word** if the whole layer is charged to the `CORE` words; 0.66 per search step |
| `coreHit` alone on a consumed word | 0.69 word-equivalents per `CORE` word |
| core table alone | 67.2 s CPU = 195,830 word-equivalents (1.05 per core body word) |
| proof rules | no `native_decide` / `ofReduceBool` / `axiom` / `opaque` / `unsafe` / `partial` / `implemented_by` / `set_option` in the new Lean files; the only `sorry` is the comparator placeholder `N13Replay/Bench/Challenge.lean` (outside the default build); `module` header in every file; lines ≤ 120 characters; files ≤ 8,987 lines |

## 2. File map

| path | lines | content |
|---|---|---|
| `gen_n10_12_13/ISA.md` §6.6 | +76 | **new subsection** "Segmented core-table stream": events, positions, items, holds, segments, equivalence with 6.5. Nothing else in the ISA changed |
| `N101213CoreVM/Body.lean` | 217 | core bodies (ISA 4.10): `execFTermQ`, `coreStep`, `runCoreCode`, `Core`, `cellsIn`, `coreState`, **`coreOK`** |
| `N101213CoreVM/Table.lean` | 132 | `CoreTree` (`get`, `size`), `treeOK`, **`TreeRefuted`**, `CoreTab`, `coreMatch`, `coreClose`, **`coreHit`** |
| `N101213CoreVM/Root.lean` | 292 | `cadvanceBurst`, `cadvance`, `cresume`, `CSeg`, `runClose`, `runLeaf`, **`csegOK`**, `CRootCovered`, **`CoreProgramAccepted`** |
| `N101213CoreVM.lean` | 9 | root module |
| `N13Replay/Pool.lean` | generated | the 30 pool cells as named records `pl0 … pl29` |
| `N13Replay/C0.lean … C3.lean` | generated | the 3,125 cores in 313 groups `cr<a>_<b> : CoreTree`, one theorem `ok_cr<a>_<b> : treeOK env13 cr<a>_<b> = true` per group |
| `N13Replay/Tab.lean` | generated | the table as a tree over the groups (`ct<i>`), `coreTab : CoreTab`, **`cores_refuted : TreeRefuted env13 coreTab.tree`** (a proof term over the group theorems) |
| `N13Replay/P0.lean … P12.lean` | generated | the 869 peeled chunks (targets of `DELEGATE`): `k<j>`, `c<j>`, `d<j>`, `ok<j> : verifyChunk env13 k<j> d<j> c<j> = true`, `cov<j> : BoxCovered env13 k<j>` (same layout as `N12Replay/P*.lean`) |
| `N13Replay/S0.lean … S48.lean` | generated | the 3,702 segments `s<i> : CSeg` with `seg<i> : csegOK env13 coreTab p h q h' s<i> = true`, and one chain theorem `chain<f>` per file |
| `N13Replay/Top.lean`, `N13Replay.lean` | generated | **`n13_program_accepted`**; root module |
| `N13Replay/shards.json` | generated | manifest: every kernel theorem with its words, leaves, `CORE` words, search steps, visits and positions |
| `N13Replay/Bench/Defs.lean` | 77 | **not in the default build.** `wsegOK` (the root layer without chunks), `hitsOK` (`coreHit` alone) |
| `N13Replay/Bench/Walk0 … Walk10.lean`, `Hits0 … Hits2.lean`, `bench.json` | generated | not in the default build: the 3,702 segments without their chunks; `coreHit` on every 5th close event (29,896 triples) |
| `N13Replay/Bench/Challenge.lean` | 28 | not in the default build: comparator placeholder, **the only `sorry`** |
| `N13Replay/comparator_n13_m5b.json` | 13 | measurement-only comparator configuration |
| `gen_n10_12_13/emit_lean.py` | +1,612 | additive: core-table mode of `shards`, `check`, `bench`, `tamper` (selected by `root_sweep = 2` of the build); no existing line changed |
| `gen_n10_12_13/measure_m5b.py` | new | the measurements of section 7 |
| `gen_n10_12_13/results/n13_regen_b1000_{emulate,lean_check,tamper,m5b_measurements}.json` | new | emulator report on the copied build, differential check, tamper, measurements |
| `lakefile.toml` | +6 | `[[lean_lib]]` blocks `N101213CoreVM`, `N13Replay` appended at the end |

Frozen paths: `git diff --name-only 88bf08a` lists `gen_n10_12_13/ISA.md`,
`gen_n10_12_13/emit_lean.py`, `lakefile.toml` only; every other change is a new file.
`N101213VM/Env13.lean` is used unchanged (`env13`). `emit_lean.py shards --n 12 --tag _b1000
--out scratch/…` reproduces the 61 committed files of `N12Replay/` and `N12Replay.lean` byte
for byte (checked with `cmp` after the last edit of the emitter).

Size of the generated library: 69 Lean files, 62.9 MB, at most 8,954 lines per file, every
line at most 120 characters.

## 3. Design of the segmented core-table layer

### 3.1 The problem

ISA 6.5 defines the root layer of `n = 13` as one depth-first search that reads one stream of
149,477 `CORE` words: 423,027 visited prefixes, 864,601 search steps (candidate evaluations
and frame pops), 24,992 emitted roots. The M1 measurements price a search step at about
115 KiB of kernel memory inside one theorem, so the search cannot be one kernel theorem, and
the stream has to be cut. A cut needs two things that 6.5 does not have: a name for "where
the search is" that a later theorem can start from, and a way to make the pieces add up to
the unsegmented run.

### 3.2 Events, items, positions, holds (ISA 6.6)

* An **event** is a reached child that is closed by a `CORE` word (*close event*) or emitted
  as a root (*leaf event*). The search orders the events: 149,477 + 24,992 = 174,469 events.
* There is one **item** per event: `CSeg.close w` (the consumed word) or
  `CSeg.leaf w deps code` (the *peek word* `w`, i.e. the next unconsumed word at that moment,
  `0` if none, and the tree chunk of the emitted root).
* The **position** of an event at the prefix `[c_1 < … < c_d]` is
  `16 · (Σ c_t · 32^(d−t)) + d`. Right after an event the search holds exactly one frame per
  proper prefix, with the candidates above the next cell of the path, so the search state is
  a function of the position; `cresume` rebuilds it. Position `0` is the start and, as an
  end, exhaustion.
* For each item the search is continued to the next event with the item's word as the only
  word it may consume (`cadvance … w …`). A `close` item needs a close event, a `leaf` item
  a leaf event whose raw box is accepted by the item's chunk.
* The **hold** makes the pieces add up. After `leaf w …` the hold is `w + 1`, after `close`
  it is `0`; an item with word `w` requires hold `0` or `w + 1`. So once a leaf item has
  named `w` as the next unconsumed word, every following item is about the same `w` until a
  `close w` consumes it; `hold = 1` (after `leaf 0`) says the stream is exhausted. At the end
  of the program the hold must be `≤ 1` and the search, continued with no word, must be
  exhausted.
* A **segment** `(p, h, q, h', seg)` runs the items of `seg` from position `p` with hold `h`
  and must stop at position `q` with hold `h'` (`q = 0`: the end of the program).
  `CRootCovered` chains segments `(0, 0) → … → (0, 0)`.

ISA 6.6 states and argues the equivalence: the concatenated `close` words of an accepted
chain are a stream that the unsegmented search of 6.5 accepts, with the same closed prefixes
and the same roots in the same order. `emit_lean.py check --n 13` tests the data side of
this (section 5): the concatenated words of the emitted text are the stream of `root.bin`,
and every peek word is the next word of that stream. `emulate.py` is not changed.

Soundness will not need the equivalence, the hold or the mask equality (section 9): a
consumed word closes its prefix because of the tests on `id` and `g_t(C)` alone.

### 3.3 The VM (`N101213CoreVM`)

Every check is a separate definition; hot paths use recursors and `Nat.add/sub/mul/div/mod/
beq/ble` only, as in `N101213VM`.

**Core bodies (`Body.lean`, ISA 4.10).** A core is `⟨cells, code⟩`. `coreOK env core` is
`coreCellsOk ∧ coreBodyOk`:

* `coreCellsOk`: `1 ≤ q ≤ k` and `cellsIn env.pool cells`: walking the pool in order, a pool
  record whose `idx` is the `idx` of the next cell must equal that cell in all ten fields
  (`cellEq`). So the cells are pool records and strictly increasing.
* `coreBodyOk`: the box is both anchors and the `q` cell boxes at slots `2 …` (`coreState`);
  the body runs through `runCoreCode n ⟨q + 2, U2, L⟩` and must end accepted (`vmAccepted`,
  the M1 definition).
* `coreStep` is the word step of 4.10 and nothing else: `NARROW`, `EMPTY`, `SPLIT` are the
  M1 definitions `execNarrow`, `execEmpty`, `execSplit` called with the scalars
  `⟨q + 2, U2, L⟩`; `FTERM` is the new `execFTermQ` (edge code decoded with the size's `n`,
  bound `i < j < q + 2`, then the M1 `farkasLower` / `farkasUpper`); `FFIN` is the M1
  `execFFin`; `CONE`, `LOCAL` and every `CTRL` word fail (`coreStepCold`).

**Core table (`Table.lean`).** `CoreTree` is a binary tree of cores in file order whose
nodes store the number of cores of their left subtree; `CoreTree.get t id` descends by these
sizes. `treeOK env t` (sizes right and every core `coreOK`) is what the kernel evaluates on a
group of cores; `TreeRefuted env t` is the inductive closure (`eval` for a kernel-evaluated
subtree, `node` for an inner node with `Nat.beq sz a.size = true`), so the upper part of the
table is a proof term and no kernel theorem runs more than one group.

The test on a word at a reached child (`coreHit tree pk M mrev`):

* `coreMatch pk M`: `pk / 2^27 = M` and `pk % 32 = 26` (a `CTRL/CORE` word whose `mask`
  field is the mask of `P ∪ {v}`). `M = Σ 2^c` is carried in `CFrame.mask` for this test only
  (`tm / w` with `tm = 2^m` and `Cell.w = 2^(m−c)`).
* `coreClose tree pk mrev`: `tree.get id` must exist (`id <` number of cores) and
  `imgIn (imgSel t) mrev cells`: for every cell `c` of the core, the digit of the image
  `g_t(c)` in the reversed code `mrev = Σ_{c ∈ P ∪ {v}} 2^(m−1−c)` is `1`. The reversed code
  is the M1 `FS.code` plus `Cell.rbit`; the bit of the image is `Cell.rbit` (`t = 0`) or
  `Cell.g1/g2/g3`, the constants the M1 symmetry rule already uses.
* result `miss` (no match: nothing consumed), `closed`, or `bad` (match, but `id` or `g_t`
  wrong: reject).

**Root layer (`Root.lean`).** `cadvanceBurst` is the M1 `advanceBurst` step (count rule,
symmetry rule, `filterRow`; frames are `N101213VM.Frame`) with `coreHit` evaluated at a
reached child: `closed` returns `CBurst.closed` with the stack that has dropped the child,
`miss` recurses or returns the leaf, `bad` fails. No box is narrowed. `cresume` is the M1
`resume` generalised from depth `k` to any depth `1 … k` (the low four bits of the position
are the depth). `runClose`, `runLeaf`, `runCSeg`, `csegDone`, `csegOK` implement 6.6;
`runLeaf` runs the chunk exactly as M1 does (`vmAccepted (runCode env geo code (VM.run st st
[] deps))`). `CoreProgramAccepted env tab := TreeRefuted env tab.tree ∧ CRootCovered env tab
0 0`, where `CRootCovered` also carries `BoxListCovered (BoxCovered env)` for the dependency
keys of every segment (the M1 predicates).

### 3.4 Theorem sizes

* Segments are packed greedily with the cost `tree words + search steps + CORE words ≤
  1,000` (`--budget`, `--step-cost`, `--close-cost` of the emitter). 3,702 segments: tree
  words per segment 0 … 1,000 (median 740), `CORE` words 0 … 285 (median 22), search steps
  1 … 2,278 (median 122), leaves 0 … 26. Seven segments are above 1,000 because one event
  alone is: an item cannot be cut, and the longest search between two events is 2,278 steps
  (the search-only segment `seg3699`: 116 MiB in `leanchecker-paranoid`).
* Core groups: consecutive cores with `body words + 4 · cells ≤ 1,000`: 313 groups of 4 … 17
  cores, 109 … 770 body words.
* Peeled chunks are the chunks of the build (budget 1,000 words): 869 theorems of 499 …
  1,000 words.
* In total 4,884 kernel-evaluated theorems plus 312 size checks of table nodes.

## 4. Statements

```lean
-- N101213CoreVM/Body.lean
def coreOK (env : Env) (core : Core) : Bool := band (coreCellsOk env core.cells) (coreBodyOk env core)

-- N101213CoreVM/Table.lean
inductive TreeRefuted (env : Env) : CoreTree → Prop where
  | eval (t : CoreTree) (h_ok : treeOK env t = true) : TreeRefuted env t
  | node (sz : Nat) (a b : CoreTree) (h_sz : Nat.beq sz a.size = true)
      (h_a : TreeRefuted env a) (h_b : TreeRefuted env b) : TreeRefuted env (CoreTree.node sz a b)

-- N101213CoreVM/Root.lean
def csegOK (env : Env) (tab : CoreTab) (p h q h' : Nat) (seg : CSeg) : Bool

inductive CRootCovered (env : Env) (tab : CoreTab) : Nat → Nat → Prop where
  | last (p h : Nat) (seg : CSeg) (h_ok : csegOK env tab p h 0 0 seg = true)
      (h_deps : BoxListCovered (BoxCovered env) (csegDeps seg)) : CRootCovered env tab p h
  | seg (p h q h' : Nat) (seg : CSeg) (h_ok : csegOK env tab p h q h' seg = true)
      (h_deps : BoxListCovered (BoxCovered env) (csegDeps seg))
      (h_rest : CRootCovered env tab q h') : CRootCovered env tab p h

def CoreProgramAccepted (env : Env) (tab : CoreTab) : Prop :=
  TreeRefuted env tab.tree ∧ CRootCovered env tab 0 0

-- N13Replay
theorem ok_cr<a>_<b> : treeOK env13 cr<a>_<b> = true := by decide +kernel          -- 313
theorem cores_refuted : TreeRefuted env13 coreTab.tree                              -- proof term
theorem ok<j> : verifyChunk env13 k<j> d<j> c<j> = true := by decide +kernel        -- 869
theorem seg<i> : csegOK env13 coreTab p h q h' s<i> = true := by decide +kernel     -- 3,702
theorem n13_program_accepted : CoreProgramAccepted env13 coreTab :=
  ⟨cores_refuted, (chain0 (chain1 … chain48))⟩
```

In words, `n13_program_accepted` says: every core of the table passes `coreOK` (its cells
are pool records in increasing order, `1 ≤ q ≤ 11`, and its body is accepted on its
`q + 2`-point box); the stored sizes of the table are right; and there is a chain of accepted
segments from the start of the search to its exhaustion in which every `CORE` word closed a
reached prefix under the tests of 6.5, no named word is left over, every emitted root box is
accepted by a chunk, and every `DELEGATE` key of those chunks is covered by an accepted
chunk, recursively.

## 5. Checks

### 5.1 Differential check

`python3 -B -I gen_n10_12_13/emit_lean.py check --n 13 --tag _regen_b1000` →
`results/n13_regen_b1000_lean_check.json`, verdict **PASS**, 8 s. The check tokenises the
emitted Lean text with its own parser (it does not reuse the emitter's data) and compares:

| item | result |
|---|---|
| `Env13.lean` numbers = `env.json`; `Pool.lean` records = the pool of `Env13.lean` | equal |
| cores decoded from `C*.lean` / `Tab.lean` (cells via the `pl` names, body words, stored sizes, `tm = 2^30`) | 3,125 cores, 187,293 body words, 26,596 cells: equal to `cores.bin` |
| **per-core verdicts**: `emulate.run_chunk(…, core_q = q)` on every decoded core | 3,125 accepted |
| concatenated `close` words of `S*.lean` | 149,477 words: equal to the stream of `root.bin` |
| peek word of every item = next word of that stream | all 174,469 items |
| Lean-faithful model of `cresume` / `cadvanceBurst` / hold over the decoded constants, every segment run on its own from its start position | 3,702 of 3,702 accepted; 423,027 visits (= emulator `nodes_total`), 864,601 steps |
| chain: `(q, h')` of segment `i` = `(p, h)` of segment `i + 1`, first `(0, 0)`, last `(0, 0)`; chain theorems and `Top.lean` name the segments in order with their dependency proofs | consistent |
| leaf boxes of the segments in order | 24,992 boxes equal to `roots.bin`; **SHA-256 `f9c2f5d2…4fb7d7` = `emulate.py --n 13`** |
| chunks decoded from the text (root key, dependency keys, words) | 25,861 chunks, 3,095,959 words: equal to `chunks_*.bin` |
| **per-chunk verdicts** and digests of the decoded chunks under `emulate.run_chunk` | 25,861 equal to `trace_*.txt`, 0 rejects |
| total words (tree + `CORE` + core bodies + core cells) | 3,459,325 = emulator `total_words` |

`emulate.py --n 13 --tag _regen_b1000` on the copied build: ACCEPT
(`results/n13_regen_b1000_emulate.json`).

### 5.2 Tamper

`python3 -B -I gen_n10_12_13/emit_lean.py tamper --n 13 --tag _regen_b1000 --run` →
`results/n13_regen_b1000_tamper.json`, verdict **PASS**: 21 of 21 mutations rejected by Lean
(`decide` proves the proposition false), 3 of 3 controls accepted, and the emulator verdict
agrees wherever the mutation exists for the emulator. The copies are in
`scratch/tamper_n13_regen_b1000/` (git-ignored); each imports `N13Replay.Tab` and states one
`csegOK` or `treeOK` theorem. Segment cases use the events 4 … 13 of the root layer as one
segment (control accepted); for stream mutations the emulator verdict is its root layer on
the whole mutated stream followed by the covering rule.

| case | mutation | emulator | Lean |
|---|---|---|---|
| `control_segment` | none | ACCEPT | PASS |
| `core_wrong_mask` | **`CORE` word with a wrong mask** (one mask bit flipped) | REJECT (words left over) | FAIL |
| `core_wrong_id` | **wrong core id** (another core, image not inside the prefix) | REJECT | FAIL |
| `core_id_out_of_range` | core id 3,125 (the table has 3,125 cores) | REJECT (bad core id) | FAIL |
| `core_wrong_gt` | **`t` changed so that `g_t(C)` does not fit the prefix** | REJECT | FAIL |
| `core_dropped` | **a `CORE` word dropped** | REJECT (55 root boxes without chunk) | FAIL |
| `core_swapped` | two `CORE` words exchanged | REJECT | FAIL |
| `core_repeated` | a `CORE` word repeated | REJECT | FAIL |
| `tree_word` | **a tree word** of a leaf chunk (`NARROW` witness + 1) | REJECT (witness too large) | FAIL |
| `leaf_peek_wrong` | peek word of a leaf item replaced by `0` | n/a (6.6 only) | FAIL |
| `leaf_dropped` | a leaf item dropped | n/a | FAIL |
| `segment_wrong_start`, `segment_wrong_end` | start one event late; end position of the next event | n/a | FAIL |
| `segment_wrong_hold_in`, `segment_wrong_hold_out` | wrong hold at entry; hold `0` after a leaf | n/a | FAIL |
| `control_core` | none (core 6: 7 cells, 20 words) | ACCEPT | PASS |
| `core_body_word` | **a corrupted core body word** (`NARROW` witness + 1) | REJECT (witness too large) | FAIL |
| `core_body_dropped_word` | last body word dropped | REJECT (chunk not closed) | FAIL |
| `core_body_ctrl_word` | a `CTRL` word inside a core body | REJECT | FAIL |
| `core_cell_replaced` | one cell of the core replaced by another pool cell | REJECT | FAIL |
| `core_cells_unsorted` | two cells exchanged | REJECT (bad cell list) | FAIL |
| `core_cell_record_altered` | a cell record with its `w` field doubled (not a pool record) | n/a | FAIL |
| `control_table` | none (cores 6, 7 as a two-leaf table) | ACCEPT | PASS |
| `table_wrong_size` | stored left size 2 instead of 1 | n/a | FAIL |

A dropped `CORE` word is not rejected by the root layer of 6.5 by itself (the prefix is then
searched, and its 55 leaves are emitted); the program is rejected because those roots have no
chunk. In the segmented layout the `close` item that follows meets a leaf event and fails.

## 6. Reproduction

```
python3 -B -I gen_n10_12_13/emulate.py --n 13 --tag _regen_b1000 --jobs 4 --timeout 3000
python3 -B -I gen_n10_12_13/emit_lean.py shards --n 13 --tag _regen_b1000     # N13Replay/*
LEAN_NUM_THREADS=6 lake build N101213CoreVM N13Replay
python3 -B -I gen_n10_12_13/emit_lean.py check --n 13 --tag _regen_b1000
python3 -B -I gen_n10_12_13/emit_lean.py tamper --n 13 --tag _regen_b1000 --run
python3 -B -I gen_n10_12_13/emit_lean.py bench --n 13 --tag _regen_b1000      # N13Replay/Bench/*
python3 -B -I gen_n10_12_13/measure_m5b.py build
python3 -B -I gen_n10_12_13/measure_m5b.py --label loaded comparator
python3 -B -I gen_n10_12_13/measure_m5b.py --label beside words cores walk pertheorem ratio
python3 -B -I gen_n10_12_13/measure_m5b.py --label loaded top
python3 -B -I gen_n10_12_13/measure_m5b.py summary
```

`lake build Mathlib --no-build` reported "All targets up-to-date" before the first build;
Mathlib was never rebuilt.

## 7. Measurements

Tool: `gen_n10_12_13/measure_m5b.py` (every command under `/usr/bin/time -l`, load averages
before and after each command); results in
`gen_n10_12_13/results/n13_regen_b1000_m5b_measurements.json`. `$TC` is
`~/.elan/toolchains/leanprover--lean4---v4.36.0/bin`. CPU is user + sys. Words: 3,095,959
tree words, 149,477 `CORE` words, 187,293 core body words, 26,596 core cell entries; total
3,459,325 (the emulator's `total_words`).

### 7.1 Cold build

`python3 -B -I gen_n10_12_13/measure_m5b.py build`: the build products of `N101213CoreVM` and
`N13Replay` are removed (36 entries under `.lake/build/lib/lean` and `.lake/build/ir`), then

```
/usr/bin/time -l env LEAN_NUM_THREADS=6 lake build N101213CoreVM N13Replay
```

| wall | user | sys | peak RSS (largest process) | load before | load after |
|---|---|---|---|---|---|
| 890.41 s | 1,290.41 s | 113.09 s | 988.1 MiB | 24.84 25.84 22.87 | 10.45 15.76 20.60 |

Two partial builds earlier in the session, which between them compiled every module of
`N13Replay` once (the first stopped at an emitter bug in `S47.lean`, since fixed), needed
178.9 s + 93.8 s wall and 896 s + 428 s user at load 22 … 36, so most of the 890 s wall is
waiting for cores on the shared host.

### 7.2 `lake comparator --paranoid`

```
/usr/bin/time -l lake comparator --config N13Replay/comparator_n13_m5b.json --paranoid --inadvisably-no-sandbox
```

rc 0, "Your solution is okay!". 6,293.67 s wall (104.89 min), 11,003.37 s user, 202.64 s
sys. Load 26.76 19.87 21.69 before, 41.16 42.48 43.05 after; 1-minute load sampled once per
second: minimum 12.8, maximum 86.5. During the first 50 minutes this session also ran the
measurements of 7.4 and 7.6 beside it (single-threaded except for four short runs). Log: `scratch/meas/comparator_n13_m5b.log`.

| stage (sampled once per second) | wall | CPU | peak RSS |
|---|---|---|---|
| `leanexport` (challenge, solution) | 3.2 s, 53.5 s | 2.7 s, 50.4 s | 902 MiB, 1,058 MiB |
| `leanchecker-paranoid` | 1,819.8 s | 1,552.1 s | 209.7 MiB |
| `lean4lean` (19,308 declarations) | 1,820.5 s | 1,622.7 s | 216.0 MiB |
| `nanoda` | 394.6 s | 1,232.6 s | 1,759.6 MiB |
| `con-leche` (19,307 declarations) | 314.5 s | 2,448.1 s | **2,111.5 MiB** |
| `con-ron` (19,307 declarations) | 360.0 s | 2,940.6 s | 2,072.3 MiB |
| `leanchecker` | 1,486.0 s | 1,317.1 s | 241.2 MiB |

For comparison, the `n = 12` run of M1 (3,403,557 words, no core table, search not
segmented by `CORE` words) took 115.0 min at load 18 … 58 with a peak of 2,166 MiB.

### 7.3 Whole export, standalone

```
lake env $TC/leanexport N13Replay.Top -- N13Replay.n13_program_accepted > scratch/meas/n13_top.ndjson
$TC/leanchecker-paranoid --from-export scratch/meas/n13_top.ndjson
$TC/nanoda_bin scratch/meas/nanoda_n13_top_j4.json          # num_threads = 4
```

| command | wall | user | sys | peak RSS | load before → after | result |
|---|---|---|---|---|---|---|
| `leanexport` | 85.44 s | 74.21 s | 1.85 s | 1,059.3 MiB | 37.3 → 37.1 | 106,298,750 bytes |
| `leanchecker-paranoid`, 1 thread | 1,742.45 s | 1,601.43 s | 11.31 s | 210.1 MiB | 37.1 → 29.8 | accepts |
| `nanoda`, 4 threads | 388.64 s | 1,176.20 s | 93.05 s | 2,270.1 MiB | 29.8 → 44.5 | 19,139 declarations, no typechecker error |

`leanchecker-paranoid` per word: 0.504 ms wall, 0.466 ms CPU per program word; 0.563 ms
wall, 0.521 ms CPU per tree word. (`nanoda` also prints "1 pretty printer errors", as it does
on the `n = 12` export of M1; it is not a typechecker message.)

### 7.4 Prices: tree word, root layer, `CORE` word, core table

Exports (all checked with `leanchecker-paranoid`, 1 thread):

| export | content | `.ndjson` | base export subtracted |
|---|---|---|---|
| `m5b_words` | the 280 peeled chunks of `P0 … P3`: 232,280 tree words, nothing else | 5.9 MB | `env13`, `verifyChunk` (0.03 s) |
| `m5b_walk` | `N13Replay.Bench.w0 … w3701`: the 3,702 segments of the program with every chunk replaced by `Code.empty` (`wsegOK`): the whole root layer, i.e. 423,027 visited prefixes, 864,601 search steps, 149,477 `CORE` words, 24,992 leaf events, 3,702 resumes | 41.3 MB | `coreTab`, `wsegOK`, `hitsOK`, `env13` (1.5 … 1.9 s) |
| `m5b_hits` | `N13Replay.Bench.hits0 … hits59`: `coreHit` alone on every 5th close event with its real `(word, mask, reversed code)`: 29,896 triples, all `closed` | 15.7 MB | the same |
| `m5b_cores` | `N13Replay.cores_refuted`: the whole core table | 6.7 MB | `env13`, `treeOK` (0.03 s) |

A word-equivalent is a ratio of two timings, and the CPU time per unit of work on this host
moves with the load (0.33 … 0.40 ms per tree word in this session). So the four exports were
run back to back in three rounds and the ratios taken per round
(`measure_m5b.py --label beside ratio`; the comparator ran beside it):

| round (load 1 min) | tree word | root layer | `coreHit` × 29,896 | core table |
|---|---|---|---|---|
| 1 (21.9 → 35.9) | 79.72 s CPU = 0.3432 ms/word | 195.64 s | 6.51 s | 67.21 s |
| 2 (35.9 → 25.6) | 79.16 s = 0.3408 ms/word | 185.14 s | 7.06 s | 61.92 s |
| 3 (25.6 → 42.1) | 76.17 s = 0.3279 ms/word | 205.17 s | 7.29 s | 75.42 s |

(base exports subtracted; the wall times are 82 … 90 s, 212 … 242 s, 9 … 11 s, 65 … 87 s.)

| in word-equivalents (CPU ÷ CPU per tree word of the same round) | round 1 | round 2 | round 3 | median |
|---|---|---|---|---|
| root layer, total | 570,036 | 543,258 | 625,665 | **570,036** |
| **per visited prefix** (423,027) | 1.348 | 1.284 | 1.479 | **1.35** |
| **per `CORE` word** (149,477), whole root layer charged to them | 3.814 | 3.634 | 4.186 | **3.81** |
| per search step (864,601) | 0.659 | 0.628 | 0.724 | 0.66 |
| `coreHit` alone, per consumed `CORE` word | 0.634 | 0.693 | 0.744 | **0.69** |
| core table, total | 195,830 | 181,692 | 229,993 | **195,830** |
| per core body word (187,293) | 1.046 | 0.970 | 1.228 | 1.05 |

Reading:

* The two per-unit prices of the root layer are alternative ways to charge the same
  570,036 word-equivalents, not two parts of it. A decomposition that the data support:
  the test on the 149,477 consumed words costs about 0.69 × 149,477 ≈ 104,000
  (`CoreTree.get` through up to 14 levels and one division per core cell), the rest, about
  466,000, is the search with its 3,702 resumes and 174,469 item restarts: 0.54 per search
  step or 1.10 per visited prefix.
* The M1 price of the `n = 12` search was 0.71 word-equivalents per visited prefix and 0.38
  per search step, measured on 16 theorems without any word test. The `n = 13` layer is
  1.9 times as expensive per visited prefix. The parts are not separated further than above
  (candidates: the mask and position arithmetic and the `coreHit` miss test at every reached
  child, the restart of `cadvance` per item, `cresume` per segment).
* The core table costs as much per body word as a tree word (1.05), which is what
  "the core runner is the tree VM" predicts.
* First, unpaired runs of the same exports (`words`, `cores`, `walk` sections, load 28 … 51):
  0.3375 ms CPU per tree word, 196.06 s for the root layer, 63.69 s for the core table,
  6.31 s for the hits; other kernels on the root layer: `con-ron` j1 173.0 s CPU / 227 MiB,
  `nanoda` j1 114.7 s CPU / 523 MiB, `nanoda` j4 40.8 s wall / 475 MiB; on the core table:
  `nanoda` j4 20.7 s wall / 656 MiB, `con-ron` j16 17.7 s wall / 1,247 MiB.

### 7.5 Word-equivalent budget

| part | words / word-equivalents (median round) | worst round |
|---|---|---|
| tree words (25,861 chunks) | 3,095,959 | 3,095,959 |
| root layer (search, `CORE` words, resumes) | 570,036 | 625,665 |
| core table (3,125 bodies, cell checks) | 195,830 | 229,993 |
| **total** | **3,861,825** | **3,951,617** |

The core-table layer as a whole (root layer + core table) is 765,866 word-equivalents
(worst round 855,658) for 363,366 data words and 423,027 prefix visits; the M0b gate G3 put
1.2 M on this sum.

Cross-check on the whole export. The standalone `leanchecker-paranoid` run of 7.3 used
1,612.74 s CPU at load 37 → 30; the prediction from the parts at the median price of 7.4
(0.3408 ms) is 1,316 s. One run of `m5b_words` directly after it (load 39.8 → 41.2) gave
0.4024 ms CPU per tree word (93.49 s CPU, 101.5 s wall), and 1,612.74 s / 0.4024 ms =
**4.01 M** word-equivalents. Divided by the price of the paired rounds, which were taken an
hour earlier at a lower load, the same run would read 4.73 M; that quotient mixes two load
levels and is not a word-equivalent count. Both are below 5.0 M. The remaining gap between
3.86 M and 4.01 M is within what the load does to a single run here; whether a part of it
is a real cost of the larger export cannot be decided on this host.

### 7.6 Per-theorem memory

Single-theorem exports (`pertheorem` section; load 27 … 45). The export of a segment
contains `coreTab`, so its `.ndjson` is about 6.0 MB and its checking time is dominated by
the table (base: 1.5 … 1.9 s in `leanchecker-paranoid`); only the peak RSS is informative.

| theorem | tree words | leaves | `CORE` words | search steps | `leanchecker-paranoid` | `con-ron` j1 | `con-leche` j1 | `nanoda` j1 |
|---|---|---|---|---|---|---|---|---|
| base (`coreTab`, `csegOK`, `treeOK`, `env13`) | – | – | – | – | 17.6 MiB | 38.5 | 25.8 | 9.9 |
| `seg586` (most `CORE` words) | 0 | 0 | 285 | 715 | 66.6 MiB | 79.6 | 51.8 | 83.0 |
| `seg3699` (longest search) | 0 | 0 | 1 | 2,278 | 115.7 MiB | 120.0 | 77.1 | 168.9 |
| `seg2720` (most tree words) | 1,000 | 1 | 0 | 6 | 116.5 MiB | 155.4 | 99.2 | 276.8 |
| `seg1011` (most leaves) | 858 | 26 | 20 | 108 | 104.5 MiB | 135.7 | 84.4 | 175.2 |
| `seg128` (mixed) | 285 | 4 | 208 | 506 | 81.4 MiB | 98.7 | 63.0 | 144.7 |
| `seg3701` (last: exhaustion) | 0 | 0 | 1 | 1,466 | 84.5 MiB | 93.2 | 58.2 | 142.4 |
| `ok_cr2404_2407` (4 cores, 770 words) | – | – | – | – | 86.4 MiB | 104.1 | 67.8 | 166.6 |
| `ok_cr16_32` (17 cores, 558 words) | – | – | – | – | 69.0 MiB | 85.8 | 55.6 | 148.8 |

No single theorem needs more than 277 MiB in any kernel; the peak of the parallel kernels
(2.1 … 2.3 GiB) is set by the size of the whole export, as in M1.

## 8. Risks

1. **Host load.** Every time was taken at a 1-minute load between 12.8 and 86.5 on 18 cores.
   The CPU time per tree word moved between 0.33 and 0.40 ms within the session. Gates 3 and
   4 passed under that load; they are upper bounds, but the comparator's 104.9 min is only
   15 min below its limit and the `n = 12` run of M1 needed 115.0 min for less work on a
   busier host. A busier host can push the `n = 13` run over 120 min.
2. **Word-equivalents are ratios.** The paired rounds give 3.86 M (worst 3.95 M), the whole
   export 4.01 M at its own load (section 7.5). The budget of 5.0 M holds under both; the
   number itself is not known to better than about 5 %.
3. **ISA 6.6 is new and reviewed by its author only.** The equivalence with 6.5 is argued in
   prose in the ISA and tested on the data (section 5.1), not proved in Lean, and
   `emulate.py` does not implement the segmented layout. Soundness does not depend on it:
   an accepted chain needs no property of the hold or of the mask equality to close a prefix
   (section 9). The layout is defined for `NOP`-free streams and core bodies only; the
   emitter refuses a build that contains a `NOP` word there.
4. **Seven segments exceed the 1,000-unit budget** because one search gap alone does (up to
   2,278 steps, 116 MiB in `leanchecker-paranoid`). A different build could have a much
   longer gap; the emitter reports `max_segment_cost` in `shards.json` (2,279 here) and does
   not fail on it.
5. **Price of the root layer.** 1.35 word-equivalents per visited prefix is 1.9 times the
   `n = 12` price of M1. It is 15 % of the program here; for a size whose core-table layer
   has many more visits per tree word it would matter. The checker was written for
   reuse of the M1 definitions, not for speed.
6. **Field limits.** Positions use four bits for the depth (`k ≤ 14`; here `k = 11`) and base
   32 for cells (`m ≤ 31`; here `m = 30`); the core id is 20 bits; `coreMatch` compares the
   whole word above bit 27 with the mask, so nothing is truncated. `WALK_FUEL` is
   10^8 bursts of 48 steps; running out is `fail`.
7. **The comparator challenge imports `N13Replay.Tab`.** Its statement mentions `coreTab`,
   so the core table (data and the `ok_cr…` theorems of the imported modules) is part of the
   challenge environment. This is acceptable for a resource measurement; a final challenge
   should state the mathematical theorem and not mention the table.
8. **Three implementations of the search** now exist (emulator, Lean, and the Lean-faithful
   Python model `CoreSearch` inside `emit_lean.py` that plans the segments). The differential
   check compares all three on this build only.
9. **Manifest detail.** In `shards.json` the `steps` of the last segment include the 1,385
   steps of the final exhaustion, its `visits` do not include the 243 visits of that tail
   (segment sum 422,784, total 423,027).
10. **Repository size.** `N13Replay/` adds 62.9 MB of generated Lean text and 11.3 MB under
    `Bench/`.

## 9. What the soundness proof will need

Target: from `CoreProgramAccepted env13 coreTab`, `RootTablesOK env13 grid13 11`
(`rootTablesOK13`, proved in `N101213RootSound/Inst13.lean`) and the chunk-side soundness,
every valid size-`k` path of the prefix search is either an emitted leaf whose raw box is
accepted by a chunk, or has a prefix `P ∪ {v}` that contains `g_t(C)` for a refuted core `C`.

Reusable from `N101213RootSound` without change (the frame part of a `CFrame` is the M1
`Frame`, and nothing is narrowed, so the stack is still `belowR`): `Arith.lean`,
`Tables.lean`, `availR`, `belowR`, `PrefOK`, `Valid`, `Valid.suffix`, `Pending`, `mkFrame`,
`filterRow_map`, `count_eq`, `sym_sound`, `findCell_map`, `stR_eq_leafState`, `visit_valid`,
`visit_leaf_path`, `visit_subset_range`.

New work, in the order of the definitions:

1. **Step lemma with a third outcome.** `cadvanceBurst` on `toStack` with masks: the M1
   `step_inv` case analysis, plus: if `coreHit = closed` the burst returns the stack without
   the child, and every pending valid path through `v :: Pr` is discharged by "closed"
   (`StepPost` gets the outcome the M3c-B README section 8 anticipates, with "dead prefix"
   replaced by "closed prefix"). The mask component needs no invariant for soundness: it
   only decides between `miss` and the other two results, and `miss` is the M1 step.
2. **`coreClose` to sets.** With `FS.code = Σ_{c ∈ Pr} 2^(m−1−c)` (an invariant
   `sym_sound` already uses) and `rbit_eq`, `g1_eq … g3_eq` of `RootTablesOK`: `imgIn (imgSel
   t) mrev cells = true` gives `g_t(c) ∈ P ∪ {v}` for every cell of the core (a digit of a
   sum of distinct powers of two). `imgSel` for `t ≥ 4` cannot occur (`t = (pk / 32) % 4`).
3. **`CoreTree.get` and `TreeRefuted`.** `TreeRefuted env t → t.get id = some core → coreOK
   env core = true` (induction; `treeOK` unfolds to `treeSized ∧ treeCoresOk`, `get` follows
   the stored sizes). Whether `get` returns the core with file index `id` is irrelevant: any
   core it returns is refuted.
4. **`coreOK` to geometry.** `cellsIn env.pool cells = true` gives: the cells are records of
   the pool (so `box_eq` of `RootTablesOK` applies) with increasing `idx`. `coreBodyOk`
   needs the chunk-side soundness instantiated at `Geo ⟨q + 2, U2, L⟩`: `execNarrow`,
   `execEmpty`, `execSplit`, `execFFin` are the M1 definitions, so their lemmas apply if they
   are stated for an arbitrary `geo`; `execFTermQ` needs one new lemma (same Farkas
   accumulators, edge decode by `n`, bound by `q + 2`). `CONE` and `LOCAL` do not occur.
   Result: no family of `q + 2` points (anchors and one point in each cell box) has all
   pairwise squared distances in `[L, U²]`.
5. **Restriction and transport (ISA 6.5 facts).** An admissible `n`-point configuration with
   free points in the cells of `P ∪ {v} ⊇ g_t(C)` restricts to `q + 2` points in the cells
   of `g_t(C)`; the reflection `rho_t` maps them into the cells of `C` and fixes the anchor
   pair as a set. The table side is `g1_eq … g3_eq` (`poolMap g (rho_t g.ny)`) and `box_eq`;
   the geometric side (reflections are isometries of the constraint set and exchange or fix
   the anchors) is the fact `sym_sound` rests on, used here for boxes instead of orders.
6. **`cresume` at any depth.** `resume_spec` generalised from `Qr.length = k` to
   `1 ≤ Qr.length ≤ k`: `cresume env tm (16 · packR Qr + |Qr|)` is `toStack` of `belowR g Qr`
   (plus masks). `resumeGo_spec` already walks level by level; the only new case is the stop
   at a depth below `k`.
7. **Chain.** `runSeg_sound` / `rootCovered_sound` with two item kinds; `LeafOK` is unchanged
   for `leaf` items (`runLeaf` passes `st = stR env Qr` to the VM exactly as M1), and a
   `close` item contributes "closed prefix". The hold arguments are ignored.
8. **Not needed:** the equivalence with the unsegmented stream, `holdOk`, `coreMatch`, the
   final `hold ≤ 1`, `WALK_FUEL` (running out of fuel is `fail`).

The final statement for `n = 13` then has the shape of `programAccepted_leaves12` with the
disjunct "or the path runs through a prefix closed by a refuted core", and composes with the
chunk side as `cover12_of_programAccepted` does.
