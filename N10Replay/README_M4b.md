# `N10Replay` — Milestone M4b of Decision 018: kernel replay of the regenerated `n = 10` program

Branch `rathmango/m4b-n10replay` (base `research/n10-12-13-lean4` at `2bf6ca6`). Host: Apple M5 Pro
(6 performance + 12 efficiency cores, 48 GiB), macOS 26.6, Lean 4.36.0 / Lake 5.0.0-src, kernels
from `~/.elan/toolchains/leanprover--lean4---v4.36.0/bin` (`$TC` below), `LEAN_NUM_THREADS=6`.
The host was shared during every measurement (1-minute load average 3.7–55 on 18 cores); each
timing is given with the load before and after it and is an upper bound. Raw records:
`gen_n10_12_13/results/n10_regen_b1000_m4b_measurements.json`.

## 1. Result

`N10Replay.n10_program_accepted : ProgramAccepted env10` is proved. The Lean kernel runs the
`n = 10` prefix search of ISA §6 itself (109,012 visited prefixes, 61,726 leaves) and, for every
leaf box, a chunk of the regenerated program (M0b) that the replay VM accepts; every `DELEGATE`
target is covered by its own accepted chunk. 1,172,129 words in 62,102 chunks, 1,349
kernel-evaluated theorems (`by decide +kernel`: 973 root segments, 376 peeled chunks), no axioms
(`#print axioms`: "does not depend on any axioms").

This is a statement about the replay VM only (`N101213VM`, unchanged). No soundness proof is
part of this milestone.

### Gate table

| gate | threshold | measured (load average 1 min, before → after) | verdict |
|---|---|---|---|
| kernel acceptance of `n10_program_accepted`, no axioms | required | accepted by `lake build` and by all six kernels of `lake comparator --paranoid` ("Your solution is okay!", rc = 0); `#print axioms`: none | **PASS** |
| `lake comparator --paranoid`, peak RSS | ≤ 5.5 GiB | **2.397 GiB** (2,454.3 MiB, largest process: `nanoda`); 12.1 → 15.3, range 8.6–55.0 | **PASS** |
| every timing reported | required | §6 | **PASS** |
| re-chunked program is the same program | emulator ACCEPT, same root SHA-256, same trees, `regen_check`, tamper | ACCEPT on full cover; root list `983b461b…cb970966` unchanged; tree diff gate D1–D6 PASS; `regen_check` PASS; emulator tamper 16 / 16 | **PASS** |
| `env.json` of the build = source of `N101213VM/Env10.lean` | equal | `emit_lean.py env` on the build reproduces `Env10.lean` byte for byte; `env.json` byte-identical to `build/n10/env.json` | **PASS** |
| differential check (`emit_lean.py check`) | chunk digests and root list reproduce the emulator | 62,102 / 62,102 chunk digests equal, root list SHA-256 reproduced from the decoded `Env10.lean` | **PASS** |
| Lean tamper | ≥ 5 mutations rejected | 23 / 23 rejected, 11 / 11 controls accepted | **PASS** |
| `emit_lean.py shards --n 12` after the emitter changes | byte-identical to committed `N12Replay/` | `diff -r` empty (61 files), `N12Replay.lean` identical | **PASS** |
| `n = 13` program re-chunked (added scope) | no chunk above 1,000 words, ACCEPT, same root SHA-256, same trees | 3,459,325 words, 25,861 tree chunks, largest 1,000; §4.2 | **PASS** |

Measurements (details and commands in §6):

| measurement | wall | CPU (user + sys) | peak RSS | load before → after |
|---|---|---|---|---|
| cold `lake build N10Replay` (66 jobs) | 115.5 s | 455.7 s | 765 MiB | 3.7 → 9.3 |
| `leanchecker-paranoid`, 1 thread, whole export | 404.5 s = **0.345 ms/word** | 399.5 s = **0.341 ms/word** | 239 MiB | 14.0 → 12.8 |
| `lake comparator --paranoid` (six kernels) | **1,668.3 s = 27.8 min** (1.423 ms/word) | 3,471.1 s (2.961 ms/word) | **2,454 MiB = 2.397 GiB** | 12.1 → 15.3 (8.6–55.0) |
| `nanoda`, 4 threads, whole export | 78.7 s (0.067 ms/word) | 310.9 s (0.265 ms/word) | 1,472 MiB (1,274–1,481 MiB over three runs) | 12.8 → 13.9 |
| exported `.ndjson` | | | 24,327,205 bytes (23.2 MiB), 20.75 bytes/word | |
| root-layer search alone | 0.197 ms per visited prefix | **0.196 ms per visited prefix** = 0.61 word-equivalents | 999 MiB per 3,407-visit theorem | 35.0 → 17.6 |

### Scope change during the task (coordinator message `msg_d79d1e2268ab`)

Scope item 5 (design proposal for the `root_sweep = 2` root layer in Lean) was dropped; this
README does not contain it. Added instead: the `n = 13` core-table program re-chunked to at most
1,000 words per tree chunk, as `gen_n10_12_13/build/n13_regen_b1000` (§4.2).

### Decisions of mine (please review)

* **Re-chunking without a new search.** `rechunk.py` reads the trees back from the M0b build,
  re-emits them with the M0b emitter (`regen_core.emit_tree`) and cuts them with
  `regen_core.chunk_recs` (the policy of `compile.py --budget`). It refuses to write anything
  unless the re-emitted words equal the stored words node by node. `regen.py --budget 1000`
  would have repeated the whole search (hours) for the same trees.
* **Leaf cap of 250 per segment theorem** (`emit_lean.py shards --max-leaves 250`, new option,
  default off). 16,477 of the 61,726 root chunks have two words, so without a cap one
  1,000-word segment can hold 500 leaves. The cap adds 35 segment theorems (973 instead of 938).
  The measurement of §6.6 shows it was not needed for memory: leaf-rich segments need less
  memory than word-dense ones. It is harmless and was kept.
* The two tamper scripts write the same report name. The emulator-level reports are stored as
  `results/n1{0,3}_regen_b1000_tamper_emulator.json`; `n10_regen_b1000_tamper.json` is the Lean one.

## 2. File map

| path | content |
|---|---|
| `N10Replay/P0.lean` … `P5.lean` | the 376 peeled chunks (`k_j`, `c_j`, `d_j`, `ok_j`, `cov_j`), 306,837 words |
| `N10Replay/S0.lean` … `S15.lean` | 973 root segments (`s_i : Seg`, `seg_i`), 865,292 words, one chain theorem per file |
| `N10Replay/Top.lean`, `N10Replay.lean` | `n10_program_accepted`; library root |
| `N10Replay/shards.json` | manifest: every theorem with its word and leaf count |
| `N10Replay/Bench/` | **not in the default build.** `Challenge` (comparator placeholder, the only `sorry`), `Defs` (the text of `N12Replay/Bench/Defs.lean` in the namespace `N10Replay.Bench`), `Walk`, `Fp` (search alone and with the leaf-box fingerprint, 32 theorems each), `bench.json` |
| `N10Replay/comparator_n10_m4b.json` | measurement-only comparator configuration (the frozen `comparator.json` is untouched) |
| `N10Replay/README_M4b.md` | this file |
| `gen_n10_12_13/rechunk.py` | new: re-peels a regenerated build with a smaller chunk budget |
| `gen_n10_12_13/rechunk_diff.py` | new: diff gate "same trees up to chunk boundaries" (uses `emulate.py` only) |
| `gen_n10_12_13/measure_m4b.py` | new: the kernel measurements of §6 (uses the helpers of `measure_m1.py`) |
| `gen_n10_12_13/emit_lean.py` | additive changes: `--max-leaves`, `--pieces`, `--walk-only`, library root text for `n = 10`, `Bench/Defs.lean` for a namespace other than `N12Replay` |
| `gen_n10_12_13/results/n10_regen_b1000_*.json` | `rechunk`, `emulate`, `rechunk_diff`, `check` (`regen_check.py`), `tamper_emulator`, `lean_check`, `tamper` (Lean), `m4b_measurements` |
| `gen_n10_12_13/results/n13_regen_b1000_*.json` | `rechunk`, `emulate`, `rechunk_diff`, `check`, `tamper_emulator` |
| `lakefile.toml` | one `[[lean_lib]]` block (`N10Replay`) appended at the end |

23 generated shard files, 185,781 lines, 20.9 MB; longest file 8,943 lines, longest line 120.
The build directories `gen_n10_12_13/build/n10_regen_b1000` and `n13_regen_b1000` are not
committed (git-ignored); §8 reproduces them from the M0b builds.

## 3. Statements

```lean
-- N101213VM (unchanged)
def verifyChunk (env : Env) (root : Key) (deps : List Key) (code : Code) : Bool
inductive BoxCovered (env : Env) : Key → Prop
def segOK (env : Env) (p q : Nat) (seg : Seg) : Bool
inductive RootCovered (env : Env) : Nat → Prop
def ProgramAccepted (env : Env) : Prop := RootCovered env 0

-- N10Replay/P*.lean, for each peeled chunk j
theorem ok_j  : verifyChunk env10 k_j d_j c_j = true := by decide +kernel
theorem cov_j : BoxCovered env10 k_j
-- N10Replay/S*.lean, for each segment i (positions p, q are packed prefixes)
theorem seg_i : segOK env10 p q s_i = true := by decide +kernel
-- N10Replay/Top.lean
theorem N10Replay.n10_program_accepted : ProgramAccepted env10
```

The meaning is that of `N12Replay/README_M1.md` §3 with `env10`: the segments tile the leaf
sequence of the checker's own prefix search without gap or overlap, each leaf box has an accepted
chunk, and all delegated keys are covered. The root list is not data; `root_sweep = 0`.

## 4. Re-chunking

### 4.1 `n = 10` (`build/n10_regen` → `build/n10_regen_b1000`)

```sh
python3 -B -I gen_n10_12_13/rechunk.py --n 10 --src-tag _regen --tag _regen_b1000 --budget 1000
python3 -B -I gen_n10_12_13/emulate.py --n 10 --tag _regen_b1000
python3 -B -I gen_n10_12_13/rechunk_diff.py --n 10 --a _regen --b _regen_b1000
python3 -B -I gen_n10_12_13/regen_check.py --n 10 --tag _regen_b1000
python3 -B -I gen_n10_12_13/tamper.py --n 10 --tag _regen_b1000
```

| | M0b build (`_regen`, budget 6,000) | this build (`_regen_b1000`) |
|---|---|---|
| words | 1,171,780 | **1,172,129** |
| chunks (root + peeled) | 61,753 (61,726 + 27) | **62,102** (61,726 + 376) |
| largest chunk | 5,817 words (124 chunks above 1,000) | **999 words** |
| tree words without `DELEGATE` | 1,171,753 | 1,171,753 |
| narrow / split / fterm / terminal | 856,808 / 31,287 / 190,645 / 93,013 | the same |
| nodes S / I / F / C / L, max depth | 31,287 / 62,563 / 24,603 / 5,837 / 10, 59 | the same |

The only difference is 349 more `DELEGATE` words (and their target chunks).

| check | result |
|---|---|
| `rechunk.py`: re-emitted words equal the stored words for all 124,300 nodes; entry box of every old chunk root equals its key | yes |
| `emulate.py --n 10 --tag _regen_b1000` | ACCEPT, scope full, 61,726 roots covered, leaves 93,013 = 61,726 + 31,287 |
| root list SHA-256 | `983b461b1d73da8ebe0fc9efdfe73083c7de68c7781dca5299abadc1cb970966` (= M0b build) |
| `rechunk_diff.py` D1 root keys equal | yes (61,726 roots) |
| D2 preorder word stream with every `DELEGATE` expanded equal, word for word | yes; SHA-256 over all roots `2cb35ab9…bf796bf9` in both builds and in `rechunk.py` |
| D3 every chunk accepted by `emulate.run_chunk`; multiset of (type, box, payload) of the 30,450 Farkas, cone and local leaves equal per root | yes |
| D4 node counts and depth per root equal; D5 same roots, `env.json`, `root.bin`; D6 emulator reports agree | yes |
| `regen_check.py` (reference leaf acceptance) | PASS: 24,603 Farkas, 5,837 cone, 10 local leaves |
| `tamper.py` (emulator level) | 16 / 16 rejected |
| `env.json` | byte-identical to `build/n10/env.json` (SHA-256 `c99bb807…84f7e4da`); `emit_lean.py env --n 10 --tag _regen_b1000` reproduces `N101213VM/Env10.lean` byte for byte |

### 4.2 `n = 13` (`build/n13_regen` → `build/n13_regen_b1000`), added scope

Same commands with `--n 13`. Only tree chunks are cut again; `root.bin` (the 149,477 `CORE`
words), `cores.bin` (3,125 cores, 187,293 body words, 26,596 cells) and `env.json` are copied
byte for byte.

| | M0b build (`n13_regen`) | `n13_regen_b1000` |
|---|---|---|
| total words | 3,458,536 | **3,459,325** |
| tree words | 3,095,170 | **3,095,959** |
| tree chunks (root + peeled) | 25,072 (24,992 + 80) | **25,861** (24,992 + 869) |
| largest tree chunk | 5,978 words | **1,000 words** |
| root-layer data words | 363,366 | 363,366 |
| chunks with at least 900 / 500 words | | 363 / 1,321 |

`emulate.py --n 13 --tag _regen_b1000`: ACCEPT, scope full, 24,992 roots covered, 423,027
visited prefixes; root list SHA-256 `f9c2f5d2639b0eaab59d9162c9d840278dd5d272d14bf105727c9cb7cb4fb7d7`
(= `n13_regen`). `rechunk_diff.py`: D1–D6 PASS (170,514 nodes, joined streams equal).
`regen_check.py`: PASS. `tamper.py`: 21 / 21 rejected.

## 5. Differential check and tamper

### 5.1 `emit_lean.py check --n 10 --tag _regen_b1000` — PASS (`results/n10_regen_b1000_lean_check.json`)

| check | result |
|---|---|
| chunks decoded from the text of `P*.lean`, `S*.lean` | 62,102 chunks, 1,172,129 words |
| decoded `(key, deps, words)` equal `chunks_*.bin` | yes, all |
| `emulate.run_chunk` on every decoded chunk | 0 rejects; digests, depth and delegate depths equal `trace_*.txt` for all 62,102 |
| segment positions against the emulator's root list | all 973 consistent; 61,726 leaves in order |
| numbers of `N101213VM/Env10.lean` equal `env.json` | yes |
| search of `Root.lean`, modelled in Python, over the constants decoded from `Env10.lean` | 109,012 visits, 61,726 leaves, root-list SHA-256 `983b461b…cb970966` |

Kernel-side counterpart: `N10Replay/Bench/Fp.lean`, 32 theorems `walkFp env10 p q ls a b = true`
(accepted by `lake build` and, in §6.5, by `leanchecker-paranoid`): the real `advance` emits the
emulator's 61,726 leaf boxes in the emulator's order, up to a 255-bit fingerprint collision, and
ends with the search exhausted.

### 5.2 Lean tamper — PASS (`results/n10_regen_b1000_tamper.json`)

`emit_lean.py tamper --n 10 --tag _regen_b1000 --run` writes single-theorem copies to
`scratch/tamper_n10_regen_b1000/` (git-ignored, outside every library) and runs `lake env lean`
on each.

| mutation (one word unless noted) | emulator | Lean |
|---|---|---|
| `NARROW` witness + 1 | REJECT (witness too large) | fails |
| `NARROW` witness − 1 | REJECT (witness too small) | fails |
| `NARROW` kind bit 0 flipped | REJECT | fails |
| `NARROW` `i` ↔ `j` | REJECT | fails |
| `EMPTY` sub flipped | REJECT (gap: not separated) | fails |
| `SPLIT` cut + 1 | REJECT | fails |
| `SPLIT` axis flipped | REJECT (cut not strictly inside) | fails |
| `FTERM` weight + 1 | REJECT (not separating) | fails |
| `FTERM` edge code → next edge | REJECT (not separating) | fails |
| `FTERM` weight doubled | REJECT (not separating) | fails |
| `CONE` `hx` + 1 | REJECT (unit separation) | fails |
| `CONE` `hx` + 1000 | REJECT (unit separation) | fails |
| `CONE` `wi` + 1 | REJECT (bad witness pair) | fails |
| `CONE` side flipped | REJECT (diameter separation) | fails |
| `LOCAL` `sx` flipped | REJECT (outside frame radius) | fails |
| last word dropped | REJECT (chunk not closed) | fails |
| two adjacent words exchanged | REJECT | fails |
| dependency key, one coordinate + 1 | REJECT (box differs from dependency key) | fails |
| root key, one coordinate + 1 | REJECT | fails |
| segment: two leaves' chunks exchanged | REJECT | fails |
| segment: end position of the next leaf | n/a (Lean root layer only) | fails |
| segment: resumed one leaf too late | n/a | fails |
| segment: last chunk dropped | n/a | fails |
| 11 unmutated controls | ACCEPT | accept |

23 of 23 mutations fail in Lean ("`decide` proved that the proposition is false"), 11 of 11
controls pass. Unlike the exact `n = 12` program, the regenerated words carry the largest
witnesses, so `witness + 1`, `weight + 1` and `hx + 1` are rejected here (they were benign in M1).

## 6. Measurements

Commands run from the repository root. Wall, CPU (user + sys) and peak RSS are from
`/usr/bin/time -l` (RSS: largest process of the tree). "Load" is the 1-minute load average
immediately before → after the run. Everything was measured under load; times are upper bounds.

```sh
python3 -B -I gen_n10_12_13/measure_m4b.py top walk pertheorem comparator
```

### 6.1 Cold build

```sh
rm -rf .lake/build/lib/lean/N10Replay* .lake/build/ir/N10Replay*
LEAN_NUM_THREADS=6 /usr/bin/time -l lake build N10Replay      # N101213VM already built
```

66 jobs, rc = 0, **115.51 s wall**, 396.33 s user + 59.39 s sys = **455.7 s CPU** (0.389 ms CPU
per word, elaboration included), **765 MiB** peak RSS. Load 3.7 → 9.3.

### 6.2 `leanchecker-paranoid`, one thread, whole export

```sh
lake env $TC/leanexport N10Replay.Top -- N10Replay.n10_program_accepted > scratch/meas/n10_top.ndjson
/usr/bin/time -l $TC/leanchecker-paranoid --from-export scratch/meas/n10_top.ndjson
```

| run | wall | CPU | peak RSS | ms/word wall | ms/word CPU | load |
|---|---|---|---|---|---|---|
| standalone | 404.54 s | 395.89 + 3.60 = 399.49 s | 238.6 MiB | **0.3451** | **0.3408** | 14.0 → 12.8 |
| inside `lake comparator` (sampled once per second) | 405.5 s | 391.5 s | 196.9 MiB | 0.3460 | 0.3340 | see §6.3 |

Without the root-layer search of §6.5 (21.4 s) the chunk words cost 378.1 s / 1,172,129 =
**0.3226 ms CPU per word**. The exact `n = 12` words cost 0.292 ms at load 11–19 (M1 §6.6).

### 6.3 `lake comparator --paranoid` (six kernels)

```sh
/usr/bin/time -l lake comparator --config N10Replay/comparator_n10_m4b.json --paranoid --inadvisably-no-sandbox
```

Challenge `N10Replay.Bench.Challenge` (`theorem N10Replay.n10_program_accepted :
ProgramAccepted env10 := sorry`), solution `N10Replay.Top`, permitted axioms `propext`,
`Quot.sound`, `Classical.choice`. Nothing else of mine ran beside it. Load 12.06 at the start
(17:49), between 8.6 and 55.0 during the run, 15.33 at the end (18:17).

**rc = 0, "Your solution is okay!", 1,668.31 s = 27.81 min wall, 3,399.14 s user + 71.98 s sys
= 3,471.1 s CPU, peak RSS 2,454.3 MiB = 2.397 GiB.**

| stage (sampled once per second) | wall | CPU | ms/word wall | ms/word CPU | peak RSS |
|---|---|---|---|---|---|
| `leanexport` | 10.4 s | 10.9 s | 0.009 | 0.009 | 926 MiB |
| Lean paranoid kernel (`leanchecker-paranoid`) | 405.5 s | 391.5 s | 0.346 | 0.334 | 197 MiB |
| `lean4lean` | 567.3 s | 491.5 s | 0.484 | 0.419 | 237 MiB |
| `nanoda` | 111.2 s | 419.6 s | 0.095 | 0.358 | **2,396 MiB sampled** (2,454 MiB by `time -l`) |
| `con-leche` | 93.3 s | 831.9 s | 0.080 | 0.710 | 2,036 MiB |
| `con-ron` | 102.8 s | 955.7 s | 0.088 | 0.815 | 2,074 MiB |
| Lean default kernel (`leanchecker`) | 362.8 s | 354.0 s | 0.310 | 0.302 | 269 MiB |
| whole run | 1,668.3 s | 3,471.1 s | 1.423 | 2.961 | 2,454 MiB |

5,862 declarations (`lean4lean`), 5,861 (`con-ron`, `con-leche`). The peak of the summed RSS of
the process tree (one sample per second) was 2,442 MiB: the kernels run one after the other.
Log: `scratch/meas/comparator_n10_m4b.log` (git-ignored).

### 6.4 `nanoda` and the other parallel kernels, standalone on the whole export

```sh
$TC/nanoda_bin scratch/meas/nanoda_n10_top_j4.json   # num_threads 4, nat_extension, the three axioms
$TC/con-ron --jobs=16 scratch/meas/n10_top.ndjson ;  $TC/con-leche --jobs=18 scratch/meas/n10_top.ndjson
```

| kernel | wall | CPU | ms/word wall | ms/word CPU | peak RSS | load |
|---|---|---|---|---|---|---|
| `nanoda`, 4 threads | 78.72 s | 310.85 s | 0.067 | 0.265 | **1,472 MiB** | 12.8 → 13.9 |
| `nanoda`, 4 threads, second run | 130.23 s | 508.36 s | 0.111 | 0.434 | 1,274 MiB | 15.8 → 13.7 |
| `nanoda`, 4 threads, third run | 94.11 s | 373.41 s | 0.080 | 0.319 | 1,481 MiB | 13.7 → 11.2 |
| `nanoda`, 8 threads | 67.83 s | 449.71 s | 0.058 | 0.384 | 2,075 MiB | 10.4 → 25.8 |
| `nanoda`, 16 threads | 33.95 s | 478.33 s | 0.029 | 0.408 | 2,777 MiB | 25.8 → 27.3 |
| `con-ron --jobs=16` | 70.85 s | 957.20 s | 0.060 | 0.817 | 2,051 MiB | 13.9 → 28.3 |
| `con-leche --jobs=18` | 60.11 s | 869.74 s | 0.051 | 0.742 | 2,032 MiB | 28.3 → 35.0 |

"Checked 5674 declarations with no typechecker errors" (`nanoda`; plus the known pretty-printer
notice), "accepted 5561 declarations" (`con-ron`, `con-leche`). The peak RSS of `nanoda` grows
with its thread count, and inside the comparator it was 970–1,180 MiB above the standalone
4-thread runs; I did not find out which thread count the comparator passes to it.

### 6.5 Export size and root-layer search alone

`n10_top.ndjson`: **24,327,205 bytes (23.2 MiB)** for 1,172,129 words, 20.75 bytes per word.
`leanexport`: 13.25 s wall, 13.19 s CPU, 930 MiB (load 16.0 → 14.0).

```sh
python3 -B -I gen_n10_12_13/emit_lean.py bench --n 10 --tag _regen_b1000 --walk-only --pieces 32
lake build N10Replay.Bench.Walk N10Replay.Bench.Fp
python3 -B -I gen_n10_12_13/measure_m4b.py walk
```

`walkN env10 p q ls = true` for 32 pieces of 1,929 leaves (the last 1,927): the whole search,
109,012 visited prefixes, 61,726 leaves, 194,483 search steps (147,196 candidate evaluations +
47,287 frame pops). Three runs of `leanchecker-paranoid --from-export` each:

| export | wall (three runs) | CPU (three runs) | peak RSS | load |
|---|---|---|---|---|
| base (definitions and `env10`) | 0.04 / 0.02 / 0.02 s | 0.02 s | 10.5 MiB | 35.0 → 19.6 |
| `Walk` (search only) | 21.45 / 23.30 / 24.03 s | 21.38 / 23.17 / 23.84 s | 999 MiB | 35.0 → 18.4 |
| `Fp` (search + full leaf box + fingerprint) | 24.05 / 24.55 / 25.33 s | 23.94 / 24.39 / 25.17 s | 1,011 MiB | 29.1 → 17.6 |
| `Walk`, `con-ron` j1 | 23.86 s | 23.66 s | 983 MiB | 17.6 → 16.5 |
| `Walk`, `con-leche` j1 | 27.23 s | 27.08 s | 626 MiB | 16.5 → 13.9 |
| `Walk`, `nanoda` j1 | 12.72 s | 12.57 s | 1,328 MiB | 13.9 → 13.2 |

Best of three, base subtracted, `leanchecker-paranoid`:

| per | ms CPU | ms wall | word-equivalents (÷ 0.3226 ms CPU per word, §6.2) |
|---|---|---|---|
| **visited prefix** (109,012) | **0.196** | 0.197 | **0.61** |
| leaf (61,726) | 0.346 | 0.347 | 1.07 |
| search step (194,483) | 0.110 | 0.110 | 0.34 |

`n = 12` (M1 §6.8): 0.207 ms CPU per visited prefix = 0.71 of its 0.292 ms word. The absolute
price per visit is the same within 6 %; the ratio differs because the regenerated words are
10 % dearer. Other kernels, CPU per visited prefix: `con-ron` 0.217 ms, `con-leche` 0.248 ms,
`nanoda` 0.115 ms. The whole `n = 10` root layer costs as much as about 66,000 words (5.6 % of
the program). A search-only theorem over 1,929 leaves (3,407 visits) peaks at 999 MiB
(0.52 MiB per leaf, 0.29 MiB per visit; M1: 0.49 MiB per leaf); inside segment theorems the
search is cut by the chunk runs and does not show this (§6.6).

### 6.6 Per-theorem time and peak RSS

```sh
python3 -B -I gen_n10_12_13/measure_m4b.py pertheorem     # one export per theorem, four kernels, load ≈ 12
```

Each cell: user seconds, peak RSS in MiB.

| theorem | words | leaves | `leanchecker-paranoid` | `con-ron` j1 | `con-leche` j1 | `nanoda` j1 |
|---|---|---|---|---|---|---|
| `ok327` | 514 | 0 | 0.20 s, 72 | 0.32 s, 107 | 0.39 s, 72 | 0.12 s, 146 |
| `ok283` | 750 | 0 | 0.28 s, 107 | 0.45 s, 168 | 0.57 s, 110 | 0.16 s, 169 |
| `ok228` (largest chunk) | 999 | 0 | 0.37 s, 131 | 0.52 s, 195 | 0.66 s, 130 | 0.23 s, 282 |
| `seg875` | 1,000 | 2 | 0.33 s, 126 | 0.48 s, 177 | 0.60 s, 117 | 0.21 s, 281 |
| `seg219` | 995 | 125 | 0.31 s, 105 | 0.33 s, 120 | 0.49 s, 77 | 0.14 s, 165 |
| `seg46` (leaf cap reached) | 883 | 250 | 0.26 s, 103 | 0.35 s, 120 | 0.44 s, 78 | 0.13 s, 156 |
| `seg91` (leaf cap reached) | 500 | 250 | 0.18 s, 73 | 0.24 s, 90 | 0.30 s, 59 | 0.08 s, 82 |

* Memory follows the largest single chunk run of a theorem, not the leaf count: segments of
  many small chunks need less than one 1,000-word chunk.
* One 1,000-word theorem of regenerated words needs 131 MiB (`leanchecker-paranoid`), 195 MiB
  (`con-ron`), 130 MiB (`con-leche`), 282 MiB (`nanoda`); the exact `n = 12` words needed 108,
  126, 82, 265 MiB (M1 §6.6). The parallel kernels on the whole program: `con-ron` j16
  2,051–2,074 MiB, `con-leche` j18 2,032–2,036 MiB.

## 7. Projection for the `n = 13` program

Inputs: `n13_regen_b1000` has 3,095,959 tree words and 187,293 core-body words (both run by the
tree VM), 423,027 visited prefixes and 149,477 `CORE` closures; the stated total is 3,458,536
words (3,459,325 after re-chunking). The Lean root layer for `root_sweep = 2` does not exist
yet, so the price of one `CORE` closure and of the table checks is not measured. I count the
search at the measured 0.61–0.71 word-equivalents per visited prefix and allow 0 to 0.5
word-equivalents per `CORE` word.

| program | VM words | visits | word-equivalents `E` | comparator wall | per `E` | comparator CPU | per `E` | load |
|---|---|---|---|---|---|---|---|---|
| `n = 10` (this milestone) | 1,172,129 | 109,012 | 1,238,400 | 1,668.3 s | 1.347 ms | 3,471.1 s | 2.803 ms | 12 → 15 (8.6–55) |
| `n = 12` (M1) | 3,403,557 | 170,507 | 3,524,600 | 6,900.7 s | 1.958 ms | 10,711.8 s | 3.039 ms | 18 → 42 (up to 58) |
| `n = 13` (projected) | 3,283,252 | 423,027 | 3,540,000–3,660,000 | | | | | |

| `n = 13`, projected | value |
|---|---|
| comparator wall at the `n = 10` rate (load as in this milestone) | 4,770–4,930 s = **79–82 min** |
| comparator wall at the `n = 12` rate (load 18–58) | 6,930–7,170 s = **116–119 min** |
| comparator CPU | 9,900–11,100 s |
| `leanchecker-paranoid`, 1 thread (0.3226 ms CPU per `E`, this milestone) | 1,140–1,180 s CPU |
| comparator peak RSS | **2.1–3.2 GiB** (below 5.5 GiB) |

* Time. Both measured rates were taken under load, with the heavier load for `n = 12`; they are
  upper bounds, and the spread between them (1.35 against 1.96 ms) is mostly load. The `n = 13`
  words are regenerated words like those of `n = 10`, so the `n = 10` rate is the better match
  for the word mix. On a host loaded like the M1 run the comparator would end within a few
  minutes of 120 min.
* RSS. The peak is set by the per-theorem working sets of the parallel kernels, not by the
  total size: 2.115 GiB at 3.40 M words (`n = 12`, `con-ron`), 2.397 GiB at 1.17 M words
  (`n = 10`, `nanoda`). With the 1,000-word cap the `n = 13` chunk sizes resemble `n = 12`
  (363 chunks of at least 900 words against 326; 1,321 of at least 500 against 1,465).
  `con-ron` j16 and `con-leche` j18 stayed at 1,850–2,166 MiB at both sizes; 16 `con-ron` workers
  that all hold a 1,000-word theorem of regenerated words would reach 16 × 195 MiB = 3,120 MiB.
  `nanoda` was 1,691 MiB (`n = 12`) and 2,454 MiB (`n = 10`) inside the comparator, 1,274–2,026 MiB
  standalone with 4 threads, and grows by 0.1–0.35 KiB per word of total size (0.2–0.8 GiB from
  the `n = 10` to the `n = 13` size). The range 2.1–3.2 GiB spans the `n = 12` observation and
  the `n = 10` `nanoda` peak plus that growth.
* This holds only if the `n = 13` root layer keeps the theorem caps: at most 1,000 words per
  theorem (chunks, core bodies) and search-only stretches kept short (0.29 MiB per visited
  prefix in a theorem that only searches, §6.5).

## 8. Reproduction

```sh
# builds (from the M0b builds build/n10_regen and build/n13_regen)
python3 -B -I gen_n10_12_13/rechunk.py --n 10 --src-tag _regen --tag _regen_b1000 --budget 1000
python3 -B -I gen_n10_12_13/emulate.py --n 10 --tag _regen_b1000
python3 -B -I gen_n10_12_13/rechunk_diff.py --n 10 --a _regen --b _regen_b1000
python3 -B -I gen_n10_12_13/regen_check.py --n 10 --tag _regen_b1000
python3 -B -I gen_n10_12_13/tamper.py --n 10 --tag _regen_b1000      # writes n10_regen_b1000_tamper.json
#   (rename it to n10_regen_b1000_tamper_emulator.json before the Lean tamper run)
# the same five commands with --n 13 for build/n13_regen_b1000

# Lean
python3 -B -I gen_n10_12_13/emit_lean.py shards --n 10 --tag _regen_b1000 --max-leaves 250   # byte-identical on rerun
python3 -B -I gen_n10_12_13/emit_lean.py check --n 10 --tag _regen_b1000
python3 -B -I gen_n10_12_13/emit_lean.py bench --n 10 --tag _regen_b1000 --walk-only --pieces 32
LEAN_NUM_THREADS=6 lake build N10Replay
LEAN_NUM_THREADS=6 lake build N10Replay.Bench.Walk N10Replay.Bench.Fp N10Replay.Bench.Challenge
python3 -B -I gen_n10_12_13/emit_lean.py tamper --n 10 --tag _regen_b1000 --run
python3 -B -I gen_n10_12_13/measure_m4b.py top walk pertheorem comparator

# emitter regression (needs build/n12_b1000 of M1)
python3 -B -I gen_n10_12_13/emit_lean.py shards --n 12 --tag _b1000 --out <scratch>/N12Replay
diff -r <scratch>/N12Replay N12Replay    # only README_M1.md, Bench, comparator_n12_m1.json are missing
```

## 9. Risks and what is not done

* **No soundness.** `ProgramAccepted env10` is not connected to `N101213Core`.
* **Host load.** Every timing was taken on a shared host and is an upper bound; no quiet rerun.
  The `n = 13` time projection inherits this: its two rates differ by 45 %.
* **`nanoda` memory is not understood.** Inside the comparator it used 2,454 MiB, standalone
  with 4 threads 1,274–1,481 MiB, with 16 threads 2,777 MiB. It is the comparator's peak for
  `n = 10`. The gate has a margin of 3.1 GiB, but the `n = 13` RSS projection rests on two
  comparator runs that do not show a trend.
* **The price of a `CORE` closure is not measured** (no Lean root layer for `root_sweep = 2`);
  the projection brackets it with 0–0.5 word-equivalents per `CORE` word.
* **Leaf cap** of 250 per segment is a choice of mine that the measurement did not require (§1).
* `rechunk.py` was written for builds of `regen.py` (all `NARROW` words with `s = 1`) and has
  only been run on `n10_regen` and `n13_regen`. It stops on any build whose words the M0b
  emitter does not reproduce; I did not try it on the exact M0 builds.
* For `build/n12_b1000` I used a copy of the M1 worker's build directory (read-only source);
  it was not recompiled here.
* The comparator ran with `--inadvisably-no-sandbox` (no `bwrap` on macOS), as for `n = 11`, `12`.
* `/usr/bin/time -l` reports the largest single process of a tree, not the sum; the sampled sum
  of the comparator's tree peaked at 2,442 MiB.
* 20.9 MB of generated Lean text is committed (`N10Replay/P*.lean`, `S*.lean`).

## 10. Hygiene

* `sorry`: only the comparator placeholder `N10Replay/Bench/Challenge.lean` (never imported).
* No `native_decide`, `ofReduceBool`, `axiom`, `opaque`, `unsafe`, `partial`, `implemented_by`,
  `set_option` in `N10Replay/`.
* `#print axioms N10Replay.n10_program_accepted`: does not depend on any axioms.
* All 28 Lean files start with `module`; longest line 120; longest file 8,943 lines.
* Frozen paths untouched: `git status` shows `lakefile.toml` (one block appended) and
  `gen_n10_12_13/emit_lean.py` (additive) as the only modified files; everything else is new.
  `ISA.md`, `compile.py`, `emulate.py`, `regen*.py`, `N101213VM/`, `N12Replay/` are unchanged.
  `lake update` not run; nothing pushed.
