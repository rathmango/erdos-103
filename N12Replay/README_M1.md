# `N12Replay` — Milestone M1 of Decision 018: exact `n = 12` replay kernel pilot

Branch `rathmango/m1-n12-pilot`. Host: Apple M5 Pro (6 performance + 12 efficiency cores, 48 GiB),
macOS 26.6, Lean 4.36.0 / Lake 5.0.0-src, toolchain kernels from
`~/.elan/toolchains/leanprover--lean4---v4.36.0/bin` (`$TC` below). The host was shared with other
workers and an unrelated job during every measurement (load average 8–58 on 18 cores); the load
of each run is recorded in `gen_n10_12_13/results/n12_b1000_m1_measurements.json`.

## 1. Result

`N12Replay.n12_program_accepted : ProgramAccepted env12` is proved: the Lean kernel runs the
`n = 12` prefix search of ISA §6 itself (170,507 visited prefixes, 75,114 leaves), and for every
leaf box runs a chunk that the replay VM accepts; every `DELEGATE` target is covered by its own
accepted chunk. 3,403,557 words in 76,211 chunks, 3,832 kernel-evaluated theorems
(`by decide +kernel`), no axioms at all (`#print axioms`: "does not depend on any axioms").

This is a statement about the replay VM only. No soundness proof links it to `N101213Core`
(out of scope for M1).

### Gate table

**Measured under load (load averages as logged), upper bounds.** The host ran at load average
18–58 on 18 cores for all timings (about 14 cores were taken by a job outside this project), so
no quiet window was available. Times are therefore upper bounds; CPU time (user + sys) per word
is given beside wall time. Peak RSS is not sensitive to load. Rerun command for a release-time
measurement on a quiet host: §6.10.

| gate | threshold | measured under load (upper bound) | verdict |
|---|---|---|---|
| `leanchecker-paranoid`, 1 thread, per word, whole program (3,403,557 words) | ≤ 0.62 ms/word | **0.557 ms/word wall** inside the comparator (1,896 s, load 14–35). Second run, standalone at load 37–52: 0.803 ms/word wall, **0.506 ms/word CPU** (2,734.6 s wall, 1,721.9 s CPU). At load 11–19: 0.29 ms/word wall and CPU on single-chunk exports | **PASS** as an upper bound (comparator run); the standalone run at load ≈ 50 is above the threshold in wall time and below it in CPU time |
| `lake comparator --paranoid`, 6 kernels, wall | ≤ 120 min | **115.0 min** (6,900.7 s wall, 10,711.8 s CPU), rc = 0, "Your solution is okay!", all six kernels accept; load 18 at the start, up to 58, 42 at the end | **PASS** |
| `lake comparator --paranoid`, peak RSS | ≤ 5.5 GiB | **2.115 GiB** (2,165.9 MiB, `con-ron` with 16 workers) | **PASS** |
| `nanoda`, 4 threads, whole program | report | **2,026 MiB**; 355.7 s wall (0.105 ms/word), 1,103.1 s CPU (0.324 ms/word) at load ≈ 37. Inside the comparator: 1,691 MiB, 577 s wall | RSS well below 5.5 GiB |
| differential check before timing | must reproduce verdicts and root SHA-256 | 76,211 / 76,211 chunk digests equal, root list `fdf17441…126bb5` reproduced, kernel fingerprint chain accepted | **PASS** |
| tamper | ≥ 5 mutations fail | 20 / 20 fail, 12 / 12 controls and benign cases pass | **PASS** |
| proof rules | no `sorry`/`native_decide`/axioms… | top theorem depends on no axioms; only `sorry` is the comparator placeholder in `Bench/Challenge.lean` | **PASS** |
| cold `lake build N101213VM N12Replay` | report | 211.6 s wall, 1,531.1 s CPU, 773 MiB largest process (load ≈ 14–18) | — |
| exported `.ndjson` | report | 75,302,291 bytes (71.8 MiB), 15,502 declarations | — |
| root-layer search alone | report | 0.207 ms CPU per visited prefix = **0.71 word-equivalents per visit** (0.74 by wall time), §6.8 | — |
| generic vs. specialised VM | report | ratio 1.007 (min) / 0.969 (median) of CPU per word: no measurable difference, §6.9 | — |

### Deviation from the task text (my decision, please review)

The task names the default `compile.py --n 12` output (budget 6,000 words per chunk:
3,402,562 words, 75,216 chunks, 102 peeled). **The shards are generated from
`compile.py --n 12 --budget 1000 --tag _b1000` instead: 3,403,557 words, 76,211 chunks, 1,097
peeled, largest chunk 1,000 words.** Same certificate, same tree, same root layer and root-list
SHA-256; the only difference is where the compiler cuts subtrees into chunks (995 more
`DELEGATE` words). `--budget` is an existing option of the frozen `compile.py`; no M0 script was
edited. `emulate.py --tag _b1000` says ACCEPT and `diffgate.py --tag _b1000` returns 0
(`gen_n10_12_13/results/n12_b1000_*.json`).

Reason: one chunk is one kernel theorem (a chunk cannot be split across theorems, because the VM
state lives inside one evaluation), and every kernel keeps about 70–220 KiB per word alive
until the theorem is finished (§6.6). Measured on the 16 largest chunks of the default peeling
(5,801–5,972 words each, one theorem each, `N12Replay/Bench/Big*.lean`):

| kernel on the 16-theorem export (94,501 words), load ≈ 19 | wall (ms/word) | CPU user + sys (ms/word) | peak RSS |
|---|---|---|---|
| `con-ron --jobs=16` (the comparator's setting) | 6.26 s (0.066) | 73.3 s (0.776) | **10,924 MiB** |
| `con-leche --jobs=18` (the comparator's setting) | 5.21 s (0.055) | 51.3 s (0.543) | **6,838 MiB** |
| `nanoda`, 4 threads (the comparator's setting) | 7.45 s (0.079) | 29.3 s (0.310) | **5,246 MiB** |
| `leanchecker-paranoid` (1 thread) | 27.42 s (0.290) | 27.39 s (0.290) | 646 MiB |

So the default peeling breaks the 5.5 GiB gate as soon as a few large chunks meet in the
parallel kernels (the default program has 293 chunks above 1,200 words). With a 1,000-word cap
the same kernels stay near 0.1–0.27 GiB per theorem.

## 2. File map

| path | content |
|---|---|
| `N101213VM/Basic.lean` | `hex_pack!`, constants, `Box2`/`Group4`/`State` (16-slot point tree), `getFast`/`setFast`, `Key` and `unpackKey` |
| `N101213VM/Env.lean` | `Geo`, `LocalFrame`, `Cell`, `Env` (all size-dependent constants as data), `Env.wfScalars` |
| `N101213VM/Env10.lean`, `Env12.lean`, `Env13.lean` | `env10`, `env12`, `env13` (generated from `env.json`), `envN_wfScalars` |
| `N101213VM/VM.lean` | ISA §3–§5: one definition per check (`nk0`…`nk7` for the eight `NARROW` kinds, `emptyOk`, `execSplit`, `execDelegate`, `farkasLower`/`farkasUpper`/`farkasOk`, `coneOk`, `localOk`), `vmStep`, packed-literal runner `runWord180`…`runWord2880`, `Code`, `runCode`, `verifyChunk`, `BoxListCovered`, `BoxCovered` |
| `N101213VM/Root.lean` | ISA §6 with `root_sweep = 0`: `advanceBurst`/`advance` (prefix search), `resume`, `Seg`, `segOK`, `RootCovered`, `ProgramAccepted`; search-only `walkOK` |
| `N12Replay/P0.lean` … `P14.lean` | the 1,097 peeled chunks (`k_j : Key`, `c_j : Code`, `d_j : List Key`, `ok_j`, `cov_j`), 860,013 words |
| `N12Replay/S0.lean` … `S43.lean` | 2,735 root segments (`s_i : Seg`, `seg_i`), 2,543,544 words, one chain theorem per file |
| `N12Replay/Top.lean`, `N12Replay.lean` | `n12_program_accepted`; library root |
| `N12Replay/shards.json` | manifest: every theorem with its word and leaf count |
| `N12Replay/Bench/` | **not in the default build.** `Defs`, `Walk`, `Fp` (search alone, leaf-box fingerprint), `Spec12` + `FragData`/`FragGen`/`FragSpec` (generic vs. specialised VM), `Big0`…`Big3` (default-peeling chunks), `Challenge` (comparator placeholder, the only `sorry`), `bench.json` |
| `N12Replay/comparator_n12_m1.json` | measurement-only comparator configuration |
| `gen_n10_12_13/emit_lean.py` | emitter: modes `env`, `shards`, `check`, `bench`, `tamper` (standard library only, reads `compile.py` output through `emulate.py`'s readers) |
| `gen_n10_12_13/measure_m1.py` | runs the kernel measurements of §6 |
| `gen_n10_12_13/results/n12_b1000_*.json` | compile/emulate/diffgate reports of the re-peeled program, `lean_check`, `tamper`, `m1_measurements` |

60 generated shard files, 512,574 lines, 57.9 MB; longest file 8,954 lines, longest line 120.
`lakefile.toml`: two `[[lean_lib]]` blocks appended at the end, nothing else changed.

## 3. Statements

```lean
-- N101213VM/VM.lean
def verifyChunk (env : Env) (root : Key) (deps : List Key) (code : Code) : Bool
inductive BoxCovered (env : Env) : Key → Prop where
  | chunk (root : Key) (deps : List Key) (code : Code)
      (h_ok : verifyChunk env root deps code = true)
      (h_deps : BoxListCovered (BoxCovered env) deps) : BoxCovered env root

-- N101213VM/Root.lean
def segOK (env : Env) (p q : Nat) (seg : Seg) : Bool
inductive RootCovered (env : Env) : Nat → Prop where
  | last (p : Nat) (seg : Seg) (h_ok : segOK env p 0 seg = true)
      (h_deps : BoxListCovered (BoxCovered env) (segDeps seg)) : RootCovered env p
  | seg (p q : Nat) (seg : Seg) (h_ok : segOK env p q seg = true)
      (h_deps : BoxListCovered (BoxCovered env) (segDeps seg))
      (h_rest : RootCovered env q) : RootCovered env p
def ProgramAccepted (env : Env) : Prop := RootCovered env 0

-- N12Replay/Top.lean
theorem N12Replay.n12_program_accepted : ProgramAccepted env12
```

* `verifyChunk env root deps code`: ISA §4. The VM starts from `unpack(root)` with both anchors,
  runs the words of `code`, and accepts iff `ok ∧ ¬active ∧ stack = [] ∧ deps = [] ∧ ¬fopen`.
  `DELEGATE` pops the next key of `deps` and requires the current box to equal it exactly.
* `segOK env p q seg`: positions are packed prefixes `Σ c_t · 32^(k-t)` (`0` = before the first
  leaf / search exhausted). The walker rebuilds the search stack right after leaf `p`
  (`resume`), and for every leaf of `seg`, in order, advances the search of ISA §6.1 to the
  next canonical leaf and requires that leaf's raw box (anchors + the `k` cell boxes) to be
  accepted by the leaf's chunk. At the end the last emitted leaf must be `q`; for `q = 0` one
  more `advance` must report exhaustion.
* `RootCovered env 0` therefore says: the segments tile the whole leaf sequence of the search,
  without gap or overlap, each leaf box has an accepted chunk, and all delegated keys are covered.
* The root layer is not data: no root list is emitted, the kernel computes it. Count rule and
  irreparable-symmetry rule are evaluated arithmetically from the per-cell constants of `Env`
  (`row`, `rowRev`, `w`, `rbit`, `g1`–`g3`).

Design points that matter for the later soundness proof:

* Only `Nat.add/sub/mul/div/mod/beq/ble` are used. A probe showed `con-ron` and `con-leche` do
  not accelerate `Nat.land`/shifts/`Nat.log2` (seconds for one 16k-bit operation).
* Every op's check is its own definition; the hot `NARROW` path is recursor-only (`@Bool.rec`,
  structure recursors), cold ops use `match`.
* `Env` tables are untrusted data. `envN_wfScalars` checks only `U2 = U²`, `S = 2U`,
  `SU = S + U`, `k + 2 = n`, `n ≤ 16`, `m ≤ 31`. The cell tables (`row`, `rowRev`, `g1`–`g3`,
  boxes, local frames) still have to be tied to their first-principles definitions.
* `resume env q` trusts nothing: it only follows the digits of `q`. Soundness needs the lemma
  "if the walk emitted leaf `q`, then `resume env q` is the walk's stack at that moment".
* `advance` runs in bursts of `WALK_BURST = 48` steps (see §7, kernel depth).

## 4. Reproduction

```sh
python3 -B -I gen_n10_12_13/compile.py --n 12 --budget 1000 --tag _b1000 --jobs 8 --timeout 3600
python3 -B -I gen_n10_12_13/emulate.py --n 12 --tag _b1000
python3 -B -I gen_n10_12_13/diffgate.py --n 12 --tag _b1000
python3 -B -I gen_n10_12_13/emit_lean.py env --n 12 --tag _b1000      # also --n 10, --n 13 (default builds)
python3 -B -I gen_n10_12_13/emit_lean.py shards --n 12 --tag _b1000   # 2 s; byte-identical on rerun
python3 -B -I gen_n10_12_13/emit_lean.py check --n 12 --tag _b1000    # 11 s
python3 -B -I gen_n10_12_13/emit_lean.py bench --n 12 --tag _b1000    # needs build/n12 as well (Big*)
lake build N101213VM N12Replay
lake build N12Replay.Bench.Walk N12Replay.Bench.Fp N12Replay.Bench.FragGen N12Replay.Bench.FragSpec \
  N12Replay.Bench.Big0 N12Replay.Bench.Big1 N12Replay.Bench.Big2 N12Replay.Bench.Big3
python3 -B -I gen_n10_12_13/emit_lean.py tamper --n 12 --tag _b1000 --run
python3 -B -I gen_n10_12_13/measure_m1.py pertheorem big walk pair top
```

## 5. Differential check and tamper (done before any kernel timing was used)

### 5.1 Differential check — PASS (`results/n12_b1000_lean_check.json`)

`emit_lean.py check` parses the emitted Lean **text** with its own tokenizer (it does not reuse
the emitter's data) and compares with what `compile.py` and `emulate.py` wrote:

| check | result |
|---|---|
| chunks decoded from `P*.lean`, `S*.lean` | 76,211 chunks, 3,403,557 words |
| decoded `(key, deps, words)` equal `chunks_*.bin`, word for word | yes, all 76,211 |
| `emulate.run_chunk` on every decoded chunk | 0 rejects; struct digest, box digest, depth and delegate depths equal `trace_*.txt` for all 76,211 |
| segment positions `p`, `q` against the emulator's root list (`roots.bin`) | all 2,735 consistent; 75,114 leaves covered in order |
| numbers of `N101213VM/Env12.lean` equal `env.json` | yes |
| the search of `Root.lean`, modelled in Python, run on the constants **decoded from `Env12.lean`** | 170,507 visits, 75,114 leaves, root-list SHA-256 `fdf174413fd5e34e847f9f699faabe8c499096a142bde4bb16aabdd890126bb5` (= `emulate.py`) |

Lean-side counterpart (kernel, not a Python model): `N12Replay/Bench/Fp.lean` holds 16 theorems
`walkFp env12 p q ls a b = true`. They run the real `advance` over all 75,114 leaves and fold
every leaf box (16 slots) into `acc ↦ (acc·(2^64+13) + stateKey box) mod (2^255−19)`. The
expected values are computed by `emit_lean.py bench` from `roots.bin`, the root list written by
the emulator's own ISA §6 implementation. All 16 are accepted, the last one ends with the search
exhausted: the Lean search emits the emulator's 75,114 boxes in the emulator's order (up to a
255-bit fingerprint collision). Per-chunk verdicts on the Lean side are the 3,832 accepted
theorems plus §5.2.

### 5.2 Tamper — PASS (`results/n12_b1000_tamper.json`)

`emit_lean.py tamper --run` writes single-theorem copies to `scratch/tamper_n12_b1000/`
(git-ignored) and runs `lake env lean` on each. For word mutations it takes the first chunk
and word where the emulator's verdict changes.

| mutation (one word unless noted) | emulator | Lean |
|---|---|---|
| `NARROW` witness − 1 | REJECT (witness too small) | fails |
| `NARROW` kind bit 0 flipped | REJECT | fails |
| `NARROW` `i` ↔ `j` | REJECT | fails |
| `EMPTY` sub flipped | REJECT (gap: not separated) | fails |
| `SPLIT` cut + 1 | REJECT | fails |
| `SPLIT` axis flipped | REJECT (cut not strictly inside) | fails |
| `FTERM` edge code → next edge | REJECT (not separating) | fails |
| `FTERM` weight doubled | REJECT (not separating) | fails |
| `CONE` `hx` + 1000 | REJECT (unit separation) | fails |
| `CONE` `wi` + 1 | REJECT (unit separation) | fails |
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
| *benign:* `NARROW` witness + 1 (20,001 candidates, emulator accepts all) | ACCEPT | **accepts** |
| *benign:* `FTERM` weight + 1 (20,040 candidates, emulator accepts all) | ACCEPT | **accepts** |
| *benign:* `CONE` `hx` + 1 (all 456 `CONE` words) | ACCEPT | **accepts** |
| 9 unmutated controls | ACCEPT | accept |

20 of 20 rejecting mutations fail in Lean ("`decide` proved that the proposition is false"),
12 of 12 accepting cases pass; emulator and Lean VM agree in both directions.

## 6. Measurements

All commands run from the repository root; `$TC` is the toolchain `bin` directory; wall time, CPU
time (user + sys) and peak RSS are from `/usr/bin/time -l` (RSS: largest process of the tree).
**Every timing below was taken under load and is an upper bound.** Raw records with the exact
command lines: `gen_n10_12_13/results/n12_b1000_m1_measurements.json` (one `uptime` reading
per section; `slope` and all later runs also carry the load averages immediately before and
after every single timing).

### 6.1 Cold build

```sh
rm -rf .lake/build/lib/lean/N101213VM* .lake/build/lib/lean/N12Replay* \
       .lake/build/ir/N101213VM* .lake/build/ir/N12Replay*
/usr/bin/time -l lake build N101213VM N12Replay
```

141 jobs, **211.56 s wall**, 1,440.33 s user + 90.76 s sys = 1,531.1 s CPU (0.450 ms CPU per
word, elaboration included), **773 MiB** peak RSS (largest Lean process), rc = 0. Load average
14–18. The 15 P files build one after the other (≈ 12 s each), the 44 S files in parallel
(12–39 s each).

### 6.2 `leanchecker-paranoid`, one thread, per word

```sh
lake env $TC/leanexport N12Replay.Top -- N12Replay.n12_program_accepted > scratch/meas/n12_top.ndjson
/usr/bin/time -l $TC/leanchecker-paranoid --from-export scratch/meas/n12_top.ndjson
```

| run | words | wall | CPU (user + sys) | peak RSS | ms/word wall | ms/word CPU | load (1 min) |
|---|---|---|---|---|---|---|---|
| whole program, inside `lake comparator` | 3,403,557 | 1,896 s | not sampled to the end (1,260 s after 1,384 s) | 327 MiB | **0.557** | ≈ 0.51 (at the sampled ratio) | 14 → 35 |
| whole program, standalone | 3,403,557 | 2,734.6 s | 1,721.9 s | 325.7 MiB | 0.803 | **0.506** | 52 → 37 |
| 240 segment theorems (30,751 leaves) | 236,945 | 120.4 s | 103.6 s | 175 MiB | 0.508 | 0.437 | 45 → 36 |
| 60 segment theorems (15,000 leaves) | 60,000 | 22.3 s | 19.1 s | 141 MiB | 0.372 | 0.318 | 45 → 42 |
| 32 largest budget-1000 chunks (`FragGen`), 5 runs | 31,862 | 11.7–16.4 s | 9.60–10.34 s | 143–154 MiB | 0.367–0.515 | 0.301–0.325 | ≈ 33 |
| 16 default-peeling chunks (`Big*`) | 94,501 | 27.4 s | 27.4 s | 646 MiB | 0.290 | 0.290 | ≈ 19 |
| 7 single-chunk theorems, least-squares slope (§6.6) | 486–5,972 | | | | 0.293 | 0.292 | 11–19 |

The same binary on the same kind of data needs 0.29 ms/word (wall = CPU) at load ≤ 19 and
0.51 ms/word CPU, 0.56–0.80 ms/word wall, at load 35–52: the host has 6 performance and 12
efficiency cores, and under load the process is moved to efficiency cores and time-sliced.
For orientation (not a measurement): 0.292 ms/word × 3,403,557 words + 35 s of search (§6.8)
≈ 1,030 s ≈ 0.30 ms/word for the whole program on an idle performance core.

### 6.3 `lake comparator --paranoid` (six kernels)

```sh
/usr/bin/time -l lake comparator --config N12Replay/comparator_n12_m1.json --paranoid --inadvisably-no-sandbox
```

Challenge `N12Replay.Bench.Challenge` (`theorem N12Replay.n12_program_accepted :
ProgramAccepted env12 := sorry`), solution `N12Replay.Top`, permitted axioms `propext`,
`Quot.sound`, `Classical.choice`. Load average 18.2 at the start (14:08), up to 58, 41.8 at the
end (16:03); a standalone `leanchecker-paranoid` and other measurements of mine ran beside it.

**rc = 0, "Your solution is okay!", 6,900.69 s = 115.0 min wall, 10,560.36 s user + 151.41 s sys
= 10,711.8 s CPU, peak RSS 2,271,068,160 bytes = 2,165.9 MiB = 2.115 GiB.**

| stage (sampled once per second) | wall | CPU (user + sys) | ms/word wall | ms/word CPU | peak RSS |
|---|---|---|---|---|---|
| `leanexport` | 135 s | | 0.040 | | 963 MiB |
| Lean paranoid kernel (`leanchecker-paranoid`) | 1,896 s | not sampled to the end | 0.557 | | 327 MiB |
| `lean4lean` | 2,250 s | 1,503 s | 0.661 | 0.442 | 280 MiB |
| `nanoda` (4 threads) | 577 s | 1,182 s | 0.169 | 0.347 | 1,691 MiB |
| `con-leche` (18 workers) | 285 s | 2,535 s | 0.084 | 0.745 | 1,850 MiB |
| `con-ron` (16 workers) | 236 s | 2,373 s | 0.069 | 0.697 | **2,166 MiB** |
| Lean default kernel (`leanchecker`) | 1,487 s | 1,214 s | 0.437 | 0.357 | 347 MiB |
| whole run | 6,900.7 s | 10,711.8 s | 2.027 | 3.147 | 2,166 MiB |

15,502 declarations (lean4lean), 15,501 (con-ron, con-leche). Log: `scratch/meas/comparator_loaded.log`
(git-ignored). The `n = 11` reference run took 41.15 min for 2,759,420 words.

### 6.4 `nanoda`, 4 threads

```sh
$TC/nanoda_bin scratch/meas/nanoda_n12_top_j4.json   # num_threads 4, nat_extension, the three axioms
```

Whole program, standalone, load ≈ 37: 355.7 s wall (0.105 ms/word), 1,028.97 s user + 74.14 s
sys = 1,103.1 s CPU (0.324 ms/word), **2,025.8 MiB**, "Checked 15314 declarations with no
typechecker errors" (plus the known pretty-printer notice "Unable to print axioms"). Inside the
comparator: 577 s wall, 1,182 s CPU, 1,691 MiB.

### 6.5 Export size

`n12_top.ndjson`: **75,302,291 bytes (71.8 MiB)** for 3,403,557 words, i.e. 19.5 bytes per word
plus about 0.8 MB for the VM and `env12`. `leanexport`: 135 s wall inside the comparator;
281.1 s wall, 168.0 s CPU standalone at load 52; 963 MiB.

### 6.6 Per-theorem peak RSS and time against words

```sh
python3 -B -I gen_n10_12_13/measure_m1.py pertheorem     # one export per theorem, four kernels
```

Each cell: user seconds, peak RSS in MiB (load 11–19).

| theorem | words | leaves | `leanchecker-paranoid` | `con-ron` j1 | `con-leche` j1 | `nanoda` j1 |
|---|---|---|---|---|---|---|
| `ok142` | 486 | 0 | 0.17 s, 58 | 0.28 s, 72 | 0.29 s, 45 | 0.09 s, 126 |
| `ok942` | 550 | 0 | 0.15 s, 64 | 0.28 s, 78 | 0.31 s, 52 | 0.11 s, 147 |
| `ok962` | 700 | 0 | 0.19 s, 80 | 0.34 s, 105 | 0.39 s, 65 | 0.12 s, 160 |
| `ok601` | 850 | 0 | 0.23 s, 95 | 0.37 s, 115 | 0.44 s, 76 | 0.14 s, 172 |
| `ok534` | 1,000 | 0 | 0.27 s, 108 | 0.41 s, 126 | 0.47 s, 82 | 0.19 s, 265 |
| `seg2552` | 100 | 1 | 0.05 s, 22 | 0.14 s, 33 | 0.15 s, 22 | 0.02 s, 29 |
| `seg626` | 401 | 2 | 0.12 s, 51 | 0.23 s, 65 | 0.25 s, 41 | 0.07 s, 85 |
| `seg2425` | 700 | 1 | 0.19 s, 80 | 0.32 s, 96 | 0.36 s, 62 | 0.12 s, 162 |
| `seg1549` | 1,000 | 4 | 0.27 s, 108 | 0.41 s, 126 | 0.48 s, 81 | 0.19 s, 265 |
| `seg231` (333 tiny chunks) | 999 | 333 | 0.41 s, 167 | 0.50 s, 180 | 0.64 s, 119 | 0.25 s, 267 |
| `big0` (default peeling) | 5,869 | 0 | 1.62 s, 580 | 2.03 s, 631 | 2.47 s, 404 | 1.30 s, 1,297 |
| `big12` (default peeling) | 5,972 | 0 | 1.73 s, 603 | 2.06 s, 714 | 2.59 s, 440 | 1.37 s, 1,308 |

Least squares over the seven chunk theorems (`ok*`, `big*`), RSS = a + b · words:

| kernel | a | b | ms/word wall | ms/word CPU (user + sys) |
|---|---|---|---|---|
| `leanchecker-paranoid` | 10.4 MiB | **100.5 KiB/word** | 0.293 | 0.292 |
| `con-ron` j1 | 20.0 MiB | **112.9 KiB/word** | 0.346 | 0.341 |
| `con-leche` j1 | 14.5 MiB | **70.5 KiB/word** | 0.425 | 0.423 |
| `nanoda` j1 | 18.5 MiB | **222.2 KiB/word** | 0.250 | 0.248 |

Memory is linear in the words of one theorem and is released between theorems (the whole
program needs 326 MiB in `leanchecker-paranoid`). Leaves cost memory too: `seg231` needs 59 MiB
more than a 1,000-word theorem with 4 leaves (≈ 0.18 MiB per leaf). Chosen budget: **1,000
words per theorem** (0.11–0.27 GiB per theorem; 16 `con-ron` workers ≈ 2.0 GiB). With the
default 6,000-word chunks the same 16 workers reach 10.9 GiB (§1).

### 6.7 Comparator RSS against total words

The `n = 11` point is 2,759,420 words, 2.790 GiB, 41.15 min; `n = 12` is 3,403,557 words,
2.115 GiB, 115.0 min under load. The line through the two points has slope −1.07 KiB/word: the
peak does not follow the total size. It is set by the parallel kernels' per-theorem working
sets. At the fixed 1,000-word budget (`measure_m1.py slope`: the first 60 / 240 / 960 segment
theorems, then the whole program; load 36–51):

| export | words | `.ndjson` | `nanoda` j4 | `con-ron` j16 | `con-leche` j18 | `leanchecker-paranoid` |
|---|---|---|---|---|---|---|
| 60 segments | 60,000 | 0.86 MB | 691 MiB | 1,990 MiB | 1,712 MiB | 141 MiB |
| 240 segments | 236,945 | 3.05 MB | 1,030 MiB | 2,028 MiB | 1,758 MiB | 175 MiB |
| 960 segments | 919,639 | 17.2 MB | 1,442 MiB | 2,017 MiB | 1,771 MiB | — |
| whole program | 3,403,557 | 75.3 MB | 1,691 MiB (comparator), 2,026 MiB (standalone) | 2,166 MiB | 1,850 MiB | 326 MiB |

Wall / CPU per word of the parallel kernels on the 960-segment export: `nanoda` j4 0.091 / 0.271
ms, `con-ron` j16 0.085 / 0.674 ms, `con-leche` j18 0.101 / 0.805 ms.

Slope against total words: `con-ron` j16 ≈ 0.02–0.05 KiB/word (intercept 2.0 GiB), `con-leche`
j18 ≈ 0.04–0.06 KiB/word, `leanchecker-paranoid` ≈ 0.06 KiB/word, `nanoda` j4 0.82 KiB/word up
to 0.9 M words and 0.10–0.24 KiB/word beyond. Linear extrapolation of these slopes (not
measured): 16.4 M words (`n = 10` as compiled today) would put `con-ron` near 2.8 GiB and
`nanoda` j4 between 3 and 5 GiB; 100 M words would not fit 5.5 GiB in `nanoda`.

### 6.8 Root-layer search alone

```sh
python3 -B -I gen_n10_12_13/measure_m1.py walk
# exports N12Replay.Bench.walk0 … walk15 and fp0 … fp15, runs leanchecker-paranoid three times
```

`walkN env12 p q ls = true`: resume at `p`, advance to the next leaf `Σ 2^l` times, force each
leaf box, stop at `q`; 16 theorems of 4,695 leaves (the last 4,689) cover the whole search:
170,507 visited prefixes, 75,114 leaves, 316,184 search steps (candidate evaluations + frame
pops).

| export, kernel | wall | CPU (user + sys) | peak RSS |
|---|---|---|---|
| base (definitions and `env12` only), `leanchecker-paranoid` | 0.02 s | 0.02 s | 10.5 MiB |
| `Walk` (search only), `leanchecker-paranoid`, three runs | 36.76 / 38.03 / 38.96 s | 35.26 / 35.73 / 36.73 s | 2,280 MiB |
| `Fp` (search + full leaf box + fingerprint), three runs | 35.53 / 39.20 / 47.90 s | 35.49 / 37.05 / 40.49 s | 2,332 MiB |
| `Walk`, `con-ron` j1 | 34.66 s | 33.10 s | 2,181 MiB |
| `Walk`, `con-leche` j1 | 51.78 s | 46.42 s | 1,418 MiB |
| `Walk`, `nanoda` j1 | 43.69 s | 30.65 s | 2,627 MiB |

Load 8–15 (the comparator's single-threaded first kernel ran beside it). Best of three,
`leanchecker-paranoid`:

| per | ms CPU | ms wall | word-equivalents (CPU: ÷ 0.292 ms/word; wall: ÷ 0.293 ms/word) |
|---|---|---|---|
| **visited prefix** (170,507) | **0.207** | 0.216 | **0.71** (CPU), 0.74 (wall) |
| leaf (75,114) | 0.469 | 0.489 | 1.61, 1.67 |
| search step (316,184) | 0.112 | 0.116 | 0.38, 0.40 |

* The divisor is the per-word time of the same kernel in the same load range (§6.6). Against the
  0.301 ms CPU per word of §6.9 the price is 0.69 words per visited prefix.
* Other kernels, CPU per visited prefix: `con-ron` 0.194 ms (0.57 of its own word), `con-leche`
  0.272 ms (0.64), `nanoda` 0.180 ms (0.72).
* The whole `n = 12` root layer costs as much as about 121,000 words (3.6 % of the program).
* Forcing and hashing the full leaf box adds nothing measurable (35.49 s vs. 35.26 s CPU).
* Memory: a search-only theorem over 4,695 leaves peaks at 2.28 GiB (≈ 0.49 MiB per leaf).
  A walk theorem must be cut by leaf count; 1,000 leaves per theorem ≈ 0.5 GiB.

### 6.9 Size-generic VM against a size-specialised copy

```sh
python3 -B -I gen_n10_12_13/measure_m1.py pair
```

`N12Replay/Bench/Spec12.lean` is a mechanical copy of the `env`/`geo`-dependent part of
`N101213VM/VM.lean` (20 definitions) without `Env`/`Geo` arguments on the word path: `n`, `U²`,
`L` are literals in `execNarrow`, `env12` is a constant in the cold ops. Fragment: the 32
largest peeled chunks, 31,862 words, identical data for both (`FragData.lean`). Five
alternating runs of `leanchecker-paranoid --from-export` at load ≈ 33:

| | CPU, user + sys (s, sorted) | wall (s, sorted) | ms/word CPU (min / median) | ms/word wall (min / median) |
|---|---|---|---|---|
| generic (`verifyChunk env12 …`) | 9.60, 9.96, 10.19, 10.28, 10.34 | 11.69, 11.88, 12.34, 13.17, 16.40 | 0.301 / 0.320 | 0.367 / 0.387 |
| specialised (`Spec12.verifyChunk …`) | 9.67, 9.79, 9.87, 9.98, 10.30 | 10.33, 11.79, 12.83, 13.05, 16.60 | 0.304 / 0.310 | 0.324 / 0.403 |

Ratio specialised / generic of CPU per word: 1.007 (min), 0.969 (median). The difference is
inside the run-to-run spread (±4 %): passing the size as data costs at most a few percent, if
anything.

### 6.10 Rerun on a quiet host (release-time measurement)

No quiet window was available for M1. The script stores labelled runs beside the loaded ones
and records the load averages immediately before and after every timing:

```sh
python3 -B -I gen_n10_12_13/measure_m1.py --label quiet top comparator walk pair pertheorem
```

`top`: `leanchecker-paranoid` and `nanoda` j4 on the whole export (≈ 25 min); `comparator`: the
six-kernel run with per-process wall, CPU and peak RSS, and the peak of the summed RSS of the
process tree (≈ 65 min expected on a quiet host); `walk`, `pair`, `pertheorem`: ≈ 5 min.
Results land in `results/n12_b1000_m1_measurements.json` under `top_quiet`, `comparator_quiet`, ….

## 7. Findings for the other milestones

1. **Kernel depth hazard in the prefix walk (fixed here, relevant for `n = 13`).** The Lean
   kernel evaluates a chain of reductions that never returns to a caller with growing native
   stack. The search runs 1,564 steps between two leaves at worst and 3,118 steps after the
   last leaf of `n = 12`; as one `Nat.rec` loop this ends in `(kernel) deep recursion detected`
   (seen on the exhausting piece, and on a 4,096-leaf lazy walk). `advance` therefore runs
   bursts of 48 steps and returns a constructor between bursts. Step counts of the same search
   skeleton: `n = 10` max gap 1,128, tail 596; `n = 13` (without the narrowing sequences) max
   gap 3,736, tail 12,365. Any `n = 13` walk needs the same burst structure.
2. **Price of the root-layer search**: 0.207 ms CPU per visited prefix = 0.71 word-equivalents
   (0.74 by wall time), 1.61 per leaf, 0.38 per search step (§6.8).
3. **Memory is per theorem and grows with leaves as well as words** (§6.6): a theorem budget
   must cap both. About 0.10 MiB per word and 0.18 MiB per leaf in `leanchecker`; a search-only
   theorem over 4,695 leaves needs 2.3 GiB.
4. **A size-generic VM costs nothing measurable** (§6.9): `env` as data vs. constants inlined.
5. **Chunk size is a memory parameter, not only a file-layout parameter** (§1): `compile.py
   --budget` has to be chosen from the per-theorem RSS, for every size.

## 8. Risks and what is not done

* **No soundness.** `ProgramAccepted env12` is not connected to `N101213Core.BoxClosed`.
  Obligations visible now: op-by-op soundness of each check, `Env` table verification
  (§3), the `resume` lemma, and the meaning of the arithmetic count/symmetry rules.
* **Re-peeled program** (budget 1,000) instead of the default 6,000-word peeling (§1). If the
  default peeling is mandatory, the RSS gate fails by a wide margin.
* **`root_sweep = 0` only.** `env13` exists as data, but ISA §6.3 (narrowing sequences of
  `n = 13`) is not implemented; `emit_lean.py shards` refuses `root_sweep = 1`.
* `n = 10` and `n = 13`: only the environment files are built; no shard was emitted.
* **Host load.** All timings were taken on a shared machine (load 8–58, efficiency cores in
  use) and are upper bounds; no quiet rerun was possible. Per-word times vary by a factor of
  about two to three with the load (0.29 ms/word at load ≤ 19; 0.56–0.80 ms/word wall, 0.51
  ms/word CPU at load 35–52). The comparator's 115.0 min is 5 min below its gate under this
  load. RSS numbers are not affected. Rerun command: §6.10.
* `lean4lean` was run only inside `lake comparator`; no standalone invocation was found.
* `/usr/bin/time -l` reports the largest single process of a tree, not the sum.
* The comparator was run with `--inadvisably-no-sandbox` (no `bwrap` on macOS), as for `n = 11`.
* The fingerprint of §5.1 is a 255-bit polynomial hash, not SHA-256; the SHA-256 itself is
  reproduced by the Python model over the decoded `Env12.lean`, not by the kernel.
* The P files import each other along dependency order, so they build as a chain (about 3 min
  of the cold build is this chain); flattening the imports would shorten the build.
* 58 MB of generated Lean text is committed (`N12Replay/P*.lean`, `S*.lean`).

## 9. Hygiene

* `sorry`: none in `N101213VM/` and in the default build of `N12Replay/`. The only occurrence is
  the comparator placeholder `N12Replay/Bench/Challenge.lean` (never imported).
* No `native_decide`, `ofReduceBool`, `axiom`, `opaque`, `unsafe`, `partial`, `implemented_by`.
* `#print axioms N12Replay.n12_program_accepted`: does not depend on any axioms.
* All 77 Lean files start with `module`; longest line 120; longest file 8,954 lines.
* Frozen paths untouched (`git status`: only `lakefile.toml` modified, everything else new).
  `lake update` not run; nothing pushed.
