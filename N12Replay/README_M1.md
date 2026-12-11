# `N12Replay` — Milestone M1 of Decision 018: exact `n = 12` replay kernel pilot

Branch `rathmango/m1-n12-pilot`. Host: Apple M5 Pro (6 performance + 12 efficiency cores, 48 GiB),
macOS 26.6, Lean 4.36.0 / Lake 5.0.0-src, toolchain kernels from
`~/.elan/toolchains/leanprover--lean4---v4.36.0/bin` (`$TC` below). The host was shared with other
workers during every measurement (load average 8–35 on 18 cores); each number carries the
`uptime` reading of its run in `gen_n10_12_13/results/n12_b1000_m1_measurements.json`.

## 1. Result

`N12Replay.n12_program_accepted : ProgramAccepted env12` is proved: the Lean kernel runs the
`n = 12` prefix search of ISA §6 itself (170,507 visited prefixes, 75,114 leaves), and for every
leaf box runs a chunk that the replay VM accepts; every `DELEGATE` target is covered by its own
accepted chunk. 3,403,557 words in 76,211 chunks, 3,832 kernel-evaluated theorems
(`by decide +kernel`), no axioms at all (`#print axioms`: "does not depend on any axioms").

This is a statement about the replay VM only. No soundness proof links it to `N101213Core`
(out of scope for M1).

### Gate table

**Status of the timing gates: measured on an overloaded host (load average 18–58 on 18 cores);
the coordinator ruled these timings not gate-valid. They are reported as *loaded*; a repeat in a
quiet window (load < 20) is requested and will be added as §6.10.** RSS figures are final.

| gate | threshold | measured | verdict |
|---|---|---|---|
| `leanchecker-paranoid`, 1 thread, per word, whole program | ≤ 0.62 ms/word | *loaded:* 0.557 ms/word wall inside the comparator (load 14–35); 0.803 ms/word wall, 0.502 ms/word CPU standalone (load 37–52). At load 11–19: 0.283–0.286 ms/word on single-chunk theorems and on a 94,501-word export | **pending quiet rerun** (loaded: PASS in the comparator, FAIL standalone at load ≈ 50) |
| `lake comparator --paranoid`, 6 kernels, wall | ≤ 120 min | *loaded:* **115.0 min**, rc = 0, "Your solution is okay!", all six kernels accept (load 18 → 58 → 42) | PASS even loaded; quiet rerun pending |
| `lake comparator --paranoid`, peak RSS | ≤ 5.5 GiB | **2.115 GiB** (2,165.9 MiB, `con-ron` with 16 workers) | **PASS** |
| `nanoda`, 4 threads, whole program | report | 2,026 MiB, 356 s wall standalone; 1,691 MiB, 577 s inside the comparator (*loaded* times) | RSS well below 5.5 GiB |
| differential check before timing | must reproduce verdicts and root SHA-256 | 76,211 / 76,211 chunk digests equal, root list `fdf17441…126bb5` reproduced, kernel fingerprint chain accepted | **PASS** |
| tamper | ≥ 5 mutations fail | 20 / 20 fail, 12 / 12 controls and benign cases pass | **PASS** |
| proof rules | no `sorry`/`native_decide`/axioms… | top theorem depends on no axioms; only `sorry` is the comparator placeholder in `Bench/Challenge.lean` | **PASS** |
| cold `lake build N101213VM N12Replay` | report | 211.6 s wall, 1,440 s CPU, 773 MiB largest process (load ≈ 14–18) | — |
| exported `.ndjson` | report | 75,302,291 bytes (71.8 MiB), 15,502 declarations | — |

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

| kernel on the 16-theorem export (94,501 words) | wall | peak RSS |
|---|---|---|
| `con-ron --jobs=16` (the comparator's setting) | 6.3 s | **10,924 MiB** |
| `con-leche --jobs=18` (the comparator's setting) | 5.2 s | **6,838 MiB** |
| `nanoda`, 4 threads (the comparator's setting) | 7.5 s | **5,246 MiB** |
| `leanchecker-paranoid` (1 thread) | 27.4 s | 646 MiB |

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

All commands run from the repository root; `$TC` is the toolchain `bin` directory; wall time and
peak RSS are from `/usr/bin/time -l` (largest process of the tree). Raw records, including the
exact command line and one `uptime` reading per section (`slope` and all later runs: the load
averages immediately before and after every single timing):
`gen_n10_12_13/results/n12_b1000_m1_measurements.json`.

### 6.1 Cold build

```sh
rm -rf .lake/build/lib/lean/N101213VM* .lake/build/lib/lean/N12Replay* \
       .lake/build/ir/N101213VM* .lake/build/ir/N12Replay*
/usr/bin/time -l lake build N101213VM N12Replay
```

141 jobs, **211.56 s wall**, 1,440.33 s user, 90.76 s sys, **773 MiB** peak RSS (largest Lean
process), rc = 0. Load average ≈ 14–18 from other workers. The 15 P files build one after the
other (≈ 12 s each), the 44 S files in parallel (12–39 s each).

### 6.2 `leanchecker-paranoid`, one thread, per word

```sh
lake env $TC/leanexport N12Replay.Top -- N12Replay.n12_program_accepted > scratch/meas/n12_top.ndjson
/usr/bin/time -l $TC/leanchecker-paranoid --from-export scratch/meas/n12_top.ndjson
```

| run | words | wall | CPU (user) | peak RSS | ms/word | load |
|---|---|---|---|---|---|---|
| whole program, standalone (*loaded*) | 3,403,557 | 2,734.6 s | 1,707.0 s | 325.7 MiB | 0.803 wall, 0.502 CPU | 52 → 37 |
| whole program, inside `lake comparator` (*loaded*) | 3,403,557 | 1,896 s | ≥ 1,260 s after 1,384 s | 327 MiB | 0.557 wall | 14 → 35 |
| 16 default-peeling chunks (`Big*`) | 94,501 | 27.4 s | 27.05 s | 646 MiB | 0.286 | ≈ 19 |
| 32 largest budget-1000 chunks (`FragGen`) | 31,862 | 11.7–16.4 s | 9.51–10.25 s | 143 MiB | 0.298–0.322 CPU | ≈ 33 |
| 7 single-chunk theorems, least-squares fit (§6.6) | 486–5,972 | | | | 0.283 | 11–19 |

The same binary on the same kind of data needs 0.28–0.29 ms/word at load ≤ 19 and 0.50 ms/word
CPU at load ≈ 50 (the host has 6 performance and 12 efficiency cores; under load the process
runs on efficiency cores and is time-sliced). The gate value has to come from the quiet rerun.
For orientation only: 0.283 ms/word × 3,403,557 words + 35 s of search (§6.8) ≈ 1,000 s
≈ 0.29 ms/word for the whole program.

### 6.3 `lake comparator --paranoid` (six kernels)

```sh
/usr/bin/time -l lake comparator --config N12Replay/comparator_n12_m1.json --paranoid --inadvisably-no-sandbox
```

Challenge `N12Replay.Bench.Challenge` (`theorem N12Replay.n12_program_accepted :
ProgramAccepted env12 := sorry`), solution `N12Replay.Top`, permitted axioms `propext`,
`Quot.sound`, `Classical.choice`. *Loaded run* (load average 18 at the start, up to 58, 42 at the
end; a standalone `leanchecker-paranoid` and other measurements of mine ran beside it):

**rc = 0, "Your solution is okay!", 6,900.69 s = 115.0 min wall, 10,560 s user, peak RSS
2,271,068,160 bytes = 2,165.9 MiB = 2.115 GiB.**

| stage (sampled once per second) | wall | CPU | peak RSS |
|---|---|---|---|
| `leanexport` | 135 s | | 963 MiB |
| Lean paranoid kernel (`leanchecker-paranoid`) | 1,896 s | | 327 MiB |
| `lean4lean` | 2,250 s | 1,503 s | 280 MiB |
| `nanoda` (4 threads) | 577 s | 1,182 s | 1,691 MiB |
| `con-leche` (18 workers) | 285 s | 2,535 s | 1,850 MiB |
| `con-ron` (16 workers) | 236 s | 2,373 s | **2,166 MiB** |
| Lean default kernel (`leanchecker`) | 1,487 s | 1,214 s | 347 MiB |

15,502 declarations (lean4lean), 15,501 (con-ron, con-leche). Log: `scratch/meas/comparator_loaded.log`
(git-ignored).

### 6.4 `nanoda`, 4 threads

```sh
$TC/nanoda_bin scratch/meas/nanoda_n12_top_j4.json   # num_threads 4, nat_extension, the three axioms
```

Whole program, standalone (*loaded*, load ≈ 37): 355.7 s wall, 1,029 s user, **2,025.8 MiB**,
"Checked 15314 declarations with no typechecker errors" (plus the known pretty-printer notice
"Unable to print axioms"). Inside the comparator: 577 s, 1,691 MiB.

### 6.5 Export size

`n12_top.ndjson`: **75,302,291 bytes (71.8 MiB)** for 3,403,557 words, i.e. 19.5 bytes per word
plus about 0.8 MB for the VM and `env12` (`leanexport`: 135–281 s wall under load, 963 MiB).

### 6.6 Per-theorem peak RSS and time against words

```sh
python3 -B -I gen_n10_12_13/measure_m1.py pertheorem     # one export per theorem, four kernels
```

Each cell: CPU seconds, peak RSS in MiB (load 11–19).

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

| kernel | a | b | time per word |
|---|---|---|---|
| `leanchecker-paranoid` | 10.4 MiB | **100.5 KiB/word** | 0.283 ms |
| `con-ron` j1 | 20.0 MiB | **112.9 KiB/word** | 0.328 ms |
| `con-leche` j1 | 14.5 MiB | **70.5 KiB/word** | 0.413 ms |
| `nanoda` j1 | 18.5 MiB | **222.2 KiB/word** | 0.231 ms |

Memory is linear in the words of one theorem and is released between theorems (the whole
program needs 326 MiB in `leanchecker-paranoid`). Leaves cost memory too: `seg231` needs 59 MiB
more than a 1,000-word theorem with 4 leaves (≈ 0.18 MiB per leaf). Chosen budget: **1,000
words per theorem** (0.11–0.27 GiB per theorem; 16 `con-ron` workers ≈ 2.0 GiB).

### 6.7 Comparator RSS against total words

The `n = 11` point is 2,759,420 words, 2.790 GiB, 41.15 min; `n = 12` is 3,403,557 words,
2.115 GiB (115.0 min *loaded*). The line through the two points has slope −1.07 KiB/word: the
peak does not follow the total size. It is set by the parallel kernels' per-theorem working
sets. At the fixed 1,000-word budget (`measure_m1.py slope`: the first 60 / 240 / 960 segment
theorems, then the whole program):

| export | words | `.ndjson` | `nanoda` j4 | `con-ron` j16 | `con-leche` j18 | `leanchecker-paranoid` |
|---|---|---|---|---|---|---|
| 60 segments | 60,000 | 0.86 MB | 691 MiB | 1,990 MiB | 1,712 MiB | 141 MiB |
| 240 segments | 236,945 | 3.05 MB | 1,030 MiB | 2,028 MiB | 1,758 MiB | 175 MiB |
| 960 segments | 919,639 | 17.2 MB | 1,442 MiB | 2,017 MiB | 1,771 MiB | — |
| whole program | 3,403,557 | 75.3 MB | 1,691 MiB (comparator), 2,026 MiB (standalone) | 2,166 MiB | 1,850 MiB | 326 MiB |

Slope against total words: `con-ron` j16 ≈ 0.02–0.05 KiB/word (≈ +0.06 MiB per 1,000 words,
intercept 2.0 GiB), `con-leche` j18 ≈ 0.04–0.06 KiB/word, `leanchecker-paranoid` ≈ 0.06 KiB/word,
`nanoda` j4 0.82 KiB/word up to 0.9 M words and 0.10–0.24 KiB/word beyond. Linear extrapolation
of these slopes (not measured): 16.4 M words (`n = 10` as compiled today) would put `con-ron`
near 2.8 GiB and `nanoda` j4 between 3 and 5 GiB; 100 M words would not fit 5.5 GiB in `nanoda`.

### 6.8 Root-layer search alone

```sh
python3 -B -I gen_n10_12_13/measure_m1.py walk
# exports N12Replay.Bench.walk0 … walk15 and fp0 … fp15, runs leanchecker-paranoid three times
```

`walkN env12 p q ls = true`: resume at `p`, advance to the next leaf `Σ 2^l` times, force each
leaf box, stop at `q`; 16 theorems of 4,695 leaves cover the whole search (170,507 visited
prefixes, 75,114 leaves, 316,184 search steps = candidate evaluations + frame pops).

| export | wall | CPU | peak RSS |
|---|---|---|---|
| base (definitions and `env12` only) | 0.02 s | 0.02 s | 10.5 MiB |
| `Walk` (search only), three runs | 36.8–39.0 s | 34.70 / 35.11 / 35.89 s | 2,280 MiB |
| `Fp` (search + full leaf box + fingerprint), three runs | 35.5–47.9 s | 34.87 / 36.35 / 39.67 s | 2,332 MiB |
| `Walk` in `con-ron` j1 / `con-leche` j1 / `nanoda` j1 | 34.7 / 51.8 / 43.7 s | 32.4 / 46.2 / 29.2 s | 2,181 / 1,418 / 2,627 MiB |

Load 8–15 (the comparator's single-threaded stage ran beside it).

* **0.203 ms per visited prefix** (34.68 s / 170,507), 0.462 ms per leaf, 0.110 ms per search step.
* In word-equivalents (0.283 ms/word, same kernel, same load range): **0.72 words per visited
  prefix**, 1.63 words per leaf, 0.39 words per search step. Against the 0.298 ms/word of
  §6.9 it is 0.68 words per visited prefix.
* The whole `n = 12` root layer costs as much as about 123,000 words (3.6 % of the program).
* Forcing and hashing the full leaf box adds nothing measurable (34.85 s vs. 34.68 s).
* Memory: a search-only theorem over 4,695 leaves peaks at 2.28 GiB (≈ 0.49 MiB per leaf).
  A walk theorem must be cut by leaf count; 1,000 leaves per theorem ≈ 0.5 GiB.

### 6.9 Size-generic VM against a size-specialised copy

```sh
python3 -B -I gen_n10_12_13/measure_m1.py pair
```

`N12Replay/Bench/Spec12.lean` is a mechanical copy of the `env`/`geo`-dependent part of
`N101213VM/VM.lean` (20 definitions) without `Env`/`Geo` arguments on the word path: `n`, `U²`,
`L` are literals in `execNarrow`, `env12` is a constant in the cold ops. Fragment: the 32
largest peeled chunks, 31,862 words, identical data for both
(`FragData.lean`). Five alternating runs of `leanchecker-paranoid --from-export`, CPU seconds
(load ≈ 33, *loaded*):

| | runs (s) | min | median | ms/word (min / median) |
|---|---|---|---|---|
| generic (`verifyChunk env12 …`) | 10.19, 10.09, 9.84, 9.51, 10.25 | 9.51 | 10.09 | 0.298 / 0.317 |
| specialised (`Spec12.verifyChunk …`) | 9.89, 9.56, 9.69, 9.75, 10.19 | 9.56 | 9.75 | 0.300 / 0.306 |

Ratio specialised / generic: 1.005 (min), 0.966 (median). The difference is inside the run-to-run
spread (±4 %): passing the size as data costs at most a few percent, if anything.

## 7. Findings for the other milestones

1. **Kernel depth hazard in the prefix walk (fixed here, relevant for `n = 13`).** The Lean
   kernel evaluates a chain of reductions that never returns to a caller with growing native
   stack. The search runs 1,564 steps between two leaves at worst and 3,118 steps after the
   last leaf of `n = 12`; as one `Nat.rec` loop this ends in `(kernel) deep recursion detected`
   (seen on the exhausting piece, and on a 4,096-leaf lazy walk). `advance` therefore runs
   bursts of 48 steps and returns a constructor between bursts. Step counts of the same search
   skeleton: `n = 10` max gap 1,128, tail 596; `n = 13` (without the narrowing sequences) max
   gap 3,736, tail 12,365. Any `n = 13` walk needs the same burst structure.
2. **Price of the root-layer search**: 0.20 ms per visited prefix ≈ 0.7 word-equivalents (§6.8).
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
* **Host load.** All timings were taken on a shared machine (load 8–35, efficiency cores in
  use). Per-word times vary by a factor of about two with the load (0.28 ms/word quiet,
  0.56 ms/word inside the comparator under load). RSS numbers are not affected.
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
