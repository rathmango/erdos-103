<!-- Archived verbatim (local packet/scratch paths sanitized) from the independent debate-isolated L3 xhigh audit (Claude Opus 5.5 xhigh, separate Orca folder workspace) of the n = 12 vertical slice (N101213VM, N12Replay, N101213RootSound, N101213Sound, N12Final.n12_main) at research commits up to f83e346. Auditor scratch sources and logs are in 029-l3-scratch/ (large exports, regenerated shards and generated attack files AdvChunks*/AdvSeg* omitted; regenerate with tools/adv.py and tools/adv_seg.py). -->

# L3 report: n = 12 vertical slice (Round 1, independent verifier)

L3_VERDICT: PASS

- Auditor: independent L3 verifier, Claude Opus 5.5 (`claude-opus-5-5`, effort xhigh), session
  `orca_session_id:d45c823b-04c1-4f2d-b15f-92a515a8f01a`, task `task_b770eeddcbd6`, dispatch `ctx_0fbc08c6be95`.
- Date: 2026-12-11 (KST). Host: macOS (Darwin 25.6.0), 18 cores, shared with other jobs (load averages 9–55 during
  the audit; every timing below carries the load reading taken next to it).
- Toolchain: Lean 4.36.0 / Lake 5.0.0 (`lean-toolchain`), Mathlib v4.36.0 prebuilt in `.lake/packages`.
  `lake build Mathlib --no-build` → `All targets up-to-date (18249 jobs)` before (7.0 s, load 8.95) and after
  the audit (15 s, load 67.6 → 70.2).
- Isolation: only files inside `<l3-packet>` were read (plus the Lean/Python toolchains being
  executed). No web. No packet file was modified (see §7 for the restore check of `gen_n10_12_13/results/`).
  All my artefacts are under `l3_scratch/`, `gen_n10_12_13/build/`, `.lake/build`.

Statement audited:

```
N12Final.n12_main : Erdos103.minDiam 12 = √(5 + 2 * √3) ∧ Erdos103.h 12 = 1
```

## Summary

All six passes completed. **0 BLOCKERS.** The independent replay of the *full* export of `N12Final.n12_main`
(246 MB, all 3,832 kernel-evaluated shard theorems, no sampling) by `leanchecker-paranoid` accepts (RC 0,
3,620 s wall); a second full replay with Lean's default kernel, run by `lake comparator` against my own
challenge statement, also accepts ("Your solution is okay!", RC 0). The headline theorem is axiom-clean
(`[propext, Classical.choice, Quot.sound]`), states exactly the canonical `Erdos103.minDiam` / `Erdos103.h` claim, the
replay program is reproduced bit-for-bit from the certificate by the generator, the VM matches the ISA, the
soundness chain composes without gaps, and 50+ concrete attacks were rejected (or, where accepted, shown to be
semantically harmless and in agreement with the reference emulator).

## BLOCKERS

None.

## ADVISORIES (non-blocking)

A1. **Unmasked top fields in the decoder** — `N101213VM/Basic.lean:240-242` (`unpackBox`: `y1 := Nat.div w SH96`,
   no `mod 2^32`), `Basic.lean:245-252` (`unpackGroup`/`unpackKey`: the last box of each group is
   `Nat.div _ SH384` / `Nat.div k0 SH128`, unmasked), and `N101213VM/VM.lean:709-711` (`runWord180`: the third
   word of a 180-bit block is `Nat.div r1 SH60`, so the last word of a literal `≥ 2^2880` can be `≥ 2^60`).
   The ISA says a word is `< 2^60` and a key is `4k` 32-bit naturals. Words: an oversized last word is rejected by
   every op's payload-width check, so this part is behaviourally benign. Keys: a key whose top field exceeds 32 bits
   is decoded (to a box with a coordinate `≥ 2^32`) instead of rejected, so the Lean VM accepts key encodings that
   the ISA cannot express. **Not a soundness issue**: `good_vmStep` (`N101213Sound/Chunk.lean:325`) carries no
   hypothesis on the word, `boxClosed_of_verifyFrom` holds for whatever box the state denotes, and `DELEGATE`
   compares full states (`stateEq`), so a dependency always refers to the same box as the chunk that covers it.
   Minimal fix: mask (`Nat.mod … SH32` / `SH60`) or document the deviation in ISA §3/§4.1.
A2. **`DELEGATE` is stricter than the ISA** — `N101213VM/VM.lean:337` uses `stateEq` over all 16 slots (64
   naturals, `Basic.lean:139`) between `cur` and `env.rootState key` of the head dependency, whereas the ISA
   compares the `4n` naturals of the live points. Slots `≥ n` are never touched by `SPLIT`/`NARROW` (`idx < n`), so
   the extra equalities can only make `DELEGATE` reject more, never accept more: a completeness, not a soundness,
   difference, and it costs nothing here because the `n = 12` program is accepted. (In the 1,097 key literals of
   `N12Replay/P*.lean` I parsed, `k3` — points 12–15 — is 0.) Minimal fix: document in ISA §4.5.
A3. **Committed emulator JSON is stale** — `gen_n10_12_13/results/n12_b1000_emulate.json` lacks the keys `scope`
   and `roots_covered` that the packet's `emulate.py` now emits (`"scope": "full"`, `"roots_covered": 75114`);
   all shared keys agree except timing. Minimal fix: regenerate and commit.
A4. **Delta files do not list the whole audit scope** — `n12s_changed_files.txt` / `n12s_delta_excluding_shards.patch`
   list only `N101213RootSound/*`, `N101213Sound/*`, `N12Final.lean`, `lakefile.toml` (the patch's base already
   contains `N101213VM` and `N12Replay`, see the `lakefile.toml` hunk context). The spec puts `N101213VM/` and
   `N12Replay/` under audit, so a reviewer relying on the delta alone would miss them. I audited them in full
   (Pass 3, Pass 4). All 34 new files in the patch are byte-identical to the packet files.
A5. **"No edit to `Erdos103/` / previously audited libraries" is not verifiable inside the isolation** — the packet
   carries no hash of the frozen `Erdos103/`, `N101213Core/`, `N12Cert/`, `N10Cert/`, `N13Cert/` trees (the seal
   in `research/` covers only the certificate, receipt and reference verifier). It is consistent with the delta
   patch (which touches none of them). I reviewed `Erdos103/Defs.lean:28-66` and the definitions mean what the
   problem says (`minDiam n = sInf` of diameters of 1-separated `n`-point planar sets; `h n` = sup of cardinalities
   of families of pairwise non-congruent minimisers). Recommend the coordinator check `Erdos103/` against the
   frozen hash / upstream `formal-conjectures` commit outside this packet.
A6. **Lines > 120 characters in frozen `Erdos103/` files** — 128 lines (max 182 chars,
   `Erdos103/GlobalRigidityAndHullSharp.lean:16`) in files that are *not* imported by `N12Final`; the two imported
   ones (`Erdos103/Defs.lean`, `Erdos103/Minimiser.lean`) and every slice file are ≤ 120. Informational.
A7. **Comparator reproducibility on macOS** — `lake comparator` needs `bwrap` (Linux only). With
   `--*-from-export` + `--inadvisably-no-sandbox`, an export restricted to the target theorem is rejected with
   `Const not found in challenge 'String.mk'`; the exports must also contain the kernel-literal builtins
   (`String.mk`, `Char.ofNat`, `List.cons`, `Nat.*` …). Documenting this would help later auditors.
A8. **Default build is wider than needed** — `N101213Sound/Inst10.lean`, `Tables10.lean`,
   `N101213RootSound/Inst10.lean`, `Inst13.lean` and the `N10Cert`/`N13Cert` libraries (incl. their tamper modules
   imported by the library roots) are built and are in `N12Final`'s import closure (163 project modules). They
   are axiom-clean (Pass 1 sweep) and harmless, but enlarge the trusted-build surface and build time.
A9. **Host/tooling** — `lean` in the toolchain is a memory-lease shim that execs `lean.real`; with the shared load,
   `lake build N101213Sound.Tamper12` took 479 s wall. Timings in this report are therefore noisy upper bounds.
A10. **Resource gate "`leanchecker-paranoid` one thread ≤ 0.62 ms/word" not reproduced on this host** — my full
   replay used 3,048 CPU-s (3,620 s wall, peak RSS 1.64 GiB) for the whole closure; subtracting the ≤ 233 CPU-s
   non-program part (sample run, §2.1) leaves ≈ 0.83 ms/word, 34 % above the stated bound, at load averages
   21–55 on an 18-core host shared with other jobs' kernel replays and with my own comparator / sample replays.
   This is a performance figure measured under heavy contention, not a correctness finding; the spec states the
   gate as the implementer's own measurement.
   Suggest re-measuring on an idle host before quoting the bound externally.

---

## 1. Pass 1 — Mechanical

### 1.1 Clean build

```
$ ls .lake/build            # absent before the audit
$ lake build Mathlib --no-build
All targets up-to-date (18249 jobs)                            # 7.0 s, load 8.95
$ /usr/bin/time -l env LEAN_NUM_THREADS=6 lake build N12Final   > l3_scratch/build_full.log
START 17:54 load averages: 8.93 11.90 17.39
✔ [5488/5490] Built N12Final (6.0s)
Build completed successfully (5490 jobs).
      488.08 real      1930.70 user       182.85 sys
          2902917120  maximum resident set size                 # 2.70 GiB
RC=0 END 18:02 load averages: 34.25 21.59 19.82
$ grep -ci warning l3_scratch/build_full.log   → 0          (0 errors)
```

163 project modules built: `Erdos103` 2 (Defs, Minimiser), `N101213Core` 19, `N12Cert` 16, `N10Cert` 15,
`N13Cert` 16, `N101213VM` 8, `N12Replay` 60, `N101213RootSound` 12, `N101213Sound` 14, `N12Final` 1.

### 1.2 Forbidden tokens

`l3_scratch/tools/tokscan.py` (strips `--`/`/- -/` comments, doc comments and string literals, then token-matches
`sorry admit native_decide ofReduceBool axiom opaque unsafe partial implemented_by set_option extern csimp elab
initialize run_cmd #eval macro macro_rules syntax export …`) over all 243 `.lean` files:

```
N101213VM/Basic.lean:17   syntax   (hex_pack! literal macro)
N101213VM/Basic.lean:19   macro_rules (expands to a single `nat_lit`)
N12Replay/Bench/Challenge.lean:22   sorry   (the comparator placeholder)
```

No other hit. `N12Replay/Bench/*` is imported by nothing (not in `N12Replay.lean`, not in the default target;
`.lake/build` after the default build has no `Bench` oleans). The `hex_pack!` macro only builds a numeral; its
output is checked by the kernel like any literal and was re-derived bit-exactly by the generator (Pass 3).

### 1.3 Axioms

`l3_scratch/AxSweep.lean` (memoised sweep over the whole environment after `import N12Final`):

```
N12Final.n12_main : Erdos103.minDiam 12 = √(5 + 2 * √3) ∧ Erdos103.h 12 = 1
'N12Final.n12_main' depends on axioms: [propext, Classical.choice, Quot.sound]
env constants: 460625; project constants: 18269 (theorems 10789, defs 7314, other 166)
axiom-set histogram over project constants: [([Classical.choice, Quot.sound, propext], 1177),
 ([Quot.sound, propext], 157), ([propext], 803), ([], 16132)]
union of axioms reached from project constants: [propext, Quot.sound, Classical.choice]
constants with a non-standard axiom: 0 []
axiom declarations in project modules: []
all axiom declarations in the environment (12): [lcUnreachable, lcAny, propext, Quot.sound, sorryAx, lcProof,
 isScalarObj, Quot.lcInv, lcErased, lcCast, lcVoid, Classical.choice]        # core only
```

Cross-check, `l3_scratch/AxSweep2.lean` (plain `Lean.collectAxioms` per theorem, no memo; 5.20 s, load 23–28):

```
project modules imported by N12Final (transitively): 163
theorems swept with Lean.collectAxioms: 10789 (of which in N12Replay: 8806)
histogram: [([Classical.choice, Quot.sound, propext], 878), ([Quot.sound, propext], 148), ([propext], 629), ([], 9134)]
theorems with an axiom outside [propext, Classical.choice, Quot.sound]: 0 []
```

### 1.4 Statement / shadowing

`#check` and `#print` with `pp.fullNames true`, `pp.explicit true`, `pp.fieldNotation false` (AxSweep.lean):

```
theorem N12Final.n12_main : And
  (@Eq Real (Erdos103.minDiam (@OfNat.ofNat Nat (nat_lit 12) …)) (Real.sqrt (… 5 + 2 * Real.sqrt 3 …)))
  (@Eq ENat (Erdos103.h (@OfNat.ofNat Nat (nat_lit 12) …)) (@OfNat.ofNat ENat (nat_lit 1) …)) :=
N12Cert.n12_conditional (N101213Sound.cover12_of_accepted N12Replay.n12_program_accepted)
```

`Erdos103.minDiam`, `Erdos103.h` are the constants of `Erdos103/Defs.lean:56,65`. `namespace Erdos103` occurs in no
file outside `Erdos103/`; no project declaration redefines `minDiam`/`h`/`Real.sqrt`. Independently confirmed by
the comparator run of §2.2 (my own challenge file, statement typed from scratch against `Erdos103.Defs`).

### 1.5 Size limits

243 `.lean` files. Max file length 8,953 lines (`N12Replay/P13.lean`) ≤ 10k. Lines > 120 characters
(counted in Unicode characters): 0 in every slice file and in every file of `N12Final`'s closure; 128 in
non-imported frozen `Erdos103/` files (A6).

### 1.6 Packet integrity

`PACKET_MANIFEST.txt` (286 paths): all present, and no unlisted file in the packet apart from my permitted
outputs. All 34 new files of `n12s_delta_excluding_shards.patch` are byte-identical to the packet files; the only
modified file in the patch is `lakefile.toml` (+3 `lean_lib`s: `N101213RootSound`, `N101213Sound`, `N12Final`).

## 2. Pass 2 — Independent kernel replay

### 2.1 Export + `leanchecker-paranoid`

```
$ /usr/bin/time -l lake env $TC/leanexport N12Final -- N12Final.n12_main > l3_scratch/n12final.ndjson
  316.33 real  246.21 user   max RSS 3,082,289,152 B          # load 33.46 → 36.71, rc 0
  246,267,063 bytes; 29,876 thm, 13,324 def, 793 inductive, 3 axioms (propext, Quot.sound, Classical.choice),
  4 quot, 2 opaque (core: String.Internal.append, Lean.opaqueId)
  N12Replay theorems in the export: seg 2,735 + ok 1,097 (= the 3,832 kernel-evaluated shard theorems),
  cov 1,097, chain 44, n12_program_accepted.
$ /usr/bin/time -l $TC/leanchecker-paranoid --from-export l3_scratch/n12final.ndjson    (l3_scratch/run_lcp.sh)
START 18:09 (epoch 1796980150)  load averages: 43.50 31.02 25.03
Lean default kernel accepts the solution
     3619.64 real      3048.18 user       138.66 sys
          1761902592  maximum resident set size              # 1.64 GiB
RC=0 END 19:09 (epoch 1796983770)  load averages: 21.01 30.18 34.27
```

The export is the full dependency closure of `N12Final.n12_main` (Mathlib + Lean core + all project
declarations it uses), so this replay covers **all** 3,832 kernel-evaluated shard theorems, not a sample.

Hedge run (started before the full run finished, in case it hit the 2 h background limit) — it is not needed for
the verdict but gives a cost split: export of `N101213Sound.cover12_of_accepted`, `N12Cert.n12_conditional` and 220
shard theorems drawn with `random.Random(20261211)` (161 `seg`, 59 `ok`; `l3_scratch/sample/sample_names.txt`;
`l3_scratch/tools/export_names.py` confirms exactly these 220 and no `cov`/`chain`/top theorem in the export):

```
$ leanexport N12Final -- <roots>  → l3_scratch/sample/sample.ndjson, 174,317,715 B, 21,509 thm (20.90 s, load 24.4)
$ leanchecker-paranoid --from-export l3_scratch/sample/sample.ndjson
Lean default kernel accepts the solution
      276.25 real       233.38 user         9.45 sys      max RSS 1,731,887,104 B
RC=0                                                       # load 26.12 → 36.32
```

So the non-program part of the full closure costs ≤ 233 CPU-s, and the 3,403,557-word program ≈ 2,815 CPU-s
≈ 0.83 ms/word (whole run: 0.90 ms/word CPU, 1.06 ms/word wall) at load 21–55 on 18 cores (A10).

### 2.2 Comparator with my own challenge (optional item)

`l3_scratch/chal/L3Challenge.lean` (written by me, not by the authors):

```lean
import Erdos103.Defs
open Erdos103
namespace N12Final
theorem n12_main : minDiam 12 = Real.sqrt (5 + 2 * Real.sqrt 3) ∧ h 12 = 1 := sorry
end N12Final
```

Config `l3_scratch/chal/comparator_l3.json`: `theorem_names ["N12Final.n12_main"]`, `definition_names []`,
`permitted_axioms [propext, Quot.sound, Classical.choice]`. `bwrap` is unavailable on macOS, so both sides were
supplied as exports (`--challenge-from-export`, `--solution-from-export`, `--inadvisably-no-sandbox`; nothing is
built by the comparator in that mode). Exports include the kernel-literal builtins as extra roots (A7).

```
negative control 1 (challenge export used as both challenge and solution):
  error: Illegal axiom detected: 'sorryAx'                                   RC=1   (load 34.2)
negative control 2 (l3_scratch/chal/neg/: same file with `h 12 = 2`, vs the real solution export):
  error: Challenge and solution theorem statement do not match: 'N12Final.n12_main'   RC=1   45 s, load 39.3 → 46.5
real run (l3_scratch/chal/comparator_full.log; solution re-exported with the builtins: 223.00 s real, 181.19 user,
  max RSS 3,069,444,096 B, load 31.7 → 34.9, 246,268,103 bytes):
$ /usr/bin/time -l lake comparator --config l3_scratch/chal/comparator_l3.json \
    --challenge-from-export l3_scratch/chal/challenge2.ndjson \
    --solution-from-export l3_scratch/chal/solution2.ndjson --inadvisably-no-sandbox
COMPARATOR START 18:58  load averages: 35.59 36.30 37.46
WARNING: Sandbox disabled, this run is not trustworthy.
Running Lean default kernel on solution
Lean default kernel accepts the solution
Your solution is okay!
     2203.98 real      1865.55 user        12.17 sys
          1546076160  maximum resident set size
COMPARATOR RC=0 END 19:35  load averages: 59.33 48.80 44.13
```

The statement and axiom checks come before the kernel replay (negative control 2 fails there, in 45 s). The real
run passes them and then replays the whole solution export with Lean's default kernel (`leanchecker`): my
independently typed statement over `Erdos103.Defs` and the authors' `N12Final.n12_main` are the same term, the
axioms are permitted, and the kernel accepts — a second full replay, independent of §2.1. (An earlier attempt of the
same run, `l3_scratch/chal/comparator_full_try3_killed.log`, was stopped by my 30-min background limit while in the
kernel phase; it was re-run unchanged. `--paranoid`, i.e. the five extra kernels, was not run: `leanchecker-paranoid`
is covered by §2.1 and the other three were not needed for the pass requirement.)

## 3. Pass 3 — Program provenance

```
$ python3 -B -I gen_n10_12_13/compile.py --n 12 --budget 1000 --tag _b1000 --jobs 8
  rc 0, 3.88 s wall (load 44.8 → 45.1): tree.words 3,403,557, tree.chunks 76,211, tree.max_chunk_words 1000,
  root_layer.nodes_total 170,507, canonical_leaves 75,114, max_depth 37
$ python3 -B -I gen_n10_12_13/emulate.py …     ACCEPT, scope full, roots_covered 75,114, 170,507 nodes,
  roots_sha256 fdf174413fd5e34e847f9f699faabe8c499096a142bde4bb16aabdd890126bb5          (3.49 s, load 49.7)
$ python3 -B -I gen_n10_12_13/diffgate.py …    PASS; G1_emulator_accept, G2_counts, G3_depth,
  G4_root_boxes_bit_identical, G5_struct_digests, G6_box_digests_all_nodes, G7_coverage all true; 0 mismatches
  (reference: total_cliques 299,728, v4_canonical 75,114, interval 85,651, cone 456, dual 3,712, local 5,
  split 14,710, depth 37, leaves 89,824)                                                    (5.68 s, load 52.0)
$ python3 -B -I gen_n10_12_13/emit_lean.py shards … --out l3_scratch/regen
  60 files, 57,921,932 bytes
$ diff -r l3_scratch/regen N12Replay
  Only in N12Replay: Bench, README_M1.md, comparator_n12_m1.json         # nothing else differs
$ cmp l3_scratch/N12Replay.lean N12Replay.lean      → identical (root module); Top.lean, shards.json identical
$ python3 -B -I gen_n10_12_13/emit_lean.py env … --out l3_scratch/regen_env/Env12.lean
$ cmp l3_scratch/regen_env/Env12.lean N101213VM/Env12.lean            → identical
```

- Regenerated `compile_stats` / `diffgate` JSON equal the committed ones except timing; `emulate.json` see A3.
- Determinism: a second `compile.py` run rewrote all 195 files of `gen_n10_12_13/build/n12_b1000/`
  byte-identically (`l3_scratch/build_b1000_{before,after}.sha256`), and its stdout equals the first run's
  except timing keys.
- **What `compile.py` reads** — by code reading (`compile.py:42-59, 744`) and at run time under a Python audit
  hook (`l3_scratch/tools/audit_open.py`, inherited by the 8 forked workers; log `l3_scratch/compile_audit.tsv`,
  512 events). Apart from the Python stdlib, the only files opened are:
  `gen_n10_12_13/compile.py` (r), `gen_n10_12_13/sweeps.py` (r),
  `gpu_certified/phase1/verify_exact_cert.py` (r, loaded via `importlib` as `refv_readonly` for
  `strict_json_loads` / `verify_header_and_frames`), `proofs/n12_exact/n12_certificate.json.gz` (r), plus
  attempted reads of absent `__pycache__/*.pyc`; writes go only to `gen_n10_12_13/build/n12_b1000/*`
  (64 `chunks_*.bin`, 64 `sidecar_*.txt`, `env.json`, `root.bin`) and `gen_n10_12_13/results/n12_b1000_compile_stats.json`.
  No subprocess, no socket, no other path. The reference verifier is never opened for writing.
- Seal: `research/` seal sha256 / byte counts match the certificate, the receipt and `verify_exact_cert.py`.

## 4. Pass 4 — VM fidelity (`N101213VM` vs `gen_n10_12_13/ISA.md` §3–§6)

Read word by word against the ISA; each op is one definition (`N101213VM/VM.lean`):

| ISA | Lean | Checked |
|---|---|---|
| §3 word `< 2^60`, op = bits [0,3), word 0 = NOP | `vmStep` (VM.lean:683), `runWord180…2880` (705-731) | NOP skipped (`Nat.beq w 0`), `done` + non-NOP → `fail`, `fail` absorbing, 48 words / literal, first word lowest; A1 for the unmasked last word |
| §4.1 state, init, `close()` | `VM` (4 ctors), `verifyFrom` (777), `closeLeaf` (41) | `cur = snap = unpack(root)`, `stack = []`, `F = 0`; close pops or deactivates, resets `F` |
| §4.2 NARROW kinds 0–7 | `nk0`…`nk7` (48-197), `execNarrow` (199) | field decode, `k < 2^32`, `ser ≤ 3 ⇒ r = 0`, HI/LO bounds with `U2`/`L`, witness check against `snap`, anchors 0/1 allowed as in the ISA |
| §4.3 EMPTY | `emptyOk`, `execEmpty` (285-304) | fields `sub i(4) j(4)`, no high bits, `i, j < n`, `i ≠ j`; `sub = 0`: `U2 < gap²`, else `reach² < L`; then `close()` |
| §4.4 SPLIT | `execSplit` (309) | `cut < 2^32`, `2 ≤ idx < n`, `a < cut < b`, push order |
| §4.5 CTRL/DELEGATE | `execDelegate` (337) | whole payload `r = 0` (`sub = 0`, no high bits); `deps = key :: rest` else reject; `stateEq cur (env.rootState key)` (A2); then `deps := rest`, `close()`; `fopen = false` holds structurally (only the `run` state dispatches here) |
| §4.6 FTERM / FFIN | `addSigned`…`execFFin` (351-470) | `0 < w < 2^32`, `i < j < n`, sign conventions, accumulator, final strict inequality `rp + mn < mp + rn` |
| §4.7 CONE | `coneCheckPoint`…`execCone` (501-571) | offsets `2^21`, `hyf < 2^22`, anchor tests for every point |
| §4.8 LOCAL | `piList`…`localOk` (576-640) | `piRest = 0`, `allLt`, `allDistinct`, `nth = none ⇒ reject`, frame tables with shift |
| §4.9 / §5 acceptance, covering | `vmAccepted` (700), `BoxCovered` (790-797) | accept iff `done []`; inductive covering with covered deps |
| §6 root layer (`root_sweep = 0`) | `N101213VM/Root.lean` (`segOK` 240, `ProgramAccepted` 261) | prefix DFS, count rule (base-32 digit of `x'·rowRev`), symmetry rule `code(P) + 2^(m−v) ≤ code(M_t)`, `resume`, segments |
| env scalars | `Env.wfScalars` (Env.lean) | `U2 = U·U`, `S = 2U`, `SU = S + U`, `k + 2 = n`, `n ≤ 16`, `m ≤ 31` |

No deviation that affects soundness; deviations listed as A1, A2. The 36-case differential test of §6.1 shows the
Lean VM and `emulate.py` agree on accept/reject for mutated chunks (including field-width and dependency attacks).

## 5. Pass 5 — Soundness chain

(c) Top-down, every arrow is a kernel-checked term (axiom-clean, §1.3):

```
N12Final.n12_main                                         N12Final.lean:36-37
  = N12Cert.n12_conditional (cover12_of_accepted n12_program_accepted)
N12Cert.n12_conditional : Cover12 → minDiam 12 = √(5+2√3) ∧ h 12 = 1    N12Cert/Main.lean:41  (audited core)
N101213Sound.cover12_of_accepted : ProgramAccepted env12 → Cover12      N101213Sound/Inst12.lean:35
  = cover12_of_programAccepted leafChunk_closed12
N101213RootSound.cover12_of_programAccepted (hchunk) (hacc)             N101213RootSound/Inst12.lean:61
  = N12Cert.cover12_of_visit (…)          hypothesis matched literally, N12Cert/RootCover.lean:81 (audited core)
  uses programAccepted_leaves12 (Inst12.lean:48) ← programAccepted_leaves + rootTablesOK12 (all 19 clauses by
  `decide +kernel`, Inst12.lean:24-43)
N101213Sound.leafChunk_closed12 (Inst12.lean:25)
  = rootBox_closed chunkTables12 rootTablesOK12 …         Decode.lean:91 (decode lemma stateBox_leafState :55)
     ← boxClosed_of_verifyFrom / boxClosed_of_boxCovered  Chunk.lean:495-511 ← good_vmStep (Chunk.lean:325)
     ← chunkTables12 : ChunkTablesOK env12 U12 z12 S12    Tables12.lean:44 (decide +kernel + cutoff12 + frameSem12)
N12Replay.n12_program_accepted : ProgramAccepted env12    N12Replay/Top.lean:64 (kernel evaluation, 3,832 shards)
```

(a) `N101213Sound`: the invariant `Good` is read backwards from acceptance (`VM.fail → False`), `good_vmStep`
has no hypothesis on the word (so A1 cannot break it), one lemma per op (Narrow/Farkas/Cone/Local/…), and
`ChunkTablesOK` ties the integer tables to the real geometry: `z_pos`, `cutoff : (L:ℝ) ≤ U²/z`, and
`tables : ∃ Fs, chunkTablesCheck … ∧ FrameSem …` where `entryCheck` is the outward-containment test of ISA §2
(attacks a3_* in §6.3 confirm outward moves are rejected, inward accepted).

(b) `N101213RootSound`: `RootTablesOK` (19 clauses: pool, compatibility digits `row`/`rowRev`, V4 maps `g1…g3`,
cell boxes vs `cellBox` with shift, anchors, scalars) is discharged clause by clause by `decide +kernel`;
`programAccepted_leaves` turns `RootCovered env 0` into "every `Visit` state with `|P| = 10` has an accepted chunk on
`leafState env12 P` with covered deps", which is exactly the hypothesis shape of the audited `cover12_of_visit`.

Non-vacuity: `exists_rootCells12` (`N12Cert/RootCover.lean`) gives a `RootCells grid12 10` list, and
`exists_accepted_leaf12` (`N101213RootSound/Inst12.lean:78`) derives from `ProgramAccepted env12` an actual accepted
leaf chunk; the search is not empty. In any case `n12_main` is unconditional, its statement is over the canonical
definitions only (§1.4, §2.2), and its proof is kernel-checked with standard axioms, so no vacuous intermediate
predicate could make the final claim false.

## 6. Pass 6 — Adversarial

All attack files live in `l3_scratch/adv/` (outside the default build), compiled with
`LEAN_NUM_THREADS=6 lake env lean <file>`; every claim is a `theorem … := by decide +kernel` (or a `¬` proof by
contradiction from a table clause), so a wrong expectation is a compile error.

### 6.1 Chunk mutations — `AdvChunks.lean` (36 cases, 5.35 s, 0 errors)

Generated by `l3_scratch/tools/adv.py` from three real chunks (P0 chunk 0, 823 words, no deps; P1 chunk 76,
1 dep; P2 chunk 154, 3 deps). Expected verdicts come from the packet's `emulate.py`, not from Lean.
Mutations: NARROW `k−1`, NARROW kind bit 0, NARROW `e` flag, 4 random bit flips per chunk, last word with
payload bit 59 set (field-width attack), dependency key `+1`, deps dropped, extra dep, root key `+1`
(`x0` of point 2 moved by one grid unit).
Result: 3 controls true, 30 mutants rejected (`= false`), 3 mutants accepted (`= true`) — and in **all 36** the Lean
verdict equals the emulator's. The 3 accepted mutants are harmless: two are `root key + 1` on chunks whose
certificate is also valid for the neighbouring box (a theorem about a *different* box, which no segment links to
the original leaf), one is a random flip (P2 w731 b21) that turns a step into another valid step.
Negative control `AdvChunksNeg.lean` (2 expectations flipped) → exactly 2 kernel errors.

### 6.2 Root-layer segment mutations — `AdvSeg.lean` (segment 106, 6 leaves, roots 20634…20639)

`segOK env12 p q seg`: control true; leaves swapped → false; `q` replaced by the next segment's `q` → false;
resume start `p` shifted to the next leaf → false; last leaf's chunk replaced by the first leaf's → false; a leaf's
deps emptied → false. Negative control `AdvSegNeg.lean` → exactly 2 errors.

### 6.3 Table / environment mutations — `AdvEnv.lean` (14.4 s, 0 errors)

- `chunkTablesCheck … = false` for: frame 2 T[1][0] entry 5 `x_lo − 1`; frame 5 T[1][1] entry 9 `y_hi + 1`;
  frame 3 T[0][1] entry 7 `x_hi + 1`; frame 0 entries 3/4 swapped; one frame dropped. Inward move
  (`x_lo + 1`) → true (sound: containment is one-sided); control `env12` → true.
- `¬ RootTablesOK … grid12 10` for: cell 3 `row` digit 20 cleared (`a4_row_genuine` proves it was a genuine
  compatibility, i.e. the attack would prune a real branch); cell 20 `rowRev` digit 3 flipped; cell 0 `g3` doubled;
  cell 11 box moved one grid unit in `y`.
- Scalars: `geo.n = 13` → `¬ ChunkTablesOK` for every `z`, `S`; `k = 11` → `wfScalars = false`; `U + 1` →
  `¬ ChunkTablesOK` and `¬ RootTablesOK`.

### 6.4 The authors' tamper copies

- `N101213RootSound/Tamper/Env12Row.lean`, `Env12RowRev.lean`, `Env12G1.lean`: diffed against `N101213VM/Env12.lean`
  entry by entry — each differs in exactly one field of pool cell 14 (`row` −32^3; `rowRev` −32^24;
  `g1` 2097152 → 4194304) and nothing else; each compiles (`lake env lean`, ≈3 s each) proving the stated rejection.
- `N101213Sound/Tamper12.lean`: single-field structure updates of `env12`; `lake build N101213Sound.Tamper12`
  succeeds (479 s, A9).

## 7. Commands, artefacts, restore check

- Build log `l3_scratch/build_full.log`; axioms `l3_scratch/axsweep.out`, `l3_scratch/axsweep2.out`;
  export `l3_scratch/n12final.ndjson` (+ `leanexport.err`); replay `l3_scratch/lcp_full.log`;
  sample replay `l3_scratch/sample/*`; comparator `l3_scratch/chal/*` (negative control in `l3_scratch/chal/neg/`);
  provenance `l3_scratch/{compile,emulate,diffgate}.log`, `l3_scratch/regen/`, `l3_scratch/regen_env/`,
  `l3_scratch/compile_audit.tsv`, `l3_scratch/build_b1000_{before,after}.sha256`; attacks `l3_scratch/adv/`;
  scripts `l3_scratch/tools/`.
- End-of-audit check: `PACKET_MANIFEST.txt` complete, the only file outside the manifest (excluding
  `.lake`, `l3_scratch`, `gen_n10_12_13/build`) is this report.
- `compile.py`/`emulate.py`/`diffgate.py` overwrite `gen_n10_12_13/results/n12_b1000_*.json`; I backed the
  directory up first (`l3_scratch/results_orig/`, `l3_scratch/results_orig.sha256`) and restored it after each run;
  `shasum -a 256 -c l3_scratch/results_orig.sha256` → all OK. No `__pycache__` was created (all Python runs `-B -I`).
- Python never exceeded 8 processes; every Lean command used `LEAN_NUM_THREADS=6`; Mathlib was never rebuilt.
