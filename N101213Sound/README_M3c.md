# M3c-A: chunk soundness of the replay VM and the n = 12 assembly

Status: `[L-PROBE]` (worker output, not yet independently audited).
Branch `rathmango/m3c-chunk`, based on `research/n10-12-13-lean4` at `88bf08a`.

What is here:

1. Library `N101213Sound`: every word of the replay VM (`N101213VM`, ISA sections 3–6) is
   sound against the `BoxClosed` rules of `N101213Core`. Main theorem, generic in `env`:
   an accepted chunk with covered dependencies closes its start box.
2. `ChunkTablesOK env U z S`: the table facts the proof needs, with instances for `env12`
   and `env10`.
3. Decode lemma: the leaf state of the root layer (`N101213RootSound.leafState`) is the
   `rootBox` of the core.
4. Library `N12Final`: `n12_main`, the unconditional theorem for n = 12.
5. Tamper copies of `env12` (outside the default build).

No well-formedness hypothesis on the start state is needed: the main theorem holds for every
`State`. The only hypotheses are `ChunkTablesOK` and acceptance.

## 1. File map

| File | Lines | Content |
|------|------:|---------|
| `N101213Sound/Basic.lean` | 288 | VM primitives as mathematics; `stateBox`, `cfg`, `InSt`, `VAdm` |
| `N101213Sound/Narrow.lean` | 438 | `NARROW`: `NarrowStep`, `nk0_step` … `nk7_step`, `execNarrow_step` |
| `N101213Sound/Leaves.lean` | 142 | `EMPTY`, `SPLIT`, `DELEGATE` word lemmas |
| `N101213Sound/Farkas.lean` | 415 | `FTERM`, `FFIN`: accumulator semantics, `farkasOk_false` |
| `N101213Sound/Tables.lean` | 237 | `Scalars`, `chunkTablesCheck`, `FrameSem`, `ChunkTablesOK` |
| `N101213Sound/Cone.lean` | 307 | `CONE`: `coneOk_spec`, `coneOk_sound` |
| `N101213Sound/Local.lean` | 275 | `LOCAL`: `localOk_spec`, `localOk_sound` |
| `N101213Sound/Chunk.lean` | 518 | the invariant `Good`, one lemma per op, the main theorem |
| `N101213Sound/Tables12.lean` | 58 | `chunkTables12 : ChunkTablesOK env12 U12 z12 S12` |
| `N101213Sound/Tables10.lean` | 54 | `chunkTables10 : ChunkTablesOK env10 U10 z10 S10` |
| `N101213Sound/Decode.lean` | 100 | `stateBox_leafState`, `rootBox_closed` |
| `N101213Sound/Inst12.lean` | 38 | `leafChunk_closed12`, `cover12_of_accepted` |
| `N101213Sound/Inst10.lean` | 38 | `leafChunk_closed10`, `cover10_of_accepted` |
| `N101213Sound/Tamper12.lean` | 100 | tamper copies of `env12` (not imported by the root) |
| `N101213Sound.lean` | 15 | root module (all files except `Tamper12`) |
| `N12Final.lean` | 39 | `n12_main` |

The narrowing lemmas of `Narrow.lean` (from the first `nk0_step` on) were written with a
generator script and then committed as ordinary source; the file is self-contained.

Changes to files that existed before: `lakefile.toml` only (two `[[lean_lib]]` blocks appended
at the end: `N101213Sound`, `N12Final`). Nothing in `N101213VM/`, `N12Replay/`,
`N101213Core/`, `N12Cert/`, `N10Cert/`, `N101213RootSound/` or any frozen path was edited.

## 2. Exact statements

All names are in namespace `N101213Sound` unless prefixed.

### 2.1 Boxes

```lean
def toIntBox (S : ℕ) (b : Box2) : IntBox :=
  ⟨(b.x0 : ℤ) - S, (b.x1 : ℤ) - S, (b.y0 : ℤ) - S, (b.y1 : ℤ) - S⟩

noncomputable def stateBox (env : Env) (st : State) : Fin (env.k + 2) → IntBox :=
  fun i => toIntBox env.S (getFast st i.val)
```

`stateBox env st` typechecks against `BoxClosed (k := env.k)`; for `env12` the type
`Fin (env12.k + 2)` is `Fin 12` by unfolding. The shift is `env.S` (`= 2U` under the scalar
check). A real configuration `X` is moved to the VM's coordinates by
`cfg env X m = (X m).1 + S, (X m).2 + S`, and
`inBoxes_stateBox : InBoxes (stateBox env st) X ↔ InSt (env.k + 2) st (cfg env X)`.

### 2.2 Tables

```lean
structure ChunkTablesOK (env : Env) (U : ℤ) (z : ℝ) (S : Fin (env.k + 2) → ℝ × ℝ) : Prop where
  z_pos : 0 < z
  cutoff : ((env.geo.L : ℕ) : ℝ) ≤ (U : ℝ) ^ 2 / z
  tables : ∃ Fs : List (Frame31 (env.k + 2)),
    chunkTablesCheck env U Fs = true ∧ ∀ F ∈ Fs, FrameSem z S F

def chunkTablesCheck (env : Env) (U : ℤ) (Fs : List (Frame31 (env.k + 2))) : Bool :=
  env.wfScalars && decide ((env.U : ℤ) = U) && decide (0 < U) &&
    framesCheck U env.S env.frames Fs
```

| Fact | Where it is checked | Used by |
|------|---------------------|---------|
| `n = k + 2`, `n ≤ 16` | `env.wfScalars` | every op (slot indices, 16-slot tree) |
| `U2 = U · U`, `env.U = U` | `env.wfScalars`, `decide` | `NARROW`, `EMPTY`, `FTERM`, `CONE` (upper bound) |
| `S = 2U`, `SU = S + U` | `env.wfScalars` | `CONE` (anchor coordinates `(S, S)`, `(SU, S)`) |
| `L ≤ U² / z` (reals) | field `cutoff` | `NARROW`, `EMPTY`, `FTERM` (lower pair bound) |
| `0 < U`, `0 < z` | `decide`, field `z_pos` | `LOCAL` |
| local tables vs frames | `framesCheck` (`entryCheck`) | `LOCAL` |
| frame real facts | `FrameSem z S F` | `LOCAL` (`boxClosed_local`) |

`entryCheck F U S sx sy t m` is, for a table entry `t = ⟨x_lo, x_hi, y_lo, y_hi⟩` and a frame
vertex `m`, with `q̃ = reflQ sx sy (F.Q m)`:

```
(x_hi - S) / U - q̃.x.lo ≤ R   and   q̃.x.hi - (x_lo - S) / U ≤ R     (same on y)
```

in exact rational arithmetic. `frameCheck` requires the two anchors of `F` to be distinct and
each of the four tables `T[sx][sy]` to have exactly one entry per moving vertex, in increasing
vertex order (`movers F`). `framesCheck` requires as many frame certificates as local frames.

The cone test uses no table: its constants are the scalars `U2`, `S`, `SU` above and the
global offset `N101213VM.CONE_OFF`, whose value does not matter for soundness (the direction
`h` of `ConeImprovable` is existentially quantified; any offset gives some direction).
The Farkas words carry all their coefficients in the word itself; they index no table.

`FrameSem z S F` (the real-number content of one frame):

```lean
def FrameSem {k : ℕ} (z : ℝ) (S : Fin (k + 2) → ℝ × ℝ) (F : Frame31 (k + 2)) : Prop :=
  F.check = true ∧ ∃ qs : Fin (k + 2) → ℝ × ℝ, (∀ m, InQBox (F.Q m) (qs m)) ∧
    qs F.a = (0, 0) ∧ qs F.b = (1, 0) ∧
    (∀ e ∈ F.edges, e.diam = false → distSq (qs e.i) (qs e.j) = 1 / z) ∧
    (∀ e ∈ F.edges, e.diam = true → distSq (qs e.i) (qs e.j) = 1) ∧
    ∀ v w, distSq (qs v) (qs w) = distSq (S v) (S w) / z
```

These are exactly the hypotheses of `N101213Core.boxClosed_local`.

Instances:

```lean
theorem chunkTables12 : ChunkTablesOK env12 U12 z12 S12
theorem chunkTables10 : ChunkTablesOK env10 U10 z10 S10
```

`chunkTablesCheck env12 U12 Fs12 = true` with `Fs12 = [F12 0, …, F12 5]` and
`((env12.geo.L : ℕ) : ℤ) = L12` are kernel evaluations (`decide +kernel`); the cutoff is
`N12Cert.cutoff12`; `FrameSem z12 S12 (F12 f)` is the tuple of the existing theorems
`F12_check`, `qs12_inQBox`, `qs12_anchor0`, `qs12_anchor1`, `qs12_unit`, `qs12_diam`,
`qs12_frame`. The same for n = 10 with five frames.

### 2.3 Main theorem and corollary

```lean
theorem boxClosed_of_verifyFrom (T : ChunkTablesOK env U z S) {st : State} {deps : List Key}
    {code : Code} (h : verifyFrom env st deps code = true)
    (hd : BoxListCovered (BoxCovered env) deps) : BoxClosed U z S (stateBox env st)

theorem boxClosed_of_boxCovered (T : ChunkTablesOK env U z S) {key : Key}
    (hc : BoxCovered env key) : BoxClosed U z S (stateBox env (env.rootState key))
```

`boxClosed_of_boxCovered` is by the recursor of the nested inductive `BoxCovered` (two motives:
a covered key has a closed root box; a covered list is `KeysClosed`), and
`boxClosed_of_verifyFrom` follows from it and `boxClosed_of_verifyFrom_keys` (the same
statement with `KeysClosed` in place of covered dependencies).

### 2.4 Decode and composition

```lean
theorem stateBox_leafState {env : Env} {g : Grid} (hT : RootTablesOK env g env.k)
    {P : Finset ℕ} (hP : ∀ v ∈ P, v < (pool g).length) (hcard : P.card = env.k)
    {C : List ℕ} (hC : C.Pairwise (· < ·)) (hCP : C.toFinset = P.image (poolCell g)) :
    stateBox env (leafState env P) = rootBox g C

theorem rootBox_closed {env : Env} {U : ℤ} {z : ℝ} {S : Fin (env.k + 2) → ℝ × ℝ} {g : Grid}
    (T : ChunkTablesOK env U z S) (hT : RootTablesOK env g env.k) {P : Finset ℕ}
    (hP : ∀ v ∈ P, v < (pool g).length) (hcard : P.card = env.k) {deps : List Key}
    {code : Code} (h : verifyFrom env (leafState env P) deps code = true)
    (hd : BoxListCovered (BoxCovered env) deps) {C : List ℕ} (hC : C.Pairwise (· < ·))
    (hCP : C.toFinset = P.image (poolCell g)) : BoxClosed U z S (rootBox g C)
```

`stateBox_leafState` uses only M3c-B's table facts `RootTablesOK.anchor0_eq`, `anchor1_eq`,
`box_eq`, `k_le` and the slot lemmas `getFast_leafState`, `leafSlot_free`; the pool-box table
is not re-proved. `cells_eq_map_sort` identifies `C` with the cells of the increasing list of
`P` (`poolCell_lt_poolCell`). `rootBox_closed` is generic in `env`; its two instances are the
hypotheses `hchunk` of M3c-B's composition lemmas, matched literally:

```lean
theorem leafChunk_closed12 : ∀ P : Finset ℕ, P ⊆ Finset.range 28 → P.card = 10 →
    ∀ deps code, verifyFrom env12 (leafState env12 P) deps code = true →
    BoxListCovered (BoxCovered env12) deps →
    ∀ C : List ℕ, C.Pairwise (· < ·) → C.toFinset = P.image (poolCell grid12) →
      BoxClosed (k := 10) U12 z12 S12 (rootBox grid12 C)

theorem cover12_of_accepted (hacc : ProgramAccepted env12) : Cover12
theorem cover10_of_accepted (hacc : ProgramAccepted env10) : Cover10
```

(`leafChunk_closed10` is the same with `env10`, `grid10`, `8`, `U10 z10 S10`.) For n = 10 the
only missing input is an accepted replay program `ProgramAccepted env10`.

### 2.5 Assembly

```lean
theorem N12Final.n12_main : minDiam 12 = Real.sqrt (5 + 2 * Real.sqrt 3) ∧ h 12 = 1 :=
  n12_conditional (N101213Sound.cover12_of_accepted N12Replay.n12_program_accepted)
```

`cover12_of_accepted` is `N101213RootSound.cover12_of_programAccepted leafChunk_closed12`,
which itself goes through `N12Cert.cover12_of_visit` (the root cover of the core, the same
contract as `N12Cert.n12_of_visit`).

## 3. The VM invariant

The invariant is read backwards, from acceptance to the start (`Chunk.lean`, `Good`):

```lean
def Good (env : Env) (U : ℤ) (z : ℝ) (S : Fin (env.k + 2) → ℝ × ℝ) : VM → Prop
  | VM.fail => False
  | VM.done _ => True
  | VM.run cur sn stack deps =>
    KeysClosed env U z S deps → PairClosed env U z S cur sn ∧ StackClosed env U z S stack
  | VM.far cur stack deps acc =>
    KeysClosed env U z S deps → AccValid env U z cur acc →
      BoxClosed U z S (stateBox env cur) ∧ StackClosed env U z S stack
```

* `KeysClosed deps`: every key still on the dependency list has a closed root box
  (`BoxListCovered (fun key => BoxClosed U z S (stateBox env (env.rootState key))) deps`).
* `PairClosed cur sn`: every admissible configuration (`U² / z ≤ s`, `Admissible U s X`) lying
  in the box of `cur` **and** in the box of the snapshot `sn` is `ConeImprovable` or
  `FrameIdentified`. With `cur = sn` this is `BoxClosed` of `cur`. The snapshot needs no
  separate invariant: `NARROW` reads bounds from `sn`, and the configurations it has to keep
  are exactly those in both boxes.
* `StackClosed stack`: every pending box on the stack is `BoxClosed`.
* `AccValid cur acc` (a Farkas sum is open): the coefficients of the slots `≥ k + 2` are zero
  and every admissible configuration in the box of `cur` satisfies the accumulated inequality
  `Σ_m (x⁺_m - x⁻_m) · Y_m.x + (y⁺_m - y⁻_m) · Y_m.y + rn ≤ rp` (`AccLe`, `Y = cfg env X`).

Step lemma: `good_vmStep : Good (vmStep env env.geo vm w) → Good vm`. Then
`good_runWord180` … `good_runWord2880` (packed words), `good_vmSeq`, `good_runCode`
(induction on the `Code` tree). An accepted run ends in `VM.done []` (`good_of_accepted`), so
the start state `VM.run st st [] deps` is `Good`, which gives `PairClosed st st`.

The dependency list is consumed by `DELEGATE` only; `Good (VM.done deps)` holds for any
`deps`, so whether all dependencies were used plays no role in soundness (acceptance requires
it anyway).

## 4. Per-op proof map

Each op has a *word lemma* (pure VM semantics: what the outcome of the word can be) and an
*invariant lemma* (the outcome being `Good` makes the state before the word `Good`).

| Op | Word lemma | Invariant lemma | Core rule |
|----|------------|-----------------|-----------|
| `NOP` (`w = 0`) | — | `good_vmStep` | state unchanged |
| `NARROW` (0) | `execNarrow_step` | `good_narrow`, `good_narrowStep` | outward contraction |
| `SPLIT` (1) | `execSplit_word` | `good_split` | both halves closed |
| `DELEGATE` (2) | `execDelegate_word` | `good_delegate` | box = root box of a closed key |
| `EMPTY` (3) | `execEmpty_word` | `good_empty` | no admissible configuration |
| `FTERM` (4) | `execFTerm_word` | `good_fterm_cold`, `good_fterm_far` | secant / tangent term |
| `FFIN` (5) | `execFFin_word` | `good_ffin` | Farkas sum infeasible on the box |
| `CONE` (6) | `execCone_word` | `good_cone` | `ConeImprovable` |
| `LOCAL` (7) | `execLocal_word` | `good_local` | `boxClosed_local` (Lemma 3.1(b)) |

Details:

* **`NARROW`.** `NarrowStep n U2 L cur sn stack deps i v`: `v` is `VM.fail`, or there is a box
  `b'` containing point `i` of every `Y` with `VAdm n U2 L Y` in both `cur` and `sn`, and
  `v = VM.run (setFast cur i b') sn stack deps`, or `b'` is empty and `v = closeLeaf stack deps`.
  Eight kinds (`nk0_step` … `nk7_step`: x/y, upper/lower pair bound, lower/upper end), from
  `hi_abs` (`U2 ≤ k² + m²` and a gap `m` on the other axis give `|x - y| ≤ k`) and `lo_abs`
  (`k² + m² ≤ L` and a reach `m` give `k ≤ |x - y|`). Truncated subtraction only weakens.
  With the `s` bit the snapshot is `cur` itself; the new snapshot is then a box containing
  every configuration of `cur ∩ snap`, which is all `good_narrowStep` needs.
* **`SPLIT`.** `v = VM.run L L (R :: stack) deps` with `L`, `R` the two halves of point `idx`;
  every point of the old box is in one of the halves (`execSplit_word`).
* **`DELEGATE`.** `deps = key :: rest`, `cur = env.rootState key` (the VM's `stateEq` test is
  structural equality of the 16 slots, `stateEq_eq`), `v = closeLeaf stack rest`. The inclusion
  "the covered box contains the current box" is equality here.
* **`EMPTY`.** `emptyOk_false`: for `i ≠ j`, `U2 < gap²` or `reach² < L` contradicts the pair
  bounds.
* **`FTERM` / `FFIN`.** Every term adds a consequence of a pair bound to the accumulator:
  `farkasLower_spec` (lower bound `L ≤ ‖Y_i - Y_j‖²`, secant form on the box,
  `N101213Core.farkas_secant`; needs `i ≠ j`), `farkasUpper_spec` (upper bound
  `‖Y_i - Y_j‖² ≤ U2`, tangent form, `N101213Core.farkas_tangent`). `farkasOk_false`: if the
  minimum of the linear form over the box
  plus `rn` exceeds `rp`, no configuration of the box satisfies the inequality; coefficients
  of unused slots are zero (`CoefZero`), so the 16-slot sum is the sum over the points.
* **`CONE`.** `coneOk_spec` unfolds the 16-way check; `coneOk_sound` gives `ConeImprovable`
  with apex `a < 2` and direction `h = (hxf - CONE_OFF, hyf - CONE_OFF)`: active unit-distance
  neighbours (`‖X_a - X_j‖² ≤ reach²` of the witness pair `wi < wj`; `reach² ≥ s`) get a
  positive product, diameter neighbours (`U2 ≤ ‖·‖²`) a negative one. The anchor coordinates
  are exact (`Admissible.anchor0/1`, `S = 2U`, `SU = S + U`).
* **`LOCAL`.** `localOk_spec`: a frame `fr = env.frames[f]`, a list `pl` of `env.k` distinct
  numbers `< env.k` (`piList`), and for each `s` a table entry `T[sx][sy][pl[s]]` containing
  the box of point `2 + s`. `localOk_sound` builds the vertex assignment `τ` (anchors to the
  frame anchors, swapped when `sx = 1`; point `2 + s` to moving vertex number `pl[s]`),
  proves it injective, derives `N101213Core.localCheck F U (stateBox env cur) sx sy τ = true`
  from `entryCheck` by monotonicity, and applies `boxClosed_local`.

## 5. Tamper (outside the default build)

`N101213Sound/Tamper12.lean`, built with `lake build N101213Sound.Tamper12`. Each copy is
`env12` with one entry changed (structure update, so nothing else can differ).

| Copy | Change | Kernel-checked result |
|------|--------|-----------------------|
| `env12_tFlo` | frame 0, `T[0][0]`, entry 0: `x_lo - 1` | `chunkTablesCheck … Fs12 = false` |
| `env12_tFhi` | frame 0, `T[0][0]`, entry 0: `y_hi + 1` | `chunkTablesCheck … Fs12 = false` |
| `env12_tSU` | `SU + 1` | check `= false`; `¬ ChunkTablesOK env12_tSU U12 z S` for all `z S` |
| `env12_tU2` | `U2 + 1` | check `= false`; `¬ ChunkTablesOK env12_tU2 U12 z S` for all `z S` |
| `env12_tS` | `S + 1` | check `= false`; `¬ ChunkTablesOK env12_tS U12 z S` for all `z S` |
| `env12_tL` | `L + 1` | `((env12_tL.geo.L : ℕ) : ℤ) ≠ L12` |

The first two show the local tables are tight: one grid unit outward on one bound of one
enclosure already fails. `env12_tFlo_entry`, `env12_tFhi_entry` display the changed values
(`82099492`, genuine `82099493`; `54631516`, genuine `54631515`).

## 6. Gates

All commands were run in the worktree with `LEAN_NUM_THREADS=6` on a shared 18-core host
(Lean 4.36.0, Mathlib v4.36.0). Load averages are the `uptime` values next to each run.

| Gate | Result |
|------|--------|
| `lake build N101213Sound N12Final` (clean, see below) | success, 5491 jobs, 0 warnings, 0 errors |
| `lake build N101213Sound.Tamper12` | success, 0 warnings |
| forbidden-token scan of the 16 new Lean files | 0 hits |
| docstring lines starting with a declaration keyword | 0 |
| lines over 120 characters (Lean files and this README) | 0 |
| `module` header in every new Lean file | yes |
| largest new file | `Chunk.lean`, 518 lines (3,062 lines in total) |
| environment-wide axiom sweep | `[Quot.sound, Classical.choice, propext]` only |
| diff against `research/n10-12-13-lean4` (`88bf08a`) | 17 new files, `lakefile.toml` (+6 lines) |

Timings (`/usr/bin/time -l`):

| Run | Wall | User | Peak RSS | Load average (1 min) |
|-----|-----:|-----:|---------:|----------------------|
| first `lake build N12Final` (see note) | 339.85 s | 1291.67 s | 1,396,408,320 B | 12.9 → 14.7 (peak 33.0) |
| clean `lake build N101213Sound N12Final` | 14.86 s | 16.42 s | 1,343,340,544 B | 13.9 → 12.8 |

Note on the first run: it started from a tree in which `N101213Sound` was built and
`N12Replay`, the root module of `N101213RootSound` and `N12Final` were not; it is dominated by
the cold build of `N12Replay` (60 modules). The clean run is the gate run: the build
products of `N101213Sound` and `N12Final` were deleted (`.lake/build/lib/lean` and
`.lake/build/ir`), all other libraries were up to date, so it measures the 15 modules of
`N101213Sound` and `N12Final` only. Peak RSS is the maximum over the build's processes as
reported by `time -l`.

Forbidden tokens scanned (whole words): `sorry`, `native_decide`, `ofReduceBool`, `axiom`,
`opaque`, `unsafe`, `partial`, `implemented_by`, `set_option`, `admit`, `reduceBool`,
`extern`, `csimp`, `unsafeCast`.

Axiom sweep: a script importing `N12Final` and `N101213Sound.Tamper12` takes every constant
declared in a module of `N101213Sound`, `N12Final`, `N101213RootSound`, `N101213VM`,
`N12Replay`, `N101213Core`, `N12Cert`, `N10Cert` (17,905 constants; 418 of them in
`N101213Sound` and `N12Final`, 314 theorems), follows all used constants (49,451 reached) and
collects every axiom declaration met:

```
axioms reached: [Quot.sound, Classical.choice, propext]
```

Per-declaration `Lean.collectAxioms` over the 418 constants of `N101213Sound` and `N12Final`:
201 with `[propext, Classical.choice, Quot.sound]`, 21 with `[propext, Quot.sound]`, 77 with
`[propext]`, 119 with none.

`#print axioms`, verbatim:

```
'N12Final.n12_main' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.boxClosed_of_verifyFrom' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.boxClosed_of_boxCovered' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.chunkTables12' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.chunkTables10' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.stateBox_leafState' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.rootBox_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.leafChunk_closed12' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.cover12_of_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.leafChunk_closed10' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.cover10_of_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.good_vmStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.execNarrow_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.coneOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.localOk_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.farkasOk_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.emptyOk_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.env12_tFlo_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.env12_tFhi_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.env12_tSU_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.env12_tU2_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.env12_tS_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.env12_tL_ne' does not depend on any axioms
```

Not re-measured here: a build of the whole tree from an empty `.lake/build` (Mathlib and the
other libraries were already built in this worktree).

## 7. Risks and limits

* **What `ChunkTablesOK` does not check.** `env.m`, `env.bm` and `env.pool` are not used by any
  chunk word; they belong to the root layer (`RootTablesOK`, M3c-B).
* **`L + 1`.** The Boolean check does not see `L`; the link is the separate field `cutoff`.
  For the tampered copy only `≠ L12` is shown, not the failure of `cutoff` (that would need a
  real-number lower bound on `z12`).
* **Frame tamper.** For the two frame copies the result is the failure of the check against
  the genuine frame list `Fs12`, not the non-existence of any certificate list.
* **Statement shape.** `stateBox` has type `Fin (env.k + 2) → IntBox`; uses at `k := 10`
  rely on `env12.k` unfolding to `10`. This is definitional and checked by the kernel in
  `leafChunk_closed12`.
* **Rational arithmetic in the kernel.** `chunkTablesCheck12` / `10` evaluate 960 / 640
  rational comparisons by `decide +kernel`; they take about a second each.
* **Host load.** All timings below were taken on a shared, loaded host.

## 8. What an auditor should check

1. `stateBox` (2.1) is the intended reading of a VM state: slot `i`, shift `env.S`, both axes.
2. `ChunkTablesOK` (2.2) has no hidden assumption: its three fields, `chunkTablesCheck`,
   `entryCheck` (direction of the four inequalities, the reflection `reflQ sx sy`, the order of
   `movers F` against ISA section 2) and `FrameSem`.
3. `Good` (section 3) for `VM.fail` is `False` and the final theorem starts from
   `vmAccepted … = true`; no step lemma has a hypothesis on the word.
4. The statements of `boxClosed_of_verifyFrom`, `boxClosed_of_boxCovered`,
   `stateBox_leafState`, `leafChunk_closed12` against the task text and against the
   hypothesis of `cover12_of_programAccepted`.
5. `n12_main` is literally `minDiam 12 = Real.sqrt (5 + 2 * Real.sqrt 3) ∧ h 12 = 1` with
   `minDiam`, `h` from `Erdos103`, and its axioms (section 6).
6. Forbidden tokens and the environment-wide axiom sweep (section 6), re-run independently.
7. The tamper copies differ from `env12` in exactly the stated entry.
