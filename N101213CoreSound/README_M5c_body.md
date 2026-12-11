# M5c-body: soundness of the core-body runner

Status: `[L-PROBE]` (worker output, not yet independently audited).
Branch `rathmango/m5c-body`, based on `research/n10-12-13-lean4` at `512cf43`.

The n = 13 certificate closes prefixes of the root layer by cores (ISA 4.10, 6.5). M5b defined
the Lean runner (`N101213CoreVM.Body`: `coreOK env core`); M5c-pre proved the semantic target
(`N101213Sound.coreRefuted_of_stEmpty`: an empty core box gives `CoreRefuted`). This milestone
proves the link: **`coreOK env core = true` implies that the cell list of the core is
`CoreRefuted`**, generically in `env`, and instantiates it for `env13`.

No existing file is changed. The only edit to an existing file is the `[[lean_lib]]` block
`N101213CoreSound` appended at the end of `lakefile.toml`. `N13Replay` is not imported.

## 1. File map

| File | Lines | Content |
|------|------:|---------|
| `N101213CoreSound/Runner.lean` | 247 | `execFTermQ_word`; `goodR_coreStep`, packed layers, `goodR_runCoreCode` |
| `N101213CoreSound/Cells.lean` | 193 | `cellsIn` gives a sublist of the pool; `CellsOK`; slot agreement |
| `N101213CoreSound/Main.lean` | 97 | `coreRefuted_of_coreOK` (generic) |
| `N101213CoreSound/Inst13.lean` | 42 | `coreRefuted13_of_coreOK`, `coreClosed13_of_coreOK` |
| `N101213CoreSound/NonVacuity.lean` | 86 | core 0 of the n = 13 table accepted; 3 corrupted copies rejected |
| `N101213CoreSound.lean` | 6 | root module (all files except `NonVacuity`) |

## 2. Statements

Generic (`N101213CoreSound/Main.lean`), exactly the interface fixed in the task, with no
hypothesis added:

```lean
theorem coreRefuted_of_coreOK {env : Env} {g : Grid} {k : ℕ} (hS : Scalars env g.U)
    (hT : RootTablesOK env g k) (hLe : ((env.geo.L : ℕ) : ℤ) ≤ g.L) {core : Core}
    (h : coreOK env core = true) :
    (∀ v ∈ (core.cells.map Cell.idx).toFinset, v < (pool g).length) ∧
    CoreRefuted g ((((core.cells.map Cell.idx).toFinset).sort (· ≤ ·)).map (poolCell g))
```

Instance (`N101213CoreSound/Inst13.lean`):

```lean
theorem coreRefuted13_of_coreOK {core : N101213CoreVM.Core}
    (h : N101213CoreVM.coreOK env13 core = true) :
    (∀ v ∈ (core.cells.map Cell.idx).toFinset, v < 30) ∧
    CoreRefuted grid13 ((((core.cells.map Cell.idx).toFinset).sort (· ≤ ·)).map (poolCell grid13))
theorem coreClosed13_of_coreOK (h : coreOK env13 core = true)
    (hgt : gt = id ∨ gt ∈ poolMaps grid13)
    (hsub : (core.cells.map Cell.idx).toFinset.image gt ⊆ P) : CoreClosed13 P
```

`coreClosed13_of_coreOK` is a convenience for the assembly: it packs the instance into the
disjunct `N13Bridge.CoreClosed13 P` of `cover13_of_rootLayer` (with
`Q := (core.cells.map Cell.idx).toFinset`).

Intermediate statements that may be useful on their own:

```lean
-- Runner.lean (no environment, no table; any size n, any geo with geo.n ≤ 16)
theorem execFTermQ_word (n : ℕ) (geo : Geo) (hn : geo.n ≤ 16) … :
    FTermWord geo cur stack deps acc (execFTermQ n geo cur stack deps acc r)
theorem goodR_coreStep (hn : geo.n ≤ 16) (n : ℕ) (vm : VM) (w : ℕ)
    (hg : GoodR geo (coreStep n geo vm w)) : GoodR geo vm
theorem goodR_runCoreCode (hn : geo.n ≤ 16) (n : ℕ) (code : Code) :
    ∀ vm : VM, GoodR geo (runCoreCode n geo code vm) → GoodR geo vm
theorem stEmpty_of_runCoreCode (hn : geo.n ≤ 16) (n : ℕ)
    (h : vmAccepted (runCoreCode n geo code (VM.run st st [] deps)) = true) : StEmpty geo st

-- Cells.lean
theorem sublist_of_cellsIn : ∀ pool cells, cellsIn pool cells = true → cells.Sublist pool
structure CellsOK (env : Env) (g : Grid) (cells : List Cell) : Prop where
  sorted : (cells.map Cell.idx).Pairwise (· < ·)
  lt : ∀ c ∈ cells, c.idx < (pool g).length
  eq : ∀ c ∈ cells, env.pool.getD c.idx default = c
theorem cellsOK_of_cellsIn (hT : RootTablesOK env g k) (h : cellsIn env.pool cells = true) :
    CellsOK env g cells
theorem getFast_coreState (h : CellsOK env g cells) (hlen : cells.length ≤ 14)
    (hi : i < cells.length + 2) :
    getFast (coreState env cells) i = leafSlot env (cells.map Cell.idx).toFinset i

-- Main.lean (no table)
theorem stEmpty_of_coreBodyOk (hlen : cells.length ≤ 14)
    (h : coreBodyOk env ⟨cells, code⟩ = true) :
    StEmpty (coreGeo env cells.length) (coreState env cells)
```

## 3. Proof map

Write `cells`, `code` for the two fields of `core`, `q = cells.length`,
`Q = (cells.map Cell.idx).toFinset`, `st = coreState env cells`.

1. **Cell list** (`Cells.lean`). `coreCellsOk` is `1 ≤ lenC cells`, `lenC cells ≤ env.k`,
   `cellsIn env.pool cells` (`coreCellsOk_iff`, `lenC_eq_length`). `cellsIn` walks the pool
   and consumes a cell only when `cellEq` holds, which compares all ten fields (`cellEq_eq`),
   so `cells` is a sublist of `env.pool` (`sublist_of_cellsIn`). Under `RootTablesOK`,
   `env.pool.map Cell.idx = List.range (pool g).length` (`pool_map_idx`, from `pool_length`
   and `idx_eq`); a sublist of a range is strictly increasing, and each cell is the pool
   record at its `idx` (`pool_getD_idx`). Hence `CellsOK`, `Q.sort (· ≤ ·) = cells.map
   Cell.idx` (`sort_toFinset_idx`), `Q.card = q` (`card_toFinset_idx`), every element of `Q`
   is `< (pool g).length`. From `hT.k_eq`, `hT.k_le`: `q ≤ env.k = k ≤ 14`.
2. **Slot agreement** (`Cells.lean`). `placeCells cells s st0` leaves the slots `< s`
   unchanged and writes `cells[t].box` to slot `s + t` when `s + cells.length ≤ 16`
   (`getFast_placeCells_lt`, `getFast_placeCells_ge`, by the landed `getFast_setFast_self` /
   `getFast_setFast_ne`). So slots `0`, `1` of `st` are the anchors and slot `2 + t` is
   `cells[t].box = (env.pool.getD cells[t].idx default).box`, which is `leafSlot env Q
   (t + 2)` by `leafSlot_free` and step 1 (`getFast_coreState`). Slots `≥ q + 2` are not
   compared (they are `Box2.zero` on both sides, but nothing needs it).
3. **Runner** (`Runner.lean`). The refutation invariant `GoodR geo` of M5c-pre is read
   backwards through the runner, case by case:

   | `coreStep` case | definition called | outcome lemma | invariant lemma |
   |---|---|---|---|
   | `w = 0` (`NOP`) | identity | — | — |
   | `fail` | `VM.fail` | — | `GoodR geo VM.fail` is `False` |
   | `done`, `w ≠ 0` | `VM.fail` | — | `GoodR geo (VM.done _)` is `True` |
   | `run`, op 0 `NARROW` | M1 `execNarrow geo` | landed `execNarrow_step` | `goodR_narrow` |
   | `run`, op 3 `EMPTY` | M1 `execEmpty geo` | landed `execEmpty_word` | `goodR_empty` |
   | `run`, op 4 `FTERM` | `execFTermQ n geo`, `FAcc.zero` | **new** `execFTermQ_word` | `goodR_fterm_cold` |
   | `run`, op 1 `SPLIT` | M1 `execSplit geo` | landed `execSplit_word` | `goodR_split` |
   | `run`, ops 2, 5, 6, 7 | `VM.fail` | — | `goodR_fail_elim` |
   | `far`, op 4 `FTERM` | `execFTermQ n geo` | **new** `execFTermQ_word` | `goodR_fterm_far` |
   | `far`, op 5 `FFIN` | M1 `execFFin` | landed `execFFin_word` | `goodR_ffin` |
   | `far`, other ops | `VM.fail` | — | `goodR_fail_elim` |

   `execFTermQ_word` is the landed proof of `execFTerm_word`: `execFTermQ` differs from
   `execFTerm` only in the divisor used to split the edge code into `i`, `j` (the size's `n`
   instead of `geo.n`), and the proof uses only the tests `i < j` and `j < geo.n`, then
   `farkasLower_spec` / `farkasUpper_spec`. The packed layers `coreWord180 … coreWord2880`
   and the code tree (`runCoreCode`: `Code.rec`, `vmSeq`) mirror the M3c-A lemmas
   `good_runWord180 … good_runCode` (`goodR_coreWord180 … goodR_runCoreCode`, with
   `goodR_vmSeq` of M5c-pre). With `goodR_of_accepted`: an accepted body gives
   `GoodR geo (VM.run st st [] [])`, hence `StEmpty geo st` (`stEmpty_of_runCoreCode`).
4. **Combination** (`Main.lean`). `coreBodyOk env ⟨cells, code⟩` matches on `env.geo` and uses
   `lenC cells`; `coreBodyOk_eq` rewrites it (by `cases env; rfl`) to `vmAccepted (runCoreCode
   env.geo.n (coreGeo env (lenC cells)) code (VM.run st st [] []))`, and `lenC_eq_length`
   turns `lenC cells` into `q`. Step 3 with `geo = coreGeo env q` (`geo.n = q + 2 ≤ 16`) gives
   `StEmpty (coreGeo env q) st` (`stEmpty_of_coreBodyOk`); rewriting `q = Q.card` and applying
   `N101213Sound.coreRefuted_of_stEmpty` with step 2 gives `CoreRefuted`.

Nothing in `N101213CoreVM` had to change: every field that soundness needs is checked by
`coreOK` (all ten cell fields through `cellEq`; `1 ≤ q ≤ env.k`; the point bound `q + 2` in
every word).

## 4. Hypotheses of the generic theorem and how n = 13 discharges them

| Hypothesis | n = 13 |
|---|---|
| `hS : Scalars env g.U` | `N13Bridge.scalars13` (`chunkTables13.scalars`) |
| `hT : RootTablesOK env g k` | `N101213RootSound.rootTablesOK13` (`k = 11`) |
| `hLe : env.geo.L ≤ g.L` | `N13Bridge.env13_L_le` (equality `env13_L`) |
| `h : coreOK env core = true` | supplied by the core table (`TreeRefuted env13 …`, M5b) |

Where they are used:

- `hS`: only inside `coreRefuted_of_stEmpty` (shift, `U2 = U²`, `VAdm` of a configuration).
- `hT`: `pool_length`, `idx_eq` (step 1); `k_eq`, `k_le` (`q ≤ 14`); `box_eq` and the anchors
  (decode inside `coreRefuted_of_stEmpty`).
- `hLe`: every `s ≥ g.L` satisfies the VM's lower pair bound.
- `h`: steps 1–4.

`(pool grid13).length = 30` is `N13Cert.pool13_length`. The theorem does not use
`ChunkTablesOK` (no frames, no cone constants): a core body has no `CONE` / `LOCAL` words.

## 5. Non-vacuity (`NonVacuity.lean`, not in the default build)

`core0` is a literal copy of core number 0 of the n = 13 core table (`N13Replay.cr0_15`, first
leaf: pool cells 1 and 2, one packed word); the copied hex string was compared with the
generated file. `core0_ok : coreOK env13 core0 = true` by `decide +kernel`, so

```lean
theorem core0_refuted :
    CoreRefuted grid13 (((({1, 2} : Finset ℕ)).sort (· ≤ ·)).map (poolCell grid13))
```

Corrupted copies, each rejected by `decide +kernel` (`coreOK env13 … = false`):

| copy | change |
|------|--------|
| `core0_tBody` | empty body (`Code.empty`) |
| `core0_tBox` | cell 1 with `box.x0 + 1` (no longer a pool record) |
| `core0_tOrder` | cells in decreasing order `[cell 2, cell 1]` |

## 6. Risks and notes for the assembly

- **Interface with M5c-root.** The conclusion is stated for
  `Q = (core.cells.map Cell.idx).toFinset`. M5c-root must produce its inclusion in the same
  form, `Q.image gt ⊆ P` with `gt = id ∨ gt ∈ poolMaps grid13`; then `coreClosed13_of_coreOK`
  gives `CoreClosed13 P` directly. If M5c-root states the inclusion on the list
  `core.cells.map Cell.idx` instead, `List.mem_toFinset` converts.
- **Where `coreOK` comes from.** This milestone assumes `coreOK env13 core = true` for the
  core in question. Extracting it for core `id` from `TreeRefuted env13 tree` and
  `tree.get id = some core` (`treeOK`, `treeCoresOk`) is on the M5c-root side
  (`CoreProgramAccepted`), not here.
- **Point count.** `q ≤ 14` comes from `q ≤ env.k = k ≤ 14` (`RootTablesOK.k_le`); for a
  size with `k > 14` the theorem would not apply (no such size is planned).
- **`deps`.** The body starts with an empty dependency list; `GoodR` ignores dependencies, and
  no core word reads them (`DELEGATE` fails), so nothing is assumed about them.
- **`n` of `execFTermQ`.** The lemmas hold for every `n`; in particular nothing is assumed
  about `env.geo.n` beyond what `Scalars` gives to `coreRefuted_of_stEmpty`. A wrong `n`
  would only change which pairs `(i, j)` a word names, never soundness.
- **Non-vacuity** covers one core of the table and three corruptions; it does not show that
  every corruption is rejected.
- **Scope.** Nothing here asserts `Cover13` or the n = 13 theorem.

## 7. Gates

Host: macOS, shared with other workers, loaded throughout (load averages below).

| Gate | Result |
|------|--------|
| `lake build Mathlib --no-build` before starting | up to date (18,249 jobs) |
| Clean build `lake build N101213CoreSound N101213CoreSound.NonVacuity` (6 new modules) | success, 5308 jobs |
| Wall time / peak RSS | 13.77 s / 1,252,409,344 B (`/usr/bin/time -l`, `LEAN_NUM_THREADS=6`) |
| Load averages before / after | 25.43 32.51 36.92 / 25.45 32.28 36.78 |
| Warnings | 0 |
| Forbidden tokens (word match, all new `.lean` files) | none |
| Lines > 120 characters; docstring lines starting with a declaration keyword | none |
| `module` header in every new file | yes |
| Env-wide axiom sweep | see below |
| `git diff --stat research/n10-12-13-lean4` | `lakefile.toml` only (3 insertions) |

Forbidden tokens scanned (whole words): `sorry`, `native_decide`, `ofReduceBool`, `axiom`,
`opaque`, `unsafe`, `partial`, `implemented_by`, `set_option`, `admit`, `reduceBool`,
`extern`, `csimp`, `unsafeCast`.

Env-wide sweep (a script importing `N101213CoreSound` and `N101213CoreSound.NonVacuity`): every
constant declared in a module of `N101213CoreSound` (109), `N13Bridge` (20), `N13Cert` (353),
`N101213Sound` (418), `N101213RootSound` (365), `N101213VM` (666), `N101213CoreVM` (39),
`N101213Core` (1053), `Erdos103` (42) — 3,065 constants; `collectAxioms` on each, and an
independent walk over all used constants (34,619 reached, 0 not found):

```
axioms reached: [Quot.sound, Classical.choice, propext]
constants outside the allowed set: 0
```

`N101213CoreSound`: 109 constants, 85 theorems; axiom sets
`[propext, Classical.choice, Quot.sound]` (27), `[propext, Quot.sound]` (18), `[propext]`
(10), none (30).

```
'N101213CoreSound.coreRefuted13_of_coreOK' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213CoreSound.coreRefuted_of_coreOK' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213CoreSound.coreClosed13_of_coreOK' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213CoreSound.goodR_runCoreCode' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213CoreSound.stEmpty_of_coreBodyOk' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213CoreSound.getFast_coreState' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213CoreSound.cellsOK_of_cellsIn' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213CoreSound.execFTermQ_word' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213CoreSound.core0_ok' does not depend on any axioms
'N101213CoreSound.core0_refuted' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213CoreSound.core0_tBody_rejected' does not depend on any axioms
'N101213CoreSound.core0_tBox_rejected' does not depend on any axioms
'N101213CoreSound.core0_tOrder_rejected' does not depend on any axioms
```
