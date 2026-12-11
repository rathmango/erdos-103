# M3c-B: soundness of the replay VM's root layer (`N101213RootSound`)

Status: **complete for the scope of M3c-B.** The root layer of the replay VM (`N101213VM/Root.lean`,
the prefix search of ISA §6 with `root_sweep = 0`) is proved sound against the abstract pruned
search `Visit` of `N101213Core/DFSRules.lean`, generically in the environment, with table
instances for `n = 12`, `n = 10` and `n = 13` and program-level instances for `n = 12` and
`n = 10`. 0 `sorry`, 0 `native_decide`, axioms within `[propext, Classical.choice, Quot.sound]`.

Branch `rathmango/m3c-root` (not pushed), based on `248e88a`. Commits: `dfa613b` (`leafState`,
committed first and unchanged since), `a72aa95` (soundness, instances, tamper copies), and the
commit that adds this file (path form, composition lemmas, non-vacuity, README).

What is **not** here: chunk soundness (M3c-A; the exact hypothesis it has to supply is the
`hchunk` of `cover12_of_programAccepted`, section 3.4) and the `n = 13` root layer with sweeps
(section 8).

## 1. Gates

All numbers are from this worktree, `LEAN_NUM_THREADS=6`, measured with `/usr/bin/time -l`. The
host was shared with other jobs; the load average (1 / 5 / 15 min, 46 sessions) is given with
every timing, so the wall times are upper bounds.

| gate | result |
|---|---|
| `lake build N101213RootSound`, artifacts of the library removed first | `Build completed successfully (5332 jobs)`, 12 modules of this library rebuilt |
| warnings in that build | 0 |
| forbidden tokens (`sorry`, `native_decide`, `ofReduceBool`, `axiom`, `opaque`, `unsafe`, `partial`, `implemented_by`, `set_option`; `grep -nEw` over the root file, the library and `Tamper/`) | no match |
| lines over 120 characters (same files and `make_tamper.py`) | none |
| `module` header | every `.lean` file |
| docstring line starting with the word "theorem" | none |
| largest file | `Search.lean`, 575 lines (tamper copies 410 lines each) |
| env-wide axiom sweep (`Lean.collectAxioms` over every constant whose name starts with `N101213RootSound` or whose module is in the library) | 286 theorems, 109 definitions, 11 other; **0 constants with a non-standard axiom** |
| frozen paths | `git diff 248e88a --name-only` outside `N101213RootSound*` lists only `lakefile.toml` (3 lines appended at the end) |

Timings:

| what | wall | peak RSS | load average before → after |
|---|---|---|---|
| clean build of the library, final tree | 9.97 s (12.71 s user, 6.86 s sys) | 1,395,867,648 B | 5.78 18.49 34.33 → 5.51 18.02 33.97 |
| clean build, earlier tree (before the composition lemmas) | 16.53 s (17.62 s user, 9.25 s sys) | 1,396,178,944 B | 22.27 → 22.92 (1 min) |
| `lake env lean N101213RootSound/Inst12.lean` (all 19 `decide +kernel` clauses, n = 12) | 2.74 s | 1,495,433,216 B | 5.31 17.77 33.79 |
| `lake env lean N101213RootSound/Inst10.lean` | 2.65 s | 1,522,696,192 B | 5.21 17.54 33.62 |
| `lake env lean N101213RootSound/Inst13.lean` | 2.82 s | 1,537,949,696 B | 5.21 17.54 33.62 |
| axiom sweep (imports the whole library) | 2.03 s | 2,675,933,184 B | 5.51 18.02 33.97 |
| tamper `Env12Row.lean` | 1.57 s | 1,383,923,712 B | 5.51 18.02 33.97 |
| tamper `Env12RowRev.lean` | 1.69 s | 1,381,548,032 B | 5.51 18.02 33.97 |
| tamper `Env12G1.lean` | 1.73 s | 1,380,548,608 B | 5.31 17.77 33.79 |

Under load 22 to 25 the same single-file checks took 4.3 s to 4.7 s (instances) and 2.8 s to
4.4 s (tamper copies). `N12Replay` was not rebuilt: nothing in this library imports it. The
library imports `N101213VM.Env12/Env10/Env13` and `N12Cert/N10Cert/N13Cert.RootCover`.

Axiom sets found by the sweep: `[propext, Classical.choice, Quot.sound]` 73 constants, `[]` 123,
`[propext, Quot.sound]` 69, `[propext]` 141. `rootTablesOK12/10/13` depend on `[propext]` only
(no `Lean.ofReduceBool`, no `Lean.trustCompiler`); `advance_leaf` and `advance_exhausted` on no
axiom. The sweep script is not committed (it lives in the ignored `scratch/m3c/AxSweep.lean`);
it was checked against a planted axiom before use. Reproduce with any non-`module` file that
imports `N101213RootSound` and runs `Lean.collectAxioms` over the environment.

## 2. File map

| file | lines | content |
|---|---|---|
| `N101213RootSound.lean` | 13 | root module, imports the eleven files below (not `Tamper/`) |
| `LeafState.lean` | 84 | `leafSlot`, **`leafState`**, `getFast_leafState`, `leafSlot_zero/one/free/none`; `Inhabited Box2`, `Inhabited Cell` |
| `Tables.lean` | 100 | `boxInt`, **`RootTablesOK`** with `box_eq`, `anchor0_eq`, `anchor1_eq`, `box_coords` |
| `Arith.lean` | 344 | reversed binary codes vs `LexLt` (`revCode_lt_of_lexLt`, `lexLt_of_revCode_lt`, `symPruned_of_le`), base-32 digit extraction (`count_digit`), packed prefixes (`packR`, `packR_digit`), list helpers |
| `Step.lean` | 234 | lemma (d): `step1`, `Reaches`, `advanceBurst_sound`, `advance_leaf`, `advance_exhausted` |
| `Search.lean` | 575 | lemma (a): spec-level stack (`availR`, `belowR`, `PrefOK`, `stR`, `mkFrame`, `toStack`), `Inv`, `Valid`, `Pending`, `StepPost`, `count_eq`, `sym_sound`, `step_inv`, `reaches_inv`, `advance_leaf_inv`, `advance_exhausted_inv` |
| `LeafBox.lean` | 108 | lemma (b): `stR_eq_leafState` |
| `Resume.lean` | 229 | lemma (c), positions: `resume_root`, `findCell_map`, `resumeGo_spec`, `resume_spec` |
| `Main.lean` | 329 | lemma (c), chaining: `LeafOK`, `runSeg_sound`, `rootCovered_sound`; `visit_valid`, `visit_leaf_path`, `visit_subset_range`; `programAccepted_paths`, **`programAccepted_leaves`** |
| `Inst12.lean` | 87 | `rootTablesOK12`, **`programAccepted_leaves12`**, `cover12_of_programAccepted`, `exists_accepted_leaf12` |
| `Inst10.lean` | 76 | `rootTablesOK10` (k = 8), `programAccepted_leaves10`, `cover10_of_programAccepted` |
| `Inst13.lean` | 48 | `rootTablesOK13` (k = 11) only |
| `Tamper/make_tamper.py` | 122 | generator of the three tamper copies |
| `Tamper/Env12Row.lean`, `Env12RowRev.lean`, `Env12G1.lean` | 410 each | tampered copies of `env12`, each with a proof of `¬ RootTablesOK … grid12 10`; outside the default build |

The only pre-existing file touched is `lakefile.toml` (`[[lean_lib]] name = "N101213RootSound"`
appended at the end). No definition of `N101213VM` was changed or needed to change.

## 3. Exact statements

Namespace `N101213RootSound`; `open N101213VM N101213Core`.

### 3.1 `leafState` (stable since `dfa613b`)

```lean
def leafSlot (env : Env) (P : Finset ℕ) (i : ℕ) : Box2 :=
  if i = 0 then env.anchor0 else if i = 1 then env.anchor1
  else match (P.sort (· ≤ ·))[i - 2]? with
    | some v => (env.pool.getD v default).box
    | none => Box2.zero

def leafState (env : Env) (P : Finset ℕ) : State   -- slots 0 … 15 are leafSlot env P 0 … 15
```

Slot 0 and slot 1 are the two anchors, slot `t + 2` is the VM box of the `t`-th smallest pool
index of `P`, the remaining slots are `Box2.zero`. This is the state the root search hands to a
chunk (`stR_eq_leafState`). Access lemmas for the chunk side: `getFast_leafState` (`i < 16`),
`leafSlot_zero`, `leafSlot_one`, `leafSlot_free` (`t < P.card`), `leafSlot_none`.

### 3.2 `RootTablesOK`

```lean
structure RootTablesOK (env : Env) (g : Grid) (k : ℕ) : Prop
```

Fields, with `m = (pool g).length` and `c v = env.pool.getD v default`, every per-cell clause
quantified `∀ v, v < m →` (and `∀ w, w < m →` for the two row clauses):

| field | statement |
|---|---|
| `k_eq`, `k_pos`, `k_le` | `env.k = k`, `0 < k`, `k ≤ 14` |
| `m_eq`, `m_le`, `pool_length` | `env.m = m`, `m ≤ 31`, `env.pool.length = m` |
| `bm_eq` | `env.bm = 32 ^ (m - 1)` |
| `U_eq`, `SU_eq` | `(env.U : Int) = g.U`, `env.SU = env.S + env.U` |
| `idx_eq`, `bitB_eq` | `(c v).idx = v`, `(c v).bitB = 32 ^ v` |
| `w_eq`, `rbit_eq` | `(c v).w = 2 ^ (m - v)`, `(c v).rbit = 2 ^ (m - 1 - v)` |
| `row_iff` | `(c v).row / 32 ^ w % 2 = 1 ↔ PoolCompat g v w` |
| `rowRev_digit` | `(c v).rowRev / 32 ^ (m - 1 - w) % 32 = if PoolCompat g v w then 1 else 0` |
| `g1_eq`, `g2_eq`, `g3_eq` | `(c v).g_t = 2 ^ (m - 1 - poolMap g (rho_t g.ny) v)` for `rho1`, `rho2`, `rho3` |
| `box_eq` | `boxInt env.S (c v).box = cellBox g (poolCell g v)` |

Named lemmas for the chunk side: `RootTablesOK.box_eq` (the field), `RootTablesOK.anchor0_eq :
boxInt env.S env.anchor0 = IntBox.point 0 0`, `RootTablesOK.anchor1_eq : boxInt env.S env.anchor1
= IntBox.point g.U 0`, `RootTablesOK.box_coords` (the four coordinates separately),
`RootTablesOK.U_eq`. `boxInt S b` is the VM box `b` (naturals shifted by `S`) as an `IntBox`.

Instances (every clause by `decide +kernel`; `k_pos`, `k_le` by `decide`):

```lean
theorem rootTablesOK12 : RootTablesOK env12 grid12 10
theorem rootTablesOK10 : RootTablesOK env10 grid10 8
theorem rootTablesOK13 : RootTablesOK env13 grid13 11
```

The task text asks for "env10/grid10 (correct k)"; the correct value is `k = 8`
(`env10.k = 8`, and `N10Cert.n10_of_visit` is stated with 8 free points and `Finset.range 28`).

### 3.3 Main theorem

```lean
theorem programAccepted_leaves (hg : g.WF) (hT : RootTablesOK env g k)
    (h : ProgramAccepted env) : ∀ P avail : Finset ℕ,
    Visit (PoolCompat g) (poolMaps g) k (Finset.range (pool g).length) P avail → P.card = k →
      ∃ deps code, verifyFrom env (leafState env P) deps code = true ∧
        BoxListCovered (BoxCovered env) deps
```

There is one hypothesis beyond the task text: `hg : g.WF`. It is needed because the symmetry
rule is transported through `poolMaps_lt` and `poolMaps_injOn`, which hold for well-formed grids
only. It is discharged by `grid12_wf`, `grid10_wf`, `grid13_wf` in the instances.

```lean
theorem programAccepted_leaves12 (h : ProgramAccepted env12) : ∀ P avail : Finset ℕ,
    Visit (PoolCompat grid12) (poolMaps grid12) 10 (Finset.range 28) P avail → P.card = 10 →
      ∃ deps code, verifyFrom env12 (leafState env12 P) deps code = true ∧
        BoxListCovered (BoxCovered env12) deps

theorem programAccepted_leaves10 (h : ProgramAccepted env10) : ∀ P avail : Finset ℕ,
    Visit (PoolCompat grid10) (poolMaps grid10) 8 (Finset.range 28) P avail → P.card = 8 → …
```

The `Visit` premise of `programAccepted_leaves12` is literally the premise of
`N12Cert.cover12_of_visit` / `n12_of_visit` (same `PoolCompat grid12`, `poolMaps grid12`, `10`,
`Finset.range 28`). That the decidability instances agree is checked by the composition lemma of
3.4, which type-checks against `cover12_of_visit` without any `convert`.

Path form (reusable for `n = 13`, see section 8):

```lean
def LeafOK (env : Env) (Qr : List ℕ) : Prop :=
  ∃ deps code, verifyFrom env (stR env Qr) deps code = true ∧ BoxListCovered (BoxCovered env) deps

theorem programAccepted_paths (hg : g.WF) (hT : RootTablesOK env g k) (h : ProgramAccepted env)
    {Qr : List ℕ} (hval : Valid g k Qr) (hlen : Qr.length = k) : LeafOK env Qr
```

### 3.4 Composition with the chunk side (conditional)

```lean
theorem cover12_of_programAccepted
    (hchunk : ∀ P : Finset ℕ, P ⊆ Finset.range 28 → P.card = 10 → ∀ deps code,
      verifyFrom env12 (leafState env12 P) deps code = true →
      BoxListCovered (BoxCovered env12) deps →
      ∀ C : List ℕ, C.Pairwise (· < ·) → C.toFinset = P.image (poolCell grid12) →
        BoxClosed (k := 10) U12 z12 S12 (rootBox grid12 C))
    (hacc : ProgramAccepted env12) : Cover12
```

`hchunk` is what M3c-A has to deliver for `n = 12` (an accepted chunk with covered dependencies
on the leaf box of a 10-set of pool indices closes the root box of the cells of the set).
`cover10_of_programAccepted` is the same with `env10`, `grid10`, 8, `U10 z10 S10`, `Cover10`.
The restriction `P ⊆ Finset.range 28` is supplied by `visit_subset_range`; it matters because
`poolCell g v = 0` for `v ≥ m`, so statements outside the range are meaningless.

Non-vacuity:

```lean
theorem exists_accepted_leaf12 (hacc : ProgramAccepted env12) :
    ∃ (P : Finset ℕ) (deps : List Key) (code : Code), P.card = 10 ∧
      verifyFrom env12 (leafState env12 P) deps code = true
```

### 3.5 The four separate lemmas

(a) **Loop invariant** (`Search.lean`).

```lean
theorem step_inv (hg : g.WF) (hT : RootTablesOK env g k) {Pr Tl : List ℕ} (hP : PrefOK g Pr)
    (hlen : Pr.length < k) (hTl : Tl <:+ availR g Pr) :
    StepPost env g k ((Pr, Tl) :: belowR g Pr)
      (step1 env.bm (toStack env k ((Pr, Tl) :: belowR g Pr)))
theorem reaches_inv … (h : Reaches env.bm S S1) : ∀ specs, S = toStack env k specs → Inv g k specs →
    ∃ specs1, S1 = toStack env k specs1 ∧ Inv g k specs1 ∧
      ∀ Q, Pending g k specs Q → Pending g k specs1 Q
theorem advance_leaf_inv … (h : advance env.bm fuel (toStack env k specs) = Adv.leaf S' st pc) :
    ∃ Qr, Qr.length = k ∧ PrefOK g Qr ∧ st = stR env Qr ∧ pc = packR Qr ∧
      S' = toStack env k (belowR g Qr) ∧
      ∀ Q, Pending g k specs Q → Q = Qr ∨ Pending g k (belowR g Qr) Q
theorem advance_exhausted_inv … (h : advance env.bm fuel (toStack env k specs) = Adv.exhausted)
    (Q : List ℕ) : ¬ Pending g k specs Q
```

(b) **Leaf state** (`LeafBox.lean`).

```lean
theorem stR_eq_leafState (env : Env) {Qr : List ℕ} (hs : Qr.Pairwise (· > ·))
    (hlen : Qr.length ≤ 14) : stR env Qr = leafState env Qr.toFinset
```

(c) **Segment chaining and `resume`** (`Resume.lean`, `Main.lean`).

```lean
theorem resume_root (hT : RootTablesOK env g k) :
    resume env 0 = RS.pos (toStack env k [([], availR g [])]) 0
theorem resume_spec (hT : RootTablesOK env g k) {Qr : List ℕ} (hlen : Qr.length = k)
    (hP : PrefOK g Qr) (hne : packR Qr ≠ 0) :
    resume env (packR Qr) = RS.pos (toStack env k (belowR g Qr)) (packR Qr)
theorem runSeg_sound (hg : g.WF) (hT : RootTablesOK env g k) : ∀ seg specs last S' last',
    Inv g k specs → BoxListCovered (BoxCovered env) (segDeps seg) →
    runSeg env env.geo env.bm seg (RS.pos (toStack env k specs) last) = RS.pos S' last' →
    ∃ Qr, Qr.length = k ∧ PrefOK g Qr ∧ S' = toStack env k (belowR g Qr) ∧
      last' = packR Qr ∧ ∀ Q, Pending g k specs Q → LeafOK env Q ∨ Pending g k (belowR g Qr) Q
theorem rootCovered_sound (hg : g.WF) (hT : RootTablesOK env g k) {p : ℕ}
    (h : RootCovered env p) : ∀ specs last, Inv g k specs →
      resume env p = RS.pos (toStack env k specs) last →
      ∀ Q, Pending g k specs Q → LeafOK env Q
```

(d) **Bursts and `WALK_FUEL`** (`Step.lean`; no table hypothesis, no axiom).

```lean
theorem advanceBurst_sound (bm : ℕ) : ∀ (n : ℕ) (S : List Frame),
    match advanceBurst bm n S with
    | Burst.more S' => Reaches bm S S'
    | Burst.leaf S' st pc => ∃ S1, Reaches bm S S1 ∧ step1 bm S1 = Burst.leaf S' st pc
    | Burst.exhausted => ∃ S1, Reaches bm S S1 ∧ step1 bm S1 = Burst.exhausted
    | Burst.fail => True
theorem advance_leaf (bm : ℕ) : ∀ fuel S S' st pc, advance bm fuel S = Adv.leaf S' st pc →
    ∃ S1, Reaches bm S S1 ∧ step1 bm S1 = Burst.leaf S' st pc
theorem advance_exhausted (bm : ℕ) : ∀ fuel S, advance bm fuel S = Adv.exhausted →
    ∃ S1, Reaches bm S S1 ∧ step1 bm S1 = Burst.exhausted
```

The values `WALK_BURST = 48` and `WALK_FUEL = 100000000` are never unfolded: the lemmas hold for
every burst length and every fuel. Fuel exhaustion returns `Adv.fail`, which makes `segOK` false,
so a too small fuel can only reject a program, never accept a wrong one.

## 4. Invariants

All prefixes are **reversed lists** `Pr` of pool indices (most recent cell first). The VM stack
is described by a spec-level stack `specs : List (List ℕ × List ℕ)` of pairs (prefix, remaining
candidates), top first, and `toStack env k specs` is the VM stack it denotes.

* `availR g Pr`: the candidates of the prefix `Pr`. `availR g [] = List.range m`; after choosing
  `c`, the candidates above `c` that are compatible with `c`. Always strictly increasing
  (`availR_pairwise`) and below `m` (`mem_availR_lt`).
* `PrefOK g Pr`: every cell of `Pr` was a candidate of the prefix before it. Implies `Pr` strictly
  decreasing (`prefOK_pairwise`).
* `belowR g (c :: Pr) = (Pr, candidates of Pr above c) :: belowR g Pr`: the frames under the
  frame of a prefix. The stack is a function of the top prefix alone; this is what makes `resume`
  provable.
* `mkFrame env k Pr Tl`: the VM frame. Its fields are functions of `(Pr, Tl)`: cell records of
  `Tl`, `|Tl|`, `sumX`, remaining depth `k - |Pr|`, the accumulated `rbit`, `g1`, `g2`, `g3` sums
  (`accV`), the packed prefix `packR Pr`, the next slot `2 + |Pr|`, and the box state `stR env Pr`.
* **`Inv g k specs`** (stack invariant): `specs = []`, or `specs = (Pr, Tl) :: belowR g Pr` with
  `PrefOK g Pr`, `|Pr| < k`, and `Tl` a suffix of `availR g Pr`.
* **`Valid g k Qr`** (list form of a `Visit` path): for each step `v` after `Pr`: `v ∈ availR g Pr`,
  the loop guard `k - |Pr| ≤ |{w ∈ availR g Pr | v ≤ w}|`, the count rule
  `¬ |availR g (v :: Pr)| < k - |Pr| - 1`, and `¬ SymPruned (poolMaps g) (insert v Pr.toFinset) v`.
  These are the premises of `Visit.child`; `visit_valid` turns a `Visit` state into a `Valid` list
  with `Qr.toFinset = P` and `(availR g Qr).toFinset = avail`.
* **`Pending g k specs Q`**: `Q` is a valid path of length `k` that still goes through the stack:
  some frame `(Pr, Tl)` of `specs` and some `v ∈ Tl` with `v :: Pr` a suffix of `Q`.
* **`StepPost`** (what one VM step guarantees): a silent step leads to a stack with `Inv` and
  keeps every pending leaf pending; a leaf step emits some `Qr` of length `k` with
  `st = stR env Qr`, `pc = packR Qr`, leaves the stack `belowR g Qr`, and every pending leaf is
  `Qr` or still pending; exhaustion and failure carry no claim.

The proof of `step_inv` follows the four branches of the VM step. Loop guard fails: the frame is
popped, and no pending leaf goes through it (a pending leaf through `(Pr, Tl)` at `v` needs
`k - |Pr|` candidates at or above `v`, all of which are in `Tl`). Symmetry skip: `sym_sound`
shows the VM test implies `SymPruned`, so no valid path uses `v`. Count rule fails: `count_eq`
shows the VM count equals `|availR g (v :: Pr)|`, so no valid path uses `v`. Otherwise
the VM descends (or emits, at depth 1), and the new top frame is `(v :: Pr, availR g (v :: Pr))`
on `belowR g (v :: Pr)` by `filterRow_map`.

The direction of every pruning lemma is **VM prunes ⇒ `Visit` prunes**. Nothing is proved in the
other direction, and nothing in the other direction is needed: a VM that prunes less only emits
more leaves, each of which needs its own accepted chunk.

## 5. Table encoding and why each clause is the one used

* **Compatibility filter.** `filterRow` keeps the candidate `w` iff the digit `32^w` of `row` is
  odd (`bitB = 32^w` selects the digit). `row_iff` states exactly this parity, nothing about the
  other bits of the digit.
* **Count rule.** The VM computes `sumX Tl * rowRev / bm % 32` with `sumX Tl = Σ_{w ∈ Tl} 32^w` and
  `bm = 32^(m-1)`. The digit `32^(m-1)` of the product is `Σ_w digit_{m-1-w}(rowRev)` if no carry
  enters it. `rowRev_digit` says each digit is 0 or 1 (the full digit modulo 32, not only its
  parity), and there are at most `m ≤ 31` candidates, so every lower digit of the product is at
  most 31 and no carry occurs (`count_digit`, `count_eq`). This is why `m_le` is `≤ 31` and why
  `rowRev_digit` is stated on the whole digit. `row` and `rowRev` are constrained independently;
  the predicate does not assume one is the reversal of the other.
* **Symmetry rule.** The VM keeps `Σ rbit` over the prefix (the reversed binary code
  `revCode m P = Σ_{c ∈ P} 2^(m-1-c)`) and `Σ g_t` (the code of the image of the prefix under
  `ρ_t`). For a candidate `v` it skips iff `lim ≤ c_t` for some `t` (`symSkip`), where
  `lim = Σ rbit(Pr) + w(v)` and `c_t = Σ g_t(Pr) + g_t(v)`. Since `w(v) = 2^(m-v) = 2 · rbit(v)`,
  this reads `revCode (P ∪ {v}) + 2^(m-1-v) ≤ revCode (ρ_t (P ∪ {v}))`: the image code exceeds
  the code by at least the weight of `v`. `revCode_lt_of_lexLt` / `lexLt_of_revCode_lt` relate
  code order to `LexLt` (larger code = lexicographically smaller set), `symPruned_of_le` turns the
  inequality into `SymPruned`, and `sym_one` / `sym_sound` apply it to the three maps.
  Injectivity of `poolMap g ρ` on the range (`poolMaps_injOn`, needs `g.WF`) is what makes the
  image code a sum of distinct powers.
* **Boxes.** `box_eq` is stated through `boxInt env.S`, the unshifted integer box, so the chunk
  side never sees the shift. The anchors are definitional in `Env` (`anchor0_eq` holds for every
  `env`; `anchor1_eq` needs `U_eq` and `SU_eq`).
* **Slots.** `k ≤ 14` because a state has 16 slots and two are anchors; `stR_eq_leafState` needs
  it, and `leafState env P` is meaningful only for `|P| ≤ 14` (larger sets are truncated).
* **Positions.** A segment position is `packR Qr`, the cells of the leaf as base-32 digits, most
  recent cell lowest. `resume` re-walks the digits with `findCell`; `resume_spec` shows the stack
  it builds is `belowR g Qr`, the stack the live search has after emitting `Qr`. Position 0 is
  the start (as `p`) and "exhausted" (as `q`); `packR Qr ≠ 0` for a real leaf is derived in
  `rootCovered_sound` from `q ≠ 0`, it is not assumed about the grid.
* **Default records.** `env.pool.getD v default` uses the `Inhabited Cell` instance of
  `LeafState.lean` (all fields 0). The default is never reached inside the range because of
  `pool_length`; outside the range no statement is made.

## 6. Tamper copies

`Tamper/make_tamper.py` copies `N101213VM/Env12.lean` and changes one constant. The copies are not
imported by the root module; check them with `lake env lean N101213RootSound/Tamper/<file>.lean`.

| file | change | refuted clause | theorem |
|---|---|---|---|
| `Env12Row.lean` | digit `32^3` of `row` of pool cell 14 flipped (one compat digit) | `row_iff 14 _ 3 _` | `env12TamperRow_not_ok : ¬ RootTablesOK env12TamperRow grid12 10` |
| `Env12RowRev.lean` | digit `32^(m-1-3)` of `rowRev` of pool cell 14 flipped | `rowRev_digit 14 _ 3 _` | `env12TamperRowRev_not_ok` |
| `Env12G1.lean` | `g1` of pool cell 14: `2097152 → 4194304` | `g1_eq 14 _` | `env12TamperG1_not_ok` |

All three compile with no output. Each proof is
`fun h => absurd (h.<clause> … (by decide +kernel)) (by decide +kernel)`.
What the tamper copies show: the predicate is sensitive to a single digit of each table family.
What they do not show: that a tampered environment would make the search unsound in practice.

## 7. Root index mapping (which box a certificate root index denotes)

The sidecar of ISA §8.3 has one line `<root_idx> <path>` per chunk. The index is a position in
the order in which the root layer emits leaf boxes.

* **`n = 12` and `n = 10`** (`root_sweep = 0`). The search takes the candidates of every frame in
  increasing pool index, so leaves are emitted in lexicographic order of the increasing list of
  pool indices of `P` (DFS order). Root index `i` denotes the box `leafState env P` of the `i`-th
  canonical mask in that order: 75,114 roots for `n = 12`, 61,726 for `n = 10`. In terms of this
  library: the `i`-th leaf step of the VM search emits `stR env Qr` with `Qr` the reversed list of
  `P`, and `stR env Qr = leafState env Qr.toFinset`. In terms of `Visit`: every state `(P, avail)`
  with `|P| = k` is `Qr.toFinset` for exactly such a `Qr` with `Valid g k Qr` (`visit_leaf_path`),
  and its box is the `rootBox g C` of `cover12_of_visit` via `box_eq` (chunk side).
  What is proved is the inclusion "every size-`k` `Visit` state is an emitted leaf with an
  accepted chunk". The equality "emitted leaves = size-`k` `Visit` states", and hence "index =
  rank among `Visit` leaves", is not proved and not needed; it is supported by the counts
  (75,114 emitted leaves in `README_M1.md` = 75,114 `min_lex`-canonical cliques in
  `README_M3b.md`) and by the differential checks of M1.
* **`n = 13`** (`root_sweep = 1`). Root index `i` denotes the `i`-th box among the 132,528
  survivors of the 2-sweep, in emission order. These are not `leafState env13 P`: each is a
  narrowed sub-box of the raw leaf box. Figures quoted from the coordinator's M3b audit advisory,
  not re-measured here: 1,133,982 canonical cliques; 391,473 canonical leaves reached; 252,095
  prefixes killed before the leaf; 258,945 leaves killed by the final sweep; 132,528 emitted.
  A size-11 `Visit` state therefore maps to at most one root index, and to none when it or one of
  its prefixes is dead.

## 8. `n = 13`: where the sweep layer plugs in (scope item 5)

Only `rootTablesOK13` is proved for `n = 13`. `programAccepted_leaves` is **false as a description
of the `n = 13` certificate**: the `n = 13` root layer (ISA 6.3, 6.4) skips the subtree of a dead
prefix (EMPTY, or NARROW with `e = 1`), drops leaves that fail the final sweep, and hands the
surviving subtrees to segments. The target statement there is:

> every size-`k` `Visit` state is either an emitted leaf with an accepted chunk, or has a prefix
> (possibly itself) whose narrowing sequence is dead.

The sweep layer sits **between the leaf state and `verifyFrom`**. In this library that is the one
place `runSeg_leaf` / `runSeg_sound` pass `st = stR env Qr` to `verifyFrom env st deps code`. For
`n = 13` the VM would pass a narrowed state `st'` instead, and the bridge to the root box is:
`st'` is a sub-box of `stR env Qr = leafState env P` obtained by a sequence of sweeps, each of
which is justified by `boxClosed_narrowX` / `boxClosed_narrowY` (`N101213Core/Global.lean`), so
`BoxClosed` of the narrowed box gives `BoxClosed` of `rootBox`; a dead sequence closes the box
with no chunk.

What can be reused unchanged: `Arith.lean`, `Tables.lean` and `rootTablesOK13`; `Step.lean`
(lemma d); `availR`, `belowR`, `PrefOK`, `Valid`, `Valid.suffix`, `Pending`, `visit_valid`,
`visit_leaf_path`, `visit_subset_range`; `filterRow_map`, `count_eq`, `sym_sound`; `findCell_map`
and the `resume` lemmas; `stR_eq_leafState`. Valid paths are closed under suffix
(`Valid.suffix`), which is the form "has a prefix whose narrowing sequence is dead" needs.

What has to change: `StepPost` gets a third outcome for a silent step that discards a subtree
("every pending leaf through the discarded frame has a dead prefix"), `LeafOK` becomes
"accepted chunk on the narrowed state, or dead", and `Pending` is weakened accordingly
(`Pending … Q ∨ Dead Q`). The stack description `belowR` stays valid as long as the sweeps do
not change which candidates a frame holds; if the `n = 13` layer stores narrowed boxes in
frames, `stR` has to become a function of the prefix and its narrowing history.

## 9. Risks and what an auditor should check

1. **Statement, not proof.** Read `RootTablesOK` (3.2) and `programAccepted_leaves` (3.3) against
   `N101213VM/Root.lean` and `N101213Core/DFSRules.lean`. The proof is kernel-checked; whether the
   statement is the intended one is not.
2. **Extra hypothesis `g.WF`.** Present in every generic theorem that touches the symmetry rule.
   Discharged for the three grids by lemmas of the frozen `N1xCert` libraries.
3. **One direction only.** The VM search may emit more leaves than `Visit` has states. This costs
   certificate size, not soundness.
4. **`leafState` outside its domain.** For `|P| > 14` or `P` not inside the range the definition
   still returns a state (truncated list, default records). Every theorem that uses it has
   `P.card = k ≤ 14` and `P ⊆ Finset.range m`; the chunk side must keep both restrictions, as
   `hchunk` in 3.4 does.
5. **Range restriction.** `poolCell g v = 0` for `v ≥ m` and `poolIdx g c = m` for an invalid `c`.
   All statements here are about `Finset.range m`; none quantifies over arbitrary naturals.
6. **Decidability instances.** `Visit.child` filters with the `DecidableRel (PoolCompat g)`
   instance of `N101213Core/Cells.lean:283`; `availR` uses `decide (PoolCompat g c w)` with the
   same instance, and `card_filter_toFinset` / `availR_toFinset_cons` connect the two.
   `LexLt`, `MinLex`, `SymPruned` have no `Decidable` instance in `N101213Core`; none was needed
   and none was added.
7. **Fuel and `fail`.** `Adv.fail` and `RS.fail` make `segOK` false (`segDone_fail`); the proofs
   never assume the search terminates within the fuel.
8. **`decide +kernel` instances.** The 19 clauses per environment are finite checks over at most
   31 × 31 pairs with numerals below `32^31 = 2^155`; they take under 3 s per environment and depend
   on `[propext]` only. An auditor can confirm with `#print axioms N101213RootSound.rootTablesOK12`.
9. **Matching instances in the final statement.** `cover12_of_programAccepted` and
   `cover10_of_programAccepted` are the check that `programAccepted_leaves12/10` plug into
   `cover12_of_visit` / `cover10_of_visit` without coercion. They are conditional on `hchunk`.
10. **Not measured here.** `ProgramAccepted env12` itself is the business of `N12Replay` (M1) and
    is not rebuilt or re-proved in this milestone.

Suggested audit commands:

```
LEAN_NUM_THREADS=6 lake build N101213RootSound
lake env lean N101213RootSound/Tamper/Env12Row.lean
lake env lean N101213RootSound/Tamper/Env12RowRev.lean
lake env lean N101213RootSound/Tamper/Env12G1.lean
grep -nEw "sorry|native_decide|ofReduceBool|axiom|opaque|unsafe|partial|implemented_by|set_option" \
  N101213RootSound.lean N101213RootSound/*.lean N101213RootSound/Tamper/*.lean
git diff 248e88a --name-only | grep -v '^N101213RootSound'    # expect: lakefile.toml
```

## 10. What is left

* M3c-A: chunk soundness, in the form of `hchunk` (3.4), for `env12` and `env10`.
* With `hchunk` and `ProgramAccepted env12` (M1 shards): `Cover12` by `cover12_of_programAccepted`,
  then `n12_conditional`.
* `n = 13`: a VM root layer with sweeps and the statement of section 8.
