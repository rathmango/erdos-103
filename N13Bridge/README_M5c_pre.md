# M5c-pre: the parts of the n = 13 bridge that do not depend on the Lean root layer

Status: `[L-PROBE]` (worker output, not yet independently audited).
Branch `rathmango/m5c-pre`, based on `research/n10-12-13-lean4` at `8f3c61e`.

The n = 13 certificate uses the core-table mode (ISA 4.10, 6.5): the root layer closes some
prefixes by naming a core `C` and an image index `t` with `g_t(C)` inside the prefix, and emits
the remaining size-11 prefixes as raw leaf boxes. This milestone proves everything about that
mode that can be said without the Lean definitions of the n = 13 root layer and of the
core-body runner (milestone M5b, in progress elsewhere):

1. generic mathematics of cores: restriction, closure, transport, the pool-index combination;
2. a refutation invariant for VM words on `q + 2` points, and the semantic target
   "accepted core body implies `CoreRefuted`", proved for the existing step function;
3. `chunkTables13 : ChunkTablesOK env13 U13 z13 S13`, with tamper copies rejected;
4. the n = 13 composition: `cover13_of_rootLayer`, `n13_of_rootLayer`.

No landed file is changed. The only edit to an existing file is the `[[lean_lib]]` block
`N13Bridge` appended at the end of `lakefile.toml`. The three new files in `N101213Core/` and
`N101213Sound/` are not imported by the landed roots `N101213Core.lean` / `N101213Sound.lean`;
they are built through the new root `N13Bridge.lean`.

## 1. File map

| File | Lines | Content |
|------|------:|---------|
| `N101213Core/CoreClosure.lean` | 344 | `CoreRefuted`; restriction, closure, transport, `boxClosed_of_core` |
| `N101213Sound/Refute.lean` | 315 | refutation invariant `GoodR`, one lemma per word outcome |
| `N101213Sound/CoreBody.lean` | 168 | `coreGeo`, `coreEnv`; `coreRefuted_of_stEmpty` / `_goodR` / `_accepted` |
| `N13Bridge/Tables13.lean` | 60 | `chunkTables13 : ChunkTablesOK env13 U13 z13 S13` |
| `N13Bridge/Cover13.lean` | 135 | `LeafAccepted13`, `CoreClosed13`, `cover13_of_rootLayer`, `n13_of_rootLayer` |
| `N13Bridge/Tamper13.lean` | 100 | tamper copies of `env13` (not imported by the root) |
| `N13Bridge.lean` | 7 | root module (all files except `Tamper13`) |

## 2. Core closure (`N101213Core/CoreClosure.lean`)

For a list `C` of `q` cells the core box is `coreBox g C := rootBox g C` (`q + 2` points:
the two anchors and the cell boxes of `C`).

```lean
def CoreRefuted (g : Grid) (C : List ℕ) : Prop :=
  ∀ (s : ℝ) (Y : Fin (C.length + 2) → ℝ × ℝ), (g.L : ℝ) ≤ s → Admissible g.U s Y →
    ¬ InBoxes (coreBox g C) Y
```

`coreRefuted_iff (hq : C.length = q)` restates it with `Y : Fin (q + 2) → ℝ × ℝ`.

(a) Restriction. `liftSel sel : Fin (q + 2) → Fin (k + 2)` fixes the anchors and maps free
point `t` to free point `sel t`.

```lean
theorem Admissible.restrict (h : Admissible U s X) (hsel : Function.Injective sel) :
    Admissible (k := q) U s (X ∘ liftSel sel)
theorem exists_core_restriction (hq : C.length = q) (hnd : C.Nodup) (hsub : ∀ c ∈ C, c ∈ D)
    (hD : D.length ≤ k) (hX : Admissible g.U s X) (hB : InBoxes (rootBox g D) X) :
    ∃ Y : Fin (q + 2) → ℝ × ℝ, Admissible g.U s Y ∧ InBoxes (rootBox g C) Y
```

Only injectivity of the selection is used, so `C` needs to be duplicate-free, not sorted, and
`D` may be shorter than `k` (the landed `rootBox` reads `D.getD (i - 2) 0`; the proof only
reads the positions of the members of `C` in `D`).

(b) Closure.

```lean
theorem CoreRefuted.boxClosed (h : CoreRefuted g C) (hnd : C.Nodup) (hsub : ∀ c ∈ C, c ∈ D)
    (hD : D.length ≤ k) (S : Fin (k + 2) → ℝ × ℝ) (hL : (g.L : ℝ) ≤ (g.U : ℝ) ^ 2 / z) :
    BoxClosed g.U z S (rootBox g D)
theorem CoreRefuted.boxClosed_of_subset (h : CoreRefuted g C) (hC : C.Pairwise (· < ·))
    (hsub : C.toFinset ⊆ D.toFinset) (hD : D.length = k) (S : Fin (k + 2) → ℝ × ℝ)
    (hL : (g.L : ℝ) ≤ (g.U : ℝ) ^ 2 / z) : BoxClosed g.U z S (rootBox g D)
```

The box is closed through `boxClosed_of_empty`: no admissible configuration with
`U² / z ≤ s` lies in it. `CoreRefuted.mono` is the same statement between cores.

(c) Transport along the three maps `rho1`, `rho2`, `rho3` (`rhoList g.ny`).

```lean
theorem CoreRefuted.map_rho (hg : g.WF) (h : CoreRefuted g C) (hC : ∀ c ∈ C, c < 4 * g.ny)
    (hρ : ρ ∈ rhoList g.ny) : CoreRefuted g (C.map ρ)
theorem CoreRefuted.sort_image (hg : g.WF) (h : CoreRefuted g C) (hnd : C.Nodup)
    (hC : ∀ c ∈ C, c < 4 * g.ny) (hρ : ρ ∈ rhoList g.ny) :
    CoreRefuted g ((C.toFinset.image ρ).sort (· ≤ ·))
```

`map_rho1` uses `flipX` (anchor swap), `map_rho2` uses `flipY`, `map_rho3` is their
composition. The transported list `C.map ρ` is in general not increasing; `sort_image` is the
increasing form asked for in the task, obtained by `mono`.

(d) The combination in pool-index form (`Visit` / `poolMaps` / `poolCell`).

```lean
theorem boxClosed_of_core_finset (hg : g.WF) (S : Fin (k + 2) → ℝ × ℝ)
    (hL : (g.L : ℝ) ≤ (g.U : ℝ) ^ 2 / z) {Q : Finset ℕ} (hlt : ∀ v ∈ Q, v < (pool g).length)
    (href : CoreRefuted g ((Q.sort (· ≤ ·)).map (poolCell g))) {gt : ℕ → ℕ}
    (hgt : gt = id ∨ gt ∈ poolMaps g) {P : Finset ℕ} (hcard : P.card ≤ k)
    (hsub : Q.image gt ⊆ P) (hC : C.Pairwise (· < ·))
    (hCP : C.toFinset = P.image (poolCell g)) : BoxClosed g.U z S (rootBox g C)
```

`boxClosed_of_core` is the same with the core as a duplicate-free list `Q` of pool indices.
The conclusion has exactly the shape of the hypothesis of `cover13_of_visit`.

## 3. Core-body soundness, VM-independent part

`N101213Sound/Refute.lean` defines an invariant in VM coordinates that does not mention an
environment, dependencies or `BoxClosed`:

```lean
def StEmpty (geo : Geo) (st : State) : Prop :=
  ∀ Y : ℕ → ℝ × ℝ, VAdm geo.n geo.U2 geo.L Y → InSt geo.n st Y → False
def GoodR (geo : Geo) : VM → Prop
  | VM.fail => False
  | VM.done _ => True
  | VM.run cur sn stack _ => PairEmpty geo cur sn ∧ StackEmpty geo stack
  | VM.far cur stack _ acc => AccSound geo cur acc → StEmpty geo cur ∧ StackEmpty geo stack
```

It is proved backwards, one lemma per word-outcome predicate of the landed chunk proof
(`NarrowWord`, `EmptyWord`, `SplitWord`, `FTermWord`, `FFinWord`), for every `geo.n ≤ 16`:

```lean
theorem goodR_run_of_outcome (hn : geo.n ≤ 16) (h : RunOutcome geo cur snap stack deps v)
    (hg : GoodR geo v) : GoodR geo (VM.run cur snap stack deps)
theorem goodR_far_of_outcome (h : FarOutcome geo cur stack deps acc v) (hg : GoodR geo v) :
    GoodR geo (VM.far cur stack deps acc)
theorem goodR_vmStep (hn : geo.n ≤ 16) (env : Env) (vm : VM) (w : ℕ)
    (hop : RefOp (Nat.mod w 8)) (hg : GoodR geo (vmStep env geo vm w)) : GoodR geo vm
theorem stEmpty_of_accepted (hn : geo.n ≤ 16) (env : Env) (hops : ∀ w ∈ ws, RefOp (Nat.mod w 8))
    (h : vmAccepted (ws.foldl (vmStep env geo) (VM.run st st [] deps)) = true) : StEmpty geo st
```

`RefOp op := op ≠ 2 ∧ op ≠ 6 ∧ op ≠ 7` (no `DELEGATE`, `CONE`, `LOCAL`).

`N101213Sound/CoreBody.lean` links this to `CoreRefuted`. `coreGeo env q := ⟨q + 2, U2, L⟩`;
`coreEnv env q` is `env` with `geo := coreGeo env q`, `k := q` (so that the landed
`stateBox`, `cfg`, `stateBox_leafState` apply with `q` free points; `Scalars.core`,
`RootTablesOK.core`). **The semantic target**:

```lean
theorem coreRefuted_of_stEmpty (hS : Scalars env g.U) (hT : RootTablesOK env g k)
    (hLe : ((env.geo.L : ℕ) : ℤ) ≤ g.L) {Q : Finset ℕ} (hQ : ∀ v ∈ Q, v < (pool g).length)
    (hq0 : 0 < Q.card) (hq : Q.card ≤ 14) {st : State}
    (hst : ∀ i, i < Q.card + 2 → getFast st i = leafSlot env Q i)
    (hempty : StEmpty (coreGeo env Q.card) st) :
    CoreRefuted g ((Q.sort (· ≤ ·)).map (poolCell g))
```

with the variants `coreRefuted_of_goodR` (from `GoodR (coreGeo env Q.card) (VM.run st st stack
deps)`) and `coreRefuted_of_accepted` (an accepted word list of the existing `vmStep env
(coreGeo env Q.card)` from `leafState env Q`, words restricted by `RefOp`).
`rootBox_closed_of_core` composes it with `boxClosed_of_core_finset`.

Only the first `q + 2` slots of the start state are read; slots `q + 2 … 15` are arbitrary.

## 4. n = 13 (`N13Bridge`)

```lean
theorem chunkTables13 : ChunkTablesOK env13 U13 z13 S13
def LeafAccepted13 (P : Finset ℕ) : Prop :=
  ∃ deps code, verifyFrom env13 (leafState env13 P) deps code = true ∧
    BoxListCovered (BoxCovered env13) deps
def CoreClosed13 (P : Finset ℕ) : Prop :=
  ∃ (Q : Finset ℕ) (gt : ℕ → ℕ), (∀ v ∈ Q, v < 30) ∧ (gt = id ∨ gt ∈ poolMaps grid13) ∧
    Q.image gt ⊆ P ∧ CoreRefuted grid13 ((Q.sort (· ≤ ·)).map (poolCell grid13))
theorem cover13_of_rootLayer
    (h : ∀ P avail : Finset ℕ,
      Visit (PoolCompat grid13) (poolMaps grid13) 11 (Finset.range 30) P avail → P.card = 11 →
        LeafAccepted13 P ∨ CoreClosed13 P) : Cover13
```

`n13_of_rootLayer` has the same hypothesis and the conclusion of `N13Cert.n13_conditional`.
`leafChunk_closed13` and `coreClosed13_closed` close the two disjuncts.
`coreRefuted13_of_stEmpty`, `coreRefuted13_of_goodR`, `coreRefuted13_of_accepted` are the
n = 13 instances of section 3 (`Q.card ≤ 14`, `v < 30`).

`chunkTables13` is checked by `decide +kernel` on `chunkTablesCheck env13 U13 Fs13` (six
frames, `6 · 4 · 11` local-table boxes against `F13`, scalars, cone constants) plus
`env13_L : ((env13.geo.L : ℕ) : ℤ) = L13` and `cutoff13`.

Tamper copies (`lake build N13Bridge.Tamper13`, not in the default build):

| copy | change | result |
|------|--------|--------|
| `env13_tFlo` | frame 0, `T[0][0]`, entry 0: `x_lo - 1` (618430683 → 618430682) | check `= false` |
| `env13_tFhi` | frame 0, `T[0][0]`, entry 0: `y_hi + 1` (510115377 → 510115378) | check `= false` |
| `env13_tSU` | `SU + 1` | check `= false`, `¬ ChunkTablesOK` |
| `env13_tU2` | `U2 + 1` | check `= false`, `¬ ChunkTablesOK` |
| `env13_tS` | `S + 1` | check `= false`, `¬ ChunkTablesOK` |
| `env13_tL` | `L + 1` | `≠ L13` |

## 5. What remains for the n = 13 bridge once M5b lands

1. **Root layer with closures.** Prove the hypothesis of `cover13_of_rootLayer` for the Lean
   root layer: from acceptance of the n = 13 program, every `Visit` state `P` with
   `P.card = 11` is an emitted leaf with an accepted chunk and covered dependencies
   (`LeafAccepted13 P`, as in `cover12_of_programAccepted`) or lies under a prefix closed by a
   `CTRL/CORE` word, i.e. there are a core `Q` and `gt ∈ {id} ∪ poolMaps grid13` with
   `Q.image gt ⊆ P` and the body of `Q` accepted (`CoreClosed13 P` through item 2). The loop
   invariant of `N101213RootSound` needs a third alternative for closed prefixes; the
   monotonicity "a closed prefix closes every extension" is already inside
   `boxClosed_of_core_finset` (only `Q.image gt ⊆ P` is asked of the final state).
2. **Core-body runner soundness.** For M5b's runner on core `Q` (`q = Q.card`), show
   `GoodR (coreGeo env13 q) (VM.run st st [] deps)` at its start state and
   `getFast st i = leafSlot env13 Q i` for `i < q + 2`; then `coreRefuted13_of_goodR` applies.
   Three routes, by how the runner is defined:
   - it folds the existing `vmStep env13 (coreGeo env13 q)` and rejects ops 2, 6, 7:
     `coreRefuted13_of_accepted` applies as it stands;
   - it has its own step function whose words reuse `execNarrow`, `execEmpty`, `execSplit`,
     `execFFin`: give each word a `RunOutcome` / `FarOutcome` (the landed `execNarrow_step`,
     `execEmpty_word`, `execSplit_word`, `execFFin_word` do this) and fold
     `goodR_run_of_outcome` / `goodR_far_of_outcome`;
   - `FTERM` is the expected difference: ISA 4.10 decodes `FTERM.code` with the size's
     `n = 13` and then requires `i < j < q + 2`, while `execFTerm (coreGeo env13 q)` decodes
     with `q + 2`. A runner following the ISA needs one new lemma, `FTermWord (coreGeo env13 q)`
     for its `FTERM`, from the landed `farkasLower_spec` / `farkasUpper_spec` (they are stated
     for arbitrary `i`, `j` below the point count, `i ≠ j` in the lower form), as in the
     landed `execFTerm_word`.
   `FFIN` needs nothing new: `farkasOk` sums over all 16 slots and `FTermWord` keeps the
   coefficients of slots `≥ q + 2` zero (`CoefZero`).
3. **Assembly.** `n13_main` from `n13_of_rootLayer`, the replay result for the n = 13 program
   and items 1, 2.

## 6. Risks

- **Statement mismatch with M5b.** `CoreClosed13` fixes one reading of ISA 6.5: the core is a
  set of pool indices, its cell list is the increasing list of indices mapped by `poolCell`,
  and `g_t` acts on pool indices as `poolMap grid13 rho_t`. If M5b stores cores as cell lists
  or applies `g_t` to cells, use `boxClosed_of_core` (list form) or
  `CoreRefuted.sort_image` / `CoreRefuted.boxClosed_of_subset` (cell form) instead; all are
  proved.
- **Core start state.** `coreRefuted_of_stEmpty` asks for agreement with `leafSlot env13 Q` on
  the first `q + 2` slots. If M5b builds the core box by another function, a slot-wise
  equality lemma is needed (the analogue of `getFast_leafState`).
- **`env13` regenerated.** `chunkTables13`, `rootTablesOK13` and the tamper constants are
  about the landed `N101213VM/Env13.lean`. If M5b regenerates `env13` (for instance to add
  core tables), `Tables13` rebuilds unchanged as long as the frames and scalars keep their
  values, but the two literal values in `Tamper13` would have to be re-read.
- **Cutoff.** The link between the VM's `L` and the mathematical cutoff is
  `env13_L : ((env13.geo.L : ℕ) : ℤ) = L13` with `cutoff13 : (L13 : ℝ) ≤ U13² / z13`;
  `CoreRefuted grid13` quantifies over all `s ≥ grid13.L = L13`, which includes every
  `s ≥ U13² / z13`. A core body run with a different `L` would need its own link.
- **Point count.** All core lemmas need `q + 2 ≤ 16`, i.e. `q ≤ 14`; n = 13 has `q ≤ 11`.
- **Tamper copies** show sensitivity of the table check for the listed entries only, as in M3c.
- **Scope of this milestone.** `cover13_of_rootLayer` is conditional; nothing here asserts
  `Cover13` or the n = 13 theorem.

## 7. Gates

Host: macOS, shared with other workers (load averages high throughout).

| Gate | Result |
|------|--------|
| Clean build `lake build N13Bridge N13Bridge.Tamper13` (7 new modules rebuilt) | success, 5298 jobs |
| Wall time / peak RSS | 10.34 s / 1,459,159,040 B (`/usr/bin/time -l`, `LEAN_NUM_THREADS=6`) |
| Load averages before / after | 18.66 25.57 22.63 / 17.47 24.97 22.47 |
| Warnings | 0 |
| Forbidden tokens (word match, all new `.lean` files) | none |
| Lines > 120 characters; docstring lines starting with a declaration keyword | none |
| `module` header in every new file | yes |
| Env-wide axiom sweep (18,394 constants declared, 49,942 reached) | see below |
| `git diff --stat research/n10-12-13-lean4` | `lakefile.toml` only (3 insertions) |

Env-wide sweep (imports `N13Bridge`, `N13Bridge.Tamper13`, `N12Final`, `N101213Sound.Tamper12`;
libraries `N13Bridge`, `N13Cert`, `N101213Sound`, `N12Final`, `N101213RootSound`, `N101213VM`,
`N12Replay`, `N101213Core`, `N12Cert`, `N10Cert`):

```
axioms reached: [Quot.sound, Classical.choice, propext]
```

Per-declaration sweep of the M5c-pre modules: 136 constants (107 theorems), axiom sets
`[propext, Classical.choice, Quot.sound]` (86), `[propext, Quot.sound]` (16), `[propext]` (15),
none (19).

```
'N101213Core.CoreRefuted.boxClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.CoreRefuted.map_rho' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.CoreRefuted.sort_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxClosed_of_core_finset' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.goodR_vmStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.stEmpty_of_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.coreRefuted_of_stEmpty' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.coreRefuted_of_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Sound.rootBox_closed_of_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Bridge.chunkTables13' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Bridge.cover13_of_rootLayer' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Bridge.n13_of_rootLayer' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Bridge.coreRefuted13_of_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Bridge.env13_tFlo_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Bridge.env13_tSU_not_ok' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Bridge.env13_tL_ne' does not depend on any axioms
```
