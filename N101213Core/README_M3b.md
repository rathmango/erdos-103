# N101213Core — Milestone M3b report (root cells, `V₄` root cover, DFS rules)

Status: **[L-PROBE]** — compiled and axiom-checked by the author only; not independently audited.

M3b adds the real-number half of the `V₄` root cover, generic in the grid parameters and in the
number `k` of free points, and the soundness of the two pruning rules of the root-layer search
(`gen_n10_12_13/ISA.md`, Sections 2 and 6.1). Three new files in `N101213Core/`, one new file in
each of `N12Cert/`, `N10Cert/`, `N13Cert/`. Nothing in `N101213VM` is created, edited or
imported; no VM or mask encoding is assumed. All statements are about natural cell ids, finite
sets of naturals and increasing lists of naturals.

## Acceptance gates

| Gate | Result |
|---|---|
| `lake build N101213Core N12Cert N10Cert N13Cert` from scratch | `Build completed successfully (5315 jobs).` |
| Warnings / errors | 0 / 0 (72 modules of the four libraries rebuilt) |
| Wall time / CPU (user) time / peak RSS | 327.3 s / 332.4 s / 2,951,364,608 bytes (load average 38–41) |
| Forbidden tokens (6 new Lean files and all 72 files of the four libraries) | 0 hits |
| Lines ≤ 120 characters, `module` headers, files ≤ 10k lines | yes (longest new file 657 lines) |
| Frozen paths and existing files | see "Changes to existing files" |
| Environment-wide axiom sweep | `[propext, Classical.choice, Quot.sound]` only |
| Root cover stated generically and instantiated for `n = 12, 10, 13` | `root_cover`, `root_cover12/10/13` |

Lake of this toolchain has no `-j` option; the build ran with `LEAN_NUM_THREADS=6`.

Axiom sweep: one traversal from all 2051 constants declared in the four libraries (31,882
constants reached) meets exactly the three axioms above. The per-declaration sweep of the 346
constants of the six M3b modules (266 theorems): 144 use all three, 42 use
`[propext, Quot.sound]`, 90 use `[propext]`, 70 use none.

### Changes to existing files

Additions only: three `public import` lines appended to `N101213Core.lean`, and one
`public import N1xCert.RootCover` line appended to each of `N12Cert.lean`, `N10Cert.lean`,
`N13Cert.lean`. No existing declaration, statement or proof is changed; `lakefile.toml` is
unchanged; `git diff c362494 --stat` shows no other existing file.

## File map

| File | Lines | Content |
|---|---|---|
| `N101213Core/DFSRules.lean` | 461 | `LexLt`, `MinLex`, count rule, symmetry rule, `Visit`, transport |
| `N101213Core/Cells.lean` | 501 | `Grid`, `cellBox`, `BoxCompat`, `ValidCell`, `pool`, `rho1/2/3` |
| `N101213Core/RootCover.lean` | 657 | point-to-cell lemma, `RootCells`, `root_cover`, bridging theorems |
| `N12Cert/RootCover.lean` | 105 | instance `grid12`, pool of 28 cells, `root_cover12`, `cover12_of_*` |
| `N10Cert/RootCover.lean` | 109 | instance `grid10`, pool of 28 cells, `root_cover10`, `cover10_of_*` |
| `N13Cert/RootCover.lean` | 109 | instance `grid13`, pool of 30 cells, `root_cover13`, `cover13_of_*` |
| `gen_n10_12_13/m3b_root_probe.py` | 193 | Python probe of pools, canonical cliques, pruned search |

`DFSRules.lean` imports only Mathlib (finite sets); `Cells.lean` imports `Global.lean`;
`RootCover.lean` imports both. The per-size files contain 10 `decide +kernel` checks each
(integer arithmetic on at most 36 cells; `lake env lean` on one file: 1.1 s CPU, 1.4 GB peak RSS).

## 1. Cells (`Cells.lean`)

Coordinates are unshifted and signed, as in `IntBox`. `nx = 4` is fixed.

```lean
structure Grid where
  U : Int
  ny : ℕ
  L : Int

def Grid.DX (g : Grid) : Int := g.U / 4
def Grid.DY (g : Grid) : Int := 7 * g.U / (4 * (g.ny : Int))
def Grid.YMAX (g : Grid) : Int := 7 * g.U / 8

structure Grid.WF (g : Grid) : Prop where
  U_pos : 0 < g.U
  ny_pos : 0 < g.ny
  dvd_DX : 4 ∣ g.U
  dvd_DY : 4 * (g.ny : Int) ∣ 7 * g.U
  dvd_YMAX : 8 ∣ 7 * g.U

def cellId (ny ix iy : ℕ) : ℕ := ny * ix + iy

def cellBox (g : Grid) (c : ℕ) : IntBox :=
  ⟨((c / g.ny : ℕ) : Int) * g.DX, (((c / g.ny : ℕ) : Int) + 1) * g.DX,
    -g.YMAX + ((c % g.ny : ℕ) : Int) * g.DY, -g.YMAX + (((c % g.ny : ℕ) : Int) + 1) * g.DY⟩

def BoxCompat (U L : Int) (P Q : IntBox) : Prop :=
  gapSq P Q ≤ U ^ 2 ∧ L ≤ reachSq P Q

def CellCompat (g : Grid) (a b : ℕ) : Prop :=
  BoxCompat g.U g.L (cellBox g a) (cellBox g b)

def ValidCell (g : Grid) (c : ℕ) : Prop :=
  c < 4 * g.ny ∧ BoxCompat g.U g.L (cellBox g c) (IntBox.point 0 0) ∧
    BoxCompat g.U g.L (cellBox g c) (IntBox.point g.U 0)

def pool (g : Grid) : List ℕ :=
  (List.range (4 * g.ny)).filter fun c => decide (ValidCell g c)

def rho1 (ny c : ℕ) : ℕ := cellId ny (3 - c / ny) (c % ny)
def rho2 (ny c : ℕ) : ℕ := cellId ny (c / ny) (ny - 1 - c % ny)
def rho3 (ny c : ℕ) : ℕ := rho1 ny (rho2 ny c)
def rhoList (ny : ℕ) : List (ℕ → ℕ) := [rho1 ny, rho2 ny, rho3 ny]
```

`gapSq` and `reachSq` are the existing definitions of `Interval.lean`. From `Grid.WF`:
`4 * DX = U`, `4 * ny * DY = 7 * U`, `8 * YMAX = 7 * U`, `2 * YMAX = ny * DY`, and `DX`, `DY`,
`YMAX` are positive. `BoxCompat`, `CellCompat` and `ValidCell` are decidable.

The `V₄` maps are the box flips of `Global.lean`, and they preserve compatibility and validity:

```lean
theorem cellBox_rho1 {g : Grid} (h : g.WF) {c : ℕ} (hc : c < 4 * g.ny) :
    cellBox g (rho1 g.ny c) = (cellBox g c).flipX g.U
theorem cellBox_rho2 {g : Grid} (h : g.WF) (c : ℕ) :
    cellBox g (rho2 g.ny c) = (cellBox g c).flipY

theorem cellCompat_rho1 {g : Grid} (h : g.WF) {a b : ℕ} (ha : a < 4 * g.ny)
    (hb : b < 4 * g.ny) : CellCompat g (rho1 g.ny a) (rho1 g.ny b) ↔ CellCompat g a b
theorem cellCompat_rho2 {g : Grid} (h : g.WF) (a b : ℕ) :
    CellCompat g (rho2 g.ny a) (rho2 g.ny b) ↔ CellCompat g a b
theorem cellCompat_rho3 {g : Grid} (h : g.WF) {a b : ℕ} (ha : a < 4 * g.ny)
    (hb : b < 4 * g.ny) : CellCompat g (rho3 g.ny a) (rho3 g.ny b) ↔ CellCompat g a b

theorem ValidCell.rho1 {g : Grid} (h : g.WF) {c : ℕ} (hv : ValidCell g c) :
    ValidCell g (rho1 g.ny c)
theorem ValidCell.rho2 {g : Grid} (h : g.WF) {c : ℕ} (hv : ValidCell g c) :
    ValidCell g (rho2 g.ny c)
theorem ValidCell.rho3 {g : Grid} (h : g.WF) {c : ℕ} (hv : ValidCell g c) :
    ValidCell g (rho3 g.ny c)
```

Also in this file: the group relations on ids in range (`rho1_rho1`, `rho2_rho2`, `rho2_rho1`,
`rho3_rho3`, `rho1_rho3`, `rho2_rho3`, `rho3_rho1`, `rho3_rho2`), `mem_pool`
(`c ∈ pool g ↔ ValidCell g c`), `pool_pairwise` (the pool is strictly increasing), symmetry of
compatibility (`BoxCompat.symm`), and the pool-index view used by the search:

```lean
def poolCell (g : Grid) (v : ℕ) : ℕ := (pool g).getD v 0
def poolIdx (g : Grid) (c : ℕ) : ℕ := (pool g).idxOf c
def poolMap (g : Grid) (ρ : ℕ → ℕ) (v : ℕ) : ℕ := poolIdx g (ρ (poolCell g v))
def PoolCompat (g : Grid) (v w : ℕ) : Prop := CellCompat g (poolCell g v) (poolCell g w)
```

with `poolCell_poolIdx` (`poolCell g (poolIdx g c) = c` for a valid `c`), `poolIdx_lt`,
`validCell_poolCell`, `poolCell_lt_poolCell` (pool index `↦` cell id is strictly increasing) and
`poolCell_injOn`.

For the VM encoding (naturals shifted by `S = 2U`, truncated subtraction):

```lean
theorem gap1_add_right (S a0 a1 b0 b1 : Int) :
    gap1 (a0 + S) (a1 + S) (b0 + S) (b1 + S) = gap1 a0 a1 b0 b1
theorem reach1_add_right (S a0 a1 b0 b1 : Int) :
    reach1 (a0 + S) (a1 + S) (b0 + S) (b1 + S) = reach1 a0 a1 b0 b1
theorem gap1_natCast (a b c d : ℕ) :
    gap1 (a : Int) (b : Int) (c : Int) (d : Int) = ((max (a - d) (c - b) : ℕ) : Int)
theorem reach1_natCast {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) :
    reach1 (a : Int) (b : Int) (c : Int) (d : Int) = ((max (b - c) (d - a) : ℕ) : Int)
```

## 2. Point-to-cell lemma (`RootCover.lean`)

`freeIdx t : Fin (k + 2)` is the index `t + 2` of the free point number `t : Fin k`.

```lean
theorem Admissible.coord_bounds {k : ℕ} {U : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    (hU : 0 < U) (hX : Admissible U s X) (i : Fin (k + 2)) :
    0 ≤ (X i).1 ∧ (X i).1 ≤ (U : ℝ) ∧ 4 * (X i).2 ^ 2 ≤ 3 * (U : ℝ) ^ 2
theorem Admissible.abs_y_lt {k : ℕ} {g : Grid} (hg : g.WF) {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    (hX : Admissible g.U s X) (i : Fin (k + 2)) :
    -(g.YMAX : ℝ) < (X i).2 ∧ (X i).2 < (g.YMAX : ℝ)
```

(`4·y² ≤ 3·U²` is `|y| ≤ (√3/2)·U`; the strict bound uses `3/4 < 49/64`.)

Points on cell boundaries lie in two or four cells. The choice is the lowest id:

```lean
noncomputable def cellOf (g : Grid) (p : ℝ × ℝ) : ℕ :=
  if h : ∃ c, c < 4 * g.ny ∧ InBox (cellBox g c) p then Nat.find h else 0

theorem cellOf_le {g : Grid} {p : ℝ × ℝ} {c : ℕ} (hc : c < 4 * g.ny)
    (hp : InBox (cellBox g c) p) : cellOf g p ≤ c
```

With `variable {k : ℕ} {g : Grid} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}`:

```lean
theorem inBox_cellOf (hg : g.WF) (hX : Admissible g.U s X) (i : Fin (k + 2)) :
    cellOf g (X i) < 4 * g.ny ∧ InBox (cellBox g (cellOf g (X i))) (X i)
theorem validCell_cellOf (hg : g.WF) (hX : Admissible g.U s X) (hL : (g.L : ℝ) ≤ s)
    {i : Fin (k + 2)} (h0 : i ≠ 0) (h1 : i ≠ 1) : ValidCell g (cellOf g (X i))
theorem cellOf_ne_of_ne (hg : g.WF) (hdiag : g.DX ^ 2 + g.DY ^ 2 < g.L)
    (hX : Admissible g.U s X) (hL : (g.L : ℝ) ≤ s) {i j : Fin (k + 2)} (hij : i ≠ j) :
    cellOf g (X i) ≠ cellOf g (X j)
theorem cellCompat_cellOf (hg : g.WF) (hX : Admissible g.U s X) (hL : (g.L : ℝ) ≤ s)
    {i j : Fin (k + 2)} (hij : i ≠ j) : CellCompat g (cellOf g (X i)) (cellOf g (X j))
```

The same three facts hold for *any* containing cells, not only the chosen ones
(`validCell_of_inBox`, `not_inBox_same_cell`, `boxCompat_of_inBox`); the root cover uses this
form, so it never needs the choice to commute with the flips.

## 3. Root cover (`RootCover.lean`)

```lean
structure RootCells (g : Grid) (k : ℕ) (C : List ℕ) : Prop where
  length : C.length = k
  sorted : C.Pairwise (· < ·)
  valid : ∀ c ∈ C, ValidCell g c
  compat : C.Pairwise (CellCompat g)
  canon : MinLex (rhoList g.ny) C.toFinset

def rootBox (g : Grid) {k : ℕ} (C : List ℕ) (i : Fin (k + 2)) : IntBox :=
  if i.val = 0 then IntBox.point 0 0
  else if i.val = 1 then IntBox.point g.U 0
  else cellBox g (C.getD (i.val - 2) 0)

theorem root_cover {k : ℕ} {g : Grid} (hg : g.WF) (hdiag : g.DX ^ 2 + g.DY ^ 2 < g.L) {s : ℝ}
    (hs : (g.L : ℝ) ≤ s) {X : Fin (k + 2) → ℝ × ℝ} (hX : Admissible g.U s X) :
    ∃ (X' : Fin (k + 2) → ℝ × ℝ) (C : List ℕ), GridEquiv X X' ∧ Admissible g.U s X' ∧
      RootCells g k C ∧ InBoxes (rootBox g C) X'
```

`rootBox_freeIdx : rootBox g C (freeIdx t) = cellBox g (C.getD t.val 0)`, so
`InBoxes (rootBox g C) X'` says that the free point `t + 2` lies in the cell `C[t]` and the
anchors are `(0, 0)` and `(U, 0)`.

Proof outline. (i) `cellsOf_cellOf`: the cells `f t = cellOf g (X (t + 2))` contain the free
points. (ii) `exists_v4_minLex`: one of `C`, `ρ1(C)`, `ρ2(C)`, `ρ3(C)` passes `MinLex`, namely
the `LexLt`-least set of the orbit (`exists_minLex_of_closed`; the orbit is closed by the group
relations). (iii) The corresponding image `X`, `flipX U X`, `flipY X` or `flipX U (flipY X)` is
admissible and `GridEquiv` to `X` by the existing `Admissible.flipX/flipY` and
`gridEquiv_flipX/flipY`; its free points lie in the cells `ρ ∘ f` by `cellsOf_flipX`,
`cellsOf_flipY` (which use `cellBox_rho1`, `cellBox_rho2`). (iv) The new assignment is injective,
valid and pairwise compatible because the image is admissible (Section 2, any containing cell).
(v) `exists_sorted_relabel`: `Tuple.sort` gives a permutation of the free points making the
cells strictly increasing; it is extended to `Fin (k + 2)` fixing the anchors (`liftPerm`), and
`Admissible.relabel`, `gridEquiv_relabel` transport admissibility.

The full-orbit rule in its literal form:

```lean
def LexLt (A B : Finset ℕ) : Prop :=
  ∃ e ∈ A, e ∉ B ∧ ∀ x, x < e → (x ∈ A ↔ x ∈ B)

def MinLex (gs : List (ℕ → ℕ)) (C : Finset ℕ) : Prop :=
  ∀ g ∈ gs, C.image g ≠ C → LexLt C (C.image g)

theorem lexLt_iff_min_symmDiff {A B : Finset ℕ} :
    LexLt A B ↔ ∃ h : (A ∆ B).Nonempty, (A ∆ B).min' h ∈ A
theorem minLex_iff_min_symmDiff {gs : List (ℕ → ℕ)} {C : Finset ℕ} :
    MinLex gs C ↔ ∀ g ∈ gs, ∀ h : (C ∆ C.image g).Nonempty, (C ∆ C.image g).min' h ∈ C
```

Non-vacuity: `exists_rootCells` shows `∃ C, RootCells g k C` whenever a candidate with squared
distances in `[1, z]` exists and `L ≤ U² / z` (the cells of a normalized minimiser).

## 4. DFS rules (`DFSRules.lean`)

All statements are about `Finset ℕ` and arbitrary maps `ℕ → ℕ`.

```lean
theorem count_rule {M C nxt : Finset ℕ} (hMC : M ⊆ C) (hsub : C \ M ⊆ nxt) :
    C.card - M.card ≤ nxt.card
theorem count_rule_prune {M C nxt : Finset ℕ} {k : ℕ} (hlt : nxt.card < k - M.card)
    (hMC : M ⊆ C) (hC : C.card = k) (hsub : C \ M ⊆ nxt) : False

def SymPruned (gs : List (ℕ → ℕ)) (M : Finset ℕ) (v : ℕ) : Prop :=
  ∃ g ∈ gs, ∃ e ∈ (M.image g \ M).filter (· < v),
    (∀ x ∈ (M.image g \ M).filter (· < v), e ≤ x) ∧ (M \ M.image g).filter (· < e) = ∅

theorem symmetry_rule {g : ℕ → ℕ} {M C : Finset ℕ} {v e : ℕ} (hMC : M ⊆ C)
    (hnew : ∀ c ∈ C, c ∉ M → v < c) (he : e ∈ M.image g) (heM : e ∉ M) (hev : e < v)
    (hbelow : ∀ x ∈ M, x < e → x ∈ M.image g) : LexLt (C.image g) C
theorem not_minLex_of_symPruned {gs : List (ℕ → ℕ)} {M C : Finset ℕ} {v : ℕ}
    (hp : SymPruned gs M v) (hMC : M ⊆ C) (hnew : ∀ c ∈ C, c ∉ M → v < c) : ¬ MinLex gs C
theorem symPruned_full_iff {gs : List (ℕ → ℕ)} {M : Finset ℕ} {v : ℕ} (hv : ∀ x ∈ M, x ≤ v)
    (hinj : ∀ g ∈ gs, Set.InjOn g ↑M) : SymPruned gs M v ↔ ¬ MinLex gs M
```

In `ISA.md` Section 6.1: `M = P ∪ {v}`, `|M| = d + 1`, `need = k - d`; the count rule skips `v`
if `popcount(nxt) < need - 1 = k - |M|` (`count_rule_prune`); `SymPruned` is rule 2 word for
word (`E = (g(M) \ M) ∩ [0, v)`, `e = min E`, `(M \ g(M)) ∩ [0, e) = ∅`);
`symPruned_full_iff` is "at full depth rule 2 is exactly the `min_lex` test".

The two invariants of the scan, and an abstract search that prunes only by the two rules:

```lean
theorem scan_guard {P C avail : Finset ℕ} {v : ℕ} (hPC : P ⊆ C) (havail : C \ P ⊆ avail)
    (hmin : ∀ c ∈ C \ P, v ≤ c) : C.card - P.card ≤ (avail.filter (v ≤ ·)).card
theorem avail_step {R : ℕ → ℕ → Prop} [DecidableRel R] {P C avail : Finset ℕ} {v : ℕ}
    (hclique : ∀ a ∈ C, ∀ b ∈ C, a < b → R a b) (havail : C \ P ⊆ avail) (hv : v ∈ C \ P)
    (hmin : ∀ c ∈ C \ P, v ≤ c) :
    C \ insert v P ⊆ avail.filter fun w => v < w ∧ R v w

inductive Visit (R : ℕ → ℕ → Prop) [DecidableRel R] (gs : List (ℕ → ℕ)) (k : ℕ)
    (pool : Finset ℕ) : Finset ℕ → Finset ℕ → Prop
  | root : Visit R gs k pool ∅ pool
  | child {P avail : Finset ℕ} {v : ℕ} : Visit R gs k pool P avail → v ∈ avail →
      k - P.card ≤ (avail.filter (v ≤ ·)).card →
      ¬ (avail.filter fun w => v < w ∧ R v w).card < k - P.card - 1 →
      ¬ SymPruned gs (insert v P) v →
      Visit R gs k pool (insert v P) (avail.filter fun w => v < w ∧ R v w)

theorem visit_complete_full {R : ℕ → ℕ → Prop} [DecidableRel R] {gs : List (ℕ → ℕ)} {k : ℕ}
    {pool C : Finset ℕ} (hpool : C ⊆ pool) (hcard : C.card = k)
    (hclique : ∀ a ∈ C, ∀ b ∈ C, a < b → R a b) (hcanon : MinLex gs C) :
    ∃ avail, Visit R gs k pool C avail
```

The three premises of `Visit.child` after `v ∈ avail` are, in this order: the loop guard
`popcount(tmp) ≥ need` with `tmp = avail ∩ [v, ∞)`, "not skipped by the count rule" and "not
skipped by the symmetry rule"; the new `avail` is `nxt = tmp ∩ compat(v)` after removing `v`.

Transport between cell ids and pool indices:

```lean
theorem minLex_image_iff {φ : ℕ → ℕ} {S : Finset ℕ}
    (hφ : ∀ x ∈ S, ∀ y ∈ S, x < y → φ x < φ y) {gs ρs : List (ℕ → ℕ)}
    (hrel : List.Forall₂ (fun g ρ => (∀ x ∈ S, g x ∈ S) ∧ ∀ x ∈ S, ρ (φ x) = φ (g x)) gs ρs)
    {C : Finset ℕ} (hC : C ⊆ S) : MinLex ρs (C.image φ) ↔ MinLex gs C
```

## 5. Instances (`N12Cert/RootCover.lean`, `N10Cert/RootCover.lean`, `N13Cert/RootCover.lean`)

| | `n = 12` | `n = 10` | `n = 13` |
|---|---|---|---|
| grid | `grid12 = ⟨U12, 8, L12⟩` | `grid10 = ⟨U10, 8, L10⟩` | `grid13 = ⟨U13, 9, L13⟩` |
| `k` | 10 | 8 | 11 |
| `DX` | 8388608 | 8388608 | 75497472 |
| `DY` | 7340032 | 7340032 | 58720256 |
| `YMAX` | 29360128 | 29360128 | 264241152 |
| `L − (DX² + DY²)` | 8775789787168 | 21720889223053 | 36107946587631 |
| pool size | 28 | 28 | 30 |
| cells outside the pool | 3, 4, 27, 28 | 3, 4, 27, 28 | 0, 4, 8, 27, 31, 35 |

Per size, by `decide +kernel` unless noted: `gridN_DX`, `gridN_DY`, `gridN_YMAX` (the values
above), `gridN_wf : gridN.WF` (the divisibility hypotheses `4 ∣ U`, `4·ny ∣ 7U`, `8 ∣ 7U`),
`gridN_diag : gridN.DX ^ 2 + gridN.DY ^ 2 < gridN.L`, `poolN` (the pool as an explicit list) and
`poolN_length`. Then, without further computation:

```lean
theorem root_cover12 {s : ℝ} (hs : (L12 : ℝ) ≤ s) {X : Fin 12 → ℝ × ℝ}
    (hX : Admissible (k := 10) U12 s X) :
    ∃ (X' : Fin 12 → ℝ × ℝ) (C : List ℕ), GridEquiv X X' ∧ Admissible (k := 10) U12 s X' ∧
      RootCells grid12 10 C ∧ InBoxes (rootBox grid12 C) X'

theorem cover12_of_rootCells
    (hclosed : ∀ C : List ℕ, RootCells grid12 10 C →
      BoxClosed (k := 10) U12 z12 S12 (rootBox grid12 C)) : Cover12

theorem cover12_of_visit
    (hclosed : ∀ P avail : Finset ℕ,
      Visit (PoolCompat grid12) (poolMaps grid12) 10 (Finset.range 28) P avail → P.card = 10 →
        ∀ C : List ℕ, C.Pairwise (· < ·) → C.toFinset = P.image (poolCell grid12) →
          BoxClosed (k := 10) U12 z12 S12 (rootBox grid12 C)) : Cover12
```

and the same for `n = 10` (`k = 8`, `Finset.range 28`) and `n = 13` (`k = 11`,
`Finset.range 30`). `n12_of_rootCells`, `n12_of_visit` (and the `n10_`, `n13_` versions) compose
these with `n12_conditional` (`n10_conditional`, `n13_conditional`). `exists_rootCells12/10/13`
are the non-vacuity statements.

## Bridging contract for the VM side

`CoverN` is the hypothesis of `nN_conditional`. M3b reduces it to a statement about root boxes:

```lean
theorem boxCover_of_rootCells {k : ℕ} {g : Grid} (hg : g.WF)
    (hdiag : g.DX ^ 2 + g.DY ^ 2 < g.L) {z : ℝ} (S : Fin (k + 2) → ℝ × ℝ)
    (hL : (g.L : ℝ) ≤ (g.U : ℝ) ^ 2 / z)
    (hclosed : ∀ C : List ℕ, RootCells g k C → BoxClosed g.U z S (rootBox g C)) :
    ∀ (s : ℝ) (X : Fin (k + 2) → ℝ × ℝ), (g.U : ℝ) ^ 2 / z ≤ s → Admissible g.U s X →
      ∃ X', GridEquiv X X' ∧ Admissible g.U s X' ∧
        ∃ B : Fin (k + 2) → IntBox, InBoxes B X' ∧ BoxClosed g.U z S B

def poolMaps (g : Grid) : List (ℕ → ℕ) := (rhoList g.ny).map (poolMap g)

theorem RootCells.visit {k : ℕ} {g : Grid} (hg : g.WF) {C : List ℕ} (hC : RootCells g k C) :
    ∃ P avail : Finset ℕ,
      Visit (PoolCompat g) (poolMaps g) k (Finset.range (pool g).length) P avail ∧
        P.card = k ∧ P.image (poolCell g) = C.toFinset
```

`boxCover_of_visit` combines the two (statement as in `cover12_of_visit`, generic in `g`, `k`).
`poolMaps_lt` and `poolMaps_injOn` state that each induced map sends `Finset.range m` into
itself and is injective there (the hypothesis `hinj` of `symPruned_full_iff` for sets of pool
indices).

**The predicate the VM side must establish** (either form implies `CoverN`):

* *Cell-id form* (`coverN_of_rootCells`): for every list `C` with `RootCells gridN k C`, the
  box `rootBox gridN C` is `BoxClosed UN zN SN`.
* *Search form* (`coverN_of_visit`): for every state `(P, avail)` of
  `Visit (PoolCompat gridN) (poolMaps gridN) k (Finset.range m)` with `|P| = k`, the root box of
  the increasing list of the cells `poolCell gridN v`, `v ∈ P`, is `BoxClosed UN zN SN`.

A route to the search form from a concrete mask search with output list `Out`:

1. **Tables** (finite, `decide +kernel`, `m ≤ 30`): for `v, w < m` the VM's compatibility bit of
   `(v, w)` equals `PoolCompat gridN v w`; the VM's `g_t(v)` equals `poolMap gridN ρ_t v`; the
   VM's cell box of `v`, minus the shift `S = 2U` on both axes, is
   `cellBox gridN (poolCell gridN v)`, and the anchor boxes are `IntBox.point 0 0`,
   `IntBox.point U 0`. (`gap1_add_right`, `reach1_add_right`, `gap1_natCast`, `reach1_natCast`
   relate the VM's natural-number gap and reach to `gap1`, `reach1`.)
2. **Closure under `Visit`**: the set of states the VM search enters contains the root
   `(∅, full pool)` and is closed under `Visit.child`, i.e. whenever it enters `(P, avail)` and
   `v ∈ avail` satisfies the three premises (loop guard, not count-pruned, not
   symmetry-pruned), it enters `(P ∪ {v}, nxt)`. By induction on `Visit` every `Visit` state is
   entered, and every entered state with `|P| = k` is in `Out`. (If the VM prunes exactly by
   the two rules this is its loop invariant; `symPruned_full_iff` with `poolMaps_injOn` covers
   a separate `min_lex` re-check at the leaves.)
3. **Closed root boxes**: for every member of `Out`, the root box is `BoxClosed` (the tree
   layer: `BoxCovered ⇒ BoxClosed` with the `boxClosed_*` rules of `Global.lean`; for `n = 13`
   the narrowing sequence first, by `boxClosed_narrowX`, `boxClosed_narrowY`).

The cell-id form needs only: every `RootCells gridN k C` is the cell list of some member of
`Out` (completeness of the enumeration, however it is proved), and item 3.

## Cross-checks

`gen_n10_12_13/m3b_root_probe.py` (stdlib Python, 35 s) transcribes the definitions of
Sections 1, 3, 4 and reports, per size (`results/m3b_root_probe.json`, sha256 `d45690e7…bcdac`):

| | `n = 12` | `n = 10` | `n = 13` |
|---|---|---|---|
| pool size | 28 | 28 | 30 |
| compatible pairs | 324 | 324 | 405 |
| `k`-cliques | 299,728 | 246,246 | 4,534,920 |
| `min_lex`-canonical `k`-cliques | 75,114 | 61,726 | 1,133,982 |
| nodes of the pruned search | 170,508 | 109,013 | 2,283,126 |
| leaves of the pruned search | 75,114 | 61,726 | 1,133,982 |

The script asserts that the leaves of the pruned search are exactly the canonical cliques. The
`n = 12` count is the expected 75,114. The pools printed by the script are the lists proved in
`pool12`, `pool10`, `pool13`. These numbers are [L-PROBE]; no Lean proof depends on them.

**Optional in-kernel count for `n = 12`: measured, not included.** A direct executable count
over the Lean definitions (table of pool cells from `PoolCompat` and `poolMap`, enumeration of
all increasing cliques, mask form of the `min_lex` test) evaluates to 75114 with `#eval`. With
`decide +kernel`: the 28-entry table costs 1.7 s CPU; the count for cliques of size 4 costs
3.3 s CPU and 3.1 GB peak RSS; size 6 costs 25.5 s CPU and 7.6 GB peak RSS. Size 10 has about
nine times as many nodes as size 6 (1,136,803 against 127,717) and the memory grows with the node count, so the check is
not cheap and was left out, as the task allows. The prototype is not in the repository.

## `#print axioms`

Verbatim output for the main declarations (a file importing the four libraries):

```text
'N101213Core.LexLt.trans' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.lexLt_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.lexLt_iff_min_symmDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.minLex_iff_min_symmDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.exists_minLex_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.count_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.count_rule_prune' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.symmetry_rule' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.not_minLex_of_symPruned' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.symPruned_full_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.scan_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.avail_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.visit_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.visit_complete_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.minLex_image_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.cellBox_rho1' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.cellBox_rho2' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.cellCompat_rho1' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.cellCompat_rho2' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.cellCompat_rho3' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.ValidCell.rho1' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.ValidCell.rho2' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.ValidCell.rho3' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.gap1_natCast' depends on axioms: [propext, Quot.sound]
'N101213Core.reach1_natCast' depends on axioms: [propext, Quot.sound]
'N101213Core.Admissible.coord_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.Admissible.abs_y_lt' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.inBox_cellOf' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.validCell_cellOf' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.cellOf_ne_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.cellCompat_cellOf' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.exists_v4_minLex' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.exists_sorted_relabel' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.root_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxCover_of_rootCells' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.RootCells.visit' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxCover_of_visit' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.exists_rootCells' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.grid12_wf' depends on axioms: [propext]
'N12Cert.grid12_diag' depends on axioms: [propext]
'N12Cert.pool12' depends on axioms: [propext]
'N12Cert.pool12_length' depends on axioms: [propext]
'N12Cert.root_cover12' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.cover12_of_rootCells' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.cover12_of_visit' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.n12_of_visit' depends on axioms: [propext, Classical.choice, Quot.sound]
'N10Cert.grid10_wf' depends on axioms: [propext]
'N10Cert.grid10_diag' depends on axioms: [propext]
'N10Cert.pool10' depends on axioms: [propext]
'N10Cert.pool10_length' depends on axioms: [propext]
'N10Cert.root_cover10' depends on axioms: [propext, Classical.choice, Quot.sound]
'N10Cert.cover10_of_rootCells' depends on axioms: [propext, Classical.choice, Quot.sound]
'N10Cert.cover10_of_visit' depends on axioms: [propext, Classical.choice, Quot.sound]
'N10Cert.n10_of_visit' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Cert.grid13_wf' depends on axioms: [propext]
'N13Cert.grid13_diag' depends on axioms: [propext]
'N13Cert.pool13' depends on axioms: [propext]
'N13Cert.pool13_length' depends on axioms: [propext]
'N13Cert.root_cover13' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Cert.cover13_of_rootCells' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Cert.cover13_of_visit' depends on axioms: [propext, Classical.choice, Quot.sound]
'N13Cert.n13_of_visit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## What remains

* The VM-side bridge (items 1–3 of the contract) in `N101213VM` or a bridge library; nothing
  in M3b depends on it.
* The in-kernel count of canonical cliques (optional; see the measurement above). The VM's own
  root-layer search gives the same number once item 2 is proved.

## Risks and points an auditor should check

1. **Shift.** `rootBox` and `cellBox` are unshifted; the VM stores `v + 2U`. `BoxClosed` and
   `InBoxes` are stated for unshifted boxes (anchors at `(0, 0)` and `(U, 0)`), so the bridge
   must subtract the shift before it uses `coverN_of_*`.
2. **Tight margin at `n = 13`.** `L13 − (DX² + DY²) = 36107946587631`, 0.39 % of `L13`. The
   inequality is an integer fact checked by the kernel (`grid13_diag`); it depends on `ny = 9`.
3. **Boundary points.** `cellOf` (lowest id) is used only to start the proof of `root_cover`;
   the statement does not mention it. After a flip the proof uses the assignment `ρ ∘ f`, not
   a recomputed `cellOf`, so no equivariance of the choice is claimed or needed.
4. **`LexLt` versus list order.** `LexLt A B` is "the least element of `A △ B` is in `A`". For
   sets of equal size this is the lexicographic order of the increasing lists; `MinLex` only
   compares `C` with its images, which have the size of `C` when the maps are injective.
5. **`Visit` has no depth bound.** States with `|P| > k` exist formally; the contract
   quantifies only over `|P| = k`.
6. **Pool indices out of range.** `poolCell g v = 0` for `v ≥ m` and `poolIdx g c = m` for an
   invalid `c`; every statement restricts to `Finset.range m` or to valid cells.
7. **`PoolCompat` on the diagonal** is false (a cell is not compatible with itself because
   `DX² + DY² < L`). `Visit` uses the relation only on pairs `v < w`.
8. **Divisibility.** `4·ny ∣ 7U` does not imply `8 ∣ 7U` for odd `ny`; `Grid.WF` asks for both.
9. **Thread limit.** The build used `LEAN_NUM_THREADS=6` because Lake has no `-j` option here.
10. **Python probe.** The link between the Lean definitions and the Python transcription is by
    reading, except for the pools (kernel-checked literal lists) and the `#eval` count above.
