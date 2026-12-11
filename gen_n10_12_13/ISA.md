# Replay ISA for the n = 10, 12, 13 Lean VM (Erdős Problem #103)

Status: `[L-PROBE]` (Milestone M0 of Decision 017). Generic in `n ∈ {10, 12, 13}`.
This document is the single source for `emulate.py`. `compile.py` targets it.

M0b extension (Decision 018): the tree VM (section 4) is unchanged; regenerated covering
trees (`regen.py`) use only the existing tree ops. New in this revision: the **core-table
root layer** (`root_sweep = 2`, section 6.5), its word `CTRL/CORE` (section 3), **core
bodies** (section 4.10), the container `cores.bin` (section 8.4), two facts in the fact
index (section 7), and two harness-only facilities (section 9.1).

The VM is **witness-carrying and Nat-only**: every word is a natural number, every state
component is a natural number, and the checker uses only `+`, truncated `-` (written `∸`),
`*`, `=`, `≤`, `<`, `max`, `min` and fixed-width field extraction (`div`/`mod` by a power of
two when unpacking a word). It never takes a square root and never divides a data value.
Integer square roots used by the reference FBBT are supplied as operands and only squared.

Reference semantics: `gpu_certified/phase1/verify_exact_cert.py` (functions
`enumerate_canonical_roots_exact`, `sweep_row_2sweep_flat`, `propagate_5sweep_flat`,
`verify_cone_flat`, `verify_farkas_flat`, `verify_local_flat`, `verify_global_tree_exact`).

---

## 1. Geometry, units, shift

A normalised configuration has `n` points; point 0 is `(0, 0)`, point 1 is `(U, 0)`, points
`2 … n-1` are free. Grid unit: the diameter is `U`. Every pair distance squared lies in
`[L, U²]` (`L = L_n = ⌊U²/z_n*⌋`, so the true minimum distance squared is `≥ L`).

| n | U | L | ny | shift S = 2U | max shifted coord 3U |
| :-- | :-- | :-- | :-- | :-- | :-- |
| 12 | 2^25 = 33554432 | 133020603725856 | 8 | 67108864 | 100663296 (27 bits) |
| 10 | 2^25 = 33554432 | 145965703161741 | 8 | 67108864 | 100663296 (27 bits) |
| 13 | 9·2^25 = 301989888 | 9184044689683951 | 9 | 603979776 | 905969664 (30 bits) |

**Shift.** A reference coordinate `v` (x in `[0, U]`, y in `[-7U/8, 7U/8]`) is stored as
`v + S` on **both** axes, `S = 2U`. Then every stored coordinate lies in `[9U/8, 3U]`, and
because every witness satisfies `k ≤ U`, no subtraction `c ∸ k` in a narrowing step is ever
truncated on certificate data (truncation is still sound, see 4.2). Pair differences, gaps,
reaches, Farkas forms and cone dot products are translation invariant, so the shift never
enters a real-number argument except through the anchors `A0 = (S, S)`, `A1 = (S+U, S)` and
the LOCAL table (already shifted).

A **box** is `n` points × 4 naturals `(x0, x1, y0, y1)` (closed intervals, shifted).
`gap(a,b,c,d) = max(a ∸ d, c ∸ b)` and `reach(a,b,c,d) = max(b ∸ c, d ∸ a)` for intervals
`[a,b]`, `[c,d]`: the least and greatest `|p - q|` over `p ∈ [a,b]`, `q ∈ [c,d]` (both exact
for non-empty intervals).

## 2. Environment (per size, constant data)

`env.json` (schema `erdos103_n10_12_13_vm_env_v1`): `n, k = n-2, U, U2 = U², L, S, nx = 4,
ny, root_sweep ∈ {0,1,2}` and `frames[f].T[sx][sy][t] = [x_lo, x_hi, y_lo, y_hi]` (shifted
naturals; `t` indexes the frame's moving vertices in increasing vertex order).

**LOCAL table.** With `Q̃_f[sx][sy][t] = (qx_lo, qx_hi, qy_lo, qy_hi)` the reference's
transformed rational frame enclosure (`1 - Q_f` on x if `sx`, `-Q_f` on y if `sy`) and `R_f`
the frame radius,

```
x_lo = ⌈U·(qx_hi − R_f)⌉ + S      x_hi = ⌊U·(qx_lo + R_f)⌋ + S      (same for y)
```

so for integers `lx ≤ hx`: `x_lo ≤ lx+S ∧ hx+S ≤ x_hi  ⟺  hx/U − qx_lo ≤ R_f ∧ qx_hi − lx/U ≤ R_f`
(the reference test). Lean obligation (once per table entry, rational arithmetic):
`x_lo − S ≥ U·(qx_hi − R_f)` and `x_hi − S ≤ U·(qx_lo + R_f)`; only these two inequalities are
needed for soundness.

**Cells (derived, not trusted).** `DX = U/4`, `DY = 7U/(4·ny)`, `YMAX = 7U/8`. Cell
`(ix, iy)`, `0 ≤ ix < 4`, `0 ≤ iy < ny`, id `ny·ix + iy`, is the box
`[ix·DX, (ix+1)·DX] × [−YMAX + iy·DY, −YMAX + (iy+1)·DY]` (then shifted). Two boxes are
**compatible** iff `gap_x² + gap_y² ≤ U2` and `reach_x² + reach_y² ≥ L`. A cell is **valid**
iff compatible with both anchor boxes. The **pool** is the list of valid cells in increasing
id; pool index `v ∈ [0, m)`. (`m = 28` for n = 10, 12; `m = 30` for n = 13.) The V4 maps on
cell ids, `ρ1(ix,iy) = (3−ix, iy)`, `ρ2(ix,iy) = (ix, ny−1−iy)`, `ρ3 = ρ1∘ρ2`, preserve the
pool; `g_t(v)` denotes the induced maps on pool indices.

## 3. Word layout

A word is a natural `< 2^60`. Bits `[0,3)` are the opcode. Word `0` is `NOP` (padding).
Field notation `name@lsb(width)`.

| op | name | fields | bits used |
| :-- | :-- | :-- | :-- |
| 0 | `NARROW` | `s@3(1) e@4(1) r@5(1) i@6(4) j@10(4) kind@14(3) k@17(32)` | 49 |
| 1 | `SPLIT` | `idx@3(4) ax@7(1) cut@8(32)` | 40 |
| 2 | `CTRL` | `sub@3(2)`: 0 `DELEGATE`, 1 `PASS`, 2 `SEG` | 5 |
| 2 | `CTRL/CORE` | `sub@3(2) = 3`, `t@5(2) id@7(20) mask@27(30)` (root layer, `root_sweep = 2` only) | 57 |
| 3 | `EMPTY` | `sub@3(1) i@4(4) j@8(4)` | 12 |
| 4 | `FTERM` | `code@3(9) w@12(32)` | 44 |
| 5 | `FFIN` | — | 3 |
| 6 | `CONE` | `a@3(1) wi@4(4) wj@8(4) hx@12(22) hy@34(22)` | 56 |
| 7 | `LOCAL` | `f@3(3) sx@6(1) sy@7(1) π_s@(8+4s)(4)` for `s = 0 … k−1` | 8 + 4k ≤ 52 |

Any bit set above the "bits used" column makes the word invalid (reject).
`kind = 4·axis + rule`, `axis ∈ {0 = x, 1 = y}`, `rule ∈ {0 HI_LO, 1 HI_HI, 2 LO_HI, 3 LO_LO}`.
`cut` is a shifted coordinate. `hx, hy` are stored as `h + 2^21`. `code = 2·(i·n + j) + t`.
Operand maxima measured on the three certificates are in section 10.

## 4. Tree VM

### 4.1 State

`ok, active : Bool; cur, snap : Box; stack : List Box; deps : List Key; F : FarkasAcc;
fopen : Bool`. A **key** is points `2 … n−1` of a box (`4k` naturals); `unpack(key)` adds the
anchors `(S,S,S,S)` and `(S+U,S+U,S,S)` as points 0, 1.

Init for a chunk `(root, deps, words)`: `ok = active = true`, `cur = snap = unpack(root)`,
`stack = []`, `F = 0`, `fopen = false`. Words run in order; `NOP` is skipped; any failed
requirement sets `ok = false` (reject). A word executed while `active = false` rejects.

`close()` (the current box is finished): if `stack = []` then `active := false`, else pop
`b`, `cur := b`, `snap := b`. In both cases `F := 0`, `fopen := false`.

Invariant used by soundness: **`cur ⊆ snap` pointwise**, and both enclose every admissible
configuration still to be covered in the current box.

### 4.2 `NARROW` — one FBBT interval-end update with an integer witness

Requirements: `fopen = false`, `r = 0`, `i ≠ j`, `i, j < n`.
If `s = 1`: `snap := cur` first. Let `[a, b]` = interval of point `i` on `axis` in **cur**;
`[c, d]` = interval of point `j` on `axis` in **snap**; `gapO`, `reachO` = gap and reach of
the **other** axis intervals of `i` and `j` in **snap**.

| rule | requirement | update |
| :-- | :-- | :-- |
| 0 `HI_LO` | `U2 ≤ k·k + gapO·gapO` | `a' = max(a, c ∸ k)`, `b' = b` |
| 1 `HI_HI` | `U2 ≤ k·k + gapO·gapO` | `a' = a`, `b' = min(b, d + k)` |
| 2 `LO_HI` | `k·k + reachO·reachO ≤ L` and `b < c + k` | `a' = a`, `b' = min(b, d ∸ k)` |
| 3 `LO_LO` | `k·k + reachO·reachO ≤ L` and `d < a + k` | `a' = max(a, c + k)`, `b' = b` |

Then: if `a' > b'` require `e = 1` and `close()` (box proved empty); otherwise require
`e = 0` and write `[a', b']` into `cur` (only `cur` changes).

Why a snapshot: the reference 5-sweep updates the four intervals of a pair **simultaneously**
from the pre-step box. The first emitted word of a pair-step has `s = 1`, the others `s = 0`,
so partner bounds and gaps are read from the pre-step box, exactly as the reference does. The
2-sweep (root layer) is sequential: every word has `s = 1`. Reading from an older box is
sound because `cur ⊆ snap`.

Real-number facts (for all admissible configurations with `p = p_i`, `q = p_j` inside `snap`,
`p` inside `cur`; `a` = the narrowed axis, `o` = the other axis):

- HI: `|p−q|² ≤ U²` and `|p_o − q_o| ≥ gapO` give `(p_a − q_a)² ≤ U² − gapO² ≤ k²`, hence
  `q_a − k ≤ p_a ≤ q_a + k`, hence `p_a ≥ c − k` and `p_a ≤ d + k`.
- LO: `|p−q|² ≥ L` and `|p_o − q_o| ≤ reachO` give `(p_a − q_a)² ≥ L − reachO² ≥ k²`, hence
  `|p_a − q_a| ≥ k`. If `b < c + k` then `p_a − q_a < k`, so `p_a − q_a ≤ −k`, so `p_a ≤ d − k`.
  If `d < a + k` then `q_a − p_a < k`, so `p_a − q_a ≥ k`, so `p_a ≥ c + k`.
- Truncation: `c ∸ k ≤ max(0, c − k)` is still a lower bound for a natural `p_a`; `d ∸ k ≥ d − k`
  is still an upper bound.

### 4.3 `EMPTY` — emptiness by one pair

Requirements: `fopen = false`, `i ≠ j`, `i, j < n`. Read both points from **cur**.
`sub = 0`: require `U2 < gap_x² + gap_y²`. `sub = 1`: require `reach_x² + reach_y² < L`.
Then `close()`.

Facts: `|p−q|² ≥ gap_x² + gap_y² > U²` contradicts `|p−q| ≤ U`;
`|p−q|² ≤ reach_x² + reach_y² < L` contradicts `|p−q|² ≥ L`.

### 4.4 `SPLIT`

Requirements: `fopen = false`, `2 ≤ idx < n`. Let `[a, b]` = interval of point `idx` on `ax`
in `cur`. Require `a < cut < b`. Push `cur` with that interval replaced by `[cut, b]`; then
`cur :=` `cur` with the interval replaced by `[a, cut]`; `snap := cur`.

Fact: `[a, b] = [a, cut] ∪ [cut, b]`.

### 4.5 `CTRL/DELEGATE`

Requirements: `fopen = false`, `sub = 0`, `deps = key :: rest`, `cur = unpack(key)` (all `4n`
naturals equal). Then `deps := rest`, `close()`. `sub ∈ {1, 2, 3}` reject in the tree VM.

Fact: the box is covered by another chunk theorem (inductive covering predicate, section 5).

### 4.6 `FTERM` / `FFIN` — Farkas leaf

`FTERM`: require `w > 0`; `t = code mod 2`, `e = code div 2`, `i = e div n`, `j = e mod n`;
require `i < j < n`. Set `fopen := true`. Read points `i`, `j` from `cur` (never modified
while `fopen`). With `sxp = ix0 + ix1`, `sxn = jx0 + jx1`, `|sx| = |sxp − sxn|` (likewise y),
the accumulator `F` holds per point four naturals `(xp, xn, yp, yn)` (positive and negative
parts of the x and y coefficients) and `(rp, rn)` (positive and negative parts of the
right-hand side).

- `t = 0` (lower, `|p_i − p_j|² ≥ L`): coefficient of `x_i` gets `−w·sx`, of `x_j` gets
  `+w·sx` (so if `sxn ≤ sxp`: `xn_i += w·|sx|`, `xp_j += w·|sx|`; else `xp_i += w·|sx|`,
  `xn_j += w·|sx|`); same for y. With `ax = ix0 − jx1`, `bx = ix1 − jx0` (integers, `ax ≤ bx`):
  the right-hand side gets `−w·(L + ax·bx + ay·by)`. Nat form of `ax·bx`: if `jx1 ≤ ix0`,
  `+(ix0 ∸ jx1)·(ix1 ∸ jx0)`; else if `ix1 ≤ jx0`, `+(jx1 ∸ ix0)·(jx0 ∸ ix1)`; else
  `−(jx1 ∸ ix0)·(ix1 ∸ jx0)`. Positive contributions of `L + ax·bx + ay·by` go to `rn`,
  negative ones to `rp`, each times `w`.
- `t = 1` (upper, `|p_i − p_j|² ≤ U²`): coefficient of `x_i` gets `+4w·sx`, of `x_j` gets
  `−4w·sx`; same for y; `rp += w·(4·U2 + |sx|² + |sy|²)`.

`FFIN`: require `fopen`. `mp = Σ_i (xp_i ∸ xn_i)·x0_i + (yp_i ∸ yn_i)·y0_i` over the
coordinates whose net coefficient is `≥ 0`, `mn = Σ_i (xn_i ∸ xp_i)·x1_i + (yn_i ∸ yp_i)·y1_i`
over those whose net coefficient is `< 0`. Require `rp + mn < mp + rn`. Then `close()`.

Facts: (lower) for `d_x ∈ [ax, bx]`: `(d_x − ax)(d_x − bx) ≤ 0`, so `d_x² ≤ sx·d_x − ax·bx`;
adding y: `L ≤ |d|² ≤ sx·d_x + sy·d_y − ax·bx − ay·by`. (upper) `(2d_x − sx)² ≥ 0`, so
`4·sx·d_x ≤ 4·d_x² + sx²`; adding y: `4sx·d_x + 4sy·d_y ≤ 4U² + sx² + sy²`. Every term adds
opposite coefficients to `i` and `j`, so the accumulated linear form `ℓ` has coefficient sum
zero on each axis and is translation invariant (the shift is harmless). Each admissible
configuration in the box has `ℓ ≤ rhs`; the minimum of `ℓ` over the box is `mp − mn`
(lower end for coefficients `≥ 0`, upper end otherwise); `mp − mn > rp − rn` leaves no
admissible configuration.

### 4.7 `CONE`

Requirements: `fopen = false`; `cur[0] = (S,S,S,S)` and `cur[1] = (S+U,S+U,S,S)`; `wi < wj < n`;
`(hx, hy) ≠ (0, 0)` after removing the offset `2^21`. Let `sMax = reach_x² + reach_y²` of
points `wi, wj` in `cur`; `AX = S + a·U`, `AY = S`. For every `j ≠ a` with box
`(bx0, bx1, by0, by1)`:

- `dxMin = gap(AX,AX,bx0,bx1)`, `dyMin = gap(AY,AY,by0,by1)`. If `dxMin² + dyMin² ≤ sMax`,
  require `min((AX−bx0)·hx, (AX−bx1)·hx) + min((AY−by0)·hy, (AY−by1)·hy) > 0`.
- `dxMax = reach(AX,AX,bx0,bx1)`, `dyMax = reach(AY,AY,by0,by1)`. If `dxMax² + dyMax² ≥ U2`,
  require `max((AX−bx0)·hx, (AX−bx1)·hx) + max((AY−by0)·hy, (AY−by1)·hy) < 0`.

(Nat form: each signed product is a pair `(pos, neg)`; a sum is positive iff
`Σneg < Σpos`.) Then `close()`.

Facts: `sMax ≥ |p_wi − p_wj|² ≥` (minimum pair distance)². For every configuration in the box
and every `j ≠ a`: if `|A − p_j|²` can be `≤` the minimum pair distance squared (only when
`dxMin² + dyMin² ≤ sMax`) then `(A − p_j)·h > 0`; if `|A − p_j|` can equal the diameter `U`
(only when `dxMax² + dyMax² ≥ U²`) then `(A − p_j)·h < 0`. A linear form over a box attains
its extrema at interval ends. Consequence (Decision 017, item 2): moving anchor `a` by `εh`
strictly increases every distance that could be minimal and strictly decreases every distance
that could be the diameter; the `z0` synthesis consumes exactly this statement. Choosing
`(wi, wj)` as the first pair minimising reach² makes the test identical to the reference's
`S_max` rule; any other pair gives a stricter, still sound test.

### 4.8 `LOCAL`

Requirements: `fopen = false`; anchors as in 4.7; `f <` number of frames; `π_0 … π_{k−1}` is a
bijection of `{0 … k−1}` (each `π_s < k`, all distinct); for every `s`:
`T[f][sx][sy][π_s]` contains the box of point `2 + s` (`x_lo ≤ x0`, `x1 ≤ x_hi`, `y_lo ≤ y0`,
`y1 ≤ y_hi`). Then `close()`.

Fact: by section 2, containment in `T` is the reference's rational test
`hx/U − q_lo ≤ R_f ∧ q_hi − lx/U ≤ R_f` on both axes against the transformed enclosure
`Q̃_f` of frame vertex `mov_f[π_s]`; Lemma 3.1 then forces equality with the frame.

### 4.9 Acceptance

A chunk is accepted iff after its last word `ok ∧ ¬active ∧ stack = [] ∧ deps = [] ∧ ¬fopen`.

### 4.10 Core bodies (`root_sweep = 2`)

A **core** is `(cells, words)`: a strictly increasing list `cells = [c_1 < … < c_q]` of pool
indices, `1 ≤ q ≤ k`, and a word list. Its **core box** has `q + 2` points: the two anchors
and, as point `1 + t`, the cell box of `c_t`. The core body is run by the tree VM of this
section with the following changes and nothing else:

- the number of points is `q + 2` instead of `n` (every point-index requirement `… < n`
  becomes `… < q + 2`; `FTERM.code` is still decoded with the size's `n`: `i = ⌊code/2⌋ div n`,
  `j = ⌊code/2⌋ mod n`, and `i < j < q + 2` is required; `FFIN` sums over the `q + 2` points);
- init: `cur = snap =` the core box, `deps = []`;
- `CONE`, `LOCAL` and every `CTRL` word reject. (`NARROW`, `EMPTY`, `SPLIT`, `FTERM`,
  `FFIN` keep sections 4.2 – 4.4 and 4.6 verbatim.)

The core is **refuted** iff its body is accepted (4.9). Cone and local leaves are not
available in a core body: they are arguments about complete labelled configurations.

Fact (restriction): the constraints used by `NARROW`, `EMPTY`, `FTERM`/`FFIN` are the pair
constraints `L ≤ |p_i − p_j|² ≤ U²` between points of the box. If an admissible `n`-point
configuration had free points in the cells `c_1 … c_q` (and any cells for the others), its
restriction to the anchors and those `q` points would satisfy every pair constraint of the
core box, contradicting a refuted core. So no admissible configuration has free points in
all cells of a refuted core.

## 5. Covering

`BoxCovered(key)` is the inductive predicate generated by: a chunk `(root, deps, words)` that
is accepted and whose `deps` are all `BoxCovered` gives `BoxCovered(root)`. The whole tree
layer is accepted iff every chunk is accepted, every dependency key is the root key of some
chunk, the dependency relation is well founded, and every root key produced by the root
layer (section 6) is the root key of some chunk.

## 6. Root layer

A **prefix** is a strictly increasing list of pool indices `P = [c_1 < … < c_d]`, `d ≤ k`;
free point `1 + t` lives in cell `c_t`. The root layer is a deterministic depth-first search
driven by the checker; the word stream only supplies narrowing witnesses and segment
delegations (`root_sweep = 1`) or core closures (`root_sweep = 2`). It emits the list of **root boxes** in lexicographic order of `P`.

### 6.1 Deterministic search order and pruning (all sound)

`children(P, avail)`, with `need = k − d`: scan `tmp = avail` from the lowest index; while
`popcount(tmp) ≥ need`: take the lowest `v` of `tmp`, remove it, `nxt = tmp ∩ compat(v)`;

1. **count rule**: skip `v` if `popcount(nxt) < need − 1`;
2. **irreparable symmetry rule**: with `M = P ∪ {v}` and `M_t = g_t(M)` for `t = 1,2,3`:
   skip `v` if for some `t` the set `E = (M_t \ M) ∩ [0, v)` is non-empty and, for
   `e = min E`, `(M \ M_t) ∩ [0, e) = ∅`;
3. otherwise `v` is a child, visited with `avail := nxt`.

`avail` for the empty prefix is the whole pool; `compat(v)` is the set of pool cells
compatible with `v` (section 2). At `d = k` rule 2 is exactly the reference's full-orbit
`min_lex` test (`M` is canonical iff for each `t` with `M_t ≠ M` the lowest element of
`M △ M_t` belongs to `M`); the emulator re-checks that test independently at every leaf.

Facts: (cells) every free point of an admissible configuration lies in a valid cell, and no
cell contains two points (`DX² + DY² < L`), so the sorted cell list is a strictly increasing
`k`-clique of `compat`; (count) fewer than `need − 1` candidates leave no completion;
(symmetry) if `e ∈ g(M) \ M`, `e < v`, and every `s ∈ M` below `e` has `s ∈ g(M)`, then for
every completion `C ⊇ M` whose new cells exceed `v`: `e ∈ g(C) \ C` and no element of
`C \ g(C)` is below `e`, so `g(C) <_lex C`; `C` is then represented by a lexicographically
smaller V4 image (induction on `<_lex`, V4 acts by isometries fixing the anchor pair as a set).

### 6.2 State

`box` (points `0 … 1 + d` meaningful), entry box for the empty prefix: the two anchors.
`root_sweep = 0` (n = 10, 12): no words are read; a leaf emits the raw box
(anchors + the `k` cell boxes). `root_sweep = 1` (n = 13 exact replay): see 6.3.
`root_sweep = 2` (n = 13 core table): see 6.5.

### 6.3 Narrowing sequences (`root_sweep = 1`)

When a child `v` of `P` is reached, read the next word:

- `CTRL/SEG`: the subtree of `P + [v]` is delegated to the segment with prefix `P + [v]` and
  entry box = the current `box` (of `P`). Nothing else is read for this child.
- otherwise set point `1 + (d+1)` of a copy of `box` to cell `v` and run a **sequence**
  starting with this word on the copy.

A sequence is one of: the single word `CTRL/PASS` (no narrowing); or `NARROW`/`EMPTY` words
executed with tree-VM semantics (4.2, 4.3) restricted to points `i, j <` number of placed
points, ending at the first `NARROW` with `r = 1` (alive), or at a `NARROW` with `e = 1` or an
`EMPTY` (the prefix is **dead**: no admissible configuration, skip the subtree). In a
sequence `r = 1` with `e = 1` is invalid.

If the node is alive and `d + 1 < k`, recurse. If `d + 1 = k` (leaf): run one more sequence
(the reference's second sweep) on the box; if alive, emit `(P + [v], box)` as a root.

The reference's per-depth row sweep and final 2-sweep are reproduced by the compiler's choice
of words; soundness only needs 4.2/4.3.

### 6.4 Segments

A segment is `(P, entry box, words)`. The top segment has `P = []`. A segment with
`P = P' + [v]` starts exactly as "child `v` of `P'` is reached" with `box` = its entry box
(its first word is never `SEG`), with `avail`, masks and images recomputed from `P`. The root
layer is accepted iff every segment consumes exactly its words, every `SEG` hit matches a
segment (same prefix, same entry box on the placed points), and the top segment is present.

### 6.5 Core-table mode (`root_sweep = 2`)

Data: the core table `cores.bin` (section 8.4) and one word stream (a single top segment
with the empty prefix; `SEG` and `PASS` are not used in this mode). The search order and the
pruning rules are exactly 6.1; no box is narrowed in the root layer.

When a child `v` of `P` is reached (after rules 1 and 2 of 6.1), let `M` be the bit mask of
`P ∪ {v}` over pool indices. **Peek** at the next non-`NOP` word of the stream:

- if it is a `CTRL/CORE` word whose `mask` field equals `M`: consume it. Require
  `id <` number of cores and, with `C` the cell set of core `id` and `g_0 = id`,
  `g_t(C) ⊆ P ∪ {v}` (as masks: `g_t(C) ∧ ¬M = 0`). The prefix is then **closed**: its
  subtree is skipped.
- otherwise (stream exhausted, another opcode, or a `CORE` word with a different mask):
  nothing is consumed. If `d + 1 < k` recurse into the children of `P + [v]`; if `d + 1 = k`
  emit `(P + [v], raw box)` as a root (raw box = anchors + the `k` cell boxes, as in
  `root_sweep = 0`).

The root layer is accepted iff the DFS ends with the stream fully consumed and **every
core of the table is refuted** (4.10). (A `CORE` word that never matches a visited prefix is
left over and rejects.)

Facts. (closure) By 4.10 no admissible configuration has free points in all cells of `C`.
(transport) `g_1, g_2, g_3` are induced by the reflections `x ↦ U − x`, `y ↦ −y` and their
composition; these are isometries that map the anchor pair onto itself and the cell box of
`v` onto the cell box of `g_t(v)` (`4·DX = U`, `ny·DY = 2·YMAX`). The pair constraints are
invariant under isometries and do not distinguish the two anchors or the labels of free
points, so an admissible configuration with free points in all cells of `g_t(C)` reflects to
one with free points in all cells of `C`: `g_t(C)` is refuted as well. Hence a prefix that
contains `g_t(C)` has no admissible completion, and skipping it is sound. A prefix that is
not closed is searched exactly as in `root_sweep = 0`, which is sound without any word.

### 6.6 Segmented core-table stream (kernel replay layout, `root_sweep = 2`)

Added for Milestone M5b. This subsection adds no word and no fact: it is a layout of the
run of 6.5 in pieces of bounded size, with the tree chunk of every emitted root attached to
the place where the root is emitted. It is defined for streams without `NOP` words only (an
emitter must refuse a stream that contains one). `emulate.py` does not implement it;
`emit_lean.py check --n 13` re-derives the unsegmented stream from a segmented program and
compares it with `root.bin`.

**Events and positions.** Run the DFS of 6.5. An **event** is a reached child that is either
closed by a `CORE` word (*close event*) or emitted as a root (*leaf event*). The DFS orders
the events. The **position** of an event at the prefix `P ∪ {v} = [c_1 < … < c_d]` is

```
pos = 16 · (Σ_{t=1…d} c_t · 32^(d−t)) + d          (1 ≤ d ≤ k ≤ 14, c_t < 32, so pos ≠ 0)
```

Position `0` means "before the first event" as a start and "the search is exhausted" as an
end.

**State after an event.** Right after an event at `[c_1 … c_d]` the DFS holds, for each
`t = 1 … d`, one frame for the prefix `[c_1 … c_{t−1}]` whose remaining candidates are the
candidates of that prefix above `c_t`, and nothing else (a closed prefix and a leaf have no
frame of their own). This state is a function of the position, so the DFS can be resumed
after any position; a resume that meets a digit that is not a candidate rejects.

**Items.** There is one item per event, in event order:

- `CLOSE(w)`: a close event that consumes the word `w`;
- `LEAF(w, chunk)`: a leaf event; `chunk = (deps, words)` is a tree chunk (section 4) and `w`
  is the **peek word**, the next unconsumed word of the stream at that moment (`0` if the
  stream is exhausted).

**Segments.** A segment is `(p, h, q, h', items)` with positions `p`, `q` and **holds** `h`,
`h'`. It is accepted iff the following run does not reject. Resume the DFS after `p`; set
`hold := h`. For each item, with its word `w`, in order:

1. require `hold = 0` or `hold = w + 1`;
2. continue the DFS of 6.5 with a stream that consists of the single word `w` (the empty
   stream if `w = 0`) until the next event; exhaustion before an event rejects;
3. `CLOSE(w)`: the event must be a close event (it consumed `w` under the requirements of 6.5
   on `id` and `g_t(C)`); then `hold := 0`;
4. `LEAF(w, chunk)`: the event must be a leaf event, and `chunk` must be accepted (4.9) when
   started with `cur = snap =` the emitted raw box (so it is the chunk with that root key);
   then `hold := w + 1`.

After the last item: if `q ≠ 0`, the position of the last event must be `q` and `hold = h'`;
if `q = 0`, require `hold ≤ 1`, `h' = 0`, and the DFS, continued with the empty stream, must
be exhausted without a further event.

The hold records that a `LEAF` item named `w` as the next unconsumed word: the next item
must then be about the same word. `hold = 1` (after `LEAF(0, ·)`) says the stream is
exhausted, so every later item is a `LEAF(0, ·)`.

**Program.** The segmented root layer is accepted iff there are segments
`(p_i, h_i, q_i, h'_i, items_i)`, `i = 1 … s`, with `(p_1, h_1) = (0, 0)`,
`(q_i, h'_i) = (p_{i+1}, h_{i+1})`, `q_s = 0`, all accepted; every core of the table is
refuted (4.10); and every dependency key of a `LEAF` chunk is covered (section 5).

**Equivalence with 6.5.** Let `W` be the list of the words of the `CLOSE` items in chain
order. If the segmented layer is accepted, then the DFS of 6.5 on the stream `W` is accepted,
closes the same prefixes with the same words, and emits the same roots in the same order;
the chunk of the `i`-th `LEAF` item is a chunk whose root key is the `i`-th emitted root.
Reason: by induction along the chain both runs are in the same DFS state before each item,
and the next unconsumed word of `W` is the item's word `w`. (For a `CLOSE` item this is the
definition of `W` together with rule 1: every `LEAF` item since the last `CLOSE` set
`hold = w' + 1` and was followed by an item about `w'`. For `LEAF(0, ·)`: `hold = 1` forces
every later item to be `LEAF(0, ·)`, so `W` has no further word.) Between two events no word
is consumed, so the run of 6.5 peeks at `w` only, which is what rule 2 does. At the end,
`hold ≤ 1` says no named word is left over, and the final exhaustion is the end of the DFS
of 6.5 with the stream fully consumed. Conversely an accepted run of 6.5 on a `NOP`-free
stream determines the items, and any cut of the item list into segments is accepted.

Soundness does not depend on this equivalence: a consumed word closes its prefix because of
the requirements on `id` and `g_t(C)` alone, and a leaf is covered by its chunk.

## 7. One-line fact index

| op | real-number fact |
| :-- | :-- |
| `NARROW` HI | `(p_a − q_a)² ≤ U² − gapO² ≤ k²` ⇒ `q_a − k ≤ p_a ≤ q_a + k` |
| `NARROW` LO | `(p_a − q_a)² ≥ L − reachO² ≥ k²` ⇒ `\|p_a − q_a\| ≥ k`; one side excluded by `b < c + k` or `d < a + k` |
| `EMPTY` 0 | `gap_x² + gap_y² > U²` ⇒ no pair with `\|p − q\| ≤ U` |
| `EMPTY` 1 | `reach_x² + reach_y² < L` ⇒ no pair with `\|p − q\|² ≥ L` |
| `SPLIT` | `[a, b] = [a, cut] ∪ [cut, b]` |
| `DELEGATE` | covered by another chunk (inductive predicate) |
| `FTERM` 0 | `d_x ∈ [ax, bx]` ⇒ `d_x² ≤ (ax+bx)·d_x − ax·bx` |
| `FTERM` 1 | `4·s·d ≤ 4·d² + s²` for all reals |
| `FFIN` | a linear form with zero coefficient sums attains its box minimum at interval ends; `min ℓ > rhs ≥ ℓ` is impossible |
| `CONE` | reach² of any pair bounds the minimum distance² from above; linear forms attain extrema at interval ends |
| `LOCAL` | integer containment in `T` ⇔ rational `R_f`-containment in `Q̃_f` (section 2) |
| root: cell | a point within `U` of both anchors has `\|y\| ≤ (√3/2)U < YMAX`; `DX² + DY² < L` |
| root: count | not enough compatible cells left ⇒ no completion |
| root: symmetry | section 6.1 ⇒ a V4 image is lexicographically smaller |
| core: restriction | an admissible configuration restricted to the anchors and a subset of its free points satisfies every pair constraint of that subset (4.10) |
| core: transport | the reflections `x ↦ U − x`, `y ↦ −y` are isometries fixing the anchor pair as a set and mapping cell `v` onto cell `g_t(v)`; pair constraints are isometry-invariant (6.5) |

## 8. Container formats (little endian)

### 8.1 `chunks_<s>.bin`

Repeated records until end of file:
`u32 n_words, u32 n_deps, key (4k × u32), deps (n_deps × 4k × u32), words (n_words × u64)`.

### 8.2 `root.bin`

`u32 n_segments`, then per segment: `u32 d`, `d × u32` prefix cells, `4n × u32` entry box
(points not yet placed are 0), `u32 n_words`, `n_words × u64`.

### 8.3 `sidecar_<s>.txt` (harness only, never read by the VM)

One line per chunk of `chunks_<s>.bin`, same order: `<root_idx> <path>`; `path` is a string
over `{L, R}` from the root of that tree, `-` for the empty path.

### 8.4 `cores.bin` (`root_sweep = 2`)

`u32 n_cores`, then per core: `u32 q`, `q × u32` pool cells (strictly increasing),
`u32 n_words`, `n_words × u64`. The core id is the position in the file.

## 9. Differential trace (harness)

Inside a chunk a **node** begins at the chunk start, after a `SPLIT` (left child) and after
each `close()` that pops the stack (right child). Its **terminal** is the first of: `SPLIT`
(type `S`), `EMPTY` or `NARROW` with `e = 1` (type `I`), `CONE` (`C`), `FFIN` (`F`), `LOCAL`
(`L`), `DELEGATE` (pseudo-type `D`). Coordinates below are unshifted (`value − S`), big
endian two's complement.

Per chunk two SHA-256 digests over the nodes in execution order:

- `struct`: `S`: `b"S" idx(1) ax(1) cut(8)`; `C`: `b"C" a(1) hx(4) hy(4)`;
  `F`: `b"F" count(1)` then per term `code(2) w(4)`; `L`: `b"L" f(1) sx(1) sy(1) π(k bytes)`;
  `I`: `b"I"`; `D`: `b"D"`.
- `box`: for every node `b"N"` + the box at node start (`4n` × 5 bytes); then, unless the
  type is `I`, the box at the terminal (`4n` × 5 bytes) (for `D` node start = terminal: the
  box is written twice).

Relative depth: chunk root 0, children of a `SPLIT` one more. The emulator reports per
chunk the maximum relative depth and the relative depth of each `DELEGATE`.

### 9.1 Harness-only facilities added for M0b (not part of the VM)

- **Leaf hook.** `run_chunk(..., hook=…)` calls `hook(kind, box, data)` with the unshifted
  box of the current node immediately before the terminal test of every Farkas (`"F"`,
  `data` = list of `(code, w)`), cone (`"C"`, `data = (a, hx, hy)`) and local (`"L"`,
  `data = (f, sx, sy, π)`) leaf. `regen_check.py` uses it to hand every regenerated leaf to
  the unmodified reference functions. The hook cannot change the verdict.
- **Subset cover.** `emulate.py --subset FILE` restricts the covering requirement of
  section 5 to the root-layer boxes whose index (position in the emitted root list) is
  listed in the JSON file, and additionally requires that no other root-layer box owns a
  chunk tree (`leaves = listed roots + splits`). It is used for sampled measurements only;
  a subset ACCEPT is reported as `"scope": "subset"` and is not a proof of the size.

## 10. Operand-width table

Measured maxima over the three ACTUAL certificates. "cert" is a direct scan of the
certificate JSON (`widths.py`); "emu" is the maximum the independent emulator saw while
decoding every word of the compiled programs. Both agree wherever both exist. Machine
readable copy: `results/operand_widths.json` (regenerate with
`python3 -B -I gen_n10_12_13/widths.py`).

| field | width (bits) | n = 12 max (bits) | n = 10 max (bits) | n = 13 max (bits) | least margin |
| :-- | :-- | :-- | :-- | :-- | :-- |
| `NARROW.k` witness (emu) | 32 | 33554432 = U (26) | 33554432 = U (26) | 301989888 = U (29) | 3 bits |
| `SPLIT.cut` shifted (cert = emu) | 32 | 97479114 (27) | 98419643 (27) | 888827097 (30) | 2 bits |
| raw signed cut `|cut|` (cert) | — | (25) | (25) | (29) | — |
| `SPLIT.idx` (cert) | 4 | 11 | 9 | 12 | value < 16 |
| point index `i`, `j` | 4 | 11 | 9 | 12 | value < 16 |
| `FTERM.w` (cert = emu) | 32 | 100000000 (27) | 100000000 (27) | 100000000 (27) | 5 bits |
| `FTERM.code` (cert = emu) | 9 | 263 | 179 | 311 | structural max `2(n²−1)+1` = 287 / 199 / 337 < 512 |
| Farkas terms per leaf (cert = emu) | unbounded list | 20 | 17 | 23 | — |
| `CONE` `|hx|`, `|hy|` (cert = emu) | 22 (offset 2^21) | 1000000 (20) | 1000000 (20) | 1000000 (20) | 1 bit |
| `LOCAL.f` (cert) | 3 | 0 | 4 | 4 | value < 8 |
| `LOCAL.π` entry (cert) | 4 | 9 | 7 | 10 | value < 16 |
| `LOCAL` word | 8 + 4k | 48 | 40 | 52 | 8 bits below 60 |
| shifted coordinate in state and keys | 32 | 100663296 = 3U (27) | 100663296 = 3U (27) | 892839151 seen, 905969664 = 3U bound (30) | 2 bits |
| widest word (`CONE`) | 60 | 56 | 56 | 56 | 4 bits |

The 27-bit cut and 26-bit contraction fields of the n = 11 VM would overflow at n = 13
(30-bit cuts, 29-bit witnesses); the 32-bit fields above hold all three sizes with at least
2 bits of margin, and the shift `S = 2U` is the same formula for all sizes.

Derived magnitudes inside the checks (naturals, no field limit; listed for the cost model):
`U²` has 51 / 51 / 57 bits; `k² + gapO²` is below 53 / 53 / 59 bits; a Farkas accumulator
(`≤ 23` terms, `w ≤ 10^8`, coordinates `≤ 3U`, four coordinate coefficients per term) is
below 60 / 60 / 63 bits; a cone dot product is below 47 / 47 / 51 bits.
