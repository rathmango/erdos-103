<!-- Archived verbatim (local packet/scratch paths sanitized) from the independent debate-isolated L3 xhigh audit (Claude Opus 5.5 xhigh, separate Orca folder workspace) of M3b (V4 root cover, root-layer DFS rules, per-size RootCover) at research commits 752cb5a..5e92db3. Auditor scratch sources are in 028-l3-scratch/. -->

# L3 audit report — Milestone M3b (V4 root cover, root-layer DFS rules), Round 1

L3_VERDICT: PASS

Auditor: independent L3 verifier (Claude Opus 5.5, effort xhigh). Isolation: only files inside
`<l3-packet>` were read; no git, no web. No packet file was modified; auditor
outputs are in `.lake/build` (build products) and `l3_scratch/` (scripts, logs).

Toolchain: `Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7, Release)`, prebuilt
Mathlib from `.lake/packages` (not rebuilt).

Audited files (sha256):

| file | sha256 |
|---|---|
| `N101213Core/Cells.lean` | `049dd676…39f0c6` |
| `N101213Core/DFSRules.lean` | `60c6d030…782378` |
| `N101213Core/RootCover.lean` | `bca04750…24bd04` |
| `N12Cert/RootCover.lean` | `bb7c97d5…286111` |
| `N10Cert/RootCover.lean` | `e85495d4…0e21` |
| `N13Cert/RootCover.lean` | `5645ae72…c8cf5` |
| `N101213Core/README_M3b.md` | `58d5406c…7d38` |
| `m3b_delta.patch` | `b356524a…3659` |

## Summary

**0 blockers, 9 advisories.**

- The clean build passes with 0 warnings. The forbidden-token grep is empty.
- The axiom sweep covers every constant of the four libraries: 2051 constants, 1356 of them
  theorems. Each one uses only axioms from `[propext, Classical.choice, Quot.sound]`.
- `Erdos103/` is untouched. The four pre-existing root files gained only appended import lines.
- The definitions match ISA §2/§6.1 and `verify_exact_cert.py` exactly.
- An independent auditor script reproduces every count:
  - the pools (28 / 28 / 30 cells) and the compatible pairs (324 / 324 / 405);
  - the total cliques (299,728 / 246,246 / 4,534,920);
  - the full-orbit `min_lex` canonical counts (75,114 / 61,726 / 1,133,982).
- A literal transcription of the Lean `Visit` rules reproduces the ISA §6.1 scan state-for-state
  for all three sizes. Its leaves are exactly the canonical cliques.
- The mathematics (point-to-cell, separation, compatibility, V4 normalization, sorting) is
  kernel-checked. Its statements say what the spec and the paper lemma need.
- Every advisory is about documentation or interfaces for the future VM bridge. None is a
  soundness defect.

## BLOCKERS

None.

## ADVISORIES

1. **The README's VM route does not cover the n = 13 root layer.**
   - Where: `N101213Core/README_M3b.md:395-415`, items 2–3 of "A route to the search form".
   - The route requires two things:
     - the set of states the VM enters is closed under `Visit.child`;
     - every entered state with `|P| = k` is in `Out`.
   - The n = 13 root layer of ISA §6.3–6.4 breaks both:
     - it skips the subtree of every *dead* prefix (`EMPTY`, or `NARROW` with `e = 1`);
     - it drops leaves that fail the final sweep. The reference keeps 132,528 of 1,133,982
       canonical cliques.
     - it hands subtrees to segments (`CTRL/SEG`).
   - The Lean hypotheses of `cover13_of_visit` and `cover13_of_rootCells` are still satisfiable,
     and nothing unsound can follow. For a dead prefix, the bridge can replay the same `NARROW`
     words on the full root box of every completion with `boxClosed_narrowX/Y`, which touch only
     boxes `i, j`. It then closes with `boxClosed_empty_x/y` or an interval leaf.
   - Fix: amend item 2 to say: "every size-k `Visit` state is either in `Out`, or has a prefix
     (possibly itself) whose narrowing sequence is dead. In that case its root box is
     `BoxClosed` by the narrowing chain. 'Entered' is taken across all segments."
   - Also say that for n = 13 the emitted box is a *narrowed* sub-box of `rootBox`, so item 3
     must chain `boxClosed_narrow*` back to `rootBox`.
2. **The README does not say which box a certificate root index denotes.**
   - The certificates key `nontrivial` by root index:
     - n = 10, 12: the index of the canonical mask in DFS (lexicographic-`P`) order;
     - n = 13: the index among the 132,528 survivors of the 2-sweep.
   - The README never relates root indices to `Visit` states or `RootCells` lists. The Lean
     contract itself has no index, so a wrong mapping can only make the bridge fail, not make
     it unsound.
   - Fix: add one sentence defining the mapping per size.
3. **Paper Lemma `lem:v4-roots` (`paper_n10_12_13/main.tex:285-290`) compared with Lean.**
   - The Lean statement is stronger in scope: it covers every `Admissible U s X` with `L ≤ s`,
     not only normalized optimal frames.
   - The extra hypotheses `g.WF` and `DX² + DY² < L` are exactly Lock 1.
   - Not formalized:
     - uniqueness of the canonical representative in each orbit, and the Burnside identity
       `N1 + 2N2 + 4N4 = |C_k|` (neither is needed for soundness);
     - the n = 13 two-sweep FBBT claim (1,001,454 pruned, 132,528 kept), which is deferred to
       the VM layer by design.
   - The conclusion exposes `GridEquiv` (a relabelled congruence) rather than "a V4 image". The
     witness is a V4 image followed by a relabelling, and `GridEquiv` is exactly what
     `global_soundness_of_boxCover` consumes.
   - Informational; no change required.
4. **No `Decidable` instances for `LexLt`, `MinLex`, `SymPruned`.**
   - Where: `N101213Core/DFSRules.lean:44,120,199`.
   - Any in-kernel table, count or concrete check needs them. The auditor added three local
     `inferInstanceAs` instances in `l3_scratch/Adversarial.lean`; they work with
     `decide +kernel`.
   - Suggest adding these instances before the VM bridge.
5. **`Visit` depends on the `DecidableRel (PoolCompat g)` instance at `Cells.lean:283`.**
   - `Finset.filter` in `Visit.child` depends on that instance, so a bridge must use the same
     instance or rewrite with `Finset.filter_congr_decidable`.
   - Separately, `poolCell g v = 0` for `v ≥ m` (the `getD` default) and `poolIdx g c = m` for
     invalid `c` (`Cells.lean:272,275`). Kernel-confirmed: `poolCell grid13 30 = 0` and
     `¬ ValidCell grid13 0`. This is harmless only because every statement is restricted to
     `Finset.range m` or to valid cells; the README already notes it (risk 6).
   - Informational.
6. **The non-vacuity proof stops at existence; the count match is evidence only.**
   - Non-vacuity in the useful direction (the hypothesis asks for no more than the certificate
     provides) rests on `RootCells` being *exactly* the reference canonical set. The auditor
     confirmed this by computation (§2, §4); Lean proves no count.
   - `exists_rootCells{12,10,13}` prove only `∃ C`. The optional in-kernel n = 12 count was
     not included, which the spec allows.
   - Informational.
7. **The README's build metrics do not reproduce exactly.**
   - README: 327.3 s wall, 2.95 GB peak RSS.
   - This run: 651.07 s wall and 2.86 GB on a machine also running other Lean jobs.
   - Informational.
8. **`leanchecker` crashes when given several modules at once.**
   - With six modules in one call it exited 139 (segfault).
   - Run per module (`--verbose` prints `replaying <module>`), all six M3b modules replay with
     exit 0. This is a tool issue, not a library defect. Supplementary only; not relied upon.
9. **`Visit` has no depth bound (README risk 5).**
   - States with `|P| > k` exist formally. Every contract statement quantifies over
     `P.card = k`, so this is harmless.
   - Informational.

---

## Pass 1 — Mechanical

**Clean build.** No `.lake/build` existed in the packet root before the build.

```
/usr/bin/time -l lake build N101213Core N12Cert N10Cert N13Cert
...
✔ [5308/5315] Built N10Cert.RootCover (22s)
✔ [5310/5315] Built N13Cert (20s)
✔ [5313/5315] Built N10Cert (35s)
Build completed successfully (5315 jobs).
      651.07 real       349.40 user        55.76 sys
          2860384256  maximum resident set size
exit=0
```

- The log has 74 `✔ Built` lines: 72 modules of the four libraries plus `Erdos103.Defs` and
  `Erdos103.Minimiser`.
- `grep -ci warning build.log` prints 0. No line other than `✔` lines and the final line.

**Forbidden tokens.** Command:

```
grep -n -w -E 'sorry|native_decide|ofReduceBool|axiom|opaque|unsafe|partial|implemented_by|set_option' \
  N101213Core/*.lean N1{2,0,3}Cert/*.lean N101213Core.lean N1{2,0,3}Cert.lean
```

- The word-boundary search finds 0 hits (grep exit 1).
- A substring search without `-w` also finds 0 hits.
- `decide +kernel` (used for the 10 per-size checks) is not on the list. The axiom sweep shows
  it introduces no `Lean.ofReduceBool`.

**Axiom sweep.** Script: `l3_scratch/AxiomSweep.lean`, run as
`lake env lean l3_scratch/AxiomSweep.lean`. The scan is environment-wide: every constant whose
module is `N101213Core*`, `N12Cert*`, `N10Cert*` or `N13Cert*`. It does two independent things:

- (a) It calls `Lean.collectAxioms` on every constant.
- (b) It runs the auditor's own full-body walk with a shared cache and no precomputed per-module
  data.

```
constants in the four libraries: 2051; theorems: 1356; modules: 68
union of axioms (official collectAxioms): [Quot.sound, Classical.choice, propext]
constants outside allowed set: 0 []
M3b-module theorems: 266; axiom-set histogram: [([propext, Quot.sound], 40), ([propext], 75),
  ([], 35), ([propext, Classical.choice, Quot.sound], 116)]
independent walk: reached 31882 constants; axioms [Quot.sound, Classical.choice, propext];
  constants not found: 0 []
```

**Kernel replay (supplementary).**
`lake env leanchecker <M>` for each of `N101213Core.{DFSRules,Cells,RootCover}` and
`N1{2,0,3}Cert.RootCover` exits 0. `--verbose` prints `replaying N12Cert.RootCover`.

**Line and file limits.** Lengths were counted in characters with a Python script over all 72
Lean files of the four libraries.

- Longest line: 103 characters (`N13Cert/Main.lean`, `N10Cert/Main.lean`). None is over 120.
- Longest file: `N13Cert/FrameData.lean` at 3,601 lines (pre-existing). The longest new file
  is `RootCover.lean` at 657 lines.
- `README_M3b.md` and `m3b_root_probe.py` also have no line over 120.
- Every Lean file starts with `module`.

**Patch.** Script: `l3_scratch/patch_check.py`.

- Every new file in `m3b_delta.patch` is byte-identical to the packet file.
- The four pre-existing root files show `removed_lines=0`, and the appended lines are exactly
  the tail of the file on disk:
  - `N101213Core.lean`: `public import N101213Core.{DFSRules,Cells,RootCover}`;
  - `N1{2,0,3}Cert.lean`: `public import N1xCert.RootCover`.
- No `Erdos103/` path appears in the patch (`Erdos103 touched: False`). `lakefile.toml` is not
  in the patch.

## Pass 2 — Definitional fidelity

### Lean definitions against ISA §2 and `verify_exact_cert.py` (`enumerate_canonical_roots_exact`, lines 1339–1515)

| item | Lean (`Cells.lean`) | ISA §2 / reference | verdict |
|---|---|---|---|
| `DX, DY, YMAX` | `U/4`, `7U/(4·ny)`, `7U/8` (Int `/`; exact under `Grid.WF`) | `U//nx` (nx = 4), `(7U)//(4ny)`, `(7U)//8` | equal |
| cell id | `cellId ny ix iy = ny·ix + iy`; `ix = c/ny`, `iy = c%ny` | `cid = ny*ix + iy`, `divmod(cid, ny)` | equal |
| cell box | `⟨ix·DX, (ix+1)·DX, −YMAX+iy·DY, −YMAX+(iy+1)·DY⟩` (closed, signed, unshifted) | identical tuple `(x0,x1,y0,y1)` | equal |
| top row | `Grid.WF.two_YMAX : 2·YMAX = ny·DY`, so the top edge is `+YMAX`; row 0 is the most negative `y` | same | equal |
| gap / reach | `gap1 = max 0 (max (a0−b1) (b0−a1))`, `reach1 = max (a1−b0) (b1−a0)` | `max(0, p0−q1, q0−p1)`, `max(p1−q0, q1−p0)` | equal |
| compatibility | `gapSq ≤ U^2 ∧ L ≤ reachSq` | `g ≤ U2`, `fx ≥ 0 ∧ fy ≥ 0 ∧ f ≥ lo` | equal: `fx, fy ≥ 0` hold automatically for non-empty boxes |
| anchors | `IntBox.point 0 0 = ⟨0,0,0,0⟩`, `IntBox.point U 0 = ⟨U,U,0,0⟩` | `end0=(0,0,0,0)`, `end1=(U,U,0,0)` | equal |
| valid | `c < 4ny ∧` compatible with both anchors | same | equal |
| pool | `(range (4ny)).filter ValidCell` (increasing) | loop `ix, iy` in cid order | equal |
| `ρ1` | `(3−ix, iy)` | `ny*((nx−1)−ix)+iy` | equal |
| `ρ2` | `(ix, ny−1−iy)` | `ny*ix+((ny−1)−iy)` | equal |
| `ρ3` | `ρ1∘ρ2 = (3−ix, ny−1−iy)` | `pxy` | equal |
| action on a list | `MinLex` on `C.toFinset.image ρ` | mask OR of `rx_bit[v]` | equal (`minLex_image_iff` transports between pool indices and cell ids) |
| min_lex | `∀ g, g(C) ≠ C → LexLt C g(C)`, where `LexLt` means "least element of `A △ B` is in `A`" (`minLex_iff_min_symmDiff`) | `mask & lowbit(mask ^ mx) ≠ 0` | equal |

Kernel-checked bridges between cells and boxes:

- `cellBox_rho1 : cellBox (ρ1 c) = (cellBox c).flipX U`
- `cellBox_rho2 : cellBox (ρ2 c) = (cellBox c).flipY`

### Independent recomputation

Script: `l3_scratch/indep_roots.py`, written from ISA §2/§6.1 and not derived from the probe.
Run as `python3 -I l3_scratch/indep_roots.py 12 10` and `… 13`.

| | n = 12 | n = 10 | n = 13 |
|---|---|---|---|
| DX, DY, YMAX | 8388608, 7340032, 29360128 | same | 75497472, 58720256, 264241152 |
| L − (DX²+DY²) | 8775789787168 | 21720889223053 | 36107946587631 |
| pool size / excluded ids | 28 / {3,4,27,28} | 28 / {3,4,27,28} | 30 / {0,4,8,27,31,35} |
| compatible pairs | 324 | 324 | 405 |
| self-compatible cell | none | none | none |
| total k-cliques | 299,728 | 246,246 | 4,534,920 |
| canonical (`min_lex`) | **75,114** | **61,726** | **1,133,982** |
| orbits (N1, N2, N4); Burnside | (0, 364, 74750) ✓ | (6, 320, 61400) ✓ | (0, 504, 1133478) ✓ |
| ISA §6.1 pruned search: nodes / leaves | 170,508 / 75,114 | 109,013 / 61,726 | 2,283,126 / 1,133,982 |
| leaves = canonical set | True | True | True |
| `min_lex`: cell-space sorted tuples vs pool-space masks | agree on all cliques | agree on all cliques | agree on 20,000 sampled canonical cliques |

Cross-checks:

- **Certificate headers** (`l3_scratch/cert_header2.py`) match on `grid_U`, `nx = 4`,
  `ny = 8/8/9`, `ymax 7/8`, `lower_squared_grid = L12/L10/L13`, `k_free = 10/8/11`,
  `total_cliques`, `v4_canonical_cliques`, and `roots`:
  - `roots` = 75,114 for n = 12 and 61,726 for n = 10;
  - for n = 13, `roots` = 132,528 after the 2-sweep, which is outside M3b.
- **Seal 009:**
  - `grid_4x8_cell_diag_sq = 124244813938688` and `grid_4x9_cell_diag_sq = 9147936743096320`
    equal the recomputed `DX²+DY²`;
  - `L_n`, `valid_cells` and `pruned_anchor_cells` (4/4/6) match;
  - `incompat_cell_pairs` (54/54/30) equals `C(m,2) − compat`;
  - the paper's n = 13 `N2 = 504` matches.
- **Probe:** `results/m3b_root_probe.json` (sha256 `d45690e7…bcdac`) agrees on every count.
- **Reference:** `verify_exact_cert.enumerate_canonical_roots_exact`, run on synthetic headers
  (`l3_scratch/run_reference.py`), returns `12: 299728 / 75114 / 75114`,
  `10: 246246 / 61726 / 61726` and `13: 4534920 / 1133982 / 132528`.
- **Root boxes** (`l3_scratch/ref_vs_lean_rootbox.py`). For all 75,114 n = 12 and all 61,726
  n = 10 reference root boxes:
  - the anchors are `[0,0,0,0, U,U,0,0]`;
  - the free-point boxes are exactly `cellBox(C[t])` for a strictly increasing cell list `C`,
    which is the Lean `rootBox` semantics;
  - each `C` passes cell-space `min_lex`, and all are distinct.

### Per-size instances

Kernel-checked by `decide +kernel`:

- `gridN_DX`, `gridN_DY`, `gridN_YMAX`;
- `gridN_wf`: `4 ∣ U`, `4·ny ∣ 7U`, `8 ∣ 7U`, `U > 0`, `ny > 0`;
- `gridN_diag`;
- `poolN`, `poolN_length`.

The values equal the auditor's recomputation and the certificates. `pool12`, `pool10` and
`pool13` equal the auditor's pool lists element for element.

## Pass 3 — Mathematical fidelity of the root cover (`RootCover.lean`)

All of the following are kernel-checked; the audit is of what the statements say.

**(a) Point to cell.**

- `Admissible.coord_bounds` derives `0 ≤ x ≤ U` and `4y² ≤ 3U²` from `upper i 0`,
  `upper i 1` and the pinned anchors.
- `abs_y_lt` gives the strict bound `|y| < YMAX`, using `3/4 < 49/64` and `8·YMAX = 7U`.
- `exists_step` covers the closed range `[0, n·d]`, so `x = U` falls in the last column and
  every shared edge is included.
- `exists_cell_of_mem` covers `[0,U] × [−YMAX, YMAX]` with closed cells. This includes
  boundaries, `y = 0`, and the outer `x` edges; `|y| = YMAX` cannot occur.
- `cellOf` is a function of the point (`Nat.find`, lowest id), so the boundary choice is
  deterministic.
- `validCell_of_inBox` shows that *any* cell containing a free point is valid, because the
  point itself witnesses compatibility with the anchor point-boxes.

**(b) Separation.**

- `reachSq_cellBox_self = DX² + DY²`.
- `not_inBox_same_cell` chains `distSq ≤ reachSq = DX²+DY² < L ≤ s ≤ distSq` for `i ≠ j`.
- `s` is the pairwise lower bound of `Admissible.lower`, i.e. the squared minimum distance, not
  the diameter.
- Every inequality runs in the right direction.

**(c) Compatibility.** `boxCompat_of_inBox` proves both sides:

- `gapSq ≤ distSq ≤ U²` (from `upper`);
- `L ≤ s ≤ distSq ≤ reachSq` (from `lower`).

**(d) V4 normalization.**

- `flipX` relabels by `swap 0 1`:
  `X'0 = (U − X1.x, X1.y) = (0,0)` and `X'1 = (U − 0, 0) = (U,0)`, which is consistent with how
  `Admissible` pins the anchors.
- `flipY` fixes both anchors. The composite is `flipX ∘ flipY`.
- `GridEquiv` (equality of the full distance matrix up to a relabelling, anchors included) is
  witnessed by `swap 0 1`, `refl` and the sort permutation `liftPerm σ`. `liftPerm σ` fixes
  `0` and `1` (`liftPerm_zero/one`).
- `Admissible` is preserved by `Admissible.flipX/flipY/relabel`.
- Free points are transported with the *assignment* `ρ ∘ f` (`cellsOf_flipX/flipY` via
  `cellBox_rho1/2`). No equivariance of `cellOf` is needed.
- `exists_v4_minLex` takes the `LexLt`-least member of the orbit. It covers all four cases,
  including the composite-only case.
- `exists_sorted_relabel` makes `C` strictly increasing (`Tuple.sort` plus injectivity), and
  `C.toFinset` equals the canonical set.

**(e) Paper Lemma `lem:v4-roots`.** See Advisory 3. There is no gap, no unjustified extra
hypothesis, and no weakening of the conclusion that matters for soundness.

Downstream, `boxCover_of_rootCells` composes `root_cover` with `hL.trans hs`, where
`L ≤ U²/z ≤ s`. The `cutoffN` lemmas give `L ≤ U²/z`. The conclusion is literally the
`hcover` of `global_soundness_of_boxCover`, which is `CoverN` in each `Main.lean`.

## Pass 4 — DFS rules (`DFSRules.lean`)

**Rules match ISA §6.1 word for word.**

- `Visit.child` checks three premises, in this order:
  - the loop guard `k − |P| ≤ |avail ∩ [v,∞)|` (`popcount(tmp) ≥ need` with `tmp` before
    removing `v`);
  - the count rule `¬ |nxt| < k − |P| − 1` with `nxt = {w ∈ avail | v < w ∧ R v w}`, i.e.
    `popcount(nxt) < need − 1`;
  - `¬ SymPruned gs (P ∪ {v}) v`. Here
    `E = (g(M) \ M) ∩ [0,v)`, `e = min E`, `(M \ g(M)) ∩ [0,e) = ∅`.
- The while-loop "stop" of the reference is equivalent to the per-`v` guard, because
  `|avail ∩ [v,∞)|` decreases as `v` grows.
- **Literal check** (`l3_scratch/visit_literal.py`): the `Visit` rules transcribed as written
  (set semantics, natural subtraction) generate exactly the same set of states with `|P| ≤ k`
  as the ISA scan:
  - 170,508 for n = 12, 109,013 for n = 10, 2,283,126 for n = 13 (`equal: True`);
  - size-k states: 75,114 / 61,726 / 1,133,982.

**Soundness.**

- `symmetry_rule` gives `LexLt (C.image g) C` for every completion `C ⊇ M` whose new elements
  exceed `v`. No injectivity is needed. The auditor re-derived the argument independently:
  if `m` is the least element of `C \ g(C)`, then `m < e` because `e ∈ g(C) \ C`, so `m ∈ M`,
  hence `m ∈ g(M)`, a contradiction.
- `not_minLex_of_symPruned` follows from `symmetry_rule` and asymmetry.
- `visit_complete` and `visit_complete_full` show that every `MinLex` k-clique in the pool is a
  `Visit` state; they are proved by induction on the length of its least prefix.
- `symPruned_full_iff` (with `v ≥ max M` and injectivity, supplied by `poolMaps_injOn`) is the
  full-depth equivalence with `min_lex`.
- `count_rule_prune` is the count rule.

**Non-vacuity and range.**

- `cover*_of_visit` quantify only over `P.card = k`. `pool{12,10,13}_length` bind the range to
  `Finset.range 28/28/30`.
- `poolCell` maps the range bijectively onto the pool
  (`poolCell_lt_poolCell`, `validCell_poolCell`, `poolCell_poolIdx`).
- `avail` starts as the whole range and is filtered by `v < w ∧ PoolCompat v w`.
- Size-k `Visit` states are exactly the canonical cliques:
  - `⊆`: by `symPruned_full_iff` at the last step;
  - `⊇`: by `visit_complete_full`;
  - numerically: equal sets for all three sizes.
- So the search-form hypothesis is exactly as strong as the cell-id form, which is exactly the
  certificate's canonical root set.
- `RootCells grid{12,10,13}` is non-empty: `exists_rootCells{12,10,13}` prove it, and the
  auditor exhibits a concrete witness `C3_root` (Pass 6).

## Pass 5 — Bridging contract (README)

**What is precise:**

- the shift (`S = 2U` subtracted on both axes, before `coverN_of_*` is used);
- the anchors (`IntBox.point 0 0`, `IntBox.point U 0`);
- root index `t` in a cell list (free point `t+2` ↔ `C[t]`, `C` strictly increasing by cell id);
- pool index ↔ cell id (`poolCell`, strictly increasing);
- the order of free points against the reference flat box (anchors, then cells in increasing
  pool index). This was verified on all n = 10/12 reference roots.

**Why no VM can satisfy the contract unsoundly.** The binding contract is the Lean hypothesis of
`coverN_of_rootCells` / `coverN_of_visit`, whose proofs are kernel-checked, so no VM can satisfy
it unsoundly.

**What is open:** Advisories 1–2. The informal route does not cover the n = 13 dead-prefix and
segment behaviour, and the root-index mapping is unstated. Both can only stop a bridge from
going through; neither can make it unsound.

## Pass 6 — Adversarial attempts

File: `l3_scratch/Adversarial.lean`. Run as `lake env lean l3_scratch/Adversarial.lean`; it
reports 0 errors. Every claim below is kernel-checked (`decide +kernel` or `norm_num`).

| # | attempt | outcome |
|---|---|---|
| A1 | A grid with `DX² + DY² ≥ L`: `⟨U13, 8, L13⟩` (the 4×8 grid at the n = 13 scale) | `WF` holds, but `¬ (DX²+DY² < L)` is proved by the kernel, so `root_cover` cannot be instantiated. Also `¬ (4·9 ∣ 7·U12)`: ny = 9 at the 2²⁵ scale fails `Grid.WF`. |
| A2 | Mis-sized pool / out-of-range index | `(pool grid12).length ≠ 27`, `≠ 29`; `(pool grid13).length ≠ 28`. `poolCell grid12 28 = 0` and `poolCell grid13 30 = 0`, an invalid cell for n = 13. This is harmless because the search form is stated on `Finset.range 28/30` (Advisory 5). |
| A3 | A point on a four-cell corner `(U/2, 0)`, n = 12 | It lies in the closed cells 11, 12, 19 and 20, all valid. `cellOf grid12 (U/2, 0) ≤ 11` follows by `cellOf_le`. The closed-cell and lowest-id design handles it; the general lemma `validCell_of_inBox` covers every containing cell. |
| A4 | A configuration whose only valid normalization is the composite reflection | `S0 = [2,5,6,9,10,11,20,26,29,30]` (a valid compatible 10-clique). `¬MinLex` holds for `S0`, `ρ1(S0)` and `ρ2(S0)`; `MinLex` holds for `ρ3(S0) = {1,2,5,11,20,21,22,25,26,29}`. `RootCells grid12 10 C3` holds for that list, and this case is branch 4 of `exists_v4_minLex` / `root_cover`. |
| A5 | Vacuity of the search-form hypothesis | A `Visit (PoolCompat grid12) (poolMaps grid12) 10 (range 28)` state with `P.card = 10` exists, from `C3_root.visit`. |
| A6 | A clique that passes the pruned DFS but fails `min_lex`, or the reverse | Impossible in general (`symPruned_full_iff`, `visit_complete_full`). Concretely, `¬SymPruned` holds at full depth for `P3` (canonical) and `SymPruned` holds for `PS0` (non-canonical). The literal `Visit` transcription matches ISA and leaves = canonical for all three sizes (Pass 4). |
| A7 | Early firing of the irreparable rule | On the pool-index prefix `{2,3,4}` of `S0`, `SymPruned` holds at `v = 4` but not on `{2,3}` at `v = 3`. `not_minLex_of_symPruned` then shows `¬MinLex (poolMaps grid12) PS0`, so pruning there loses no canonical clique. |

## Commands (from the packet root)

```
/usr/bin/time -l lake build N101213Core N12Cert N10Cert N13Cert        # l3_scratch/build.log, build_time.txt
grep -n -w -E '<forbidden list>' N101213Core/*.lean N1{2,0,3}Cert/*.lean *.lean
lake env lean l3_scratch/AxiomSweep.lean                              # l3_scratch/axiom_sweep.out
lake env leanchecker --verbose <module>                               # per M3b module, exit 0
lake env lean l3_scratch/Adversarial.lean                             # l3_scratch/adversarial.out (0 errors)
python3 -I l3_scratch/patch_check.py
python3 -I l3_scratch/indep_roots.py 12 10 ; python3 -I l3_scratch/indep_roots.py 13   # indep_n13.txt
python3 -I l3_scratch/visit_literal.py 12 10 ; python3 -I l3_scratch/visit_literal.py 13 # visit_literal_13.txt
python3 -I l3_scratch/run_reference.py 12 10 ; python3 -I l3_scratch/run_reference.py 13 # ref13.out
python3 -I l3_scratch/ref_vs_lean_rootbox.py
python3 -I l3_scratch/cert_header2.py
```
