# N12Cert — Milestone M3a report

Status: **[L-PROBE]** — compiled, axiom-checked and differentially tested by the author only;
not independently audited.

Scope: (A) the M2 audit advisories ADV-2, ADV-3, ADV-4, ADV-6 inside `N101213Core` (additions
only), (B) the exact `n = 12` candidate algebra, (C) the 6 local frames of `n = 12`, in the new
library `N12Cert`. No VM, tree replay, root-layer or certificate-tree code.

Toolchain: Lean `v4.36.0`, Mathlib `v4.36.0`. Branch `rathmango/m2-core`, base `40775c5`
(`research/n10-12-13-lean4`, fast-forwarded).

## Acceptance gates

| Gate | Result |
|---|---|
| `lake build N101213Core N12Cert` from scratch (build outputs of both libraries deleted first) | `Build completed successfully (5087 jobs).` — 28 modules rebuilt, 0 warnings, 0 errors; 39.8 s wall (a second run: 32.0 s), peak RSS 2.48 GB (largest process, `/usr/bin/time -l`) |
| Forbidden tokens (`sorry`, `native_decide`, `ofReduceBool`, `axiom`, `opaque`, `unsafe`, `partial`, `implemented_by`, `maxRecDepth`, `maxHeartbeats`, `admit`; word match over all Lean files of both libraries) | no hits |
| Frozen paths (`N11Gate2/`, `Erdos103/`, `paper_n11/`, `paper_n10_12_13/`, `proofs/`, `research/seals/`, `Challenge.lean`, `Solution.lean`, `comparator.json`) | `git diff` empty |
| Lines ≤ 120 characters, files ≤ 10k lines | Lean: max 102 chars/line, longest file 1141 lines (`FrameData.lean`, generated); Python: max 113 |
| `#print axioms` of every main theorem | all within `[propext, Classical.choice, Quot.sound]` (61 theorems, output below) |
| Conditional theorem | `N12Cert.n12_conditional : Cover12 → minDiam 12 = √(5 + 2 * √3) ∧ h 12 = 1` |
| `lakefile.toml` | one added `[[lean_lib]] name = "N12Cert"`; `defaultTargets` unchanged |

`decide +kernel` is the only evaluation mechanism used (kernel reduction, no compiled code is
trusted). No `set_option` appears in any committed file.

## File map

### Part A — `N101213Core` (new files; no existing statement changed)

| File | Lines | Content |
|---|---|---|
| `N101213Core/BoxRules.lean` | 197 | ADV-2, ADV-3: box inclusion, `BoxClosed.mono`, pair-simultaneous FBBT step, `boxClosed_reach1_x/y` |
| `N101213Core/Lemma31Fast.lean` | 199 | ADV-4: `W`-scaled rational check `Frame31.checkFast`, equal to `Frame31.check` on valid enclosures |
| `N101213Core/Lemma31Int.lean` | 288 | ADV-4: pure-integer check `Frame31Z.check`, equal to `checkFast` of the denoted frame |
| `N101213Core/Sanity.lean` | 156 | ADV-6: `three_via_local_leaf` added (the `n = 2` instance is unchanged) |

### Parts B, C — `N12Cert`

| File | Lines | Kind | Content |
|---|---|---|---|
| `QSqrt3.lean` | 133 | hand-written | exact arithmetic and exact sign test in `ℚ(√3)` |
| `Data.lean` | 56 | generated | `S12c`, `unitEdges12`, `diamEdges12`, `U12`, `L12`, `sqrt3Lo`, `sqrt3Hi` |
| `Candidate.lean` | 140 | hand-written | `S12`, `z12`, all non-covering hypotheses of `global_soundness`, cutoff |
| `FrameData.lean` | 1141 | generated | per frame: `qs12c_f`, `Qz12_f`, `edges12_f`, `wt12_f`, `Z12_f`; `D12` |
| `CheckF0.lean` … `CheckF5.lean` | 21 each | hand-written | `Z12_f_check : Z12_f.check = true := by decide +kernel` |
| `Frames.lean` | 222 | hand-written | `Z12`, `F12`, `qs12`, frame facts, `boxClosed_local_n12` |
| `Main.lean` | 56 | hand-written | `Cover12`, `n12_global`, `n12_conditional` |
| `TamperData.lean` | 91 | generated | 18 tampered frame certificates |
| `Tamper.lean` | 55 | hand-written | 18 theorems `…_rejected : ….check = false := by decide +kernel` |

### Generator and differential check — `gen_n10_12_13/`

| File | Content |
|---|---|
| `n12_model.py` | reads the frozen certificate read-only; exact model of the candidate and frames; Python transcription of the three Lean checks |
| `gen_n12_lean.py` | emits `Data.lean`, `FrameData.lean`, `TamperData.lean`; `--check` compares byte-for-byte |
| `n12_lock4_diff.py` | differential check against the frozen reference verifier |
| `results/n12_lock4_diff.json` | its output (`"all_agree": true`) |

Regeneration (stdlib only, exact integers / `Fraction`s only):

```
python3 -B -I gen_n10_12_13/gen_n12_lean.py           # rewrite the three data files
python3 -B -I gen_n10_12_13/gen_n12_lean.py --check   # OK ×3 (byte-identical)
python3 -B -I gen_n10_12_13/n12_lock4_diff.py         # PASS
```

sha256 of the generated files and of the input:

```
175e88672382823f2184c9def4302f167331235c6bd74c4f8fc2f59b29324002  proofs/n12_exact/n12_certificate.json.gz
f63da7018afd85f7126fab95a24363743184a0f68263be3347edc608971e99ab  N12Cert/Data.lean
8eb5fe7ad8456ce6561d99ba0d0709ca37c50885581570ea21fed0cb2339c0ae  N12Cert/FrameData.lean
07344199a559a4781b62f3687bce4897e0af81b76b889bf7dd512c1d9b2709e0  N12Cert/TamperData.lean
```

## Part A — exact statements

### ADV-2: monotonicity and the pair-simultaneous FBBT step (`BoxRules.lean`)

```lean
instance : HasSubset IntBox where
  Subset b' b := b.xLo ≤ b'.xLo ∧ b'.xHi ≤ b.xHi ∧ b.yLo ≤ b'.yLo ∧ b'.yHi ≤ b.yHi

theorem InBoxes.mono {n : ℕ} {B' B : Fin n → IntBox} {X : Fin n → ℝ × ℝ} (h : InBoxes B' X)
    (hsub : ∀ i, B' i ⊆ B i) : InBoxes B X

theorem BoxClosed.mono {k : ℕ} {U : Int} {z : ℝ} {S : Fin (k + 2) → ℝ × ℝ}
    {B B' : Fin (k + 2) → IntBox} (h : BoxClosed U z S B) (hsub : ∀ i, B' i ⊆ B i) :
    BoxClosed U z S B'

structure NarrowWit where
  upx : Option Int := none
  lkx : Option Int := none
  upy : Option Int := none
  lky : Option Int := none

def NarrowWit.Valid (w : NarrowWit) (L U2 : Int) (P Q : IntBox) : Prop :=
  (∀ u, w.upx = some u →
    0 ≤ u ∧ U2 - gap1 P.yLo P.yHi Q.yLo Q.yHi * gap1 P.yLo P.yHi Q.yLo Q.yHi ≤ u * u) ∧
  (∀ l, w.lkx = some l →
    l * l ≤ L - reach1 P.yLo P.yHi Q.yLo Q.yHi * reach1 P.yLo P.yHi Q.yLo Q.yHi) ∧
  (∀ u, w.upy = some u →
    0 ≤ u ∧ U2 - gap1 P.xLo P.xHi Q.xLo Q.xHi * gap1 P.xLo P.xHi Q.xLo Q.xHi ≤ u * u) ∧
  (∀ l, w.lky = some l →
    l * l ≤ L - reach1 P.xLo P.xHi Q.xLo Q.xHi * reach1 P.xLo P.xHi Q.xLo Q.xHi)

def narrowXY (P Q : IntBox) (w : NarrowWit) : IntBox :=
  ⟨(narrow1 P.xLo P.xHi Q.xLo Q.xHi w.upx w.lkx).1, (narrow1 P.xLo P.xHi Q.xLo Q.xHi w.upx w.lkx).2,
    (narrow1 P.yLo P.yHi Q.yLo Q.yHi w.upy w.lky).1, (narrow1 P.yLo P.yHi Q.yLo Q.yHi w.upy w.lky).2⟩

def pairStep {n : ℕ} (B : Fin n → IntBox) (i j : Fin n) (wi wj : NarrowWit) : Fin n → IntBox :=
  Function.update (Function.update B i (narrowXY (B i) (B j) wi)) j (narrowXY (B j) (B i) wj)

theorem fbbt_pairStep_sound {k : ℕ} {U L : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    {B : Fin (k + 2) → IntBox} (hX : Admissible U s X) (hL : (L : ℝ) ≤ s) (hB : InBoxes B X)
    {i j : Fin (k + 2)} (hij : i ≠ j) {wi wj : NarrowWit}
    (hwi : wi.Valid L (U ^ 2) (B i) (B j)) (hwj : wj.Valid L (U ^ 2) (B j) (B i)) :
    InBoxes (pairStep B i j wi wj) X

theorem boxClosed_pairStep {L : Int} (hL : (L : ℝ) ≤ (U : ℝ) ^ 2 / z) {i j : Fin (k + 2)}
    (hij : i ≠ j) {wi wj : NarrowWit}
    (hwi : wi.Valid L (U ^ 2) (B i) (B j)) (hwj : wj.Valid L (U ^ 2) (B j) (B i))
    (h : BoxClosed U z S (pairStep B i j wi wj)) : BoxClosed U z S B

theorem boxClosed_pairStep_of_subset … {B' : Fin (k + 2) → IntBox}
    (hsub : ∀ m, pairStep B i j wi wj m ⊆ B' m) (h : BoxClosed U z S B') : BoxClosed U z S B
```

`pairStep` is one inner step of the reference `propagate_5sweep_flat`: `npx`, `npy`, `nqx`,
`nqy` are all computed from the pre-pair snapshot `px, py, qx, qy`, and `narrow1` already has the
reference's guard convention (lower trims guarded by the *original* endpoints, applied to the
post-upper interval). The reference's `(ca, bd)` and `(bc, da)` guard tests decide whether a
rule is applied; in Lean that is the choice `some`/`none`, which needs no proof. Also provided:
`NarrowWit.check` (Boolean form of `Valid`, with `NarrowWit.valid_of_check`), `gap1_comm`,
`reach1_comm` (the reference uses one `ny`/`fy` for both sides of the pair).

### ADV-3 (`BoxRules.lean`)

```lean
theorem boxClosed_reach1_x (i j : Fin (k + 2))
    (h : reach1 (B i).xLo (B i).xHi (B j).xLo (B j).xHi < 0) : BoxClosed U z S B
theorem boxClosed_reach1_y (i j : Fin (k + 2))
    (h : reach1 (B i).yLo (B i).yHi (B j).yLo (B j).yHi < 0) : BoxClosed U z S B
```

### ADV-4: cheaper Lemma 3.1 checks (`Lemma31Fast.lean`, `Lemma31Int.lean`)

```lean
def colBoundW (c : QIv) (T : ℚ) : ℚ := maxQ2 (c.hi - T) (T - c.lo)   -- maxQ2: one comparison

def Frame31.dirCheckFast (F : Frame31 n) (m : Fin n) (ax sg : Bool) : Bool :=
  decide (EWQ F.a F.b F.Q (F.edges.zip (F.wt m ax sg)) F.W m ax sg +
    F.R * ((qwSum F.a F.b (F.edges.zip (F.wt m ax sg)) : ℕ) : ℚ) < (F.W : ℚ))

theorem Frame31.checkFast_eq_check (F : Frame31 n) (hQ : ∀ m, QBoxValid (F.Q m)) :
    F.checkFast = F.check                         -- QBoxValid Q: lo ≤ hi on both coordinates

theorem Frame31.checkFast_sound …                 -- statement of check_sound with checkFast

structure Frame31Z (n : ℕ) where
  a : Fin n
  b : Fin n
  edges : List (Edge n)
  D : ℕ                                           -- common denominator of the enclosure
  Qz : List ((Int × Int) × (Int × Int))           -- numerators ((x_lo, x_hi), (y_lo, y_hi))
  Rn : ℕ
  Rd : ℕ                                          -- R_f = Rn / Rd
  W : ℕ
  wts : List (List ℕ)                             -- row 4 * m + 2 * ax + sg

def Frame31Z.toFrame31 (Z : Frame31Z n) : Frame31 n where
  a := Z.a
  b := Z.b
  edges := Z.edges
  Q := fun m => castBox Z.D (Z.qz m)
  R := (Z.Rn : ℚ) / Z.Rd
  W := Z.W
  wt := Z.wt

def Frame31Z.dirCheck (Z : Frame31Z n) (m : Fin n) (ax sg : Bool) : Bool :=
  decide ((Z.Rd : Int) * EZ Z.a Z.b Z.qz (Z.edges.zip (Z.wt m ax sg)) (Z.W * Z.D) m ax sg +
    ((Z.Rn * qwSum Z.a Z.b (Z.edges.zip (Z.wt m ax sg)) * Z.D : ℕ) : Int) <
      ((Z.W * Z.D * Z.Rd : ℕ) : Int))

theorem Frame31Z.check_eq (Z : Frame31Z n) (hD : 0 < Z.D) (hRd : 0 < Z.Rd) :
    Z.check = Z.toFrame31.checkFast

theorem Frame31Z.check_toFrame31 {Z : Frame31Z n} (h : Z.check = true) {qs : Fin n → ℝ × ℝ}
    (hQ : ∀ m, InQBox (Z.toFrame31.Q m) (qs m)) : Z.toFrame31.check = true

theorem Frame31Z.check_sound …                    -- Lemma 3.1(a) for Z.toFrame31 from Z.check
```

Both new checks are proved **equal** (as Booleans) to the previous one, so nothing is gained or
lost in acceptance: `Frame31Z.check Z = Frame31.checkFast Z.toFrame31 = Frame31.check
Z.toFrame31` for `D, Rd > 0` and nonempty enclosure intervals.

Measured kernel cost on the real frame 0 of `n = 12` (same scratch file shape, `import N12Cert`,
import-only baseline 2.4 s / 2.57 GB):

| Check evaluated by `decide +kernel` | Wall | Peak RSS |
|---|---|---|
| `(F12 0).check` (M2 rational check) | 16.5 s | 5.94 GB |
| `(F12 0).checkFast` (`W`-scaled rational) | 18.7 s | 5.82 GB |
| `Z12_0.check` (integer) | 7.3 s | 3.84 GB |

The `W`-scaled rational form by itself is **not** measurably cheaper (within noise of the M2
check): kernel time is dominated by `ℚ` normalization, not by the repeated arguments named in
ADV-4. The integer form removes that cost: about 3× less kernel time above the import baseline
(4.9 s vs 14.1 s) and about 2.7× less extra memory (1.3 GB vs 3.4 GB).

### ADV-6 (`Sanity.lean`)

```lean
theorem sanityTriB_closed : BoxClosed 1000 1 sanityTriS sanityTriB
theorem three_via_local_leaf : minDiam 3 = 1 ∧ h 3 = 1
```

Adapted from the auditor's `LocalLeafInstance.lean` (names prefixed `sanityTri…`, lines wrapped);
`Frame31.check` and `localCheck` are evaluated by `decide +kernel`, the leaf is closed by
`boxClosed_local`, and `global_soundness_of_boxCover` is applied.

## Part B — the candidate (`Candidate.lean`)

```lean
def S12cF (i : Fin 12) : (ℚ × ℚ) × (ℚ × ℚ) := S12c.getD i.val ((0, 0), (0, 0))
noncomputable def S12 : Fin 12 → ℝ × ℝ := fun i => pt3 (S12cF i)   -- (a + b √3, c + d √3)
noncomputable def z12 : ℝ := 5 + 2 * Real.sqrt 3

theorem z12_pos : 0 < z12
theorem z12_root : z12 ^ 2 - 10 * z12 + 13 = 0
theorem S12_sep : ∀ i j : Fin 12, i ≠ j → 1 ≤ distSq (S12 i) (S12 j)                     -- hS1
theorem S12_le_z12 : ∀ i j : Fin 12, distSq (S12 i) (S12 j) ≤ z12                        -- hS2
theorem S12_active : ∀ i : Fin 12, ∃ j : Fin 12, j ≠ i ∧
    (distSq (S12 i) (S12 j) = 1 ∨ distSq (S12 i) (S12 j) = z12)                          -- hSact
theorem S12_unit_edges : ∀ e ∈ unitEdges12, distSq (S12 e.1) (S12 e.2) = 1
theorem S12_diam_edges : ∀ e ∈ diamEdges12, distSq (S12 e.1) (S12 e.2) = z12
theorem S12c_active_degree : ∀ i : Fin 12,
    3 ≤ ((unitEdges12 ++ diamEdges12).filter fun e => e.1 = i ∨ e.2 = i).length
theorem cutoff12 : (L12 : ℝ) ≤ (U12 : ℝ) ^ 2 / z12       -- U12 = 2 ^ 25, L12 = 133020603725856
theorem U12_pos : 0 < U12
```

Method (`QSqrt3.lean`): a pair `(a, b) : ℚ × ℚ` denotes `q3 (a, b) = a + b √3`; `q3_add`,
`q3_sub`, `q3_mul` transport the operations; `distSq (pt3 c) (pt3 d) = q3 (dsq3 c d)`;
`q3nonneg` is an exact decidable sign test with `q3_nonneg : q3nonneg p = true → 0 ≤ q3 p`.
Every statement above reduces to a finite computation on the table `S12c`, evaluated by
`decide +kernel` (`S12c_sep`, `S12c_le_z`, `S12c_active`, `S12c_unit_edges`,
`S12c_diam_edges`, `cutoff12c`). No interval enclosure of `√3` is used in Part B.

## Part C — the 6 local frames (`Frames.lean`)

```lean
def Z12 (f : Fin 6) : Frame31Z 12            -- generated Z12_0 … Z12_5
def F12 (f : Fin 6) : Frame31 12 := (Z12 f).toFrame31
noncomputable def qs12 (f : Fin 6) : Fin 12 → ℝ × ℝ := fun m => pt3 (qs12cF f m)

theorem Z12_check : ∀ f : Fin 6, (Z12 f).check = true
theorem Z12_anchors : ∀ f : Fin 6, diamEdges12.getD f.val (0, 0) = ((Z12 f).a, (Z12 f).b)
theorem Z12_edges : ∀ f : Fin 6, (Z12 f).edges =
    (unitEdges12.map fun e => (⟨e.1, e.2, false⟩ : Edge 12)) ++
      ((diamEdges12.filter fun e => e ≠ ((Z12 f).a, (Z12 f).b)).map fun e => ⟨e.1, e.2, true⟩)
theorem Z12_params : ∀ f : Fin 6, (Z12 f).Rn = 1 ∧ (Z12 f).Rd = 100 ∧
    (Z12 f).W = 1000000000000 ∧ (Z12 f).D = D12 ∧ (Z12 f).edges.length = 26
theorem F12_params (f : Fin 6) : (F12 f).R = 1 / 100 ∧ (F12 f).W = 1000000000000
theorem Z12_wt_length : ∀ f : Fin 6, ∀ m : Fin 12, m ≠ (Z12 f).a → m ≠ (Z12 f).b →
    ∀ ax sg : Bool, ((Z12 f).wt m ax sg).length = (Z12 f).edges.length
theorem Q12_eq_bracket : ∀ f : Fin 6, ∀ m : Fin 12,
    (F12 f).Q m = q3Box sqrt3Lo sqrt3Hi (qs12cF f m)

theorem qs12_inQBox (f : Fin 6) (m : Fin 12) : InQBox ((F12 f).Q m) (qs12 f m)
theorem qs12_anchor0 (f : Fin 6) : qs12 f (F12 f).a = (0, 0)
theorem qs12_anchor1 (f : Fin 6) : qs12 f (F12 f).b = (1, 0)
theorem qs12_frame (f : Fin 6) (v w : Fin 12) :
    distSq (qs12 f v) (qs12 f w) = distSq (S12 v) (S12 w) / z12
theorem qs12_unit (f : Fin 6) : ∀ e ∈ (F12 f).edges, e.diam = false →
    distSq (qs12 f e.i) (qs12 f e.j) = 1 / z12
theorem qs12_diam (f : Fin 6) : ∀ e ∈ (F12 f).edges, e.diam = true →
    distSq (qs12 f e.i) (qs12 f e.j) = 1
theorem qs12_isFrameOf (f : Fin 6) : IsFrameOf (1 / z12) (qs12 f) (candidateSet S12)
theorem F12_check (f : Fin 6) : (F12 f).check = true

theorem lemma31_n12 (f : Fin 6) {q : Fin 12 → ℝ × ℝ} {u : ℝ}
    (ha : q (F12 f).a = qs12 f (F12 f).a) (hb : q (F12 f).b = qs12 f (F12 f).b)
    (hclose : ∀ m, m ≠ (F12 f).a → m ≠ (F12 f).b →
      |(q m).1 - (qs12 f m).1| ≤ ((F12 f).R : ℝ) ∧ |(q m).2 - (qs12 f m).2| ≤ ((F12 f).R : ℝ))
    (hunit : ∀ e ∈ (F12 f).edges, e.diam = false → u ≤ distSq (q e.i) (q e.j))
    (hdiam : ∀ e ∈ (F12 f).edges, e.diam = true → distSq (q e.i) (q e.j) ≤ 1)
    (hu : 1 / z12 ≤ u) :
    q = qs12 f ∧ u = 1 / z12

theorem boxClosed_local_n12 (f : Fin 6) {B : Fin 12 → IntBox} {sx sy : Bool}
    {τ : Fin 12 → Fin 12} (hchk : localCheck (F12 f) U12 B sx sy τ = true) :
    BoxClosed U12 z12 S12 B
```

Notes.

* **C.1.** `F12 f` is the `Frame31` value: anchors = diameter edge `f` (`Z12_anchors`), edges =
  the 21 unit edges followed by the 5 other diameter edges, in the reference order
  (`Z12_edges`; 26 per frame), `R_f = 1/100`, `W = 10¹²` (`F12_params`), certificate weights
  (table row `4m + 2·ax + sg` = certificate row `4·pos(m) + 2·ax + sg`, `sg = 0` ↔ `+e`, the
  reference's `dir_k % 2 == 0`). `qs12 f` is the exact realization; the generator computes it
  both by the reference chain (`unnorm → frame 0 → frame f`) and by direct similarity
  normalization of `S12` and asserts equality, and asserts frame 0 equals the certificate's
  `frame0_coords_q_sqrt3`.
* **C.2.** The kernel evaluates the *integer* check `Z12_f.check`; `F12_check` then gives
  `Frame31.check (F12 f) = true` by `Frame31Z.check_toFrame31` (theorem, not evaluation).
  Evaluating `(F12 0).check` directly by `decide +kernel` also succeeds (table above) but costs
  about 3× more; it is not part of the build.
* **C.3 / ADV-7.** `qs12_frame` holds for *all* pairs `v, w` with the identity labelling, for
  every frame: all six frames realize the same labelled candidate `S12`. `qs12_inQBox` is
  proved by exact sign tests in `ℚ(√3)` (`q3inBox`), not by trusting the `√3` bracket.
  `boxClosed_local_n12` discharges every frame hypothesis of `boxClosed_local`; `qs12_isFrameOf`
  is the `IsFrameOf` form.

### Per-frame kernel cost (`/usr/bin/time -l lake env lean N12Cert/CheckF<f>.lean`)

Import-only baseline of such a file: 1.9 s wall, 1.34 GB RSS.

| Frame | Anchors | Wall (run 1 / run 2) | User (run 2) | Peak RSS |
|---|---|---|---|---|
| 0 | (0, 11) | 7.33 s / 7.05 s | 5.66 s | 2.62 GB |
| 1 | (1, 4) | 7.11 s / 6.43 s | 5.21 s | 2.61 GB |
| 2 | (2, 4) | 6.50 s / 6.30 s | 5.13 s | 2.62 GB |
| 3 | (3, 8) | 6.96 s / 5.97 s | 4.80 s | 2.61 GB |
| 4 | (6, 11) | 7.24 s / 6.63 s | 5.33 s | 2.61 GB |
| 5 | (7, 8) | 6.81 s / 9.39 s | 5.91 s | 2.61 GB |

`Tamper.lean` (18 kernel evaluations to `false`): 4.6 s wall, 1.48 GB.

## Reference semantics (Lock 4) and why the translation is outward

Reference: `gpu_certified/phase1/verify_exact_cert.py`, `verify_header_and_frames`, block
"Lock 4" (and the `n == 12` branch that builds `Q_frames`).

| Reference | Lean |
|---|---|
| `Qf[k] = Q3.to_ratbox(s3_box)` = `RatBox(a) + RatBox(b) * [s_lo, s_hi]` | `q3Box sqrt3Lo sqrt3Hi` — `Q12_eq_bracket` proves the Lean enclosure *is* this box |
| unit edge: `qf = 2` if an endpoint is an anchor else `8`; `RatBox(-2) * (Qf[ei] - Qf[ej])` | `Edge.qe`, `Edge.acoefIv` (`diam = false`) |
| diameter edge ≠ anchor pair: `qf = 0`, `RatBox(2) * (…)` | `Edge.qe`, `Edge.acoefIv` (`diam = true`) |
| `col_inc`: `+w·a_iv` at `ei`, `-w·a_iv` at `ej`; `lo_acc`, `hi_acc` | `colIv` |
| `sum_wA = [lo_acc, hi_acc] * (1 / w_scale)`; `r_vm = t - sum_wA`; `E_v += r_vm.max_abs()` | `resBound`, `EvQ` |
| `E_v + R_f * R(qf_w_sum, w_scale) < 1` | `Frame31.dirCheck` |
| `0 < R_f < 1`, `w_scale > 0`, weights `≥ 0` | `Frame31.check` (weights are `ℕ`) |

**Where the reference uses fixed point.** For `n = 12` the Lock 4 computation itself is exact
`fractions.Fraction` arithmetic; there is no rounding step in it. The only non-exact input is
the certificate's dyadic bracket of `√3` (`sqrt3_bracket`, denominators `2²⁴³` and `2²⁴⁵`,
width `1.8 · 10⁻⁷⁴`), through which the exact `ℚ(√3)` frame coordinates become rational
intervals. (`RatBox.sqrt_outward`, the reference's `2²⁴⁵` fixed-point square root, is used only
in the Kronecker–RUR path of `n = 10, 13`, not for `n = 12`.)

**Why the Lean translation never accepts a frame the reference rejects.**

1. The Lean enclosure is the reference's, endpoint for endpoint (`Q12_eq_bracket` in Lean;
   `n12_lock4_diff.py` (2) against the reference's own `tilde_q`). No interval is narrowed.
2. The rescaling to integers is exact: all endpoints have denominators dividing
   `D12 = 26 · 2²⁴⁵`, and `Frame31Z.check_eq` / `Frame31.checkFast_eq_check` are *equalities*
   with `Frame31.check`. No rounding occurs anywhere, so there is no direction to be wrong in.
3. `Frame31.check` is the reference inequality, term by term (table above). The differential
   script confirms exact equality `EvQ = E_v`, `qwSum = qf_w_sum` on all 6 × 40 directions.
4. Independently of the bracket, `q*_f ∈ Q_f` is a Lean theorem (`qs12_inQBox`), so soundness
   does not rest on the certificate's bracket being correct.
5. The structural tests the reference performs and `Frame31.check` does not (edge list, anchor
   pair, row lengths; audit 024 ADV-1) are Lean theorems for this data: `Z12_edges`,
   `Z12_anchors`, `Z12_wt_length`, `Z12_params`.

### Differential check (`n12_lock4_diff.py`, result PASS)

Per frame: (1) the reference verdict from the frozen `verify_header_and_frames`; (2) enclosure
identity; (3) exact equality of `E_v`, `qf_w_sum` (reference loop re-run with the reference's
`RatBox`) with the transcribed Lean quantities `EvQ`, `qwSum`, `EWQ = W·E_v` and the integer
inequality; maximum of `E_v + R_f·qf_w_sum / W` over the 40 directions: `0.680735444291` for
every frame; (4) verdict equality reference ↔ transcribed Lean checks on the 3 Lean-checked
tampers (all rejected by both) and on a 21-case sweep of single-value perturbations of `R_f`,
`weight_scale` and one weight (frames 0–4: 14 accepted / 7 rejected; frame 5: 15 / 6; agreement
in all 6 × 24 cases).

Tampers evaluated in the Lean kernel (`Tamper.lean`, all `= false`), per frame `f`:

| Name | Single value changed | Reference verdict |
|---|---|---|
| `Z12_f_tw` | largest weight of certificate row 0 → `0` | `Lock 4 interval Lemma 3.1 failed at frame f, dir 0` |
| `Z12_f_tR` | `R_f`: `1/100` → `1/50` | `Lock 4 … failed at frame f` (dir 0, or dir 1 for `f = 3, 5`) |
| `Z12_f_tW` | `weight_scale`: `10¹²` → `5·10¹¹` | `Lock 4 … failed at frame f, dir 0` |

The link between the Python transcription and Lean is the kernel itself: the 6 untampered
checks evaluate to `true` and the 18 tampered ones to `false`, as the transcription predicts.
The 21-case sweep is checked on the Python side only.

## The conditional theorem (`Main.lean`)

```lean
def Cover12 : Prop :=
  ∀ (s : ℝ) (X : Fin 12 → ℝ × ℝ), (U12 : ℝ) ^ 2 / z12 ≤ s → Admissible U12 s X →
    ∃ X', GridEquiv X X' ∧ Admissible U12 s X' ∧
      ∃ B : Fin 12 → IntBox, InBoxes B X' ∧ BoxClosed U12 z12 S12 B

theorem n12_global (hcover : Cover12) :
    minDiam 12 = Real.sqrt z12 ∧ IsMinimiser 12 (candidateSet S12) ∧
      (∀ A, IsMinimiser 12 A → Congruent A (candidateSet S12)) ∧ h 12 = 1

theorem n12_conditional (hcover : Cover12) :
    minDiam 12 = Real.sqrt (5 + 2 * Real.sqrt 3) ∧ h 12 = 1

theorem n12_conditional_of_cover (hcover : … ConeImprovable … ∨ FrameIdentified …) :
    minDiam 12 = Real.sqrt (5 + 2 * Real.sqrt 3) ∧ h 12 = 1
```

`minDiam`, `h`, `IsMinimiser`, `Congruent` are the canonical definitions of `Erdos103.Defs`.
`Cover12` is exactly the cover hypothesis of `N101213Core.global_soundness_of_boxCover` at
`k = 10`, `U = U12`, `z = z12`, `S = S12`. Every `BoxClosed` leaf rule is now usable for
`n = 12` without further algebra: interval / FBBT / Farkas rules need `cutoff12`, cone leaves
need nothing, local leaves are `boxClosed_local_n12`.

## `#print axioms` (pasted output, 61 theorems)

```
'N101213Core.InBoxes.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.BoxClosed.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.NarrowWit.valid_of_check' depends on axioms: [propext, Quot.sound]
'N101213Core.fbbt_narrowXY_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.fbbt_pairStep_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxClosed_pairStep' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxClosed_pairStep_of_subset' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxClosed_reach1_x' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxClosed_reach1_y' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.Frame31.checkFast_eq_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.Frame31.checkFast_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.Frame31.check_of_checkFast' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.Frame31Z.check_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.Frame31Z.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.Frame31Z.check_toFrame31' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.sanityTriB_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.three_via_local_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.q3_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.distSq_pt3' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.inQBox_pt3' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.z12_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.z12_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.S12_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.S12_le_z12' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.S12_active' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.S12_unit_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.S12_diam_edges' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.S12c_active_degree' depends on axioms: [propext]
'N12Cert.cutoff12' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.Z12_0_check' depends on axioms: [propext]
'N12Cert.Z12_1_check' depends on axioms: [propext]
'N12Cert.Z12_2_check' depends on axioms: [propext]
'N12Cert.Z12_3_check' depends on axioms: [propext]
'N12Cert.Z12_4_check' depends on axioms: [propext]
'N12Cert.Z12_5_check' depends on axioms: [propext]
'N12Cert.Z12_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.Z12_anchors' depends on axioms: [propext]
'N12Cert.Z12_edges' depends on axioms: [propext]
'N12Cert.Z12_params' depends on axioms: [propext]
'N12Cert.Z12_wt_length' depends on axioms: [propext]
'N12Cert.F12_params' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.Q12_eq_bracket' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.qs12_inQBox' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.qs12_anchor0' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.qs12_anchor1' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.qs12_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.qs12_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.qs12_diam' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.qs12_isFrameOf' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.F12_check' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.lemma31_n12' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.boxClosed_local_n12' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.n12_global' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.n12_conditional' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.n12_conditional_of_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
'N12Cert.Z12_0_tw_rejected' depends on axioms: [propext]
'N12Cert.Z12_0_tR_rejected' depends on axioms: [propext]
'N12Cert.Z12_0_tW_rejected' depends on axioms: [propext]
'N12Cert.Z12_5_tw_rejected' depends on axioms: [propext]
'N12Cert.Z12_5_tR_rejected' depends on axioms: [propext]
'N12Cert.Z12_5_tW_rejected' depends on axioms: [propext]
```

The scratch file ended with a deliberately false `example : (1 : Nat) = 2 := by decide`, which
reported an error, so the run was a real elaboration.

## What remains

1. **The covering hypothesis `Cover12`** — the whole tree side: root cover (Lemma `v4-roots`),
   tree replay / VM, composition of the `boxClosed_*` rules. Out of scope here by instruction.
2. **`localCheck` at leaves.** `boxClosed_local_n12` takes `localCheck (F12 f) U12 B sx sy τ =
   true` as a hypothesis. `localCheck` is stated over `ℚ` with `(F12 f).Q` (now `castBox`
   values); evaluating it per leaf in the kernel has not been measured, and an integer form
   (as done for `Frame31.check`) may be wanted by the tree-replay design.
3. **`n = 10`, `n = 13`.** Their candidates are not in a quadratic field; `QSqrt3.lean` does not
   apply. `Frame31Z` and the generator structure are reusable, the exact-existence argument
   (ADV-7) is not.
4. **Exactness of the edge sets.** Proved: listed unit edges have squared length `1`, listed
   diameter edges `z12`, all pairs lie in `[1, z12]`. Not proved (not needed by
   `global_soundness`): that no *other* pair is active (the reference's strict inactive-pair
   bounds); it would need irrationality of `√3` or strict sign tests.
5. The 21-case perturbation sweep of the differential check is not mirrored in Lean (only the
   3 tampers per frame are).

## Risks and points an auditor should check

* **Generated data is trusted only through Lean theorems, but the correspondence "table =
  certificate" is established by the generator.** `Z12_edges`, `Z12_anchors`, `Z12_params`,
  `Q12_eq_bracket` tie the frame data to `unitEdges12`, `diamEdges12`, `sqrt3Lo/Hi`, which are
  themselves generated. Nothing in the soundness chain depends on that correspondence (a wrong
  table would make a proof fail or prove a statement about a different, still valid, frame),
  but "these are the certificate's frames" is a generator-level claim, checkable by
  `gen_n12_lean.py --check` and by reading `n12_model.py`.
* **Weights.** The certificate weights are not required to be the reference's for soundness;
  only `Z12_f.check = true` matters. Their identity with the certificate is again a
  generator-level claim (and is what the differential check (3) exercises).
* **`q3nonneg` is only proved sound**, which is all that is used.
* **Python transcription.** `n12_model.lean_check*` are hand transcriptions of the Lean
  definitions; the differential check compares the reference with *them*. The transcription is
  pinned to Lean only on the 24 kernel-evaluated verdicts (6 `true`, 18 `false`).
* **Kernel memory.** Each frame check peaks at about 2.6 GB RSS, of which about 1.3 GB is the
  import baseline; lake builds the six `CheckF*` files in parallel.
* **ADV-4 outcome.** The suggested rational restructuring alone did not reduce kernel cost; the
  integer form did (about 3×). `Frame31.checkFast` is kept because the integer check is proved
  equal to it.
* `Sanity.lean` gained two `decide +kernel` evaluations (tiny frame); it remains unused by the
  certificates.
