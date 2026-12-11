# N101213Core — Milestone M2 report (size-generic real-side Lean core)

Status: **[L-PROBE]** — compiled and axiom-checked by the author only; not independently audited.

Library `N101213Core` (Lean `v4.36.0`, Mathlib `v4.36.0`), imports only `Erdos103.Minimiser`
and Mathlib. It does not import `N11Gate2` and does not define or assume any VM / certificate
encoding. Everything is generic in `n = k + 2` (configurations `Fin (k + 2) → ℝ × ℝ`, anchors at
indices `0` and `1`).

Build: `lake build N101213Core` → `Build completed successfully (5050 jobs)`, no warnings.
Hygiene: 0 `sorry`, 0 `native_decide`, 0 `axiom` / `opaque` / `unsafe` / `partial` /
`implemented_by`, 0 `set_option maxRecDepth`, all lines ≤ 120 chars, largest file 859 lines.
`lakefile.toml`: one added `[[lean_lib]] name = "N101213Core"`; `defaultTargets` unchanged.

## File map

| File | Lines | Content | Paper reference |
|---|---|---|---|
| `Basic.lean` | 151 | `distSq`, `smulPt`, `IntBox`, `InBox`, `InBoxes`, `Admissible`, `toPlane`/`ofPlane` | Lock 1, eq. (box-bounds) |
| `Interval.lean` | 440 | gap/reach, interval leaves, witnessed FBBT narrowing, splits | Prop. `interval-farkas` (a) |
| `Farkas.lean` | 224 | secant/tangent relaxations, `farkasCheck`, `farkas_leaf` | Prop. `interval-farkas` (b) |
| `Lemma31.lean` | 597 | Lemma 3.1 equality-forcing form, rational check `Frame31.check` | Lemma `lemma31` (a), Lock 4 |
| `LocalLeaf.lean` | 247 | local-leaf transfer with `(sx, sy, τ)` | Lemma `lemma31` (b) |
| `Cone.lean` | 252 | `ConeImprovable`, `cone_perturb`, box-only `coneCheck` | Lemma `cone` (local half) |
| `Congruence.lean` | 204 | equal distance matrices ⇒ planar isometry ⇒ `Congruent` | used by the synthesis |
| `Global.lean` | 859 | `z0`, normalization, `V₄` transport, `cone_step`, `BoxClosed`, closing theorem | Lemma `cone` (global half), Lock 1/2, Thm. `global-soundness` |
| `Sanity.lean` | 49 | closing theorem instantiated at `n = 2` (non-vacuity) | — |

## Core definitions (exact)

```lean
def distSq (p q : ℝ × ℝ) : ℝ := (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

structure IntBox where xLo xHi yLo yHi : Int      -- signed integer box
def InBox (b : IntBox) (p : ℝ × ℝ) : Prop :=
  (b.xLo : ℝ) ≤ p.1 ∧ p.1 ≤ b.xHi ∧ (b.yLo : ℝ) ≤ p.2 ∧ p.2 ≤ b.yHi
def InBoxes (B : Fin n → IntBox) (X : Fin n → ℝ × ℝ) : Prop := ∀ i, InBox (B i) (X i)

structure Admissible {k : ℕ} (U : Int) (s : ℝ) (X : Fin (k + 2) → ℝ × ℝ) : Prop where
  anchor0 : X 0 = (0, 0)
  anchor1 : X 1 = ((U : ℝ), 0)
  lower : ∀ i j, i ≠ j → s ≤ distSq (X i) (X j)
  upper : ∀ i j, distSq (X i) (X j) ≤ (U : ℝ) ^ 2
```

`s` is the *real* squared unit scale `s* = U² / D(n)²` of the normalized frame. The integer
cutoff `L` of the certificates enters every statement only through a hypothesis `(L : ℝ) ≤ s`
(or `(L : ℝ) ≤ U² / z`).

## Theorem list (exact statements)

### 1. Lemma 3.1, equality-forcing form — `Lemma31.lean`

Edges are `structure Edge (n) where i j : Fin n; diam : Bool`. `Edge.qe a b e` is the quadratic
remainder constant (`0` for a diameter edge, `2` for a unit edge incident to an anchor, `8`
otherwise). `Edge.Ok qs q e` is the edge inequality (`‖q_i - q_j‖² ≥ ‖q*_i - q*_j‖²` for unit
edges, `≤` for diameter edges).

```lean
theorem lemma31_real (a b : Fin n) (edges : List (Edge n)) (wt : Fin n → Bool → Bool → List ℕ)
    {W : ℕ} (hW : 0 < W) {R : ℝ} (hR : 0 ≤ R) {qs q : Fin n → ℝ × ℝ}
    (ha : q a = qs a) (hb : q b = qs b)
    (hclose : ∀ m, m ≠ a → m ≠ b → |(q m).1 - (qs m).1| ≤ R ∧ |(q m).2 - (qs m).2| ≤ R)
    (hedge : ∀ e ∈ edges, e.Ok qs q)
    (hdir : ∀ m, m ≠ a → m ≠ b → ∀ ax sg,
      resL1 a b qs (edges.zip (wt m ax sg)) W m ax sg +
        R * (qwSum a b (edges.zip (wt m ax sg)) : ℝ) / W < 1) :
    q = qs
```

Decidable rational check (`Frame31` carries anchors `a b`, `edges`, a rational enclosure
`Q : Fin n → QIv × QIv` of `q*`, radius `R : ℚ`, scale `W : ℕ` and non-negative integer weights
`wt m ax sg : List ℕ`, one list per signed direction):

```lean
def Frame31.dirCheck (F : Frame31 n) (m : Fin n) (ax sg : Bool) : Bool :=
  decide (EvQ F.a F.b F.Q (F.edges.zip (F.wt m ax sg)) F.W m ax sg +
    F.R * (((qwSum F.a F.b (F.edges.zip (F.wt m ax sg)) : ℕ) : ℚ) / (F.W : ℚ)) < 1)

def Frame31.check (F : Frame31 n) : Bool :=
  decide (0 < F.W) && decide (0 < F.R) && decide (F.R < 1) && (F.edges.any fun e => !e.diam) &&
    (List.finRange n).all fun m => decide (m = F.a) || decide (m = F.b) ||
      (F.dirCheck m false false && F.dirCheck m false true &&
        F.dirCheck m true false && F.dirCheck m true true)

theorem Frame31.check_sound (F : Frame31 n) (hchk : F.check = true)
    {qs q : Fin n → ℝ × ℝ} {u un : ℝ}
    (hQ : ∀ m, InQBox (F.Q m) (qs m))
    (ha : q F.a = qs F.a) (hb : q F.b = qs F.b)
    (hclose : ∀ m, m ≠ F.a → m ≠ F.b →
      |(q m).1 - (qs m).1| ≤ (F.R : ℝ) ∧ |(q m).2 - (qs m).2| ≤ (F.R : ℝ))
    (hunit : ∀ e ∈ F.edges, e.diam = false →
      distSq (qs e.i) (qs e.j) = un ∧ u ≤ distSq (q e.i) (q e.j))
    (hdiam : ∀ e ∈ F.edges, e.diam = true →
      distSq (qs e.i) (qs e.j) = 1 ∧ distSq (q e.i) (q e.j) ≤ 1)
    (hu : un ≤ u) :
    q = qs ∧ u = un
```

`u = un` is the scale recovery `u* = u_n*`. `EvQ` is the interval upper bound of the
`ℓ¹` residual `‖e_v − Σ w_e A_e(q*) / W‖₁` over the enclosure `Q` (reference:
`E_v + R_f * R(qf_w_sum, w_scale) < 1` in `verify_exact_cert.py`, Lock 4).

### 2. Local-leaf transfer, Lemma 3.1(b) — `LocalLeaf.lean`

```lean
def localCheck (F : Frame31 (k + 2)) (U : Int) (B : Fin (k + 2) → IntBox) (sx sy : Bool)
    (τ : Fin (k + 2) → Fin (k + 2)) : Bool :=
  decide (0 < U) && decide (τ 0 = if sx then F.b else F.a) &&
    decide (τ 1 = if sx then F.a else F.b) && decide (List.ofFn τ).Nodup &&
    (List.finRange (k + 2)).all fun i => decide (i = 0) || decide (i = 1) ||
      (decide (((B i).xHi : ℚ) / (U : ℚ) - (reflQ sx sy (F.Q (τ i))).1.lo ≤ F.R) &&
        decide ((reflQ sx sy (F.Q (τ i))).1.hi - ((B i).xLo : ℚ) / (U : ℚ) ≤ F.R) &&
        decide (((B i).yHi : ℚ) / (U : ℚ) - (reflQ sx sy (F.Q (τ i))).2.lo ≤ F.R) &&
        decide ((reflQ sx sy (F.Q (τ i))).2.hi - ((B i).yLo : ℚ) / (U : ℚ) ≤ F.R))

theorem local_leaf_sound (F : Frame31 (k + 2)) (hF : F.check = true)
    {qs : Fin (k + 2) → ℝ × ℝ} (hQ : ∀ m, InQBox (F.Q m) (qs m))
    (hqa : qs F.a = (0, 0)) (hqb : qs F.b = (1, 0)) {un : ℝ} (hun : 0 < un)
    (hunit : ∀ e ∈ F.edges, e.diam = false → distSq (qs e.i) (qs e.j) = un)
    (hdiam : ∀ e ∈ F.edges, e.diam = true → distSq (qs e.i) (qs e.j) = 1)
    {U : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ} {B : Fin (k + 2) → IntBox}
    (hX : Admissible U s X) (hs : (U : ℝ) ^ 2 * un ≤ s) (hB : InBoxes B X)
    {sx sy : Bool} {τ : Fin (k + 2) → Fin (k + 2)} (hchk : localCheck F U B sx sy τ = true) :
    s = (U : ℝ) ^ 2 * un ∧ Function.Bijective τ ∧
      (∀ i, X i = smulPt (U : ℝ) (reflPt sx sy (qs (τ i)))) ∧
      ∀ i j, distSq (X i) (X j) = (U : ℝ) ^ 2 * distSq (qs (τ i)) (qs (τ j))
```

`reflPt sx sy` is the `V₄` element (`sx`: `x ↦ 1 − x`, `sy`: `y ↦ −y`) on the normalized frame;
`τ` is the label map `π`.

### 3. Interval / FBBT soundness — `Interval.lean`

```lean
theorem interval_leaf_gap (hX : Admissible U s X) (hB : InBoxes B X) (i j : Fin (k + 2))
    (h : U ^ 2 < gapSq (B i) (B j)) : False
theorem interval_leaf_reach (hX : Admissible U s X) (hL : (L : ℝ) ≤ s) (hB : InBoxes B X)
    (i j : Fin (k + 2)) (hij : i ≠ j) (h : reachSq (B i) (B j) < L) : False
theorem interval_leaf_empty_x (hB : InBoxes B X) (i) (h : (B i).xHi < (B i).xLo) : False
theorem interval_leaf_empty_y (hB : InBoxes B X) (i) (h : (B i).yHi < (B i).yLo) : False

theorem fbbt_stepX_sound (hX : Admissible U s X) (hL : (L : ℝ) ≤ s) (hB : InBoxes B X)
    {i j : Fin (k + 2)} (hij : i ≠ j) {up lk : Option Int}
    (hup : ∀ u, up = some u → 0 ≤ u ∧
      U ^ 2 - gap1 (B i).yLo (B i).yHi (B j).yLo (B j).yHi *
        gap1 (B i).yLo (B i).yHi (B j).yLo (B j).yHi ≤ u * u)
    (hlk : ∀ l, lk = some l →
      l * l ≤ L - reach1 (B i).yLo (B i).yHi (B j).yLo (B j).yHi *
        reach1 (B i).yLo (B i).yHi (B j).yLo (B j).yHi) :
    InBoxes (Function.update B i (narrowX (B i) (B j) up lk)) X
-- fbbt_stepY_sound: same with the axes exchanged
theorem inBoxes_split_x (h : InBoxes B X) (i) (cut : Int) :
    InBoxes (Function.update B i { B i with xHi := cut }) X ∨
      InBoxes (Function.update B i { B i with xLo := cut }) X      -- and inBoxes_split_y
```

Narrowing is in *witness form*: `up = some u` is an outward integer square-root witness for the
upper rule (`[max p0 (q0 − u), min p1 (q1 + u)]`), `lk = some l` an inward witness for the
one-sided lower trims (guarded by the original endpoints, as in `propagate_5sweep_flat`). The
VM computes `u`, `l` however it likes; soundness needs only the two displayed inequalities.

### 4. Farkas leaf — `Farkas.lean`

`FarkasEntry n = {i j : Fin n; upper : Bool; w : ℕ}`: `upper = false` is a lower-bound row
(secant relaxation of `L ≤ ‖X_i − X_j‖²`), `upper = true` an upper-bound row (tangent
relaxation of `‖X_i − X_j‖² ≤ U²`).

```lean
def farkasCheck (L U2 : Int) (B : Fin n → IntBox) (es : List (FarkasEntry n)) : Bool :=
  (es.all fun e => decide (e.i ≠ e.j)) &&
    decide (farkasRhs L U2 B es <
      boxMin B (farkasCoef (fun e => e.fx B) es) (farkasCoef (fun e => e.fy B) es))

theorem farkas_leaf (hX : Admissible U s X) (hL : (L : ℝ) ≤ s) (hB : InBoxes B X)
    (hchk : farkasCheck L (U ^ 2) B es = true) : False
```

### 5. Cone lemma — `Cone.lean`, `Global.lean`

```lean
def ConeImprovable {k : ℕ} (U : Int) (s : ℝ) (X : Fin (k + 2) → ℝ × ℝ) : Prop :=
  ∃ a, (a = 0 ∨ a = 1) ∧ ∃ h : ℝ × ℝ,
    (∀ j, j ≠ a → distSq (X a) (X j) = s → 0 < dotSub (X a) (X j) h) ∧
    (∀ j, j ≠ a → distSq (X a) (X j) = (U : ℝ) ^ 2 → dotSub (X a) (X j) h < 0)

theorem cone_perturb (hX : Admissible U s X) (hcone : ConeImprovable U s X) :
    ∃ a : Fin (k + 2), (a = 0 ∨ a = 1) ∧ ∃ p : ℝ × ℝ,
      ∀ j, j ≠ a → s < distSq p (X j) ∧ distSq p (X j) < (U : ℝ) ^ 2

-- box-only candidate rule: S_max(B) = min_{i<j} reach(B_i, B_j)²
def coneCheck (U : Int) (B : Fin (k + 2) → IntBox) (a : Fin (k + 2)) (hx hy : Int) : Bool :=
  coneCheckS U B a hx hy (sMax B)
theorem coneCheck_sound (hX : Admissible U s X) (hB : InBoxes B X)
    (hchk : coneCheck U B a hx hy = true) : ConeImprovable U s X
```

`coneCheckS` tests, for every `j ≠ a`: if `gap(p_a, B_j)² ≤ S` (possible unit contact) then
`min_{q ∈ B_j} (p_a − q)·h > 0`; if `U² ≤ reach(p_a, B_j)²` (possible diameter contact) then
`max_{q ∈ B_j} (p_a − q)·h < 0`, with integer direction `h = (hx, hy)`.

Rattler count and the minimiser form (the paper's Lemma `cone`):

```lean
open Classical in
noncomputable def z0 (A : Finset Plane) : ℕ :=
  (A.filter fun x => ∀ y ∈ A, y ≠ x →
    dist x y ≠ 1 ∧ dist x y ≠ Metric.diam (A : Set Plane)).card

theorem z0_eq_of_congruent {A B : Finset Plane} (h : Congruent A B) : z0 A = z0 B
theorem exists_max_z0 (n : ℕ) :
    ∃ A, IsMinimiser n A ∧ ∀ A', IsMinimiser n A' → z0 A' ≤ z0 A

theorem cone_step {k : ℕ} {U : Int} (hU : 0 < U) {A : Finset Plane}
    (hA : IsMinimiser (k + 2) A) {X : Fin (k + 2) → ℝ × ℝ}
    (hfr : IsFrameOf ((U : ℝ) ^ 2 / minDiam (k + 2) ^ 2) X A)
    (hX : Admissible U ((U : ℝ) ^ 2 / minDiam (k + 2) ^ 2) X)
    (hcone : ConeImprovable U ((U : ℝ) ^ 2 / minDiam (k + 2) ^ 2) X) :
    ∃ A', IsMinimiser (k + 2) A' ∧ z0 A < z0 A'
```

The paper's case "the moved anchor was the only diameter pair, so the diameter drops —
contradiction" is absorbed: the moved set is unit-separated with diameter `≤ D(n)`, hence has
diameter exactly `D(n)` by minimality.

### 6. Normalization and `V₄` transport — `Global.lean`

```lean
def IsFrameOf {n : ℕ} (c : ℝ) (X : Fin n → ℝ × ℝ) (A : Finset Plane) : Prop :=
  ∃ e : Fin n → Plane, Function.Injective e ∧ Finset.univ.image e = A ∧
    ∀ i j, distSq (X i) (X j) = c * dist (e i) (e j) ^ 2

theorem IsFrameOf.exists_isometry {n : ℕ} {c : ℝ} (hc : 0 < c) {X : Fin n → ℝ × ℝ}
    {A : Finset Plane} (h : IsFrameOf c X A) :
    ∃ (e : Fin n → Plane) (φ : Plane ≃ᵢ Plane), Function.Injective e ∧
      Finset.univ.image e = A ∧
      ∀ i, toPlane (X i) = toPlane (smulPt (Real.sqrt c) (ofPlane (φ (e i))))

theorem exists_normalized_frame {k : ℕ} {U : Int} (hU : 0 < U) {A : Finset Plane}
    (hA : IsMinimiser (k + 2) A) :
    ∃ X : Fin (k + 2) → ℝ × ℝ,
      IsFrameOf ((U : ℝ) ^ 2 / minDiam (k + 2) ^ 2) X A ∧
        Admissible U ((U : ℝ) ^ 2 / minDiam (k + 2) ^ 2) X

def GridEquiv {n : ℕ} (X X' : Fin n → ℝ × ℝ) : Prop :=
  ∃ π : Equiv.Perm (Fin n), ∀ i j, distSq (X' i) (X' j) = distSq (X (π i)) (X (π j))

def flipX (U : Int) (X) := fun i => ((U : ℝ) - (X (Equiv.swap 0 1 i)).1, (X (Equiv.swap 0 1 i)).2)
def flipY (X) := fun i => ((X i).1, -(X i).2)

theorem gridEquiv_flipX (U : Int) (X) : GridEquiv X (flipX U X)
theorem gridEquiv_flipY (X) : GridEquiv X (flipY X)
theorem gridEquiv_relabel (X) (π : Equiv.Perm (Fin n)) : GridEquiv X (X ∘ π)
theorem Admissible.flipX (h : Admissible U s X) : Admissible U s (flipX U X)
theorem Admissible.flipY (h : Admissible U s X) : Admissible U s (flipY X)
theorem Admissible.relabel (h : Admissible U s X) (π : Equiv.Perm (Fin (k + 2)))
    (h0 : π 0 = 0) (h1 : π 1 = 1) : Admissible U s (X ∘ π)
theorem inBoxes_flipX (h : InBoxes B X) :
    InBoxes (fun i => (B (Equiv.swap 0 1 i)).flipX U) (flipX U X)
theorem inBoxes_flipY (h : InBoxes B X) : InBoxes (fun i => (B i).flipY) (flipY X)
theorem IsFrameOf.of_gridEquiv (h : IsFrameOf c X A) (hg : GridEquiv X X') : IsFrameOf c X' A
```

### 7. Closing theorem — `Global.lean`

```lean
noncomputable def candidateSet {n : ℕ} (S : Fin n → ℝ × ℝ) : Finset Plane :=
  Finset.univ.image fun i => toPlane (S i)

def FrameIdentified {k : ℕ} (U : Int) (z : ℝ) (S : Fin (k + 2) → ℝ × ℝ) (s : ℝ)
    (X : Fin (k + 2) → ℝ × ℝ) : Prop :=
  s = (U : ℝ) ^ 2 / z ∧ ∃ τ : Fin (k + 2) → Fin (k + 2), Function.Bijective τ ∧
    ∀ i j, distSq (X i) (X j) = (U : ℝ) ^ 2 / z * distSq (S (τ i)) (S (τ j))

theorem global_soundness {k : ℕ} {U : Int} (hU : 0 < U) {z : ℝ} (hz : 0 < z)
    (S : Fin (k + 2) → ℝ × ℝ)
    (hS1 : ∀ i j, i ≠ j → 1 ≤ distSq (S i) (S j))
    (hS2 : ∀ i j, distSq (S i) (S j) ≤ z)
    (hSact : ∀ i, ∃ j, j ≠ i ∧ (distSq (S i) (S j) = 1 ∨ distSq (S i) (S j) = z))
    (hcover : ∀ (s : ℝ) (X : Fin (k + 2) → ℝ × ℝ), (U : ℝ) ^ 2 / z ≤ s → Admissible U s X →
      ∃ X', GridEquiv X X' ∧ Admissible U s X' ∧
        (ConeImprovable U s X' ∨ FrameIdentified U z S s X')) :
    minDiam (k + 2) = Real.sqrt z ∧ IsMinimiser (k + 2) (candidateSet S) ∧
      (∀ A, IsMinimiser (k + 2) A → Congruent A (candidateSet S)) ∧ h (k + 2) = 1

def BoxClosed {k : ℕ} (U : Int) (z : ℝ) (S : Fin (k + 2) → ℝ × ℝ) (B : Fin (k + 2) → IntBox) :
    Prop :=
  ∀ (s : ℝ) (X : Fin (k + 2) → ℝ × ℝ), (U : ℝ) ^ 2 / z ≤ s → Admissible U s X → InBoxes B X →
    ConeImprovable U s X ∨ FrameIdentified U z S s X

theorem global_soundness_of_boxCover  -- same hypotheses hU hz hS1 hS2 hSact, and
    (hcover : ∀ (s : ℝ) (X : Fin (k + 2) → ℝ × ℝ), (U : ℝ) ^ 2 / z ≤ s → Admissible U s X →
      ∃ X', GridEquiv X X' ∧ Admissible U s X' ∧
        ∃ B : Fin (k + 2) → IntBox, InBoxes B X' ∧ BoxClosed U z S B) :
    -- same conclusion
```

`minDiam`, `h`, `IsMinimiser`, `Congruent`, `Plane` are the canonical definitions of
`Erdos103.Defs`. `hS1`/`hS2` are exactly "`candidateSet S ∈ separatedSets n` with
`diam ≤ √z`"; equality `diam = √z` is a conclusion.

Leaf rules producing `BoxClosed` (the certificate-facing interface; each is one line over the
soundness theorems above):

| Rule | Leaf kind | Side conditions |
|---|---|---|
| `boxClosed_interval_gap`, `boxClosed_interval_reach`, `boxClosed_empty_x/y` | `0` | integer comparison; reach form needs `(L : ℝ) ≤ U² / z` |
| `boxClosed_farkas` | `F` | `farkasCheck L (U ^ 2) B es = true`, `(L : ℝ) ≤ U² / z` |
| `boxClosed_cone` | `C` | `coneCheck U B a hx hy = true` |
| `boxClosed_local` | `L` | `F.check = true`, `localCheck F U B sx sy τ = true`, frame facts about `q*` (below) |
| `boxClosed_split_x/y` | inner node | both children closed |
| `boxClosed_narrowX/Y` | FBBT step | witness inequalities, `(L : ℝ) ≤ U² / z`, narrowed box closed |
| `BoxClosed.of_imp`, `boxClosed_of_empty` | generic | — |

`boxClosed_local` frame hypotheses: `hQ : ∀ m, InQBox (F.Q m) (qs m)`, `qs F.a = (0, 0)`,
`qs F.b = (1, 0)`, unit edges `distSq = 1 / z`, diameter edges `distSq = 1`, and
`hframe : ∀ v w, distSq (qs v) (qs w) = distSq (S v) (S w) / z`.

### Non-vacuity — `Sanity.lean`

```lean
theorem sanity_two : minDiam 2 = 1 ∧ h 2 = 1
```

obtained by instantiating `global_soundness` (`k = 0`, `U = 1`, `z = 1`,
`S = ![(0, 0), (1, 0)]`), so the hypotheses of the closing theorem are jointly satisfiable.

## `#print axioms` (pasted output)

```
'N101213Core.lemma31_real' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.Frame31.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.local_leaf_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.interval_leaf_gap' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.interval_leaf_reach' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.fbbt_stepX_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.fbbt_stepY_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.inBoxes_split_x' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.farkas_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.farkas_leaf' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.cone_perturb' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.coneCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.exists_isometryEquiv_of_distSq_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.congruent_image_of_dist_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.z0_eq_of_congruent' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.exists_max_z0' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.IsFrameOf.exists_isometry' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.exists_normalized_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.Admissible.flipX' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.Admissible.flipY' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.Admissible.relabel' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.inBoxes_flipX' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.inBoxes_flipY' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.cone_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.frame_step' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxClosed_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxClosed_cone' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxClosed_farkas' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxClosed_narrowX' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.boxClosed_split_x' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.global_soundness' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.global_soundness_of_boxCover' depends on axioms: [propext, Classical.choice, Quot.sound]
'N101213Core.sanity_two' depends on axioms: [propext, Classical.choice, Quot.sound]
```

(The scratch file ended with a deliberately failing `exact?`, which did report an error, so the
run was a real elaboration and not a cached no-op.)

## What is proven

All seven deliverables of M2 (M2a items 1–4, M2b items 5–7) are proved, 0 `sorry`, standard
axioms only:

1. Configurations, squared distance, signed-`Int` boxes, `InBox`, anchored admissibility.
2. Lemma 3.1 equality-forcing form, parametric in `n`, with a decidable rational check and
   scale recovery.
3. Local-leaf transfer with `(sx, sy, τ)`.
4. Interval leaves, witnessed FBBT narrowing including lower trimming, splits, Farkas leaves.
5. Cone lemma: box-only candidate rule ⇒ `ConeImprovable` ⇒ a minimiser with strictly larger
   `z0`; `z0` defined on `Finset Plane` and proved a congruence invariant.
6. Normalization of every minimiser to an anchored admissible frame; `V₄` + relabelling
   transport for configurations and boxes.
7. Closing theorem `minDiam n = √z ∧ h n = 1` (plus "candidate is a minimiser" and "every
   minimiser is congruent to it") from an explicit candidate and an abstract cover.

## What remains (not in this tree)

These are outside M2 or were deliberately left to the owning worker; none is stubbed here.

1. **Root cover (Lemma `v4-roots`).** Not formalized: that every `Admissible U s X` is
   `GridEquiv` to an admissible `X'` lying in one of the certificate's root boxes (clique
   cover / canonical sorting of the free points). Only the transport lemmas of item 6 are
   supplied. This is the first conjunct of `hcover` and is a per-`n`, encoding-dependent fact.
2. **Tree induction / VM.** No certificate format, no tree-walk, no multi-sweep FBBT function.
   FBBT is delivered as single-step sound primitives; a verifier's 5-sweep loop is a
   composition of `boxClosed_narrowX/Y`. The VM worker must prove "accepted tree ⇒ root box
   `BoxClosed`" from the `boxClosed_*` rules.
3. **Exact candidate frames for `n = 10, 12, 13`.** `hS1`, `hS2`, `hSact` and the frame
   hypotheses of `boxClosed_local` (`hQ`, `hunit`, `hdiam`, `hframe`) speak about the *exact
   real* candidate `S*` / `q*`. `Frame31.check_sound` gives uniqueness near `q*`, not
   existence: each `n` still needs a Lean proof that an exact configuration with the stated
   unit and diameter equalities exists inside the rational enclosure `Q` (closed-form algebraic
   coordinates or an existence argument).
4. **Cutoff inequality.** Each `n` needs `(L : ℝ) ≤ U² / z` for its integer cutoff `L`
   (a rational upper bound on `z`).
5. **Production-scale evaluation of the checks.** `Frame31.check` was only kernel-evaluated on
   a 4-point toy frame (5 edges, `decide +kernel`, passed; kept out of the tree because that
   experiment used `set_option maxRecDepth`). Behaviour at `n = 13` is untested.

## Risks and points an auditor should check

- **`hSact` is an extra explicit hypothesis** (every candidate vertex has a unit or diameter
  partner, i.e. `z0(S*) = 0`). The synthesis argument needs it (it is what turns "the
  `z0`-maximal minimiser is `S*`" into "no minimiser has a cone leaf"). Check it against the
  paper's wording of Theorem `global-soundness` and that it holds for the three candidates.
- **`hcover` quantifies over every real `s ≥ U² / z`**, not only `s = U² / D(n)²`. This is
  stronger than needed and matches what a certificate proves without knowing `D(n)`, but it
  means the root cover must not use any a-priori upper bound on `s` other than `s ≤ U²`
  (`Admissible.le_sq`).
- **Lemma 3.1 constants.** `Edge.qe` (`0` / `2` / `8`), the direction set (4 signed directions
  per moving vertex), and the inequality `E_v + R · qwSum / W < 1` were transcribed from the
  paper and `verify_exact_cert.py`; the reference verifier works in fixed point, so the
  certificate-side translation into `Frame31` (exact `ℚ`) must be shown to be outward.
- **Local-leaf containment** is stated in exact `ℚ` (`B / U` against `reflQ sx sy (F.Q (τ i))`
  with radius `F.R`); the reference check must be compared line by line (`verify_local_flat`).
- **Cone check** uses the anchor's exact position `(0, 0)` / `(U, 0)` as a point box and the
  box-only threshold `sMax B`; compare with `verify_cone_flat` (strictness of the two
  comparisons, the `i < j` range of `s_max`).
- **Normalization picks the anchors from a diameter pair of an arbitrary labelling**; the frame
  is unique only up to `GridEquiv`, which is why every downstream statement is phrased up to
  `GridEquiv`. `IsFrameOf` is a distance-matrix statement; `IsFrameOf.exists_isometry` is the
  explicit "isometry + scaling + labelling" form.
- **`z` is a real parameter** (`D(n)²` is algebraic for these `n`), so nothing here decides
  facts about `z`; all `z`-dependent side conditions are hypotheses.
- Statements were compared against `paper_n10_12_13/main.tex` by the author only.
