module

public import N12Cert.Candidate
public import N12Cert.FrameData
public import N12Cert.CheckF0
public import N12Cert.CheckF1
public import N12Cert.CheckF2
public import N12Cert.CheckF3
public import N12Cert.CheckF4
public import N12Cert.CheckF5

/-!
# `N12Cert`: the 6 local frames of `n = 12`

For every frame `f : Fin 6` (anchor pair = diameter edge `f` of the certificate):

* `Z12 f : Frame31Z 12` — the integer frame certificate (generated data `Z12_f`), and
  `F12 f = (Z12 f).toFrame31` — the rational frame certificate it denotes;
* `qs12 f : Fin 12 → ℝ × ℝ` — the exact frame realization `q*_f` with coordinates in `ℚ(√3)`
  (generated table `qs12c_f`).

Facts, each for all `f`:

* `Z12_check` — the Lemma 3.1 check passes (kernel evaluation, files `CheckF0` … `CheckF5`);
* `Z12_anchors`, `Z12_edges`, `Z12_params`, `F12_params`, `Z12_wt_length` — the frame data is the
  certificate's: anchors = diameter edge `f`; edges = the 21 unit edges followed by the 5 other
  diameter edges; `R_f = 1/100`, `W = 10¹²`; every weight row has one weight per edge;
* `Q12_eq_bracket` — the enclosure is the reference's `a + b · [sqrt3Lo, sqrt3Hi]`;
* `qs12_inQBox` — `q*_f ∈ Q_f` (exact sign tests in `ℚ(√3)`, no bracket needed);
* `qs12_anchor0`, `qs12_anchor1` — `q*_f` has its anchors at `(0, 0)` and `(1, 0)`;
* `qs12_frame` — `‖q*_f v - q*_f w‖² = ‖S12 v - S12 w‖² / z12` for **all** `v, w`, with the
  identity labelling: every frame realizes the *same* labelled candidate `S12` (audit 024,
  ADV-7);
* `qs12_unit`, `qs12_diam` — the listed unit edges have squared length `1 / z12` in `q*_f`, the
  listed diameter edges squared length `1`;
* `qs12_isFrameOf` — `q*_f` is a frame of `candidateSet S12` with scale `1 / z12`;
* `F12_check` — `Frame31.check (F12 f) = true`;
* `boxClosed_local_n12` — the `"L"` leaf rule of `n = 12`: a box passing `localCheck` against
  frame `f` is `BoxClosed`.
-/

@[expose] public section

namespace N12Cert

open N101213Core Erdos103

/-- The integer frame certificate of frame `f`. -/
def Z12 (f : Fin 6) : Frame31Z 12 :=
  match f with
  | 0 => Z12_0
  | 1 => Z12_1
  | 2 => Z12_2
  | 3 => Z12_3
  | 4 => Z12_4
  | 5 => Z12_5

/-- Coefficient table of the exact frame realization of frame `f`. -/
def qs12c (f : Fin 6) : List ((ℚ × ℚ) × (ℚ × ℚ)) :=
  match f with
  | 0 => qs12c_0
  | 1 => qs12c_1
  | 2 => qs12c_2
  | 3 => qs12c_3
  | 4 => qs12c_4
  | 5 => qs12c_5

/-- Coefficients of vertex `m` in frame `f`. -/
def qs12cF (f : Fin 6) (m : Fin 12) : (ℚ × ℚ) × (ℚ × ℚ) := (qs12c f).getD m.val ((0, 0), (0, 0))

/-- **The exact frame realization** `q*_f`. -/
noncomputable def qs12 (f : Fin 6) : Fin 12 → ℝ × ℝ := fun m => pt3 (qs12cF f m)

/-- The rational Lemma 3.1 frame certificate of frame `f`. -/
def F12 (f : Fin 6) : Frame31 12 := (Z12 f).toFrame31

/-! ### The Lemma 3.1 check -/

/-- The integer Lemma 3.1 check passes for all 6 frames. -/
theorem Z12_check : ∀ f : Fin 6, (Z12 f).check = true := by
  intro f
  fin_cases f
  · exact Z12_0_check
  · exact Z12_1_check
  · exact Z12_2_check
  · exact Z12_3_check
  · exact Z12_4_check
  · exact Z12_5_check

/-! ### The frame data is the certificate's -/

/-- The anchor pair of frame `f` is the diameter edge `f`. -/
theorem Z12_anchors : ∀ f : Fin 6, diamEdges12.getD f.val (0, 0) = ((Z12 f).a, (Z12 f).b) := by
  decide +kernel

/-- The edge list of frame `f` is exactly the reference's: all unit edges, then all diameter
edges except the anchor pair. -/
theorem Z12_edges : ∀ f : Fin 6, (Z12 f).edges =
    (unitEdges12.map fun e => (⟨e.1, e.2, false⟩ : Edge 12)) ++
      ((diamEdges12.filter fun e => e ≠ ((Z12 f).a, (Z12 f).b)).map fun e => ⟨e.1, e.2, true⟩) := by
  decide +kernel

/-- `R_f = 1/100`, `W = 10¹²`, common denominator `D12`, 26 active edges. -/
theorem Z12_params : ∀ f : Fin 6, (Z12 f).Rn = 1 ∧ (Z12 f).Rd = 100 ∧
    (Z12 f).W = 1000000000000 ∧ (Z12 f).D = D12 ∧ (Z12 f).edges.length = 26 := by
  decide +kernel

/-- The rational frame certificate has `R_f = 1/100` and `W = 10¹²`. -/
theorem F12_params (f : Fin 6) : (F12 f).R = 1 / 100 ∧ (F12 f).W = 1000000000000 := by
  obtain ⟨h1, h2, h3, -, -⟩ := Z12_params f
  refine ⟨?_, h3⟩
  show ((Z12 f).Rn : ℚ) / ((Z12 f).Rd : ℚ) = 1 / 100
  rw [h1, h2]; norm_num

/-- Every direction of a moving vertex has exactly one weight per edge (so `List.zip` in the
check drops nothing). -/
theorem Z12_wt_length : ∀ f : Fin 6, ∀ m : Fin 12, m ≠ (Z12 f).a → m ≠ (Z12 f).b →
    ∀ ax sg : Bool, ((Z12 f).wt m ax sg).length = (Z12 f).edges.length := by
  decide +kernel

/-- The enclosure of frame `f` is the reference's `Q3.to_ratbox` on the certificate's `√3`
bracket. -/
theorem Q12_eq_bracket : ∀ f : Fin 6, ∀ m : Fin 12,
    (F12 f).Q m = q3Box sqrt3Lo sqrt3Hi (qs12cF f m) := by
  decide +kernel

/-! ### Kernel-evaluated facts on the coefficient tables -/

theorem qs12c_mem : ∀ f : Fin 6, ∀ m : Fin 12, q3inBox ((F12 f).Q m) (qs12cF f m) = true := by
  decide +kernel

theorem qs12c_anchor0 : ∀ f : Fin 6, qs12cF f (Z12 f).a = ((0, 0), (0, 0)) := by
  decide +kernel

theorem qs12c_anchor1 : ∀ f : Fin 6, qs12cF f (Z12 f).b = ((1, 0), (0, 0)) := by
  decide +kernel

/-- `‖q*_f v - q*_f w‖² · z = ‖S v - S w‖²` in `ℚ(√3)`, for all pairs and all frames. -/
theorem qs12c_frame : ∀ f : Fin 6, ∀ v w : Fin 12,
    q3mul (dsq3 (qs12cF f v) (qs12cF f w)) (5, 2) = dsq3 (S12cF v) (S12cF w) := by
  decide +kernel

theorem Z12_unit : ∀ f : Fin 6, ∀ e ∈ (Z12 f).edges, e.diam = false →
    dsq3 (S12cF e.i) (S12cF e.j) = (1, 0) := by
  decide +kernel

theorem Z12_diam : ∀ f : Fin 6, ∀ e ∈ (Z12 f).edges, e.diam = true →
    dsq3 (S12cF e.i) (S12cF e.j) = (5, 2) := by
  decide +kernel

/-! ### Real-number statements -/

/-- `q*_f ∈ Q_f`. -/
theorem qs12_inQBox (f : Fin 6) (m : Fin 12) : InQBox ((F12 f).Q m) (qs12 f m) :=
  inQBox_pt3 (qs12c_mem f m)

theorem qs12_anchor0 (f : Fin 6) : qs12 f (F12 f).a = (0, 0) := by
  show pt3 (qs12cF f (Z12 f).a) = (0, 0)
  rw [qs12c_anchor0]; exact pt3_zero

theorem qs12_anchor1 (f : Fin 6) : qs12 f (F12 f).b = (1, 0) := by
  show pt3 (qs12cF f (Z12 f).b) = (1, 0)
  rw [qs12c_anchor1]; exact pt3_one_zero

/-- **Every frame realizes the same labelled candidate**: `q*_f` is `S12`, vertex by vertex,
with all squared distances divided by `z12`. -/
theorem qs12_frame (f : Fin 6) (v w : Fin 12) :
    distSq (qs12 f v) (qs12 f w) = distSq (S12 v) (S12 w) / z12 := by
  rw [eq_div_iff z12_pos.ne', S12_distSq, z12_eq]
  show distSq (pt3 (qs12cF f v)) (pt3 (qs12cF f w)) * q3 (5, 2) = _
  rw [distSq_pt3, ← q3_mul, qs12c_frame]

/-- Unit edges of frame `f` have squared length `u = 1 / z12` in `q*_f`. -/
theorem qs12_unit (f : Fin 6) : ∀ e ∈ (F12 f).edges, e.diam = false →
    distSq (qs12 f e.i) (qs12 f e.j) = 1 / z12 := by
  intro e he hd
  rw [qs12_frame, S12_distSq, Z12_unit f e he hd, q3_rat]
  norm_num

/-- Diameter edges of frame `f` have squared length `1` in `q*_f`. -/
theorem qs12_diam (f : Fin 6) : ∀ e ∈ (F12 f).edges, e.diam = true →
    distSq (qs12 f e.i) (qs12 f e.j) = 1 := by
  intro e he hd
  rw [qs12_frame, S12_distSq, Z12_diam f e he hd, ← z12_eq, div_self z12_pos.ne']

/-- `q*_f` is a frame of the candidate set with squared-distance scale `1 / z12`. -/
theorem qs12_isFrameOf (f : Fin 6) : IsFrameOf (1 / z12) (qs12 f) (candidateSet S12) := by
  obtain ⟨hinj, -, -⟩ := candidateSet_mem (z := z12) S12_sep S12_le_z12
  refine ⟨fun i => toPlane (S12 i), hinj, rfl, fun i j => ?_⟩
  rw [dist_toPlane_sq, qs12_frame]
  ring

/-- `Frame31.check` holds for the rational frame certificate of every frame. -/
theorem F12_check (f : Fin 6) : (F12 f).check = true :=
  Frame31Z.check_toFrame31 (Z12_check f) (qs12_inQBox f)

/-- **Lemma 3.1(a) for `n = 12`, frame `f`**: a configuration `q` that agrees with `q*_f` on the
anchors, is `R_f`-close to it on the moving vertices, has the unit edges of squared length
`≥ u ≥ 1 / z12` and the diameter edges of squared length `≤ 1`, equals `q*_f`, and
`u = 1 / z12`. -/
theorem lemma31_n12 (f : Fin 6) {q : Fin 12 → ℝ × ℝ} {u : ℝ}
    (ha : q (F12 f).a = qs12 f (F12 f).a) (hb : q (F12 f).b = qs12 f (F12 f).b)
    (hclose : ∀ m, m ≠ (F12 f).a → m ≠ (F12 f).b →
      |(q m).1 - (qs12 f m).1| ≤ ((F12 f).R : ℝ) ∧ |(q m).2 - (qs12 f m).2| ≤ ((F12 f).R : ℝ))
    (hunit : ∀ e ∈ (F12 f).edges, e.diam = false → u ≤ distSq (q e.i) (q e.j))
    (hdiam : ∀ e ∈ (F12 f).edges, e.diam = true → distSq (q e.i) (q e.j) ≤ 1)
    (hu : 1 / z12 ≤ u) :
    q = qs12 f ∧ u = 1 / z12 :=
  (F12 f).check_sound (F12_check f) (qs12_inQBox f) ha hb hclose
    (fun e he hd => ⟨qs12_unit f e he hd, hunit e he hd⟩)
    (fun e he hd => ⟨qs12_diam f e he hd, hdiam e he hd⟩) hu

/-- **The `"L"` leaf rule of `n = 12`**: if the local-leaf containment check of frame `f`
passes on the box `B`, then `B` is closed. All frame hypotheses of `boxClosed_local` are
discharged. -/
theorem boxClosed_local_n12 (f : Fin 6) {B : Fin 12 → IntBox} {sx sy : Bool}
    {τ : Fin 12 → Fin 12} (hchk : localCheck (k := 10) (F12 f) U12 B sx sy τ = true) :
    BoxClosed (k := 10) U12 z12 S12 B :=
  boxClosed_local (k := 10) z12_pos (F12 f) (F12_check f) (qs12_inQBox f) (qs12_anchor0 f)
    (qs12_anchor1 f) (qs12_unit f) (qs12_diam f) (qs12_frame f) hchk

end N12Cert
