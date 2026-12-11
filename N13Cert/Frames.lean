module

public import N101213Core
public import N13Cert.Candidate
public import N13Cert.FrameData
public import N13Cert.CheckF0
public import N13Cert.CheckF1
public import N13Cert.CheckF2
public import N13Cert.CheckF3
public import N13Cert.CheckF4
public import N13Cert.CheckF5

/-!
# `N13Cert`: the 6 local frames of `n = 13`

For every frame `f : Fin 6` (anchor pair = diameter edge `f` of the certificate):

* `Z13 f : Frame31Z 13` — the integer frame certificate (generated data `Z13_f`), and
  `F13 f = (Z13 f).toFrame31` — the rational frame certificate it denotes;
* `qs13 f : Fin 13 → ℝ × ℝ` — the exact frame realization `q*_f`: the similarity image of the
  candidate `S13` with the anchors at `(0, 0)` and `(1, 0)` (`frameMap`, scale `z13`).

Facts, each for all `f`:

* `Z13_check` — the Lemma 3.1 check passes (kernel evaluation, files `CheckF0` … `CheckF5`);
* `Z13_anchors`, `Z13_edges`, `Z13_params`, `F13_params`, `Z13_wt_length` — the frame data is the
  certificate's: anchors = diameter edge `f`; edges = the 19 unit edges followed by the 5 other
  diameter edges; `R_f = 1/400`, `W = 10¹²`; every weight row has one weight per edge;
* `Q13_eq_ref` — the enclosure is the reference's: its frame-0 enclosure `Q_0^sym` for `f = 0`,
  and `propagate_frame_quadratic_from_frame0` of that box (`propIv`, anchors exact) for `f ≥ 1`;
* `qs13_inQBox` — `q*_f ∈ Q_f`: for `f = 0` this is `q0_inQ0box` (interval evaluation of the
  RUR on the tight bracket); for `f ≥ 1`, `q*_f` is the exact division-free frame change
  `propMap` of `q*_0` (`qs13_eq_prop`), and interval arithmetic is outward (`propIv_mem`);
* `qs13_anchor0`, `qs13_anchor1` — `q*_f` has its anchors at `(0, 0)` and `(1, 0)`;
* `qs13_frame` — `‖q*_f v - q*_f w‖² = ‖S13 v - S13 w‖² / z13` for **all** `v, w`, with the
  identity labelling: every frame realizes the *same* labelled candidate `S13`;
* `qs13_unit`, `qs13_diam` — the listed unit edges have squared length `1 / z13` in `q*_f`, the
  listed diameter edges squared length `1`;
* `qs13_isFrameOf` — `q*_f` is a frame of `candidateSet S13` with scale `1 / z13`;
* `F13_check` — `Frame31.check (F13 f) = true`;
* `boxClosed_local_n13` — the `"L"` leaf rule of `n = 13`: a box passing `localCheck` against
  frame `f` is `BoxClosed`.
-/

@[expose] public section

namespace N13Cert

open N101213Core Erdos103

/-- The integer frame certificate of frame `f`. -/
def Z13 (f : Fin 6) : Frame31Z 13 :=
  match f with
  | 0 => Z13_0
  | 1 => Z13_1
  | 2 => Z13_2
  | 3 => Z13_3
  | 4 => Z13_4
  | 5 => Z13_5

/-- The rational Lemma 3.1 frame certificate of frame `f`. -/
def F13 (f : Fin 6) : Frame31 13 := (Z13 f).toFrame31

/-- **The exact frame realization** `q*_f`: the candidate `S13` in the frame of the diameter
edge `f` (anchors at `(0, 0)` and `(1, 0)`, all squared distances divided by `z13`). -/
noncomputable def qs13 (f : Fin 6) (m : Fin 13) : ℝ × ℝ :=
  frameMap (S13 (Z13 f).a) (S13 (Z13 f).b) z13 (S13 m)

/-! ### The Lemma 3.1 check -/

/-- The integer Lemma 3.1 check passes for all 6 frames. -/
theorem Z13_check : ∀ f : Fin 6, (Z13 f).check = true := by
  intro f
  fin_cases f
  · exact Z13_0_check
  · exact Z13_1_check
  · exact Z13_2_check
  · exact Z13_3_check
  · exact Z13_4_check
  · exact Z13_5_check

/-! ### The frame data is the certificate's -/

/-- The anchor pair of frame `f` is the diameter edge `f`. -/
theorem Z13_anchors : ∀ f : Fin 6, diamEdges13.getD f.val (0, 0) = ((Z13 f).a, (Z13 f).b) := by
  decide +kernel

theorem Z13_anchor_mem : ∀ f : Fin 6, ((Z13 f).a, (Z13 f).b) ∈ diamEdges13 := by decide +kernel

/-- The edge list of frame `f` is exactly the reference's: all unit edges, then all diameter
edges except the anchor pair. -/
theorem Z13_edges : ∀ f : Fin 6, (Z13 f).edges =
    (unitEdges13.map fun e => (⟨e.1, e.2, false⟩ : Edge 13)) ++
      ((diamEdges13.filter fun e => e ≠ ((Z13 f).a, (Z13 f).b)).map fun e => ⟨e.1, e.2, true⟩) := by
  decide +kernel

/-- `R_f = 1/400`, `W = 10¹²`, 24 active edges; common denominator `D0c13` for frame 0 and
`D13 = D0c13²` for the others. -/
theorem Z13_params : ∀ f : Fin 6, (Z13 f).Rn = 1 ∧ (Z13 f).Rd = 400 ∧
    (Z13 f).W = 1000000000000 ∧ (Z13 f).D = (if f = 0 then D0c13 else D13) ∧
    (Z13 f).edges.length = 24 := by
  decide +kernel

/-- The rational frame certificate has `R_f = 1/400` and `W = 10¹²`. -/
theorem F13_params (f : Fin 6) : (F13 f).R = 1 / 400 ∧ (F13 f).W = 1000000000000 := by
  obtain ⟨h1, h2, h3, -, -⟩ := Z13_params f
  refine ⟨?_, h3⟩
  show ((Z13 f).Rn : ℚ) / ((Z13 f).Rd : ℚ) = 1 / 400
  rw [h1, h2]; norm_num

/-- Every direction of a moving vertex has exactly one weight per edge (so `List.zip` in the
check drops nothing). -/
theorem Z13_wt_length : ∀ f : Fin 6, ∀ m : Fin 13, m ≠ (Z13 f).a → m ≠ (Z13 f).b →
    ∀ ax sg : Bool, ((Z13 f).wt m ax sg).length = (Z13 f).edges.length := by
  decide +kernel

/-- The reference enclosure of frame `f`: `Q_0^sym` for `f = 0`; for `f ≥ 1` the frame
change of `Q_0^sym`, with exact anchors. -/
def Qref13 (f : Fin 6) (m : Fin 13) : QIv × QIv :=
  if f = 0 then Q0box13 m
  else if m = (Z13 f).a then (⟨0, 0⟩, ⟨0, 0⟩)
  else if m = (Z13 f).b then (⟨1, 1⟩, ⟨0, 0⟩)
  else propIv (Q0box13 (Z13 f).a) (Q0box13 (Z13 f).b) (Q0box13 m)

/-- The generated enclosure numerators are the reference enclosure. -/
theorem Q13_eq_ref : ∀ f : Fin 6, ∀ m : Fin 13, (F13 f).Q m = Qref13 f m := by
  decide +kernel

theorem Z13_unit_mem : ∀ f : Fin 6, ∀ e ∈ (Z13 f).edges, e.diam = false →
    (e.i, e.j) ∈ unitEdges13 := by
  decide +kernel

theorem Z13_diam_mem : ∀ f : Fin 6, ∀ e ∈ (Z13 f).edges, e.diam = true →
    (e.i, e.j) ∈ diamEdges13 := by
  decide +kernel

/-! ### Real-number statements -/

theorem anchor_distSq (f : Fin 6) : distSq (S13 (Z13 f).a) (S13 (Z13 f).b) = z13 :=
  S13_diam_edges ((Z13 f).a, (Z13 f).b) (Z13_anchor_mem f)

theorem qs13_anchor0 (f : Fin 6) : qs13 f (F13 f).a = (0, 0) := frameMap_anchor0 _ _ _

theorem qs13_anchor1 (f : Fin 6) : qs13 f (F13 f).b = (1, 0) :=
  frameMap_anchor1 z13_pos.ne' (anchor_distSq f)

/-- **Every frame realizes the same labelled candidate**: `q*_f` is `S13`, vertex by vertex,
with all squared distances divided by `z13`. -/
theorem qs13_frame (f : Fin 6) (v w : Fin 13) :
    distSq (qs13 f v) (qs13 f w) = distSq (S13 v) (S13 w) / z13 :=
  distSq_frameMap z13_pos.ne' (anchor_distSq f) _ _

/-- Frame 0 is the frame of `q0`. -/
theorem qs13_zero (m : Fin 13) : qs13 0 m = q0 m := rfl

/-- `q*_f` is the reference's division-free frame change of the frame-0 coordinates. -/
theorem qs13_eq_prop (f : Fin 6) (m : Fin 13) :
    qs13 f m = propMap (q0 (Z13 f).a) (q0 (Z13 f).b) (q0 m) :=
  (propMap_frameMap z13_pos.ne' S13_0_11 _ _ _).symm

/-- `q*_f ∈ Q_f`. -/
theorem qs13_inQBox (f : Fin 6) (m : Fin 13) : InQBox ((F13 f).Q m) (qs13 f m) := by
  rw [Q13_eq_ref]
  unfold Qref13
  split_ifs with h0 ha hb
  · rw [h0, qs13_zero]
    exact q0_inQ0box m
  · rw [ha]
    have h := qs13_anchor0 f
    rw [show (F13 f).a = (Z13 f).a from rfl] at h
    rw [h]
    exact ⟨by simpa using mem_point 0, by simpa using mem_point 0⟩
  · rw [hb]
    have h := qs13_anchor1 f
    rw [show (F13 f).b = (Z13 f).b from rfl] at h
    rw [h]
    exact ⟨by simpa using mem_point 1, by simpa using mem_point 0⟩
  · rw [qs13_eq_prop]
    exact propIv_mem (q0_inQ0box _) (q0_inQ0box _) (q0_inQ0box m)

/-- Unit edges of frame `f` have squared length `u = 1 / z13` in `q*_f`. -/
theorem qs13_unit (f : Fin 6) : ∀ e ∈ (F13 f).edges, e.diam = false →
    distSq (qs13 f e.i) (qs13 f e.j) = 1 / z13 := by
  intro e he hd
  rw [qs13_frame, S13_unit_edges (e.i, e.j) (Z13_unit_mem f e he hd)]

/-- Diameter edges of frame `f` have squared length `1` in `q*_f`. -/
theorem qs13_diam (f : Fin 6) : ∀ e ∈ (F13 f).edges, e.diam = true →
    distSq (qs13 f e.i) (qs13 f e.j) = 1 := by
  intro e he hd
  rw [qs13_frame, S13_diam_edges (e.i, e.j) (Z13_diam_mem f e he hd), div_self z13_pos.ne']

/-- `q*_f` is a frame of the candidate set with squared-distance scale `1 / z13`. -/
theorem qs13_isFrameOf (f : Fin 6) : IsFrameOf (1 / z13) (qs13 f) (candidateSet S13) := by
  obtain ⟨hinj, -, -⟩ := candidateSet_mem (z := z13) S13_sep S13_le_z13
  refine ⟨fun i => toPlane (S13 i), hinj, rfl, fun i j => ?_⟩
  rw [dist_toPlane_sq, qs13_frame]
  ring

/-- `Frame31.check` holds for the rational frame certificate of every frame. -/
theorem F13_check (f : Fin 6) : (F13 f).check = true :=
  Frame31Z.check_toFrame31 (Z13_check f) (qs13_inQBox f)

/-- **Lemma 3.1(a) for `n = 13`, frame `f`**: a configuration `q` that agrees with `q*_f` on the
anchors, is `R_f`-close to it on the moving vertices, has the unit edges of squared length
`≥ u ≥ 1 / z13` and the diameter edges of squared length `≤ 1`, equals `q*_f`, and
`u = 1 / z13`. -/
theorem lemma31_n13 (f : Fin 6) {q : Fin 13 → ℝ × ℝ} {u : ℝ}
    (ha : q (F13 f).a = qs13 f (F13 f).a) (hb : q (F13 f).b = qs13 f (F13 f).b)
    (hclose : ∀ m, m ≠ (F13 f).a → m ≠ (F13 f).b →
      |(q m).1 - (qs13 f m).1| ≤ ((F13 f).R : ℝ) ∧ |(q m).2 - (qs13 f m).2| ≤ ((F13 f).R : ℝ))
    (hunit : ∀ e ∈ (F13 f).edges, e.diam = false → u ≤ distSq (q e.i) (q e.j))
    (hdiam : ∀ e ∈ (F13 f).edges, e.diam = true → distSq (q e.i) (q e.j) ≤ 1)
    (hu : 1 / z13 ≤ u) :
    q = qs13 f ∧ u = 1 / z13 :=
  (F13 f).check_sound (F13_check f) (qs13_inQBox f) ha hb hclose
    (fun e he hd => ⟨qs13_unit f e he hd, hunit e he hd⟩)
    (fun e he hd => ⟨qs13_diam f e he hd, hdiam e he hd⟩) hu

/-- **The `"L"` leaf rule of `n = 13`**: if the local-leaf containment check of frame `f`
passes on the box `B`, then `B` is closed. All frame hypotheses of `boxClosed_local` are
discharged. -/
theorem boxClosed_local_n13 (f : Fin 6) {B : Fin 13 → IntBox} {sx sy : Bool}
    {τ : Fin 13 → Fin 13} (hchk : localCheck (k := 11) (F13 f) U13 B sx sy τ = true) :
    BoxClosed (k := 11) U13 z13 S13 B :=
  boxClosed_local (k := 11) z13_pos (F13 f) (F13_check f) (qs13_inQBox f) (qs13_anchor0 f)
    (qs13_anchor1 f) (qs13_unit f) (qs13_diam f) (qs13_frame f) hchk

end N13Cert
