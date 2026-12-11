module

public import N101213Core
public import N10Cert.Candidate
public import N10Cert.FrameData
public import N10Cert.CheckF0
public import N10Cert.CheckF1
public import N10Cert.CheckF2
public import N10Cert.CheckF3
public import N10Cert.CheckF4

/-!
# `N10Cert`: the 5 local frames of `n = 10`

For every frame `f : Fin 5` (anchor pair = diameter edge `f` of the certificate):

* `Z10 f : Frame31Z 10` — the integer frame certificate (generated data `Z10_f`), and
  `F10 f = (Z10 f).toFrame31` — the rational frame certificate it denotes;
* `qs10 f : Fin 10 → ℝ × ℝ` — the exact frame realization `q*_f`: the similarity image of the
  candidate `S10` with the anchors at `(0, 0)` and `(1, 0)` (`frameMap`, scale `z10`).

Facts, each for all `f`:

* `Z10_check` — the Lemma 3.1 check passes (kernel evaluation, files `CheckF0` … `CheckF4`);
* `Z10_anchors`, `Z10_edges`, `Z10_params`, `F10_params`, `Z10_wt_length` — the frame data is the
  certificate's: anchors = diameter edge `f`; edges = the 13 unit edges followed by the 4 other
  diameter edges; `R_f = 1/500`, `W = 10¹²`; every weight row has one weight per edge;
* `Q10_eq_ref` — the enclosure is the reference's: the frame-0 Krawczyk box for `f = 0`, and
  `propagate_frame_quadratic_from_frame0` of that box (`propIv`, anchors exact) for `f ≥ 1`;
* `qs10_inQBox` — `q*_f ∈ Q_f`: for `f = 0` this is `q0_inQ0box` (interval evaluation of the
  RUR on the tight bracket); for `f ≥ 1`, `q*_f` is the exact division-free frame change
  `propMap` of `q*_0` (`qs10_eq_prop`), and interval arithmetic is outward (`propIv_mem`);
* `qs10_anchor0`, `qs10_anchor1` — `q*_f` has its anchors at `(0, 0)` and `(1, 0)`;
* `qs10_frame` — `‖q*_f v - q*_f w‖² = ‖S10 v - S10 w‖² / z10` for **all** `v, w`, with the
  identity labelling: every frame realizes the *same* labelled candidate `S10`;
* `qs10_unit`, `qs10_diam` — the listed unit edges have squared length `1 / z10` in `q*_f`, the
  listed diameter edges squared length `1`;
* `qs10_isFrameOf` — `q*_f` is a frame of `candidateSet S10` with scale `1 / z10`;
* `F10_check` — `Frame31.check (F10 f) = true`;
* `boxClosed_local_n10` — the `"L"` leaf rule of `n = 10`: a box passing `localCheck` against
  frame `f` is `BoxClosed`.
-/

@[expose] public section

namespace N10Cert

open N101213Core Erdos103

/-- The integer frame certificate of frame `f`. -/
def Z10 (f : Fin 5) : Frame31Z 10 :=
  match f with
  | 0 => Z10_0
  | 1 => Z10_1
  | 2 => Z10_2
  | 3 => Z10_3
  | 4 => Z10_4

/-- The rational Lemma 3.1 frame certificate of frame `f`. -/
def F10 (f : Fin 5) : Frame31 10 := (Z10 f).toFrame31

/-- **The exact frame realization** `q*_f`: the candidate `S10` in the frame of the diameter
edge `f` (anchors at `(0, 0)` and `(1, 0)`, all squared distances divided by `z10`). -/
noncomputable def qs10 (f : Fin 5) (m : Fin 10) : ℝ × ℝ :=
  frameMap (S10 (Z10 f).a) (S10 (Z10 f).b) z10 (S10 m)

/-! ### The Lemma 3.1 check -/

/-- The integer Lemma 3.1 check passes for all 5 frames. -/
theorem Z10_check : ∀ f : Fin 5, (Z10 f).check = true := by
  intro f
  fin_cases f
  · exact Z10_0_check
  · exact Z10_1_check
  · exact Z10_2_check
  · exact Z10_3_check
  · exact Z10_4_check

/-! ### The frame data is the certificate's -/

/-- The anchor pair of frame `f` is the diameter edge `f`. -/
theorem Z10_anchors : ∀ f : Fin 5, diamEdges10.getD f.val (0, 0) = ((Z10 f).a, (Z10 f).b) := by
  decide +kernel

theorem Z10_anchor_mem : ∀ f : Fin 5, ((Z10 f).a, (Z10 f).b) ∈ diamEdges10 := by decide +kernel

/-- The edge list of frame `f` is exactly the reference's: all unit edges, then all diameter
edges except the anchor pair. -/
theorem Z10_edges : ∀ f : Fin 5, (Z10 f).edges =
    (unitEdges10.map fun e => (⟨e.1, e.2, false⟩ : Edge 10)) ++
      ((diamEdges10.filter fun e => e ≠ ((Z10 f).a, (Z10 f).b)).map fun e => ⟨e.1, e.2, true⟩) := by
  decide +kernel

/-- `R_f = 1/500`, `W = 10¹²`, 17 active edges; common denominator `D0c10` for frame 0 and
`D10 = D0c10²` for the others. -/
theorem Z10_params : ∀ f : Fin 5, (Z10 f).Rn = 1 ∧ (Z10 f).Rd = 500 ∧
    (Z10 f).W = 1000000000000 ∧ (Z10 f).D = (if f = 0 then D0c10 else D10) ∧
    (Z10 f).edges.length = 17 := by
  decide +kernel

/-- The rational frame certificate has `R_f = 1/500` and `W = 10¹²`. -/
theorem F10_params (f : Fin 5) : (F10 f).R = 1 / 500 ∧ (F10 f).W = 1000000000000 := by
  obtain ⟨h1, h2, h3, -, -⟩ := Z10_params f
  refine ⟨?_, h3⟩
  show ((Z10 f).Rn : ℚ) / ((Z10 f).Rd : ℚ) = 1 / 500
  rw [h1, h2]; norm_num

/-- Every direction of a moving vertex has exactly one weight per edge (so `List.zip` in the
check drops nothing). -/
theorem Z10_wt_length : ∀ f : Fin 5, ∀ m : Fin 10, m ≠ (Z10 f).a → m ≠ (Z10 f).b →
    ∀ ax sg : Bool, ((Z10 f).wt m ax sg).length = (Z10 f).edges.length := by
  decide +kernel

/-- The reference enclosure of frame `f`: the Krawczyk box for `f = 0`; for `f ≥ 1` the frame
change of the Krawczyk box, with exact anchors. -/
def Qref10 (f : Fin 5) (m : Fin 10) : QIv × QIv :=
  if f = 0 then Q0box10 m
  else if m = (Z10 f).a then (⟨0, 0⟩, ⟨0, 0⟩)
  else if m = (Z10 f).b then (⟨1, 1⟩, ⟨0, 0⟩)
  else propIv (Q0box10 (Z10 f).a) (Q0box10 (Z10 f).b) (Q0box10 m)

/-- The generated enclosure numerators are the reference enclosure. -/
theorem Q10_eq_ref : ∀ f : Fin 5, ∀ m : Fin 10, (F10 f).Q m = Qref10 f m := by
  decide +kernel

theorem Z10_unit_mem : ∀ f : Fin 5, ∀ e ∈ (Z10 f).edges, e.diam = false →
    (e.i, e.j) ∈ unitEdges10 := by
  decide +kernel

theorem Z10_diam_mem : ∀ f : Fin 5, ∀ e ∈ (Z10 f).edges, e.diam = true →
    (e.i, e.j) ∈ diamEdges10 := by
  decide +kernel

/-! ### Real-number statements -/

theorem anchor_distSq (f : Fin 5) : distSq (S10 (Z10 f).a) (S10 (Z10 f).b) = z10 :=
  S10_diam_edges ((Z10 f).a, (Z10 f).b) (Z10_anchor_mem f)

theorem qs10_anchor0 (f : Fin 5) : qs10 f (F10 f).a = (0, 0) := frameMap_anchor0 _ _ _

theorem qs10_anchor1 (f : Fin 5) : qs10 f (F10 f).b = (1, 0) :=
  frameMap_anchor1 z10_pos.ne' (anchor_distSq f)

/-- **Every frame realizes the same labelled candidate**: `q*_f` is `S10`, vertex by vertex,
with all squared distances divided by `z10`. -/
theorem qs10_frame (f : Fin 5) (v w : Fin 10) :
    distSq (qs10 f v) (qs10 f w) = distSq (S10 v) (S10 w) / z10 :=
  distSq_frameMap z10_pos.ne' (anchor_distSq f) _ _

/-- Frame 0 is the frame of `q0`. -/
theorem qs10_zero (m : Fin 10) : qs10 0 m = q0 m := rfl

/-- `q*_f` is the reference's division-free frame change of the frame-0 coordinates. -/
theorem qs10_eq_prop (f : Fin 5) (m : Fin 10) :
    qs10 f m = propMap (q0 (Z10 f).a) (q0 (Z10 f).b) (q0 m) :=
  (propMap_frameMap z10_pos.ne' S10_02 _ _ _).symm

/-- `q*_f ∈ Q_f`. -/
theorem qs10_inQBox (f : Fin 5) (m : Fin 10) : InQBox ((F10 f).Q m) (qs10 f m) := by
  rw [Q10_eq_ref]
  unfold Qref10
  split_ifs with h0 ha hb
  · rw [h0, qs10_zero]
    exact q0_inQ0box m
  · rw [ha]
    have h := qs10_anchor0 f
    rw [show (F10 f).a = (Z10 f).a from rfl] at h
    rw [h]
    exact ⟨by simpa using mem_point 0, by simpa using mem_point 0⟩
  · rw [hb]
    have h := qs10_anchor1 f
    rw [show (F10 f).b = (Z10 f).b from rfl] at h
    rw [h]
    exact ⟨by simpa using mem_point 1, by simpa using mem_point 0⟩
  · rw [qs10_eq_prop]
    exact propIv_mem (q0_inQ0box _) (q0_inQ0box _) (q0_inQ0box m)

/-- Unit edges of frame `f` have squared length `u = 1 / z10` in `q*_f`. -/
theorem qs10_unit (f : Fin 5) : ∀ e ∈ (F10 f).edges, e.diam = false →
    distSq (qs10 f e.i) (qs10 f e.j) = 1 / z10 := by
  intro e he hd
  rw [qs10_frame, S10_unit_edges (e.i, e.j) (Z10_unit_mem f e he hd)]

/-- Diameter edges of frame `f` have squared length `1` in `q*_f`. -/
theorem qs10_diam (f : Fin 5) : ∀ e ∈ (F10 f).edges, e.diam = true →
    distSq (qs10 f e.i) (qs10 f e.j) = 1 := by
  intro e he hd
  rw [qs10_frame, S10_diam_edges (e.i, e.j) (Z10_diam_mem f e he hd), div_self z10_pos.ne']

/-- `q*_f` is a frame of the candidate set with squared-distance scale `1 / z10`. -/
theorem qs10_isFrameOf (f : Fin 5) : IsFrameOf (1 / z10) (qs10 f) (candidateSet S10) := by
  obtain ⟨hinj, -, -⟩ := candidateSet_mem (z := z10) S10_sep S10_le_z10
  refine ⟨fun i => toPlane (S10 i), hinj, rfl, fun i j => ?_⟩
  rw [dist_toPlane_sq, qs10_frame]
  ring

/-- `Frame31.check` holds for the rational frame certificate of every frame. -/
theorem F10_check (f : Fin 5) : (F10 f).check = true :=
  Frame31Z.check_toFrame31 (Z10_check f) (qs10_inQBox f)

/-- **Lemma 3.1(a) for `n = 10`, frame `f`**: a configuration `q` that agrees with `q*_f` on the
anchors, is `R_f`-close to it on the moving vertices, has the unit edges of squared length
`≥ u ≥ 1 / z10` and the diameter edges of squared length `≤ 1`, equals `q*_f`, and
`u = 1 / z10`. -/
theorem lemma31_n10 (f : Fin 5) {q : Fin 10 → ℝ × ℝ} {u : ℝ}
    (ha : q (F10 f).a = qs10 f (F10 f).a) (hb : q (F10 f).b = qs10 f (F10 f).b)
    (hclose : ∀ m, m ≠ (F10 f).a → m ≠ (F10 f).b →
      |(q m).1 - (qs10 f m).1| ≤ ((F10 f).R : ℝ) ∧ |(q m).2 - (qs10 f m).2| ≤ ((F10 f).R : ℝ))
    (hunit : ∀ e ∈ (F10 f).edges, e.diam = false → u ≤ distSq (q e.i) (q e.j))
    (hdiam : ∀ e ∈ (F10 f).edges, e.diam = true → distSq (q e.i) (q e.j) ≤ 1)
    (hu : 1 / z10 ≤ u) :
    q = qs10 f ∧ u = 1 / z10 :=
  (F10 f).check_sound (F10_check f) (qs10_inQBox f) ha hb hclose
    (fun e he hd => ⟨qs10_unit f e he hd, hunit e he hd⟩)
    (fun e he hd => ⟨qs10_diam f e he hd, hdiam e he hd⟩) hu

/-- **The `"L"` leaf rule of `n = 10`**: if the local-leaf containment check of frame `f`
passes on the box `B`, then `B` is closed. All frame hypotheses of `boxClosed_local` are
discharged. -/
theorem boxClosed_local_n10 (f : Fin 5) {B : Fin 10 → IntBox} {sx sy : Bool}
    {τ : Fin 10 → Fin 10} (hchk : localCheck (k := 8) (F10 f) U10 B sx sy τ = true) :
    BoxClosed (k := 8) U10 z10 S10 B :=
  boxClosed_local (k := 8) z10_pos (F10 f) (F10_check f) (qs10_inQBox f) (qs10_anchor0 f)
    (qs10_anchor1 f) (qs10_unit f) (qs10_diam f) (qs10_frame f) hchk

end N10Cert
