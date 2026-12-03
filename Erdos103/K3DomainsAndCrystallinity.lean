module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.SmallN
public import Erdos103.BezdekFodor8
public import Erdos103.Eleven
public import Erdos103.VoronoiPacking
public import Erdos103.SixSectorBounds
public import Erdos103.UnitContactAndDegreeBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Local $A_2$-Crystallinity, Edge-Sharing $K_3$ Domains, Unit-Triangle Area Packing, & Mandatory Non-Coverage by Any Single $K_3$ Domain (`K3DomainsAndCrystallinity`)

Self-contained `sorry`-free formalization (zero edits to any frozen module, zero `native_decide`,
zero `set_option maxHeartbeats`):

1. **Exact Local $A_2$-Crystallinity at Degree-6 Vertices (Zero Trig, 5-Bucket Backward Cascade;
   classical local geometry cf. Fejes Tóth 1953, Heitmann–Radin 1980, De Luca–Friesecke 2018):**
   - `rot60Vec`: exact `60°` counterclockwise planar rotation without trigonometry.
   - `unitNeighbors_degSix_eq_rot60_orbit`: every unit-separated vertex `p` with `6 ≤ |N₁(p)|`
     has `|N₁(p)| = 6`, its unit neighbors form the exact `60°`-orbit `{p + rot60Vec^[j] (q₀ - p)}`,
     and all 6 consecutive pairs are unit struts.
   - `isTriangularLatticeSubset_insert_degSix`: `insert p (unitNeighbors A p)` embeds isometrically
     into `a2Lattice`.
2. **Edge-Sharing $K_3$ Rigid Domains & Mandatory Non-Coverage by Any Single $K_3$ Domain:**
   - `unitTriangles`, `K3Adj`, `k3Component`, `k3Domain`.
   - `eq_add_sub_of_shared_unitEdge_triangles`: two distinct unit equilateral triangles sharing
     edge `{p, q}` satisfy `r₁ + r₂ = p + q` and `dist r₁ r₂ = √3`.
   - `isTriangularLatticeSubset_of_k3Domain`: every edge-sharing $K_3$ connected component embeds
     isometrically into `a2Lattice` (cf. Heitmann–Radin 1980, De Luca–Friesecke 2018).
   - `eventually_card_sdiff_k3Domain_ge_three_div_500_sqrt` &
     `eventually_k3Domain_ne_self_of_isMinimiser`: unconditionally (`∀ᶠ n`, ZERO `h n < ⊤`), every
     `n`-minimiser leaves at least `(3 / 500) √n` points outside EVERY single $K_3$ domain,
     ruling out single-$K_3$-domain crystallization at large `n` (in sharp contrast to Heitmann–Radin
     1980 sticky disks, and quantifying Schürmann 2002; note that this is compatible with either
     multiple crystal grains or a single bulk crystal core plus an `Ω(√n)` off-lattice boundary
     collar).
3. **Empty Unit Triangles, Disjoint Open Interiors, & Unit-Triangle Area Packing Bound
   (cf. Pollack 1985, De Luca–Friesecke 2018):**
   - `convexHull_unitTriangle_inter_eq`: Lagrange identity proves `convexHull ℝ T ∩ A = T`.
   - `disjoint_interior_convexHull_of_ne_unitTriangles`: distinct unit triangles have pairwise
     disjoint open interiors (zero planar topology).
   - `sqrt_three_div_four_mul_card_unitTriangles_le_polyArea`: `(√3 / 4) * |T₁(A)| ≤ polyArea P`.
-/

open scoped BigOperators Real Classical
open Filter MeasureTheory Erdos103.BezdekFodor8 Erdos103.VoronoiPacking

@[expose] public section

namespace Erdos103

/-! ### 0. Elementary 2D Coordinate & Rotation Helpers -/

private lemma inner_plane_k3 (u v : Plane) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_plane_k3 (u : Plane) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma dist_sq_plane_k3 (u v : Plane) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane_k3]
  simp only [PiLp.sub_apply]

private lemma plane_ext_k3 {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

private def perp2K3 (u : Plane) : Plane := !₂[-u 1, u 0]

private lemma norm_perp2K3 (u : Plane) : ‖perp2K3 u‖ = ‖u‖ := by
  have hsq : ‖perp2K3 u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_plane_k3, norm_sq_plane_k3]
    simp only [perp2K3, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  nlinarith only [hsq, norm_nonneg (perp2K3 u), norm_nonneg u]

private lemma inner_perp2K3_self (u : Plane) : inner ℝ u (perp2K3 u) = 0 := by
  rw [inner_plane_k3]; simp only [perp2K3, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

private lemma inner_perp2K3_left (u w : Plane) : inner ℝ (perp2K3 u) w = det2 u w := by
  rw [inner_plane_k3]; simp only [perp2K3, det2, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Exact `60°` counterclockwise planar rotation `u ↦ (1/2) u + (√3/2) perp2 u`. -/
noncomputable def rot60Vec (u : Plane) : Plane :=
  !₂[(1 / 2 : ℝ) * u 0 - (Real.sqrt 3 / 2) * u 1,
     (Real.sqrt 3 / 2) * u 0 + (1 / 2 : ℝ) * u 1]

private lemma rot60Vec_eq_combo (u : Plane) :
    rot60Vec u = (1 / 2 : ℝ) • u + (Real.sqrt 3 / 2) • perp2K3 u := by
  apply plane_ext_k3 <;>
    simp only [rot60Vec, perp2K3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

private lemma rot60Vec_norm (u : Plane) : ‖rot60Vec u‖ = ‖u‖ := by
  have hsq : ‖rot60Vec u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_plane_k3, norm_sq_plane_k3]
    simp only [rot60Vec, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linear_combination (u 0 ^ 2 / 4 + u 1 ^ 2 / 4) * h3
  nlinarith only [hsq, norm_nonneg (rot60Vec u), norm_nonneg u]

private lemma dist_rot60Vec_self {u : Plane} (hu : ‖u‖ = 1) :
    dist (rot60Vec u) u = 1 := by
  have hsq : dist (rot60Vec u) u ^ 2 = 1 := by
    rw [dist_sq_plane_k3]
    simp only [rot60Vec, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_plane_k3, hu, one_pow]
    linear_combination (u 0 ^ 2 / 4 + u 1 ^ 2 / 4) * h3 + hu2
  nlinarith only [hsq, dist_nonneg (x := rot60Vec u) (y := u)]

private lemma rot60Vec_combo_step (a b : ℝ) (e₁ : Plane) :
    rot60Vec (a • e₁ + b • perp2K3 e₁) =
      ((1 / 2 : ℝ) * a - (Real.sqrt 3 / 2) * b) • e₁ +
      ((Real.sqrt 3 / 2) * a + (1 / 2 : ℝ) * b) • perp2K3 e₁ := by
  apply plane_ext_k3 <;>
    simp only [rot60Vec, perp2K3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

private lemma rot60Vec_frame_coords (e₁ : Plane) :
    rot60Vec e₁ = (1 / 2 : ℝ) • e₁ + (Real.sqrt 3 / 2) • perp2K3 e₁ ∧
    (rot60Vec^[2]) e₁ = (-1 / 2 : ℝ) • e₁ + (Real.sqrt 3 / 2) • perp2K3 e₁ ∧
    (rot60Vec^[3]) e₁ = (-1 : ℝ) • e₁ + (0 : ℝ) • perp2K3 e₁ ∧
    (rot60Vec^[4]) e₁ = (-1 / 2 : ℝ) • e₁ + (-Real.sqrt 3 / 2) • perp2K3 e₁ ∧
    (rot60Vec^[5]) e₁ = (1 / 2 : ℝ) • e₁ + (-Real.sqrt 3 / 2) • perp2K3 e₁ := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1 : rot60Vec e₁ = (1 / 2 : ℝ) • e₁ + (Real.sqrt 3 / 2) • perp2K3 e₁ :=
    rot60Vec_eq_combo e₁
  have h2 : (rot60Vec^[2]) e₁ = (-1 / 2 : ℝ) • e₁ + (Real.sqrt 3 / 2) • perp2K3 e₁ := by
    change rot60Vec (rot60Vec e₁) = _
    rw [h1, rot60Vec_combo_step]
    congr 1
    · congr 1; linear_combination -(1 / 4 : ℝ) * h3
    · congr 1; ring
  have h3' : (rot60Vec^[3]) e₁ = (-1 : ℝ) • e₁ + (0 : ℝ) • perp2K3 e₁ := by
    change rot60Vec ((rot60Vec^[2]) e₁) = _
    rw [h2, rot60Vec_combo_step]
    congr 1
    · congr 1; linear_combination -(1 / 4 : ℝ) * h3
    · congr 1; ring
  have h4 : (rot60Vec^[4]) e₁ = (-1 / 2 : ℝ) • e₁ + (-Real.sqrt 3 / 2) • perp2K3 e₁ := by
    change rot60Vec ((rot60Vec^[3]) e₁) = _
    rw [h3', rot60Vec_combo_step]
    congr 1 <;> (congr 1; ring)
  have h5 : (rot60Vec^[5]) e₁ = (1 / 2 : ℝ) • e₁ + (-Real.sqrt 3 / 2) • perp2K3 e₁ := by
    change rot60Vec ((rot60Vec^[4]) e₁) = _
    rw [h4, rot60Vec_combo_step]
    congr 1
    · congr 1; linear_combination (1 / 4 : ℝ) * h3
    · congr 1; ring
  exact ⟨h1, h2, h3', h4, h5⟩

private lemma frame_expand_k3 {e₁ : Plane} (he₁ : ‖e₁‖ = 1) (u : Plane) :
    u = inner ℝ u e₁ • e₁ + inner ℝ u (perp2K3 e₁) • perp2K3 e₁ := by
  have h1sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by rw [← norm_sq_plane_k3, he₁, one_pow]
  apply plane_ext_k3 <;>
    simp only [inner_plane_k3, perp2K3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · linear_combination -u 0 * h1sq
  · linear_combination -u 1 * h1sq

private lemma frame_inner_k3 {e₁ : Plane} (he₁ : ‖e₁‖ = 1) (u v : Plane) :
    inner ℝ u v = inner ℝ u e₁ * inner ℝ v e₁ + inner ℝ u (perp2K3 e₁) * inner ℝ v (perp2K3 e₁) := by
  have h1sq : e₁ 0 ^ 2 + e₁ 1 ^ 2 = 1 := by rw [← norm_sq_plane_k3, he₁, one_pow]
  simp only [inner_plane_k3, perp2K3, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination -(u 0 * v 0 + u 1 * v 1) * h1sq

private lemma frame_norm_sq_k3 {e₁ : Plane} (he₁ : ‖e₁‖ = 1) (u : Plane) :
    ‖u‖ ^ 2 = inner ℝ u e₁ ^ 2 + inner ℝ u (perp2K3 e₁) ^ 2 := by
  have h := frame_inner_k3 he₁ u u
  rw [real_inner_self_eq_norm_sq] at h
  linarith

/-! ### 1. Exact Local $A_2$-Crystallinity at Degree-6 Vertices -/

/-- Canonical `[0°, 60°)` unit-arc inner-product bound: any two points `(c₁, s₁), (c₂, s₂)`
on `I₀ := {c² + s² = 1 ∧ 1/2 < c ∧ 0 ≤ s}` satisfy `c₁ c₂ + s₁ s₂ > 1/2`. -/
private lemma arc60_dot_gt_half {c₁ s₁ c₂ s₂ : ℝ}
    (h1 : c₁ ^ 2 + s₁ ^ 2 = 1) (hc1 : (1 / 2 : ℝ) < c₁) (hs1 : 0 ≤ s₁)
    (h2 : c₂ ^ 2 + s₂ ^ 2 = 1) (hc2 : (1 / 2 : ℝ) < c₂) (hs2 : 0 ≤ s₂) :
    (1 / 2 : ℝ) < c₁ * c₂ + s₁ * s₂ := by
  have hc1_le : c₁ ≤ 1 := by nlinarith only [h1, hc1, sq_nonneg s₁]
  have hc2_le : c₂ ≤ 1 := by nlinarith only [h2, hc2, sq_nonneg s₂]
  have hs1_sq : s₁ ^ 2 < 3 / 4 := by nlinarith only [h1, hc1]
  have hs2_sq : s₂ ^ 2 < 3 / 4 := by nlinarith only [h2, hc2]
  have hcross_hi : c₁ * s₂ - s₁ * c₂ ≤ s₂ := by
    nlinarith only [hc1_le, hs2, hs1, hc2]
  have hcross_lo : -(c₁ * s₂ - s₁ * c₂) ≤ s₁ := by
    nlinarith only [hc2_le, hs1, hs2, hc1]
  have hcross_sq : (c₁ * s₂ - s₁ * c₂) ^ 2 < 3 / 4 := by
    by_cases hsign : 0 ≤ c₁ * s₂ - s₁ * c₂
    · have : (c₁ * s₂ - s₁ * c₂) ^ 2 ≤ s₂ ^ 2 := by nlinarith only [hsign, hcross_hi, hs2]
      linarith
    · have : (c₁ * s₂ - s₁ * c₂) ^ 2 ≤ s₁ ^ 2 := by nlinarith only [hsign, hcross_lo, hs1]
      linarith
  have hid : (c₁ * c₂ + s₁ * s₂) ^ 2 + (c₁ * s₂ - s₁ * c₂) ^ 2 =
      (c₁ ^ 2 + s₁ ^ 2) * (c₂ ^ 2 + s₂ ^ 2) := by ring
  have hdot_sq : (1 / 4 : ℝ) < (c₁ * c₂ + s₁ * s₂) ^ 2 := by
    rw [h1, h2, mul_one] at hid; linarith
  have hdot_pos : 0 < c₁ * c₂ + s₁ * s₂ := by nlinarith only [hc1, hc2, hs1, hs2]
  nlinarith only [hdot_sq, hdot_pos]

/-- 6-line backward cascade lemma on `I₀`: if `(c, s) ∈ I₀` and `(1/2) c + (√3/2) s ≤ 1/2`,
then `c = 1` and `s = 0`. -/
private lemma arc60_cascade_eq_one {c s : ℝ}
    (hcs : c ^ 2 + s ^ 2 = 1) (hc : (1 / 2 : ℝ) < c) (hs : 0 ≤ s)
    (hnext : c / 2 + (Real.sqrt 3 / 2) * s ≤ 1 / 2) :
    c = 1 ∧ s = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_pos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hle : Real.sqrt 3 * s ≤ 1 - c := by linarith
  have hle_nn : 0 ≤ Real.sqrt 3 * s := mul_nonneg hsq3_pos hs
  have h1c_nn : 0 ≤ 1 - c := by linarith
  have hsq : 3 * s ^ 2 ≤ (1 - c) ^ 2 := by
    have hmul : (Real.sqrt 3 * s) ^ 2 ≤ (1 - c) ^ 2 := by nlinarith only [hle, hle_nn, h1c_nn]
    have hrew : (Real.sqrt 3 * s) ^ 2 = 3 * s ^ 2 := by
      linear_combination s ^ 2 * h3
    linarith
  have hfac : (1 - c) * (2 + 4 * c) ≤ 0 := by
    have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
    rw [hs2] at hsq
    linarith
  have hc1 : c = 1 := by nlinarith only [hfac, hc, h1c_nn]
  have hs0 : s = 0 := by nlinarith only [hcs, hc1]
  exact ⟨hc1, hs0⟩

/-- 5-bucket classifier on `{x² + y² = 1, x ≤ 1/2}`:
- `0`: `J₁` (`y > 0, -1/2 < x ≤ 1/2`),
- `1`: `J₂` (`y > 0, x ≤ -1/2`),
- `2`: `J₃` (`y ≤ 0, x < -1/2`),
- `3`: `J₄` (`y < 0, -1/2 ≤ x < 1/2`),
- `4`: `J₅` (`y < 0, x = 1/2`, i.e. `w₅`). -/
private noncomputable def degSixBucket (x y : ℝ) : Fin 5 :=
  if 0 < y then
    if (-1 / 2 : ℝ) < x then ⟨0, by omega⟩ else ⟨1, by omega⟩
  else if x < (-1 / 2 : ℝ) then ⟨2, by omega⟩
  else if x < (1 / 2 : ℝ) then ⟨3, by omega⟩
  else ⟨4, by omega⟩

/-- Uniform `I₀` reduction for buckets `0, 1, 2, 3`, and exact singleton pinning for bucket `4`. -/
private lemma degSixBucket_coords {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) (hx : x ≤ 1 / 2) :
    let s3 := Real.sqrt 3
    (degSixBucket x y = ⟨0, by omega⟩ →
      let c := x / 2 + s3 / 2 * y; let s := y / 2 - s3 / 2 * x
      c ^ 2 + s ^ 2 = 1 ∧ 1 / 2 < c ∧ 0 ≤ s) ∧
    (degSixBucket x y = ⟨1, by omega⟩ →
      let c := -x / 2 + s3 / 2 * y; let s := -y / 2 - s3 / 2 * x
      c ^ 2 + s ^ 2 = 1 ∧ 1 / 2 < c ∧ 0 ≤ s) ∧
    (degSixBucket x y = ⟨2, by omega⟩ →
      let c := -x; let s := -y
      c ^ 2 + s ^ 2 = 1 ∧ 1 / 2 < c ∧ 0 ≤ s) ∧
    (degSixBucket x y = ⟨3, by omega⟩ →
      let c := -x / 2 - s3 / 2 * y; let s := -y / 2 + s3 / 2 * x
      c ^ 2 + s ^ 2 = 1 ∧ 1 / 2 < c ∧ 0 ≤ s) ∧
    (degSixBucket x y = ⟨4, by omega⟩ → x = 1 / 2 ∧ y = -(s3 / 2)) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hb
    have hy : 0 < y := by
      by_contra h; simp only [degSixBucket, h, ↓reduceIte] at hb
      split_ifs at hb <;> simp at hb
    have hxm : (-1 / 2 : ℝ) < x := by
      by_contra h; simp only [degSixBucket, hy, h, ↓reduceIte] at hb; simp at hb
    dsimp only
    refine ⟨by linear_combination (x ^ 2 / 4 + y ^ 2 / 4) * h3 + hxy, ?_, ?_⟩
    · have hsq : (1 - x) ^ 2 < (Real.sqrt 3 * y) ^ 2 := by
        have hrew : (Real.sqrt 3 * y) ^ 2 = 3 * y ^ 2 := by linear_combination y ^ 2 * h3
        rw [hrew]
        have hy2 : y ^ 2 = 1 - x ^ 2 := by linarith
        rw [hy2]
        nlinarith only [hx, hxm]
      have hpos1 : 0 < Real.sqrt 3 * y := mul_pos hs3_pos hy
      have hpos2 : 0 < 1 - x := by linarith
      nlinarith only [hsq, hpos1, hpos2]
    · by_cases hx0 : x ≤ 0
      · nlinarith only [hy, hx0, hs3_pos]
      · push Not at hx0
        have hsq : (Real.sqrt 3 * x) ^ 2 ≤ y ^ 2 := by
          have hrew : (Real.sqrt 3 * x) ^ 2 = 3 * x ^ 2 := by linear_combination x ^ 2 * h3
          rw [hrew]
          have hy2 : y ^ 2 = 1 - x ^ 2 := by linarith
          rw [hy2]
          nlinarith only [hx, hx0]
        nlinarith only [hsq, hy, hx0, hs3_pos]
  · intro hb
    have hy : 0 < y := by
      by_contra h; simp only [degSixBucket, h, ↓reduceIte] at hb
      split_ifs at hb <;> simp at hb
    have hxm : x ≤ (-1 / 2 : ℝ) := by
      by_contra h; push Not at h; simp only [degSixBucket, hy, h, ↓reduceIte] at hb; simp at hb
    have hxm1 : (-1 : ℝ) < x := by nlinarith only [hxy, hy, hxm]
    dsimp only
    refine ⟨by linear_combination (x ^ 2 / 4 + y ^ 2 / 4) * h3 + hxy, ?_, ?_⟩
    · have hsq : (1 + x) ^ 2 < (Real.sqrt 3 * y) ^ 2 := by
        have hrew : (Real.sqrt 3 * y) ^ 2 = 3 * y ^ 2 := by linear_combination y ^ 2 * h3
        rw [hrew]
        have hy2 : y ^ 2 = 1 - x ^ 2 := by linarith
        rw [hy2]
        nlinarith only [hxm, hxm1]
      have hpos1 : 0 < Real.sqrt 3 * y := mul_pos hs3_pos hy
      have hpos2 : 0 < 1 + x := by linarith
      nlinarith only [hsq, hpos1, hpos2]
    · have hsq : y ^ 2 ≤ (-(Real.sqrt 3 * x)) ^ 2 := by
        have hrew : (-(Real.sqrt 3 * x)) ^ 2 = 3 * x ^ 2 := by linear_combination x ^ 2 * h3
        rw [hrew]
        have hy2 : y ^ 2 = 1 - x ^ 2 := by linarith
        rw [hy2]
        nlinarith only [hxm]
      have hpos : 0 < -(Real.sqrt 3 * x) := by nlinarith only [hs3_pos, hxm]
      nlinarith only [hsq, hy, hpos]
  · intro hb
    have hy : y ≤ 0 := by
      by_contra h; push Not at h; simp only [degSixBucket, h, ↓reduceIte] at hb
      split_ifs at hb <;> simp at hb
    have hxm : x < (-1 / 2 : ℝ) := by
      by_contra h; simp only [degSixBucket, not_lt.2 hy, h, ↓reduceIte] at hb
      split_ifs at hb <;> simp at hb
    dsimp only
    exact ⟨by linarith, by linarith, by linarith⟩
  · intro hb
    have hy0 : y ≤ 0 := by
      by_contra h; push Not at h; simp only [degSixBucket, h, ↓reduceIte] at hb
      split_ifs at hb <;> simp at hb
    have hxm : (-1 / 2 : ℝ) ≤ x := by
      by_contra h; push Not at h; simp only [degSixBucket, not_lt.2 hy0, h, ↓reduceIte] at hb
      simp at hb
    have hxp : x < (1 / 2 : ℝ) := by
      by_contra h; simp only [degSixBucket, not_lt.2 hy0, not_lt.2 hxm, h, ↓reduceIte] at hb
      simp at hb
    have hy : y < 0 := by
      have hy2 : y ^ 2 = 1 - x ^ 2 := by linarith
      have hpos : 0 < y ^ 2 := by nlinarith only [hy2, hxm, hxp]
      nlinarith only [hy0, hpos]
    dsimp only
    refine ⟨by linear_combination (x ^ 2 / 4 + y ^ 2 / 4) * h3 + hxy, ?_, ?_⟩
    · have hsq : (1 + x) ^ 2 < (-(Real.sqrt 3 * y)) ^ 2 := by
        have hrew : (-(Real.sqrt 3 * y)) ^ 2 = 3 * y ^ 2 := by linear_combination y ^ 2 * h3
        rw [hrew]
        have hy2 : y ^ 2 = 1 - x ^ 2 := by linarith
        rw [hy2]
        nlinarith only [hxm, hxp]
      have hpos1 : 0 < -(Real.sqrt 3 * y) := by nlinarith only [hs3_pos, hy]
      have hpos2 : 0 < 1 + x := by linarith
      nlinarith only [hsq, hpos1, hpos2]
    · by_cases hx0 : 0 ≤ x
      · nlinarith only [hy, hx0, hs3_pos]
      · push Not at hx0
        have hsq : (-(Real.sqrt 3 * x)) ^ 2 ≤ (-y) ^ 2 := by
          have hrew : (-(Real.sqrt 3 * x)) ^ 2 = 3 * x ^ 2 := by linear_combination x ^ 2 * h3
          rw [hrew, neg_sq]
          have hy2 : y ^ 2 = 1 - x ^ 2 := by linarith
          rw [hy2]
          nlinarith only [hxm, hx0]
        have hpos1 : 0 < -y := by linarith
        have hpos2 : 0 < -(Real.sqrt 3 * x) := by nlinarith only [hs3_pos, hx0]
        nlinarith only [hsq, hpos1, hpos2]
  · intro hb
    have hy0 : y ≤ 0 := by
      by_contra h; push Not at h; simp only [degSixBucket, h, ↓reduceIte] at hb
      split_ifs at hb <;> simp at hb
    have hxm : (-1 / 2 : ℝ) ≤ x := by
      by_contra h; push Not at h; simp only [degSixBucket, not_lt.2 hy0, h, ↓reduceIte] at hb
      simp at hb
    have hxp : (1 / 2 : ℝ) ≤ x := by
      by_contra h; push Not at h
      simp only [degSixBucket, not_lt.2 hy0, not_lt.2 hxm, h, ↓reduceIte] at hb
      simp at hb
    have hx_eq : x = 1 / 2 := le_antisymm hx hxp
    have hy_sq : y ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
      have hs3sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by linear_combination (1 / 4 : ℝ) * h3
      rw [hs3sq]
      nlinarith only [hxy, hx_eq]
    have hy_eq : y = -(Real.sqrt 3 / 2) := by
      nlinarith only [hy_sq, hy0, hs3_pos]
    exact ⟨hx_eq, hy_eq⟩

/-- **Exact Local Regular-Hexagon Theorem at Degree-6 Vertices (`unitNeighbors_degSix_eq_rot60_orbit`):**
If `A` is unit-separated and `p ∈ A` has at least `6` unit neighbors (`6 ≤ (unitNeighbors A p).card`),
then for ANY `q₀ ∈ unitNeighbors A p`:
1. `(unitNeighbors A p).card = 6`,
2. `unitNeighbors A p` equals the exact `60°`-orbit `{p + rot60Vec^[j] (q₀ - p) | j : Fin 6}`, and
3. every consecutive pair around the hexagon is a unit strut (`dist (p + rot60Vec^[j] (q₀ - p)) (p + rot60Vec^[j+1] (q₀ - p)) = 1`). -/
theorem unitNeighbors_degSix_eq_rot60_orbit {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p q₀ : Plane}
    (hdeg6 : 6 ≤ (unitNeighbors A p).card) (hq₀ : q₀ ∈ unitNeighbors A p) :
    (unitNeighbors A p).card = 6 ∧
    unitNeighbors A p = (Finset.univ : Finset (Fin 6)).image (fun j => p + (rot60Vec^[j.1]) (q₀ - p)) ∧
    ∀ j : Fin 6, dist (p + (rot60Vec^[j.1]) (q₀ - p)) (p + (rot60Vec^[j.1 + 1]) (q₀ - p)) = 1 := by
  classical
  have hsepD := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep
  have hq₀' : q₀ ∈ A ∧ q₀ ≠ p ∧ dist p q₀ = 1 := by
    simpa [unitNeighbors, Finset.mem_filter] using hq₀
  set e₁ : Plane := q₀ - p
  set e₂ : Plane := perp2K3 e₁
  have he₁ : ‖e₁‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hq₀'.2.2
  have hS_def : ∀ q ∈ unitNeighbors A p, q ∈ A ∧ q ≠ p ∧ dist p q = 1 := fun q hq => by
    simpa [unitNeighbors, Finset.mem_filter] using hq
  set S' : Finset Plane := (unitNeighbors A p).erase q₀
  have hS'_card_ge : 5 ≤ S'.card := by
    have hcard_er : S'.card = (unitNeighbors A p).card - 1 := Finset.card_erase_of_mem hq₀
    omega
  let cx : Plane → ℝ := fun q => inner ℝ (q - p) e₁
  let cy : Plane → ℝ := fun q => inner ℝ (q - p) e₂
  have hS'_unit : ∀ q ∈ S', cx q ^ 2 + cy q ^ 2 = 1 ∧ cx q ≤ 1 / 2 := fun q hq => by
    have hqN : q ∈ unitNeighbors A p := Finset.mem_of_mem_erase hq
    have hqne : q ≠ q₀ := Finset.ne_of_mem_erase hq
    have ⟨hqA, _, hqd⟩ := hS_def q hqN
    have hnorm : ‖q - p‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hqd
    have hcsq : cx q ^ 2 + cy q ^ 2 = 1 := by
      have hfn := frame_norm_sq_k3 he₁ (q - p)
      rw [hnorm, one_pow] at hfn
      exact hfn.symm
    have hdist1 : (1 : ℝ) ≤ dist q q₀ := hsepD hqA hq₀'.1 hqne
    have hdiff : q - q₀ = (q - p) - e₁ := by dsimp [e₁]; abel
    have hdot_le : cx q ≤ 1 / 2 := by
      have hsq : 1 ≤ ‖(q - p) - e₁‖ ^ 2 := by
        rw [← hdiff, ← dist_eq_norm]; nlinarith only [hdist1]
      rw [norm_sub_sq_real, hnorm, he₁] at hsq
      dsimp [cx]; linarith
    exact ⟨hcsq, hdot_le⟩
  have hinner_le_half : ∀ q₁ ∈ S', ∀ q₂ ∈ S', q₁ ≠ q₂ →
      cx q₁ * cx q₂ + cy q₁ * cy q₂ ≤ 1 / 2 := fun q₁ h1 q₂ h2 hne => by
    have ⟨hq1A, _, hq1d⟩ := hS_def q₁ (Finset.mem_of_mem_erase h1)
    have ⟨hq2A, _, hq2d⟩ := hS_def q₂ (Finset.mem_of_mem_erase h2)
    have h12 : (1 : ℝ) ≤ dist q₁ q₂ := hsepD hq1A hq2A hne
    have hdiff : q₁ - q₂ = (q₁ - p) - (q₂ - p) := by abel
    have hsq : 1 ≤ ‖(q₁ - p) - (q₂ - p)‖ ^ 2 := by
      rw [← hdiff, ← dist_eq_norm]; nlinarith only [h12]
    have hn1 : ‖q₁ - p‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hq1d
    have hn2 : ‖q₂ - p‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hq2d
    rw [norm_sub_sq_real, hn1, hn2] at hsq
    have hfi := frame_inner_k3 he₁ (q₁ - p) (q₂ - p)
    dsimp [cx, cy, e₂]; linarith
  -- Bucket map `S' → Fin 5` is injective!
  let buck : Plane → Fin 5 := fun q => degSixBucket (cx q) (cy q)
  have hbuck_inj : Set.InjOn buck (S' : Set Plane) := by
    intro q₁ h1 q₂ h2 hbeq
    by_contra hne
    have ⟨hxy1, hx1⟩ := hS'_unit q₁ h1
    have ⟨hxy2, hx2⟩ := hS'_unit q₂ h2
    have hdot := hinner_le_half q₁ h1 q₂ h2 hne
    have hb1 := degSixBucket_coords hxy1 hx1
    have hb2 := degSixBucket_coords hxy2 hx2
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    generalize hk : buck q₁ = kb
    fin_cases kb
    · have hq1 : degSixBucket (cx q₁) (cy q₁) = ⟨0, by omega⟩ := hk
      have hq2 : degSixBucket (cx q₂) (cy q₂) = ⟨0, by omega⟩ := hbeq.symm.trans hk
      have ⟨h1a, h1b, h1c⟩ := hb1.1 hq1
      have ⟨h2a, h2b, h2c⟩ := hb2.1 hq2
      have hgt := arc60_dot_gt_half h1a h1b h1c h2a h2b h2c
      have hid : (cx q₁ / 2 + Real.sqrt 3 / 2 * cy q₁) * (cx q₂ / 2 + Real.sqrt 3 / 2 * cy q₂) +
          (cy q₁ / 2 - Real.sqrt 3 / 2 * cx q₁) * (cy q₂ / 2 - Real.sqrt 3 / 2 * cx q₂) =
          cx q₁ * cx q₂ + cy q₁ * cy q₂ := by
        linear_combination (cx q₁ * cx q₂ / 4 + cy q₁ * cy q₂ / 4) * h3
      linarith
    · have hq1 : degSixBucket (cx q₁) (cy q₁) = ⟨1, by omega⟩ := hk
      have hq2 : degSixBucket (cx q₂) (cy q₂) = ⟨1, by omega⟩ := hbeq.symm.trans hk
      have ⟨h1a, h1b, h1c⟩ := hb1.2.1 hq1
      have ⟨h2a, h2b, h2c⟩ := hb2.2.1 hq2
      have hgt := arc60_dot_gt_half h1a h1b h1c h2a h2b h2c
      have hid : (-cx q₁ / 2 + Real.sqrt 3 / 2 * cy q₁) * (-cx q₂ / 2 + Real.sqrt 3 / 2 * cy q₂) +
          (-cy q₁ / 2 - Real.sqrt 3 / 2 * cx q₁) * (-cy q₂ / 2 - Real.sqrt 3 / 2 * cx q₂) =
          cx q₁ * cx q₂ + cy q₁ * cy q₂ := by
        linear_combination (cx q₁ * cx q₂ / 4 + cy q₁ * cy q₂ / 4) * h3
      linarith
    · have hq1 : degSixBucket (cx q₁) (cy q₁) = ⟨2, by omega⟩ := hk
      have hq2 : degSixBucket (cx q₂) (cy q₂) = ⟨2, by omega⟩ := hbeq.symm.trans hk
      have ⟨h1a, h1b, h1c⟩ := hb1.2.2.1 hq1
      have ⟨h2a, h2b, h2c⟩ := hb2.2.2.1 hq2
      have hgt := arc60_dot_gt_half h1a h1b h1c h2a h2b h2c
      have hid : (-cx q₁) * (-cx q₂) + (-cy q₁) * (-cy q₂) = cx q₁ * cx q₂ + cy q₁ * cy q₂ := by ring
      linarith
    · have hq1 : degSixBucket (cx q₁) (cy q₁) = ⟨3, by omega⟩ := hk
      have hq2 : degSixBucket (cx q₂) (cy q₂) = ⟨3, by omega⟩ := hbeq.symm.trans hk
      have ⟨h1a, h1b, h1c⟩ := hb1.2.2.2.1 hq1
      have ⟨h2a, h2b, h2c⟩ := hb2.2.2.2.1 hq2
      have hgt := arc60_dot_gt_half h1a h1b h1c h2a h2b h2c
      have hid : (-cx q₁ / 2 - Real.sqrt 3 / 2 * cy q₁) * (-cx q₂ / 2 - Real.sqrt 3 / 2 * cy q₂) +
          (-cy q₁ / 2 + Real.sqrt 3 / 2 * cx q₁) * (-cy q₂ / 2 + Real.sqrt 3 / 2 * cx q₂) =
          cx q₁ * cx q₂ + cy q₁ * cy q₂ := by
        linear_combination (cx q₁ * cx q₂ / 4 + cy q₁ * cy q₂ / 4) * h3
      linarith
    · have hq1 : degSixBucket (cx q₁) (cy q₁) = ⟨4, by omega⟩ := hk
      have hq2 : degSixBucket (cx q₂) (cy q₂) = ⟨4, by omega⟩ := hbeq.symm.trans hk
      have ⟨hx1e, hy1e⟩ := hb1.2.2.2.2 hq1
      have ⟨hx2e, hy2e⟩ := hb2.2.2.2.2 hq2
      have hqeq : q₁ - p = q₂ - p := by
        rw [frame_expand_k3 he₁ (q₁ - p), frame_expand_k3 he₁ (q₂ - p)]
        change cx q₁ • e₁ + cy q₁ • e₂ = cx q₂ • e₁ + cy q₂ • e₂
        rw [hx1e, hy1e, hx2e, hy2e]
      exact hne (sub_left_inj.1 hqeq)
  have hS'_card_le : S'.card ≤ 5 := by
    calc S'.card = (S'.image buck).card := (Finset.card_image_of_injOn hbuck_inj).symm
      _ ≤ (Finset.univ : Finset (Fin 5)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 5 := by simp
  have hS'_card : S'.card = 5 := le_antisymm hS'_card_le hS'_card_ge
  have hdeg_eq : (unitNeighbors A p).card = 6 := by
    have hS'_eq : S'.card = (unitNeighbors A p).card - 1 := Finset.card_erase_of_mem hq₀
    omega
  have himg_eq : S'.image buck = Finset.univ :=
    Finset.eq_univ_of_card _ (by rw [Finset.card_image_of_injOn hbuck_inj, hS'_card]; simp)
  have hex_b : ∀ k : Fin 5, ∃ q ∈ S', buck q = k := fun k => by
    have hk : k ∈ S'.image buck := by rw [himg_eq]; exact Finset.mem_univ k
    exact Finset.mem_image.1 hk
  obtain ⟨u₁, hu1S, hb_u1⟩ := hex_b ⟨0, by omega⟩
  obtain ⟨u₂, hu2S, hb_u2⟩ := hex_b ⟨1, by omega⟩
  obtain ⟨u₃, hu3S, hb_u3⟩ := hex_b ⟨2, by omega⟩
  obtain ⟨u₄, hu4S, hb_u4⟩ := hex_b ⟨3, by omega⟩
  obtain ⟨u₅, hu5S, hb_u5⟩ := hex_b ⟨4, by omega⟩
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  -- Backward cascade: `u₅ = w₅ ⇒ u₄ = w₄ ⇒ u₃ = w₃ ⇒ u₂ = w₂ ⇒ u₁ = w₁`!
  have hu5_xy : cx u₅ = 1 / 2 ∧ cy u₅ = -(Real.sqrt 3 / 2) :=
    (degSixBucket_coords (hS'_unit u₅ hu5S).1 (hS'_unit u₅ hu5S).2).2.2.2.2 hb_u5
  have hu4_xy : cx u₄ = -1 / 2 ∧ cy u₄ = -(Real.sqrt 3 / 2) := by
    have hne45 : u₄ ≠ u₅ := fun h => by rw [h] at hb_u4; rw [hb_u4] at hb_u5; simp at hb_u5
    have hdot := hinner_le_half u₄ hu4S u₅ hu5S hne45
    have ⟨hcs, hc, hs⟩ := (degSixBucket_coords (hS'_unit u₄ hu4S).1 (hS'_unit u₄ hu4S).2).2.2.2.1 hb_u4
    have hnext : (-cx u₄ / 2 - Real.sqrt 3 / 2 * cy u₄) / 2 +
        Real.sqrt 3 / 2 * (-cy u₄ / 2 + Real.sqrt 3 / 2 * cx u₄) ≤ 1 / 2 := by
      have hid : (-cx u₄ / 2 - Real.sqrt 3 / 2 * cy u₄) / 2 +
          Real.sqrt 3 / 2 * (-cy u₄ / 2 + Real.sqrt 3 / 2 * cx u₄) =
          cx u₄ * (1 / 2) + cy u₄ * (-(Real.sqrt 3 / 2)) := by
        linear_combination (cx u₄ / 4) * h3
      rw [hid]; rw [hu5_xy.1, hu5_xy.2] at hdot; exact hdot
    have ⟨hc1, hs0⟩ := arc60_cascade_eq_one hcs hc hs hnext
    exact ⟨by linear_combination -1 / 2 * hc1 + Real.sqrt 3 / 2 * hs0 - (cx u₄ / 4) * h3,
           by linear_combination -Real.sqrt 3 / 2 * hc1 - 1 / 2 * hs0 - (cy u₄ / 4) * h3⟩
  have hu3_xy : cx u₃ = -1 ∧ cy u₃ = 0 := by
    have hne34 : u₃ ≠ u₄ := fun h => by rw [h] at hb_u3; rw [hb_u3] at hb_u4; simp at hb_u4
    have hdot := hinner_le_half u₃ hu3S u₄ hu4S hne34
    have ⟨hcs, hc, hs⟩ := (degSixBucket_coords (hS'_unit u₃ hu3S).1 (hS'_unit u₃ hu3S).2).2.2.1 hb_u3
    have hnext : (-cx u₃) / 2 + Real.sqrt 3 / 2 * (-cy u₃) ≤ 1 / 2 := by
      rw [hu4_xy.1, hu4_xy.2] at hdot; linarith
    have ⟨hc1, hs0⟩ := arc60_cascade_eq_one hcs hc hs hnext
    exact ⟨by linarith, by linarith⟩
  have hu2_xy : cx u₂ = -1 / 2 ∧ cy u₂ = Real.sqrt 3 / 2 := by
    have hne23 : u₂ ≠ u₃ := fun h => by rw [h] at hb_u2; rw [hb_u2] at hb_u3; simp at hb_u3
    have hdot := hinner_le_half u₂ hu2S u₃ hu3S hne23
    have ⟨hcs, hc, hs⟩ := (degSixBucket_coords (hS'_unit u₂ hu2S).1 (hS'_unit u₂ hu2S).2).2.1 hb_u2
    have hnext : (-cx u₂ / 2 + Real.sqrt 3 / 2 * cy u₂) / 2 +
        Real.sqrt 3 / 2 * (-cy u₂ / 2 - Real.sqrt 3 / 2 * cx u₂) ≤ 1 / 2 := by
      have hid : (-cx u₂ / 2 + Real.sqrt 3 / 2 * cy u₂) / 2 +
          Real.sqrt 3 / 2 * (-cy u₂ / 2 - Real.sqrt 3 / 2 * cx u₂) = -cx u₂ := by
        linear_combination -(cx u₂ / 4) * h3
      rw [hu3_xy.1, hu3_xy.2] at hdot; linarith
    have ⟨hc1, hs0⟩ := arc60_cascade_eq_one hcs hc hs hnext
    exact ⟨by linear_combination -1 / 2 * hc1 - Real.sqrt 3 / 2 * hs0 - (cx u₂ / 4) * h3,
           by linear_combination Real.sqrt 3 / 2 * hc1 - 1 / 2 * hs0 - (cy u₂ / 4) * h3⟩
  have hu1_xy : cx u₁ = 1 / 2 ∧ cy u₁ = Real.sqrt 3 / 2 := by
    have hne12 : u₁ ≠ u₂ := fun h => by rw [h] at hb_u1; rw [hb_u1] at hb_u2; simp at hb_u2
    have hdot := hinner_le_half u₁ hu1S u₂ hu2S hne12
    have ⟨hcs, hc, hs⟩ := (degSixBucket_coords (hS'_unit u₁ hu1S).1 (hS'_unit u₁ hu1S).2).1 hb_u1
    have hnext : (cx u₁ / 2 + Real.sqrt 3 / 2 * cy u₁) / 2 +
        Real.sqrt 3 / 2 * (cy u₁ / 2 - Real.sqrt 3 / 2 * cx u₁) ≤ 1 / 2 := by
      have hid : (cx u₁ / 2 + Real.sqrt 3 / 2 * cy u₁) / 2 +
          Real.sqrt 3 / 2 * (cy u₁ / 2 - Real.sqrt 3 / 2 * cx u₁) =
          cx u₁ * (-1 / 2) + cy u₁ * (Real.sqrt 3 / 2) := by
        linear_combination -(cx u₁ / 4) * h3
      rw [hid]; rw [hu2_xy.1, hu2_xy.2] at hdot; exact hdot
    have ⟨hc1, hs0⟩ := arc60_cascade_eq_one hcs hc hs hnext
    exact ⟨by linear_combination 1 / 2 * hc1 - Real.sqrt 3 / 2 * hs0 - (cx u₁ / 4) * h3,
           by linear_combination Real.sqrt 3 / 2 * hc1 + 1 / 2 * hs0 - (cy u₁ / 4) * h3⟩
  -- Identify `u₁..u₅` with `p + rot60Vec^[j] e₁`
  have hrot := rot60Vec_frame_coords e₁
  have hrec : ∀ q : Plane, q = p + cx q • e₁ + cy q • e₂ := fun q => by
    have h := frame_expand_k3 he₁ (q - p)
    change q - p = cx q • e₁ + cy q • e₂ at h
    rw [add_assoc, ← h]; abel
  have hu1_eq : u₁ = p + (rot60Vec^[1]) e₁ := by
    rw [hrec u₁, hu1_xy.1, hu1_xy.2, Function.iterate_one, hrot.1, add_assoc]
  have hu2_eq : u₂ = p + (rot60Vec^[2]) e₁ := by
    rw [hrec u₂, hu2_xy.1, hu2_xy.2, hrot.2.1, add_assoc]
  have hu3_eq : u₃ = p + (rot60Vec^[3]) e₁ := by
    rw [hrec u₃, hu3_xy.1, hu3_xy.2, hrot.2.2.1, add_assoc]
  have hu4_eq : u₄ = p + (rot60Vec^[4]) e₁ := by
    have h4 : -(Real.sqrt 3 / 2) = -Real.sqrt 3 / 2 := (neg_div _ _).symm
    rw [hrec u₄, hu4_xy.1, hu4_xy.2, h4, hrot.2.2.2.1, add_assoc]
  have hu5_eq : u₅ = p + (rot60Vec^[5]) e₁ := by
    have h5 : -(Real.sqrt 3 / 2) = -Real.sqrt 3 / 2 := (neg_div _ _).symm
    rw [hrec u₅, hu5_xy.1, hu5_xy.2, h5, hrot.2.2.2.2, add_assoc]
  have hu0_eq : q₀ = p + (rot60Vec^[0]) e₁ := by simp [e₁]
  set orb : Finset Plane := (Finset.univ : Finset (Fin 6)).image (fun j => p + (rot60Vec^[j.1]) e₁)
  have horb_sub : orb ⊆ unitNeighbors A p := by
    intro q hq
    rcases Finset.mem_image.1 hq with ⟨j, _, rfl⟩
    fin_cases j
    · rw [← hu0_eq]; exact hq₀
    · rw [← hu1_eq]; exact Finset.mem_of_mem_erase hu1S
    · rw [← hu2_eq]; exact Finset.mem_of_mem_erase hu2S
    · rw [← hu3_eq]; exact Finset.mem_of_mem_erase hu3S
    · rw [← hu4_eq]; exact Finset.mem_of_mem_erase hu4S
    · rw [← hu5_eq]; exact Finset.mem_of_mem_erase hu5S
  have hsub_orb : unitNeighbors A p ⊆ orb := by
    intro q hq
    by_cases hqq0 : q = q₀
    · rw [hqq0, hu0_eq]
      exact Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
    · have hqS : q ∈ S' := Finset.mem_erase.2 ⟨hqq0, hq⟩
      generalize hk : buck q = kb
      fin_cases kb
      · have hq1 : q = u₁ := hbuck_inj hqS hu1S (hk.trans hb_u1.symm)
        rw [hq1, hu1_eq]; exact Finset.mem_image.2 ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩
      · have hq2 : q = u₂ := hbuck_inj hqS hu2S (hk.trans hb_u2.symm)
        rw [hq2, hu2_eq]; exact Finset.mem_image.2 ⟨⟨2, by omega⟩, Finset.mem_univ _, rfl⟩
      · have hq3 : q = u₃ := hbuck_inj hqS hu3S (hk.trans hb_u3.symm)
        rw [hq3, hu3_eq]; exact Finset.mem_image.2 ⟨⟨3, by omega⟩, Finset.mem_univ _, rfl⟩
      · have hq4 : q = u₄ := hbuck_inj hqS hu4S (hk.trans hb_u4.symm)
        rw [hq4, hu4_eq]; exact Finset.mem_image.2 ⟨⟨4, by omega⟩, Finset.mem_univ _, rfl⟩
      · have hq5 : q = u₅ := hbuck_inj hqS hu5S (hk.trans hb_u5.symm)
        rw [hq5, hu5_eq]; exact Finset.mem_image.2 ⟨⟨5, by omega⟩, Finset.mem_univ _, rfl⟩
  have hconsec : ∀ j : Fin 6,
      dist (p + (rot60Vec^[j.1]) e₁) (p + (rot60Vec^[j.1 + 1]) e₁) = 1 := fun j => by
    have hnorm_j : ‖(rot60Vec^[j.1]) e₁‖ = 1 := by
      induction j.1 with
      | zero => simpa using he₁
      | succ k ih => rw [Function.iterate_succ_apply', rot60Vec_norm]; exact ih
    rw [dist_add_left, Function.iterate_succ_apply', dist_comm]
    exact dist_rot60Vec_self hnorm_j
  exact ⟨hdeg_eq, Finset.Subset.antisymm hsub_orb horb_sub, hconsec⟩

/-- **Degree-6 Closed Neighborhood Is an Exact $A_2$-Lattice Patch:**
For any unit-separated `A` and any vertex `p ∈ A` with `6 ≤ (unitNeighbors A p).card`,
`insert p (unitNeighbors A p)` embeds isometrically into `a2Lattice`. -/
theorem isTriangularLatticeSubset_insert_degSix {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {p : Plane}
    (hdeg6 : 6 ≤ (unitNeighbors A p).card) :
    IsTriangularLatticeSubset (insert p (unitNeighbors A p)) := by
  have hne : (unitNeighbors A p).Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨q₀, hq₀⟩ := hne
  have hq₀' : q₀ ∈ A ∧ q₀ ≠ p ∧ dist p q₀ = 1 := by
    simpa [unitNeighbors, Finset.mem_filter] using hq₀
  obtain ⟨_, horb, _⟩ := unitNeighbors_degSix_eq_rot60_orbit hsep hdeg6 hq₀
  set e₁ : Plane := q₀ - p
  set e₂ : Plane := perp2K3 e₁
  have he₁ : ‖e₁‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hq₀'.2.2
  have he₂ : ‖e₂‖ = 1 := by rw [norm_perp2K3]; exact he₁
  have horth : inner ℝ e₁ e₂ = 0 := inner_perp2K3_self e₁
  let Φ : Plane ≃ᵢ Plane := orthoFrameIsometry p e₁ e₂ he₁ he₂ horth
  refine ⟨Φ.symm, ?_⟩
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  have hmem : x ∈ insert p (unitNeighbors A p) := hx
  have hmap : ∀ (a b : ℤ), Φ (a2Vec (a, b)) = p + ((a : ℝ) + (b : ℝ) / 2) • e₁ +
      ((b : ℝ) * (Real.sqrt 3 / 2)) • e₂ := fun a b => by
    simp only [Φ, orthoFrameIsometry_apply, a2Vec, Matrix.cons_val_zero, Matrix.cons_val_one, add_assoc]
  have hrot := rot60Vec_frame_coords e₁
  rcases Finset.mem_insert.1 hmem with rfl | hxN
  · refine ⟨(0, 0), ?_⟩
    apply Φ.injective
    rw [Φ.apply_symm_apply, hmap 0 0]; simp
  · rw [horb] at hxN
    rcases Finset.mem_image.1 hxN with ⟨j, _, rfl⟩
    fin_cases j
    · refine ⟨(1, 0), ?_⟩; apply Φ.injective; rw [Φ.apply_symm_apply, hmap 1 0]; simp [e₁]
    · refine ⟨(0, 1), ?_⟩; apply Φ.injective
      rw [Φ.apply_symm_apply, hmap 0 1, Function.iterate_one, hrot.1]
      simp [e₁, e₂, add_assoc]
    · refine ⟨(-1, 1), ?_⟩; apply Φ.injective
      rw [Φ.apply_symm_apply, hmap (-1) 1, hrot.2.1]; simp only [Int.cast_neg, Int.cast_one]
      have : (-1 : ℝ) + 1 / 2 = -1 / 2 := by ring
      rw [this, one_mul, add_assoc]
    · refine ⟨(-1, 0), ?_⟩; apply Φ.injective
      rw [Φ.apply_symm_apply, hmap (-1) 0, hrot.2.2.1]; simp [e₁, e₂]
    · refine ⟨(0, -1), ?_⟩; apply Φ.injective
      rw [Φ.apply_symm_apply, hmap 0 (-1), hrot.2.2.2.1]; simp only [Int.cast_zero, Int.cast_neg, Int.cast_one]
      have h1 : (0 : ℝ) + -1 / 2 = -1 / 2 := by ring
      have h2 : (-1 : ℝ) * (Real.sqrt 3 / 2) = -Real.sqrt 3 / 2 := by ring
      rw [h1, h2, add_assoc]
    · refine ⟨(1, -1), ?_⟩; apply Φ.injective
      rw [Φ.apply_symm_apply, hmap 1 (-1), hrot.2.2.2.2]; simp only [Int.cast_one, Int.cast_neg]
      have h1 : (1 : ℝ) + -1 / 2 = 1 / 2 := by ring
      have h2 : (-1 : ℝ) * (Real.sqrt 3 / 2) = -Real.sqrt 3 / 2 := by ring
      rw [h1, h2, add_assoc]

/-! ### 2. Edge-Sharing $K_3$ Rigid Domains & Mandatory Non-Coverage by Any Single $K_3$ Domain -/

/-- All unordered unit equilateral triangles `T ⊆ A` (`|T| = 3`, all pairwise distances `= 1`). -/
noncomputable def unitTriangles (A : Finset Plane) : Finset (Finset Plane) :=
  (A.powersetCard 3).filter (fun T => ∀ x ∈ T, ∀ y ∈ T, x ≠ y → dist x y = 1)

/-- Edge-sharing adjacency between two unit equilateral triangles in `A`. -/
def K3Adj (A : Finset Plane) (T₁ T₂ : Finset Plane) : Prop :=
  T₁ ∈ unitTriangles A ∧ T₂ ∈ unitTriangles A ∧ 2 ≤ (T₁ ∩ T₂).card

/-- Connected component of unit equilateral triangles reachable from `T₀` via edge-sharing. -/
noncomputable def k3Component (A : Finset Plane) (T₀ : Finset Plane) : Finset (Finset Plane) :=
  (unitTriangles A).filter (Relation.ReflTransGen (K3Adj A) T₀)

/-- Vertex set of the edge-sharing $K_3$ domain containing `T₀`. -/
noncomputable def k3Domain (A : Finset Plane) (T₀ : Finset Plane) : Finset Plane :=
  (k3Component A T₀).biUnion id

private lemma mem_unitTriangles_iff {A T : Finset Plane} :
    T ∈ unitTriangles A ↔
      T ⊆ A ∧ T.card = 3 ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → dist x y = 1 := by
  simp [unitTriangles, Finset.mem_powersetCard, and_assoc]

private lemma triangle_apex_coords {p q r : Plane}
    (hpq : dist p q = 1) (hpr : dist p r = 1) (hqr : dist q r = 1) :
    let e₁ := q - p
    let e₂ := perp2K3 e₁
    inner ℝ (r - p) e₁ = 1 / 2 ∧ inner ℝ (r - p) e₂ ^ 2 = 3 / 4 := by
  set e₁ : Plane := q - p
  set e₂ : Plane := perp2K3 e₁
  have he₁ : ‖e₁‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hpq
  have hnr : ‖r - p‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hpr
  have hdiff : r - q = (r - p) - e₁ := by dsimp [e₁]; abel
  have hsq : ‖(r - p) - e₁‖ ^ 2 = 1 := by
    rw [← hdiff, ← dist_eq_norm, dist_comm, hqr, one_pow]
  rw [norm_sub_sq_real, hnr, he₁] at hsq
  have hdot : inner ℝ (r - p) e₁ = 1 / 2 := by linarith
  have hfn := frame_norm_sq_k3 he₁ (r - p)
  rw [hnr, one_pow, hdot] at hfn
  exact ⟨hdot, by linarith⟩

/-- **Shared-Edge Reflection Law (`eq_add_sub_of_shared_unitEdge_triangles`):**
Any two distinct unit equilateral triangles `{p, q, r₁} ≠ {p, q, r₂}` sharing unit edge `{p, q}`
satisfy `r₁ + r₂ = p + q` and `dist r₁ r₂ = √3`. -/
theorem eq_add_sub_of_shared_unitEdge_triangles {A T₁ T₂ : Finset Plane}
    (hT1 : T₁ ∈ unitTriangles A) (hT2 : T₂ ∈ unitTriangles A) (hne : T₁ ≠ T₂)
    {p q r₁ r₂ : Plane} (h1 : T₁ = {p, q, r₁}) (h2 : T₂ = {p, q, r₂}) :
    r₁ + r₂ = p + q ∧ dist r₁ r₂ = Real.sqrt 3 := by
  have ⟨_, hc1, hd1⟩ := mem_unitTriangles_iff.1 hT1
  have ⟨_, hc2, hd2⟩ := mem_unitTriangles_iff.1 hT2
  have hpq : p ≠ q := by
    intro h; subst h; rw [h1] at hc1
    have hle : ({p, p, r₁} : Finset Plane).card ≤ 2 := by
      have : ({p, p, r₁} : Finset Plane) = {p, r₁} := by ext x; simp
      rw [this]; exact Finset.card_le_two
    omega
  have hpr1 : p ≠ r₁ := by
    intro h; subst h; rw [h1] at hc1
    have : ({p, q, p} : Finset Plane) = {p, q} := by ext x; simp [or_comm]
    rw [this] at hc1; have := Finset.card_le_two (a := p) (b := q); omega
  have hqr1 : q ≠ r₁ := by
    intro h; subst h; rw [h1] at hc1
    have : ({p, q, q} : Finset Plane) = {p, q} := by ext x; simp
    rw [this] at hc1; have := Finset.card_le_two (a := p) (b := q); omega
  have hpr2 : p ≠ r₂ := by
    intro h; subst h; rw [h2] at hc2
    have : ({p, q, p} : Finset Plane) = {p, q} := by ext x; simp [or_comm]
    rw [this] at hc2; have := Finset.card_le_two (a := p) (b := q); omega
  have hqr2 : q ≠ r₂ := by
    intro h; subst h; rw [h2] at hc2
    have : ({p, q, q} : Finset Plane) = {p, q} := by ext x; simp
    rw [this] at hc2; have := Finset.card_le_two (a := p) (b := q); omega
  have hr12 : r₁ ≠ r₂ := fun h => hne (by rw [h1, h2, h])
  have d_pq : dist p q = 1 := hd1 p (by rw [h1]; simp) q (by rw [h1]; simp) hpq
  have d_pr1 : dist p r₁ = 1 := hd1 p (by rw [h1]; simp) r₁ (by rw [h1]; simp) hpr1
  have d_qr1 : dist q r₁ = 1 := hd1 q (by rw [h1]; simp) r₁ (by rw [h1]; simp) hqr1
  have d_pr2 : dist p r₂ = 1 := hd2 p (by rw [h2]; simp) r₂ (by rw [h2]; simp) hpr2
  have d_qr2 : dist q r₂ = 1 := hd2 q (by rw [h2]; simp) r₂ (by rw [h2]; simp) hqr2
  set e₁ : Plane := q - p
  set e₂ : Plane := perp2K3 e₁
  have he₁ : ‖e₁‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact d_pq
  have he₂ : ‖e₂‖ = 1 := by rw [norm_perp2K3]; exact he₁
  have ⟨hx1, hy1sq⟩ := triangle_apex_coords d_pq d_pr1 d_qr1
  have ⟨hx2, hy2sq⟩ := triangle_apex_coords d_pq d_pr2 d_qr2
  have hy_opp : inner ℝ (r₁ - p) e₂ = -inner ℝ (r₂ - p) e₂ := by
    have hfac : (inner ℝ (r₁ - p) e₂ - inner ℝ (r₂ - p) e₂) *
        (inner ℝ (r₁ - p) e₂ + inner ℝ (r₂ - p) e₂) = 0 := by nlinarith only [hy1sq, hy2sq]
    rcases mul_eq_zero.1 hfac with hsub | hadd
    · exfalso; apply hr12
      have h1e := frame_expand_k3 he₁ (r₁ - p)
      have h2e := frame_expand_k3 he₁ (r₂ - p)
      have hyeq : inner ℝ (r₁ - p) e₂ = inner ℝ (r₂ - p) e₂ := sub_eq_zero.1 hsub
      have hreq : r₁ - p = r₂ - p := by
        rw [h1e, h2e]; change inner ℝ (r₁ - p) e₁ • e₁ + inner ℝ (r₁ - p) e₂ • e₂ =
          inner ℝ (r₂ - p) e₁ • e₁ + inner ℝ (r₂ - p) e₂ • e₂
        rw [hx1, hx2, hyeq]
      exact sub_left_inj.1 hreq
    · linarith
  have hy_opp' : inner ℝ (r₂ - p) e₂ = -inner ℝ (r₁ - p) e₂ := by linarith
  have hsum : r₁ + r₂ = p + q := by
    have h1e := frame_expand_k3 he₁ (r₁ - p)
    have h2e := frame_expand_k3 he₁ (r₂ - p)
    have hcomb : (r₁ - p) + (r₂ - p) = e₁ := by
      rw [h1e, h2e]
      change (inner ℝ (r₁ - p) e₁ • e₁ + inner ℝ (r₁ - p) e₂ • e₂) +
        (inner ℝ (r₂ - p) e₁ • e₁ + inner ℝ (r₂ - p) e₂ • e₂) = e₁
      rw [hx1, hx2, hy_opp']; module
    dsimp [e₁] at hcomb
    have : r₁ + r₂ - (p + q) = (r₁ - p) + (r₂ - p) - (q - p) := by abel
    rw [sub_eq_zero.symm, this, hcomb, sub_self]
  have hdist : dist r₁ r₂ = Real.sqrt 3 := by
    have h1e := frame_expand_k3 he₁ (r₁ - p)
    have h2e := frame_expand_k3 he₁ (r₂ - p)
    have hsub : r₁ - r₂ = (2 * inner ℝ (r₁ - p) e₂) • e₂ := by
      have : r₁ - r₂ = (r₁ - p) - (r₂ - p) := by abel
      conv_lhs => rw [this, h1e, h2e]
      change (inner ℝ (r₁ - p) e₁ • e₁ + inner ℝ (r₁ - p) e₂ • e₂) -
        (inner ℝ (r₂ - p) e₁ • e₁ + inner ℝ (r₂ - p) e₂ • e₂) = _
      rw [hx1, hx2, hy_opp']; module
    have hsq : dist r₁ r₂ ^ 2 = 3 := by
      rw [dist_eq_norm, hsub, norm_smul, he₂, mul_one, Real.norm_eq_abs, sq_abs]
      nlinarith only [hy1sq]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith only [hsq, h3, dist_nonneg (x := r₁) (y := r₂), Real.sqrt_nonneg 3]
  exact ⟨hsum, hdist⟩

/-- Affine linearity of `(orthoFrameIsometry p₀ u₁ u₂ ...).symm` deduced directly from
`orthoFrameIsometry_apply` and `apply_symm_apply`. -/
private lemma orthoFrameIsometry_symm_add_sub {p₀ u₁ u₂ : Plane}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (horth : inner ℝ u₁ u₂ = 0) (p q r : Plane) :
    let Φ := orthoFrameIsometry p₀ u₁ u₂ hu₁ hu₂ horth
    Φ.symm (p + q - r) = Φ.symm p + Φ.symm q - Φ.symm r := by
  intro Φ
  apply Φ.injective
  rw [Φ.apply_symm_apply]
  have hlin : ∀ a b c : Plane, Φ (a + b - c) = Φ a + Φ b - Φ c := fun a b c => by
    simp only [Φ, orthoFrameIsometry_apply, PiLp.add_apply, PiLp.sub_apply]
    module
  rw [hlin, Φ.apply_symm_apply, Φ.apply_symm_apply, Φ.apply_symm_apply]

/-- `a2Lattice` is closed under affine reflection `a + b - c`. -/
private lemma a2Lattice_add_sub {x y z : Plane}
    (hx : x ∈ a2Lattice) (hy : y ∈ a2Lattice) (hz : z ∈ a2Lattice) :
    x + y - z ∈ a2Lattice := by
  rcases hx with ⟨⟨a1, b1⟩, rfl⟩
  rcases hy with ⟨⟨a2, b2⟩, rfl⟩
  rcases hz with ⟨⟨a3, b3⟩, rfl⟩
  refine ⟨(a1 + a2 - a3, b1 + b2 - b3), ?_⟩
  apply plane_ext_k3 <;>
    simp only [a2Vec, PiLp.add_apply, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Int.cast_add, Int.cast_sub] <;> ring

/-- **Every Edge-Sharing $K_3$ Domain Embeds Isometrically Into $A_2$ (`isTriangularLatticeSubset_of_k3Domain`):**
For any `T₀ ∈ unitTriangles A`, the entire connected component `k3Domain A T₀` embeds isometrically
into `a2Lattice` under a single fixed rigid isometry. -/
theorem isTriangularLatticeSubset_of_k3Domain {A T₀ : Finset Plane}
    (hT0 : T₀ ∈ unitTriangles A) :
    IsTriangularLatticeSubset (k3Domain A T₀) := by
  have ⟨_, hc0, hd0⟩ := mem_unitTriangles_iff.1 hT0
  obtain ⟨p₀, q₀, r₀, hpq, hpr, hqr, hT0_eq⟩ := Finset.card_eq_three.1 hc0
  have d_pq : dist p₀ q₀ = 1 := hd0 p₀ (by rw [hT0_eq]; simp) q₀ (by rw [hT0_eq]; simp) hpq
  have d_pr : dist p₀ r₀ = 1 := hd0 p₀ (by rw [hT0_eq]; simp) r₀ (by rw [hT0_eq]; simp) hpr
  have d_qr : dist q₀ r₀ = 1 := hd0 q₀ (by rw [hT0_eq]; simp) r₀ (by rw [hT0_eq]; simp) hqr
  set u₁ : Plane := q₀ - p₀
  set e₂ : Plane := perp2K3 u₁
  set u₂ : Plane := if 0 ≤ det2 u₁ (r₀ - p₀) then e₂ else -e₂
  have hu₁ : ‖u₁‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact d_pq
  have he₂ : ‖e₂‖ = 1 := by rw [norm_perp2K3]; exact hu₁
  have hu₂ : ‖u₂‖ = 1 := by dsimp [u₂]; split_ifs <;> simp [he₂]
  have horth : inner ℝ u₁ u₂ = 0 := by
    dsimp [u₂]; split_ifs
    · exact inner_perp2K3_self u₁
    · rw [inner_neg_right, inner_perp2K3_self, neg_zero]
  let Φ : Plane ≃ᵢ Plane := orthoFrameIsometry p₀ u₁ u₂ hu₁ hu₂ horth
  have hbase : ∀ x ∈ T₀, Φ.symm x ∈ a2Lattice := by
    intro x hx
    rw [hT0_eq] at hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · refine ⟨(0, 0), ?_⟩; apply Φ.injective
      rw [Φ.apply_symm_apply]; simp [Φ, orthoFrameIsometry_apply, a2Vec]
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · refine ⟨(1, 0), ?_⟩; apply Φ.injective
        rw [Φ.apply_symm_apply]; simp [Φ, orthoFrameIsometry_apply, a2Vec, u₁]
      · have hx' : x = r₀ := Finset.mem_singleton.1 hx
        rw [hx']
        refine ⟨(0, 1), ?_⟩; apply Φ.injective
        rw [Φ.apply_symm_apply]
        have ⟨hx0, hy0sq⟩ := triangle_apex_coords d_pq d_pr d_qr
        have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        have hdet_eq : det2 u₁ (r₀ - p₀) = inner ℝ (r₀ - p₀) e₂ := by
          rw [← inner_perp2K3_left, real_inner_comm]
        have hy_signed : inner ℝ (r₀ - p₀) u₂ = Real.sqrt 3 / 2 := by
          have hs3 : 0 ≤ Real.sqrt 3 / 2 := by positivity
          have hsq : inner ℝ (r₀ - p₀) e₂ ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by nlinarith only [hy0sq, h3]
          dsimp only [u₂]; split_ifs with hdet
          · have hnn : 0 ≤ inner ℝ (r₀ - p₀) e₂ := by rw [hdet_eq] at hdet; exact hdet
            nlinarith only [hsq, hnn, hs3]
          · push Not at hdet
            have hneg : inner ℝ (r₀ - p₀) e₂ < 0 := by rw [hdet_eq] at hdet; exact hdet
            rw [inner_neg_right]
            nlinarith only [hsq, hneg, hs3]
        have hre : r₀ - p₀ = (1 / 2 : ℝ) • u₁ + (Real.sqrt 3 / 2) • u₂ := by
          have hexp := frame_expand_k3 hu₁ (r₀ - p₀)
          dsimp only [u₂] at hy_signed ⊢
          split_ifs at hy_signed ⊢ with hdet
          · rw [hexp, hx0]; change (1 / 2 : ℝ) • u₁ + inner ℝ (r₀ - p₀) e₂ • e₂ = _
            rw [hy_signed]
          · rw [hexp, hx0]; change (1 / 2 : ℝ) • u₁ + inner ℝ (r₀ - p₀) e₂ • e₂ = _
            rw [inner_neg_right] at hy_signed
            have : inner ℝ (r₀ - p₀) e₂ = -(Real.sqrt 3 / 2) := by linarith
            rw [this, smul_neg, neg_smul]
        simp only [Φ, orthoFrameIsometry_apply, a2Vec, Matrix.cons_val_zero, Matrix.cons_val_one,
          Int.cast_zero, Int.cast_one, zero_add, one_mul]
        rw [add_assoc, ← hre]; abel
  -- Induction along `Relation.ReflTransGen (K3Adj A)`
  have hind : ∀ {T : Finset Plane}, Relation.ReflTransGen (K3Adj A) T₀ T →
      ∀ x ∈ T, Φ.symm x ∈ a2Lattice := by
    intro T hpath
    induction hpath with
    | refl => exact hbase
    | @tail T₁ T₂ _ hadj ih =>
      rcases hadj with ⟨hT1, hT2, h2⟩
      by_cases heq : T₁ = T₂
      · subst heq; exact ih
      · have h1lt : 1 < (T₁ ∩ T₂).card := by omega
        obtain ⟨p, hp, q, hq, hpq'⟩ := Finset.one_lt_card.1 h1lt
        have hp1 : p ∈ T₁ := (Finset.mem_inter.1 hp).1
        have hp2 : p ∈ T₂ := (Finset.mem_inter.1 hp).2
        have hq1 : q ∈ T₁ := (Finset.mem_inter.1 hq).1
        have hq2 : q ∈ T₂ := (Finset.mem_inter.1 hq).2
        have hc1 : T₁.card = 3 := (mem_unitTriangles_iff.1 hT1).2.1
        have hc2 : T₂.card = 3 := (mem_unitTriangles_iff.1 hT2).2.1
        have hsub1 : ({p, q} : Finset Plane) ⊆ T₁ := by
          intro z hz; rcases Finset.mem_insert.1 hz with rfl | hz
          · exact hp1
          · rw [Finset.mem_singleton.1 hz]; exact hq1
        have hsub2 : ({p, q} : Finset Plane) ⊆ T₂ := by
          intro z hz; rcases Finset.mem_insert.1 hz with rfl | hz
          · exact hp2
          · rw [Finset.mem_singleton.1 hz]; exact hq2
        have hc_s1 : (T₁ \ {p, q}).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub1, Finset.card_pair hpq', hc1]
        have hc_s2 : (T₂ \ {p, q}).card = 1 := by
          rw [Finset.card_sdiff_of_subset hsub2, Finset.card_pair hpq', hc2]
        obtain ⟨r₁, hr1_eq⟩ := Finset.card_eq_one.1 hc_s1
        obtain ⟨r₂, hr2_eq⟩ := Finset.card_eq_one.1 hc_s2
        have hr1_mem : r₁ ∈ T₁ := (Finset.mem_sdiff.1 (by rw [hr1_eq]; simp)).1
        have hT1_eq : T₁ = {p, q, r₁} := by
          ext z; constructor
          · intro hz
            by_cases hzp : z = p
            · simp [hzp]
            · by_cases hzq : z = q
              · simp [hzq]
              · have : z ∈ T₁ \ {p, q} := Finset.mem_sdiff.2 ⟨hz, by simp [hzp, hzq]⟩
                rw [hr1_eq, Finset.mem_singleton] at this; simp [this]
          · intro hz
            rcases Finset.mem_insert.1 hz with rfl | hz
            · exact hp1
            · rcases Finset.mem_insert.1 hz with rfl | hz
              · exact hq1
              · rw [Finset.mem_singleton.1 hz]; exact hr1_mem
        have hr2_mem : r₂ ∈ T₂ := (Finset.mem_sdiff.1 (by rw [hr2_eq]; simp)).1
        have hT2_eq : T₂ = {p, q, r₂} := by
          ext z; constructor
          · intro hz
            by_cases hzp : z = p
            · simp [hzp]
            · by_cases hzq : z = q
              · simp [hzq]
              · have : z ∈ T₂ \ {p, q} := Finset.mem_sdiff.2 ⟨hz, by simp [hzp, hzq]⟩
                rw [hr2_eq, Finset.mem_singleton] at this; simp [this]
          · intro hz
            rcases Finset.mem_insert.1 hz with rfl | hz
            · exact hp2
            · rcases Finset.mem_insert.1 hz with rfl | hz
              · exact hq2
              · rw [Finset.mem_singleton.1 hz]; exact hr2_mem
        have ⟨hsum, _⟩ := eq_add_sub_of_shared_unitEdge_triangles hT1 hT2 heq hT1_eq hT2_eq
        have hr2_form : r₂ = p + q - r₁ := eq_sub_of_add_eq' hsum
        intro x hx
        rw [hT2_eq] at hx
        rcases Finset.mem_insert.1 hx with hxp | hx
        · rw [hxp]; exact ih p hp1
        · rcases Finset.mem_insert.1 hx with hxq | hx
          · rw [hxq]; exact ih q hq1
          · rw [Finset.mem_singleton.1 hx, hr2_form, orthoFrameIsometry_symm_add_sub]
            exact a2Lattice_add_sub (ih p hp1) (ih q hq1) (ih r₁ hr1_mem)
  refine ⟨Φ.symm, ?_⟩
  intro y hy
  rcases hy with ⟨x, hx, rfl⟩
  rcases Finset.mem_biUnion.1 hx with ⟨T, hTc, hxT⟩
  exact hind (Finset.mem_filter.1 hTc).2 x hxT

private lemma a2Lattice_eq_planarLattice :
    a2Lattice = planarLattice (a2Vec (1, 0)) (a2Vec (0, 1)) := by
  ext x
  simp only [a2Lattice, planarLattice, Set.mem_range]
  constructor <;> rintro ⟨⟨a, b⟩, rfl⟩ <;> refine ⟨(a, b), ?_⟩ <;>
    apply plane_ext_k3 <;>
    simp only [a2Vec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_zero, Int.cast_one] <;> ring

private lemma a2Lattice_isSeparated : IsSeparated' 1 a2Lattice := by
  rw [isSeparated'_one_iff_dist]
  rintro x ⟨⟨a1, b1⟩, rfl⟩ y ⟨⟨a2, b2⟩, rfl⟩ hne
  set dx : ℤ := a1 - a2
  set dy : ℤ := b1 - b2
  have hne_z : dx ≠ 0 ∨ dy ≠ 0 := by
    by_contra h; push Not at h
    apply hne; congr 1; ext <;> dsimp [dx, dy] at h <;> omega
  have h4ge : (4 : ℤ) ≤ (2 * dx + dy) ^ 2 + 3 * dy ^ 2 := by
    by_cases hdy : dy = 0
    · have hdx : dx ≠ 0 := hne_z.resolve_right (not_not.2 hdy)
      have hdx2 : (1 : ℤ) ≤ dx ^ 2 := by rcases lt_or_gt_of_ne hdx with h | h <;> nlinarith
      rw [hdy]; nlinarith
    · have hdy2 : (1 : ℤ) ≤ dy ^ 2 := by rcases lt_or_gt_of_ne hdy with h | h <;> nlinarith
      by_cases hdy1 : dy ^ 2 = 1
      · have hodd : (2 * dx + dy) ≠ 0 := by
          intro h0
          have hdy_eq : dy = -(2 * dx) := by omega
          have hsq : dy ^ 2 = 4 * dx ^ 2 := by rw [hdy_eq]; ring
          omega
        have hodd2 : (1 : ℤ) ≤ (2 * dx + dy) ^ 2 := by rcases lt_or_gt_of_ne hodd with h | h <;> nlinarith
        nlinarith
      · have hdy_ge2 : dy ≤ -2 ∨ 2 ≤ dy := by
          by_contra h; push Not at h
          have hcases : dy = -1 ∨ dy = 0 ∨ dy = 1 := by omega
          rcases hcases with h1 | h1 | h1
          · rw [h1] at hdy1; norm_num at hdy1
          · exact hdy h1
          · rw [h1] at hdy1; norm_num at hdy1
        have hdy4 : (4 : ℤ) ≤ dy ^ 2 := by rcases hdy_ge2 with h | h <;> nlinarith
        nlinarith [sq_nonneg (2 * dx + dy)]
  have hsq : (1 : ℝ) ≤ dist (a2Vec (a1, b1)) (a2Vec (a2, b2)) ^ 2 := by
    rw [dist_sq_plane_k3]
    simp only [a2Vec, Matrix.cons_val_zero, Matrix.cons_val_one]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h4r : (4 : ℝ) ≤ ((2 * (dx : ℝ) + (dy : ℝ)) ^ 2 + 3 * (dy : ℝ) ^ 2) := by exact_mod_cast h4ge
    have hdx_r : (dx : ℝ) = (a1 : ℝ) - (a2 : ℝ) := by simp [dx]
    have hdy_r : (dy : ℝ) = (b1 : ℝ) - (b2 : ℝ) := by simp [dy]
    rw [hdx_r, hdy_r] at h4r
    have hid : (((a1 : ℝ) + (b1 : ℝ) / 2) - ((a2 : ℝ) + (b2 : ℝ) / 2)) ^ 2 +
        ((b1 : ℝ) * (Real.sqrt 3 / 2) - (b2 : ℝ) * (Real.sqrt 3 / 2)) ^ 2 =
        ((2 * ((a1 : ℝ) - (a2 : ℝ)) + ((b1 : ℝ) - (b2 : ℝ))) ^ 2 +
          3 * ((b1 : ℝ) - (b2 : ℝ)) ^ 2) / 4 := by
      linear_combination (((b1 : ℝ) - (b2 : ℝ)) ^ 2 / 4) * h3
    linarith
  nlinarith only [hsq, dist_nonneg (x := a2Vec (a1, b1)) (y := a2Vec (a2, b2))]

/-- **Unconditional Mandatory Non-Coverage by Any Single $K_3$ Domain
(`eventually_card_sdiff_k3Domain_ge_three_div_500_sqrt`):**
For all sufficiently large `n` (ZERO `h n < ⊤` hypothesis), EVERY `n`-minimiser `A` places at least
`(3 / 500) √n` points outside EVERY single edge-sharing $K_3$ domain `k3Domain A T₀` (for every
`T₀ : Finset Plane`, whether or not `T₀ ∈ unitTriangles A`). Note that this excludes single-domain
crystallization (cf. Heitmann–Radin 1980, Schürmann 2002) while remaining compatible with either
a single bulk crystal core plus an `Ω(√n)` off-lattice boundary collar or multiple crystal grains. -/
theorem eventually_card_sdiff_k3Domain_ge_three_div_500_sqrt :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset Plane, IsMinimiser n A →
      ∀ T₀ : Finset Plane,
        (3 / 500 : ℝ) * Real.sqrt (n : ℝ) ≤ ((A \ k3Domain A T₀).card : ℝ) := by
  have hoff := eventually_uniform_offLattice_ge_three_div_500_sqrt
  filter_upwards [hoff, eventually_ge_atTop (1 : ℕ)] with n hn hn1 A hA T₀
  by_cases hT0 : T₀ ∈ unitTriangles A
  · obtain ⟨f, hf⟩ := isTriangularLatticeSubset_of_k3Domain hT0
    have hsep_lat : IsSeparated' 1 (planarLattice (a2Vec (1, 0)) (a2Vec (0, 1))) := by
      rw [← a2Lattice_eq_planarLattice]; exact a2Lattice_isSeparated
    have hbound := hn A hA (a2Vec (1, 0)) (a2Vec (0, 1)) hsep_lat f
    have hsub : (A.image f).filter (fun y => y ∉ planarLattice (a2Vec (1, 0)) (a2Vec (0, 1))) ⊆
        (A \ k3Domain A T₀).image f := by
      intro y hy
      rcases Finset.mem_filter.1 hy with ⟨himg, hnot⟩
      rcases Finset.mem_image.1 himg with ⟨x, hxA, rfl⟩
      refine Finset.mem_image.2 ⟨x, Finset.mem_sdiff.2 ⟨hxA, fun hxD => hnot ?_⟩, rfl⟩
      rw [← a2Lattice_eq_planarLattice]
      exact hf ⟨x, hxD, rfl⟩
    have hcard_le : ((A.image f).filter (fun y => y ∉ planarLattice (a2Vec (1, 0)) (a2Vec (0, 1)))).card ≤
        (A \ k3Domain A T₀).card :=
      (Finset.card_le_card hsub).trans Finset.card_image_le
    have hcard_r : (((A.image f).filter (fun y => y ∉ planarLattice (a2Vec (1, 0)) (a2Vec (0, 1)))).card : ℝ) ≤
        ((A \ k3Domain A T₀).card : ℝ) := by exact_mod_cast hcard_le
    exact hbound.trans hcard_r
  · -- `T₀ ∉ unitTriangles A ⇒ k3Component A T₀ = ∅ ⇒ k3Domain A T₀ = ∅`!
    have hcomp_empty : k3Component A T₀ = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro T hT
      rcases Finset.mem_filter.1 hT with ⟨hTu, hpath⟩
      cases Relation.ReflTransGen.cases_head hpath with
      | inl heq => subst heq; exact hT0 hTu
      | inr hstep =>
        rcases hstep with ⟨_, hadj, _⟩
        exact hT0 hadj.1
    have hdom_empty : k3Domain A T₀ = ∅ := by simp [k3Domain, hcomp_empty]
    rw [hdom_empty, Finset.sdiff_empty, hA.1.1]
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hsq_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have : Real.sqrt (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by linarith)]; nlinarith
      nlinarith only [this, Real.sqrt_nonneg (n : ℝ), hn_ge1]
    linarith

/-- Immediate fracture corollary: for all sufficiently large `n`, NO `n`-minimiser `A` equals
any single edge-sharing $K_3$ domain `k3Domain A T₀`. -/
theorem eventually_k3Domain_ne_self_of_isMinimiser :
    ∀ᶠ n : ℕ in atTop, ∀ A : Finset Plane, IsMinimiser n A →
      ∀ T₀ : Finset Plane, k3Domain A T₀ ≠ A := by
  filter_upwards [eventually_card_sdiff_k3Domain_ge_three_div_500_sqrt,
    eventually_ge_atTop (1 : ℕ)] with n hn hn1 A hA T₀ hEq
  have h := hn A hA T₀
  rw [hEq, Finset.sdiff_self, Finset.card_empty, Nat.cast_zero] at h
  have hpos : (0 : ℝ) < (3 / 500 : ℝ) * Real.sqrt (n : ℝ) := by
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    positivity
  linarith

/-! ### 3. Empty Unit Triangles & Pairwise Disjoint Open Interiors -/

/-- **Empty Unit-Triangle Lemma (`convexHull_unitTriangle_inter_eq`):**
By the Lagrange squared-distance identity, every unit equilateral triangle `T ⊆ A` of a
unit-separated set `A` contains NO other point of `A` in its closed convex hull:
`convexHull ℝ (T : Set Plane) ∩ (A : Set Plane) = (T : Set Plane)`. -/
theorem convexHull_unitTriangle_inter_eq {A T : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) (hT : T ∈ unitTriangles A) :
    convexHull ℝ (T : Set Plane) ∩ (A : Set Plane) = (T : Set Plane) := by
  have ⟨hTsub, hcT, hdT⟩ := mem_unitTriangles_iff.1 hT
  have hsepD := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep
  ext x
  constructor
  · rintro ⟨hxH, hxA⟩
    by_contra hxnot
    obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ := Finset.card_eq_three.1 hcT
    rw [hTeq] at hxH hxnot
    rw [Finset.convexHull_eq] at hxH
    rcases hxH with ⟨w, hw0, hw1, hwx⟩
    rw [Finset.centerMass_eq_of_sum_1 _ id hw1,
      Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hwx
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hw1
    have hwa : 0 ≤ w a := hw0 a (by simp)
    have hwb : 0 ≤ w b := hw0 b (by simp)
    have hwc : 0 ≤ w c := hw0 c (by simp)
    have hxa : x ≠ a := fun h => hxnot (by simp [h])
    have hxb : x ≠ b := fun h => hxnot (by simp [h])
    have hxc : x ≠ c := fun h => hxnot (by simp [h])
    have dxa : (1 : ℝ) ≤ dist x a ^ 2 := by
      have := hsepD hxA (hTsub (by rw [hTeq]; simp)) hxa; nlinarith only [this]
    have dxb : (1 : ℝ) ≤ dist x b ^ 2 := by
      have := hsepD hxA (hTsub (by rw [hTeq]; simp)) hxb; nlinarith only [this]
    have dxc : (1 : ℝ) ≤ dist x c ^ 2 := by
      have := hsepD hxA (hTsub (by rw [hTeq]; simp)) hxc; nlinarith only [this]
    have dab : dist a b ^ 2 = 1 := by
      rw [hdT a (by rw [hTeq]; simp) b (by rw [hTeq]; simp) hab, one_pow]
    have dac : dist a c ^ 2 = 1 := by
      rw [hdT a (by rw [hTeq]; simp) c (by rw [hTeq]; simp) hac, one_pow]
    have dbc : dist b c ^ 2 = 1 := by
      rw [hdT b (by rw [hTeq]; simp) c (by rw [hTeq]; simp) hbc, one_pow]
    -- Lagrange identity: `w_a ‖x-a‖² + w_b ‖x-b‖² + w_c ‖x-c‖² = w_a w_b + w_b w_c + w_c w_a`
    have hlag : w a * dist x a ^ 2 + w b * dist x b ^ 2 + w c * dist x c ^ 2 =
        w a * w b * dist a b ^ 2 + w a * w c * dist a c ^ 2 + w b * w c * dist b c ^ 2 := by
      have hx0 : x 0 = w a * a 0 + w b * b 0 + w c * c 0 := by
        have := congrArg (fun v : Plane => v 0) hwx.symm
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_assoc] using this
      have hx1 : x 1 = w a * a 1 + w b * b 1 + w c * c 1 := by
        have := congrArg (fun v : Plane => v 1) hwx.symm
        simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_assoc] using this
      have hwc_eq : w c = 1 - w a - w b := by linarith
      rw [dist_sq_plane_k3, dist_sq_plane_k3, dist_sq_plane_k3,
        dist_sq_plane_k3, dist_sq_plane_k3, dist_sq_plane_k3, hx0, hx1, hwc_eq]
      ring
    rw [dab, dac, dbc, mul_one, mul_one, mul_one] at hlag
    have hle_third : w a * w b + w a * w c + w b * w c ≤ 1 / 3 := by
      nlinarith only [hw1, sq_nonneg (w a - w b), sq_nonneg (w b - w c), sq_nonneg (w c - w a)]
    have hge_one : 1 ≤ w a * dist x a ^ 2 + w b * dist x b ^ 2 + w c * dist x c ^ 2 := by
      nlinarith only [hwa, hwb, hwc, hw1, dxa, dxb, dxc]
    linarith
  · intro hxT
    exact ⟨subset_convexHull ℝ (T : Set Plane) hxT, hTsub hxT⟩

/-- Oriented triangle half-plane characterization (positive orientation `0 < det2 (b - a) (c - a)`). -/
private lemma mem_convexHull_tri_iff {a b c x : Plane}
    (hD : 0 < det2 (b - a) (c - a)) :
    x ∈ convexHull ℝ ({a, b, c} : Set Plane) ↔
      0 ≤ det2 (b - a) (x - a) ∧ 0 ≤ det2 (c - b) (x - b) ∧ 0 ≤ det2 (a - c) (x - c) := by
  constructor
  · intro hx
    have hfin : ({a, b, c} : Set Plane) = (({a, b, c} : Finset Plane) : Set Plane) := by simp
    rw [hfin, Finset.convexHull_eq] at hx
    rcases hx with ⟨w, hw0, hw1, hwx⟩
    have hab : a ≠ b := fun h => by subst h; simp [det2] at hD
    have hac : a ≠ c := fun h => by subst h; simp [det2] at hD
    have hbc : b ≠ c := fun h => by subst h; simp only [det2, PiLp.sub_apply] at hD; linarith
    rw [Finset.centerMass_eq_of_sum_1 _ id hw1,
      Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hwx
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc] at hw1
    have hwa : 0 ≤ w a := hw0 a (by simp)
    have hwb : 0 ≤ w b := hw0 b (by simp)
    have hwc : 0 ≤ w c := hw0 c (by simp)
    have hx0 : x 0 = w a * a 0 + w b * b 0 + w c * c 0 := by
      have := congrArg (fun v : Plane => v 0) hwx.symm
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_assoc] using this
    have hx1 : x 1 = w a * a 1 + w b * b 1 + w c * c 1 := by
      have := congrArg (fun v : Plane => v 1) hwx.symm
      simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_assoc] using this
    have hs1 : w a + w b + w c - 1 = 0 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · have hid : det2 (b - a) (x - a) = w c * det2 (b - a) (c - a) := by
        simp only [det2, PiLp.sub_apply, hx0, hx1]
        linear_combination ((b 0 - a 0) * a 1 - (b 1 - a 1) * a 0) * hs1
      rw [hid]; exact mul_nonneg hwc hD.le
    · have hid : det2 (c - b) (x - b) = w a * det2 (b - a) (c - a) := by
        simp only [det2, PiLp.sub_apply, hx0, hx1]
        linear_combination ((c 0 - b 0) * b 1 - (c 1 - b 1) * b 0) * hs1
      rw [hid]; exact mul_nonneg hwa hD.le
    · have hid : det2 (a - c) (x - c) = w b * det2 (b - a) (c - a) := by
        simp only [det2, PiLp.sub_apply, hx0, hx1]
        linear_combination ((a 0 - c 0) * c 1 - (a 1 - c 1) * c 0) * hs1
      rw [hid]; exact mul_nonneg hwb hD.le
  · rintro ⟨h1, h2, h3⟩
    set D : ℝ := det2 (b - a) (c - a)
    set u : ℝ := det2 (a - c) (x - c) / D
    set v : ℝ := det2 (b - a) (x - a) / D
    set w : ℝ := det2 (c - b) (x - b) / D
    have hu_nn : 0 ≤ u := div_nonneg h3 hD.le
    have hv_nn : 0 ≤ v := div_nonneg h1 hD.le
    have hw_nn : 0 ≤ w := div_nonneg h2 hD.le
    have hsum1 : w + u + v = 1 := by
      dsimp only [u, v, w]
      have hnum : det2 (c - b) (x - b) + det2 (a - c) (x - c) + det2 (b - a) (x - a) = D := by
        dsimp only [D]; simp only [det2, PiLp.sub_apply]; ring
      rw [← add_div, ← add_div, hnum, div_self hD.ne']
    have hx_eq : x = w • a + u • b + v • c := by
      apply plane_ext_k3
      · have h0 : D * (x 0 - (w * a 0 + u * b 0 + v * c 0)) = 0 := by
          dsimp only [u, v, w]
          rw [mul_sub, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
            mul_div_cancel₀ _ hD.ne', mul_div_cancel₀ _ hD.ne', mul_div_cancel₀ _ hD.ne']
          dsimp only [D]; simp only [det2, PiLp.sub_apply]; ring
        have hd := (mul_eq_zero.1 h0).resolve_left hD.ne'
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
      · have h1' : D * (x 1 - (w * a 1 + u * b 1 + v * c 1)) = 0 := by
          dsimp only [u, v, w]
          rw [mul_sub, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
            mul_div_cancel₀ _ hD.ne', mul_div_cancel₀ _ hD.ne', mul_div_cancel₀ _ hD.ne']
          dsimp only [D]; simp only [det2, PiLp.sub_apply]; ring
        have hd := (mul_eq_zero.1 h1').resolve_left hD.ne'
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
    have ha : a ∈ convexHull ℝ ({a, b, c} : Set Plane) := subset_convexHull ℝ _ (by simp)
    have hb : b ∈ convexHull ℝ ({a, b, c} : Set Plane) := subset_convexHull ℝ _ (by simp)
    have hc : c ∈ convexHull ℝ ({a, b, c} : Set Plane) := subset_convexHull ℝ _ (by simp)
    rw [hx_eq]
    by_cases huv : u + v = 0
    · have hu0 : u = 0 := by linarith
      have hv0 : v = 0 := by linarith
      have hw1 : w = 1 := by linarith
      rw [hu0, hv0, hw1]; simpa using ha
    · have huv_pos : 0 < u + v := lt_of_le_of_ne (by linarith) (Ne.symm huv)
      set t : ℝ := u + v
      have hbc : (u / t) • b + (v / t) • c ∈ convexHull ℝ ({a, b, c} : Set Plane) :=
        (convex_convexHull ℝ _) hb hc (div_nonneg hu_nn huv_pos.le) (div_nonneg hv_nn huv_pos.le)
          (by rw [← add_div, div_self huv_pos.ne'])
      have hfull : w • a + t • ((u / t) • b + (v / t) • c) ∈ convexHull ℝ ({a, b, c} : Set Plane) :=
        (convex_convexHull ℝ _) ha hbc hw_nn huv_pos.le (by dsimp [t]; linarith)
      convert hfull using 1
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ huv_pos.ne',
        mul_div_cancel₀ _ huv_pos.ne']; abel

/-- Every point in `interior (convexHull ℝ {a, b, c})` satisfies all three edge `det2`s strictly. -/
private lemma mem_interior_tri_det_pos {a b c z : Plane}
    (hD : 0 < det2 (b - a) (c - a)) (hz : z ∈ interior (convexHull ℝ ({a, b, c} : Set Plane))) :
    0 < det2 (b - a) (z - a) ∧ 0 < det2 (c - b) (z - b) ∧ 0 < det2 (a - c) (z - c) := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  have hstep : ∀ u v : Plane, u ≠ v →
      (∀ y ∈ Metric.ball z r, 0 ≤ det2 (v - u) (y - u)) → 0 < det2 (v - u) (z - u) := by
    intro u v huv hall
    set d : Plane := v - u
    have hd_ne : d ≠ 0 := sub_ne_zero.2 huv.symm
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd_ne
    set y : Plane := z - (r / (2 * ‖d‖)) • perp2K3 d
    have hy_ball : y ∈ Metric.ball z r := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : y - z = (-(r / (2 * ‖d‖))) • perp2K3 d := by dsimp [y]; module
      rw [hsub, norm_smul, norm_perp2K3, Real.norm_eq_abs, abs_neg,
        abs_of_pos (div_pos hr (by positivity))]
      have : r / (2 * ‖d‖) * ‖d‖ = r / 2 := by field_simp [hd_pos.ne']
      linarith
    have hnn := hall y hy_ball
    have hdet_y : det2 d (y - u) = det2 d (z - u) - (r / (2 * ‖d‖)) * ‖d‖ ^ 2 := by
      have hyu : y - u = (z - u) - (r / (2 * ‖d‖)) • perp2K3 d := by dsimp [y]; abel
      rw [hyu, norm_sq_plane_k3]
      simp only [det2, perp2K3, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    have hdec : 0 < (r / (2 * ‖d‖)) * ‖d‖ ^ 2 := by positivity
    linarith
  have hab : a ≠ b := fun h => by subst h; simp [det2] at hD
  have hbc : b ≠ c := fun h => by subst h; simp only [det2, PiLp.sub_apply] at hD; linarith
  have hca : c ≠ a := fun h => by subst h; simp [det2] at hD
  refine ⟨hstep a b hab fun y hy => ((mem_convexHull_tri_iff hD).1 (interior_subset (hball hy))).1,
          hstep b c hbc fun y hy => ((mem_convexHull_tri_iff hD).1 (interior_subset (hball hy))).2.1,
          hstep c a hca fun y hy => ((mem_convexHull_tri_iff hD).1 (interior_subset (hball hy))).2.2⟩

/-- Any unit equilateral triangle can be ordered `(a, b, c)` with `det2 (b - a) (c - a) = √3 / 2 > 0`. -/
private lemma exists_oriented_unitTriangle {A T : Finset Plane} (hT : T ∈ unitTriangles A) :
    ∃ a b c : Plane, T = {a, b, c} ∧ det2 (b - a) (c - a) = Real.sqrt 3 / 2 ∧
      0 < det2 (b - a) (c - a) := by
  have ⟨_, hcT, hdT⟩ := mem_unitTriangles_iff.1 hT
  obtain ⟨a, b, c, hab, hac, hbc, hTeq⟩ := Finset.card_eq_three.1 hcT
  have d_ab : dist a b = 1 := hdT a (by rw [hTeq]; simp) b (by rw [hTeq]; simp) hab
  have d_ac : dist a c = 1 := hdT a (by rw [hTeq]; simp) c (by rw [hTeq]; simp) hac
  have d_bc : dist b c = 1 := hdT b (by rw [hTeq]; simp) c (by rw [hTeq]; simp) hbc
  have ⟨_, hysq⟩ := triangle_apex_coords d_ab d_ac d_bc
  have hdet_eq : det2 (b - a) (c - a) = inner ℝ (c - a) (perp2K3 (b - a)) := by
    rw [← inner_perp2K3_left, real_inner_comm]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3 : 0 < Real.sqrt 3 / 2 := by positivity
  by_cases hpos : 0 ≤ det2 (b - a) (c - a)
  · have heq : det2 (b - a) (c - a) = Real.sqrt 3 / 2 := by
      rw [hdet_eq] at hpos ⊢; nlinarith only [hysq, h3, hpos, hs3]
    exact ⟨a, b, c, hTeq, heq, by rw [heq]; exact hs3⟩
  · push Not at hpos
    have hswap : det2 (c - a) (b - a) = -det2 (b - a) (c - a) := by
      simp only [det2, PiLp.sub_apply]; ring
    have heq : det2 (c - a) (b - a) = Real.sqrt 3 / 2 := by
      rw [hswap, hdet_eq]; rw [hdet_eq] at hpos; nlinarith only [hysq, h3, hpos, hs3]
    have hTeq' : T = {a, c, b} := by
      rw [hTeq]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    exact ⟨a, c, b, hTeq', heq, by rw [heq]; exact hs3⟩

/-- Affine exit from `z ∈ interior (conv {a, b, c})` toward `v ∉ conv {a, b, c}` lands on
some closed edge segment of `{a, b, c}` at a strict time `t ∈ (0, 1)`. -/
private lemma exists_exit_on_tri_edge {a b c z v : Plane}
    (hD : 0 < det2 (b - a) (c - a))
    (hz : z ∈ interior (convexHull ℝ ({a, b, c} : Set Plane)))
    (hv : v ∉ convexHull ℝ ({a, b, c} : Set Plane)) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      let p := (1 - t) • z + t • v
      p ∈ segment ℝ a b ∨ p ∈ segment ℝ b c ∨ p ∈ segment ℝ c a := by
  have ⟨hz1, hz2, hz3⟩ := mem_interior_tri_det_pos hD hz
  set g1 : Plane → ℝ := fun x => det2 (b - a) (x - a)
  set g2 : Plane → ℝ := fun x => det2 (c - b) (x - b)
  set g3 : Plane → ℝ := fun x => det2 (a - c) (x - c)
  have haff : ∀ (u w x y : Plane) (t : ℝ),
      det2 (w - u) (((1 - t) • x + t • y) - u) =
        (1 - t) * det2 (w - u) (x - u) + t * det2 (w - u) (y - u) := fun u w x y t => by
    simp only [det2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hv_neg : g1 v < 0 ∨ g2 v < 0 ∨ g3 v < 0 := by
    by_contra h; push Not at h
    exact hv ((mem_convexHull_tri_iff hD).2 h)
  -- Define exit times `t_i = if g_i v < 0 then g_i z / (g_i z - g_i v) else 2`
  let t1 : ℝ := if g1 v < 0 then g1 z / (g1 z - g1 v) else 2
  let t2 : ℝ := if g2 v < 0 then g2 z / (g2 z - g2 v) else 2
  let t3 : ℝ := if g3 v < 0 then g3 z / (g3 z - g3 v) else 2
  set t : ℝ := min t1 (min t2 t3) with ht_def
  have ht_pos : 0 < t := by
    refine lt_min ?_ (lt_min ?_ ?_)
    · dsimp [t1]; split_ifs with h
      · exact div_pos hz1 (by linarith)
      · norm_num
    · dsimp [t2]; split_ifs with h
      · exact div_pos hz2 (by linarith)
      · norm_num
    · dsimp [t3]; split_ifs with h
      · exact div_pos hz3 (by linarith)
      · norm_num
  have ht_lt1 : t < 1 := by
    rcases hv_neg with h | h | h
    · have h1 : t1 < 1 := by
        dsimp [t1]; simp only [h, ↓reduceIte]; rw [div_lt_one (by linarith)]; linarith
      exact (min_le_left _ _).trans_lt h1
    · have h2 : t2 < 1 := by
        dsimp [t2]; simp only [h, ↓reduceIte]; rw [div_lt_one (by linarith)]; linarith
      exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt h2
    · have h3 : t3 < 1 := by
        dsimp [t3]; simp only [h, ↓reduceIte]; rw [div_lt_one (by linarith)]; linarith
      exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt h3
  set p : Plane := (1 - t) • z + t • v
  have hge0 : ∀ (gi : Plane → ℝ) (ti : ℝ),
      (∀ s : ℝ, gi ((1 - s) • z + s • v) = (1 - s) * gi z + s * gi v) →
      0 < gi z → ti = (if gi v < 0 then gi z / (gi z - gi v) else 2) → t ≤ ti → 0 ≤ gi p := by
    intro gi ti hgi hgz hti hle
    rw [hgi]
    by_cases hneg : gi v < 0
    · simp only [hneg, ↓reduceIte] at hti
      have hden : 0 < gi z - gi v := by linarith
      have h1 : t * (gi z - gi v) ≤ gi z := by
        rw [hti] at hle; exact (le_div_iff₀ hden).1 hle
      linarith
    · push Not at hneg
      nlinarith only [hgz, hneg, ht_pos, ht_lt1]
  have hp1 : 0 ≤ g1 p := hge0 g1 t1 (fun s => haff a b z v s) hz1 rfl (min_le_left _ _)
  have hp2 : 0 ≤ g2 p := hge0 g2 t2 (fun s => haff b c z v s) hz2 rfl
    ((min_le_right _ _).trans (min_le_left _ _))
  have hp3 : 0 ≤ g3 p := hge0 g3 t3 (fun s => haff c a z v s) hz3 rfl
    ((min_le_right _ _).trans (min_le_right _ _))
  -- Cramer reconstruction on `p` with one vanishing coordinate yields a closed edge segment!
  have hzero_edge : ∀ {u w r : Plane}, det2 (w - u) (r - u) = det2 (b - a) (c - a) →
      det2 (w - u) (p - u) = 0 → 0 ≤ det2 (r - w) (p - w) → 0 ≤ det2 (u - r) (p - r) →
      p ∈ segment ℝ u w := by
    intro u w r hDr h0 hr1 hr2
    set D : ℝ := det2 (b - a) (c - a)
    set α : ℝ := det2 (r - w) (p - w) / D
    set β : ℝ := det2 (u - r) (p - r) / D
    have hα : 0 ≤ α := div_nonneg hr1 hD.le
    have hβ : 0 ≤ β := div_nonneg hr2 hD.le
    have hsum : α + β = 1 := by
      dsimp only [α, β]
      have hnum : det2 (r - w) (p - w) + det2 (u - r) (p - r) + det2 (w - u) (p - u) =
          det2 (w - u) (r - u) := by simp only [det2, PiLp.sub_apply]; ring
      rw [h0, add_zero, hDr] at hnum
      rw [← add_div, hnum, div_self hD.ne']
    refine ⟨α, β, hα, hβ, hsum, ?_⟩
    apply plane_ext_k3
    · have h0' : D * (α * u 0 + β * w 0 - p 0) = 0 := by
        dsimp only [α, β]
        rw [mul_sub, mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hD.ne',
          mul_div_cancel₀ _ hD.ne']
        have hEq : det2 (r - w) (p - w) * u 0 + det2 (u - r) (p - r) * w 0 +
            det2 (w - u) (p - u) * r 0 = det2 (w - u) (r - u) * p 0 := by
          simp only [det2, PiLp.sub_apply]; ring
        rw [h0, zero_mul, add_zero, hDr] at hEq; linarith
      have hd := (mul_eq_zero.1 h0').resolve_left hD.ne'
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
    · have h1' : D * (α * u 1 + β * w 1 - p 1) = 0 := by
        dsimp only [α, β]
        rw [mul_sub, mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hD.ne',
          mul_div_cancel₀ _ hD.ne']
        have hEq : det2 (r - w) (p - w) * u 1 + det2 (u - r) (p - r) * w 1 +
            det2 (w - u) (p - u) * r 1 = det2 (w - u) (r - u) * p 1 := by
          simp only [det2, PiLp.sub_apply]; ring
        rw [h0, zero_mul, add_zero, hDr] at hEq; linarith
      have hd := (mul_eq_zero.1 h1').resolve_left hD.ne'
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith
  refine ⟨t, ⟨ht_pos, ht_lt1⟩, ?_⟩
  rcases min_cases t1 (min t2 t3) with ⟨ht_eq, _⟩ | ⟨ht_eq, _⟩
  · rw [← ht_def] at ht_eq
    left
    have hg1 : g1 v < 0 := by
      by_contra h; dsimp only [t1] at ht_eq; simp only [h, ↓reduceIte] at ht_eq; linarith
    have hp1_0 : g1 p = 0 := by
      rw [show g1 p = (1 - t) * g1 z + t * g1 v from haff a b z v t, ht_eq]
      dsimp only [t1]; simp only [hg1, ↓reduceIte]
      have hden : g1 z - g1 v ≠ 0 := by linarith
      field_simp [hden]; ring
    exact hzero_edge rfl hp1_0 hp2 hp3
  · rw [← ht_def] at ht_eq
    rcases min_cases t2 t3 with ⟨ht_eq2, _⟩ | ⟨ht_eq2, _⟩
    · right; left
      have ht_eq' : t = t2 := ht_eq.trans ht_eq2
      have hg2 : g2 v < 0 := by
        by_contra h; dsimp only [t2] at ht_eq'; simp only [h, ↓reduceIte] at ht_eq'; linarith
      have hp2_0 : g2 p = 0 := by
        rw [show g2 p = (1 - t) * g2 z + t * g2 v from haff b c z v t, ht_eq']
        dsimp only [t2]; simp only [hg2, ↓reduceIte]
        have hden : g2 z - g2 v ≠ 0 := by linarith
        field_simp [hden]; ring
      exact hzero_edge (by simp only [det2, PiLp.sub_apply]; ring) hp2_0 hp3 hp1
    · right; right
      have ht_eq' : t = t3 := ht_eq.trans ht_eq2
      have hg3 : g3 v < 0 := by
        by_contra h; dsimp only [t3] at ht_eq'; simp only [h, ↓reduceIte] at ht_eq'; linarith
      have hp3_0 : g3 p = 0 := by
        rw [show g3 p = (1 - t) * g3 z + t * g3 v from haff c a z v t, ht_eq']
        dsimp only [t3]; simp only [hg3, ↓reduceIte]
        have hden : g3 z - g3 v ≠ 0 := by linarith
        field_simp [hden]; ring
      exact hzero_edge (by simp only [det2, PiLp.sub_apply]; ring) hp3_0 hp1 hp2

/-- No point of a unit-separated set `A` lies in the open segment of any unit strut `(u, v)`. -/
private lemma not_mem_openSegment_of_unitEdge {A : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane)) {u v x : Plane}
    (hu : u ∈ A) (_hv : v ∈ A) (huv : dist u v = 1) (hx : x ∈ A) :
    x ∉ openSegment ℝ u v := by
  rintro ⟨a, b, ha, hb, hab, hxeq⟩
  have hsepD := (isSeparated'_one_iff_dist (A : Set Plane)).1 hsep
  have hxu : x ≠ u := by
    intro h; subst h
    have hdiff : b • (v - x) = 0 := by
      have h1 : a • x + b • v - (a + b) • x = b • (v - x) := by module
      rw [hab, one_smul] at h1
      rw [← h1, hxeq, sub_self]
    have hxv : x = v := (sub_eq_zero.1 ((smul_eq_zero.1 hdiff).resolve_left hb.ne')).symm
    rw [hxv, dist_self] at huv; norm_num at huv
  have hdist_xu : dist u x = b := by
    have hsub : u - x = (-b) • (v - u) := by
      rw [← hxeq]
      have h1 : (a + b) • u - (a • u + b • v) = (-b) • (v - u) := by module
      rwa [hab, one_smul] at h1
    rw [dist_eq_norm, hsub,
      norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hb, ← dist_eq_norm, dist_comm, huv, mul_one]
  have hge1 : (1 : ℝ) ≤ dist u x := hsepD hu hx hxu.symm
  linarith

/-- **Pairwise Disjoint Open Interiors of Distinct Unit Equilateral Triangles:**
For any unit-separated `A` and any two distinct `T₁ ≠ T₂ ∈ unitTriangles A`,
`Disjoint (interior (convexHull ℝ T₁)) (interior (convexHull ℝ T₂))`. -/
theorem disjoint_interior_convexHull_of_ne_unitTriangles {A T₁ T₂ : Finset Plane}
    (hsep : IsSeparated' 1 (A : Set Plane))
    (hT1 : T₁ ∈ unitTriangles A) (hT2 : T₂ ∈ unitTriangles A) (hne : T₁ ≠ T₂) :
    Disjoint (interior (convexHull ℝ (T₁ : Set Plane)))
             (interior (convexHull ℝ (T₂ : Set Plane))) := by
  rw [Set.disjoint_left]
  intro z hz1 hz2
  obtain ⟨a1, b1, c1, h1eq, _, hD1⟩ := exists_oriented_unitTriangle hT1
  obtain ⟨a2, b2, c2, h2eq, _, hD2⟩ := exists_oriented_unitTriangle hT2
  have hT1s : (T₁ : Set Plane) = {a1, b1, c1} := by rw [h1eq]; simp
  have hT2s : (T₂ : Set Plane) = {a2, b2, c2} := by rw [h2eq]; simp
  rw [hT1s] at hz1
  rw [hT2s] at hz2
  by_cases h2inter : 2 ≤ (T₁ ∩ T₂).card
  · -- Shared unit edge: `T₁` and `T₂` lie strictly on opposite sides of their shared edge!
    have h1lt : 1 < (T₁ ∩ T₂).card := by omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 h1lt
    have hp1 : p ∈ T₁ := (Finset.mem_inter.1 hp).1
    have hp2 : p ∈ T₂ := (Finset.mem_inter.1 hp).2
    have hq1 : q ∈ T₁ := (Finset.mem_inter.1 hq).1
    have hq2 : q ∈ T₂ := (Finset.mem_inter.1 hq).2
    have hsub1 : ({p, q} : Finset Plane) ⊆ T₁ := by
      intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hp1
      · rw [Finset.mem_singleton.1 hx]; exact hq1
    have hsub2 : ({p, q} : Finset Plane) ⊆ T₂ := by
      intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hp2
      · rw [Finset.mem_singleton.1 hx]; exact hq2
    obtain ⟨r₁, hr1_eq⟩ := Finset.card_eq_one.1 (by
      rw [Finset.card_sdiff_of_subset hsub1, Finset.card_pair hpq, (mem_unitTriangles_iff.1 hT1).2.1])
    obtain ⟨r₂, hr2_eq⟩ := Finset.card_eq_one.1 (by
      rw [Finset.card_sdiff_of_subset hsub2, Finset.card_pair hpq, (mem_unitTriangles_iff.1 hT2).2.1])
    have hr1_mem : r₁ ∈ T₁ := (Finset.mem_sdiff.1 (by rw [hr1_eq]; simp)).1
    have hr2_mem : r₂ ∈ T₂ := (Finset.mem_sdiff.1 (by rw [hr2_eq]; simp)).1
    have hT1_pqr : T₁ = {p, q, r₁} := by
      ext x; constructor
      · intro hx; by_cases hxp : x = p
        · simp [hxp]
        · by_cases hxq : x = q
          · simp [hxq]
          · have : x ∈ T₁ \ {p, q} := Finset.mem_sdiff.2 ⟨hx, by simp [hxp, hxq]⟩
            rw [hr1_eq, Finset.mem_singleton] at this; simp [this]
      · intro hx; rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hp1
        · rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hq1
          · rw [Finset.mem_singleton.1 hx]; exact hr1_mem
    have hT2_pqr : T₂ = {p, q, r₂} := by
      ext x; constructor
      · intro hx; by_cases hxp : x = p
        · simp [hxp]
        · by_cases hxq : x = q
          · simp [hxq]
          · have : x ∈ T₂ \ {p, q} := Finset.mem_sdiff.2 ⟨hx, by simp [hxp, hxq]⟩
            rw [hr2_eq, Finset.mem_singleton] at this; simp [this]
      · intro hx; rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hp2
        · rcases Finset.mem_insert.1 hx with rfl | hx
          · exact hq2
          · rw [Finset.mem_singleton.1 hx]; exact hr2_mem
    have ⟨hsum, _⟩ := eq_add_sub_of_shared_unitEdge_triangles hT1 hT2 hne hT1_pqr hT2_pqr
    have hdet_opp : det2 (q - p) (r₂ - p) = -det2 (q - p) (r₁ - p) := by
      have hr2_sub : r₂ - p = (q - p) - (r₁ - p) := by
        have : r₂ = p + q - r₁ := eq_sub_of_add_eq' hsum
        rw [this]; abel
      rw [hr2_sub]; simp only [det2, PiLp.sub_apply]; ring
    have hdet_ne : det2 (q - p) (r₁ - p) ≠ 0 := by
      have ⟨_, _, hd1⟩ := mem_unitTriangles_iff.1 hT1
      have hpr1 : p ≠ r₁ := fun h => by
        have := Finset.mem_sdiff.1 (by rw [hr1_eq]; simp : r₁ ∈ T₁ \ {p, q})
        exact this.2 (by simp [h])
      have hqr1 : q ≠ r₁ := fun h => by
        have := Finset.mem_sdiff.1 (by rw [hr1_eq]; simp : r₁ ∈ T₁ \ {p, q})
        exact this.2 (by simp [h])
      have ⟨_, hysq⟩ := triangle_apex_coords
        (hd1 p hp1 q hq1 hpq) (hd1 p hp1 r₁ hr1_mem hpr1) (hd1 q hq1 r₁ hr1_mem hqr1)
      have hdet_e : det2 (q - p) (r₁ - p) = inner ℝ (r₁ - p) (perp2K3 (q - p)) := by
        rw [← inner_perp2K3_left, real_inner_comm]
      rw [hdet_e]; intro h0; rw [h0] at hysq; norm_num at hysq
    have hz1_pqr : z ∈ interior (convexHull ℝ ({p, q, r₁} : Set Plane)) := by
      rwa [← hT1s, hT1_pqr, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton] at hz1
    have hz2_pqr : z ∈ interior (convexHull ℝ ({p, q, r₂} : Set Plane)) := by
      rwa [← hT2s, hT2_pqr, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton] at hz2
    rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
    · have hDp2 : 0 < det2 (q - p) (r₂ - p) := by linarith
      have hDp1 : 0 < det2 (r₁ - p) (q - p) := by
        have : det2 (r₁ - p) (q - p) = -det2 (q - p) (r₁ - p) := by simp only [det2, PiLp.sub_apply]; ring
        linarith
      have h1s : ({p, q, r₁} : Set Plane) = {p, r₁, q} := by ext x; simp; tauto
      rw [h1s] at hz1_pqr
      have hz1_neg : 0 < det2 (p - q) (z - q) := (mem_interior_tri_det_pos hDp1 hz1_pqr).2.2
      have hz2_pos : 0 < det2 (q - p) (z - p) := (mem_interior_tri_det_pos hDp2 hz2_pqr).1
      have : det2 (p - q) (z - q) = -det2 (q - p) (z - p) := by simp only [det2, PiLp.sub_apply]; ring
      linarith
    · have hDp2 : 0 < det2 (r₂ - p) (q - p) := by
        have : det2 (r₂ - p) (q - p) = -det2 (q - p) (r₂ - p) := by simp only [det2, PiLp.sub_apply]; ring
        linarith
      have h2s : ({p, q, r₂} : Set Plane) = {p, r₂, q} := by ext x; simp; tauto
      rw [h2s] at hz2_pqr
      have hz1_pos : 0 < det2 (q - p) (z - p) := (mem_interior_tri_det_pos hpos hz1_pqr).1
      have hz2_neg : 0 < det2 (p - q) (z - q) := (mem_interior_tri_det_pos hDp2 hz2_pqr).2.2
      have : det2 (p - q) (z - q) = -det2 (q - p) (z - p) := by simp only [det2, PiLp.sub_apply]; ring
      linarith
  · -- `|T₁ ∩ T₂| ≤ 1`: double affine exit produces two crossing open unit struts!
    have hle1 : (T₁ ∩ T₂).card ≤ 1 := by omega
    have hT2_diff : (T₂ \ T₁).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hsub : T₂ ⊆ T₁ := Finset.sdiff_eq_empty_iff_subset.1 hemp
      have hT2c : T₂.card = 3 := (mem_unitTriangles_iff.1 hT2).2.1
      have hT1c : T₁.card = 3 := (mem_unitTriangles_iff.1 hT1).2.1
      exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    obtain ⟨v, hv_sd⟩ := hT2_diff
    have hv2 : v ∈ T₂ := (Finset.mem_sdiff.1 hv_sd).1
    have hv1_not : v ∉ T₁ := (Finset.mem_sdiff.1 hv_sd).2
    have hvA : v ∈ A := (mem_unitTriangles_iff.1 hT2).1 hv2
    have hv_not_conv1 : v ∉ convexHull ℝ ({a1, b1, c1} : Set Plane) := by
      intro hvH
      have hmem : v ∈ convexHull ℝ (T₁ : Set Plane) ∩ (A : Set Plane) := ⟨by rwa [hT1s], hvA⟩
      rw [convexHull_unitTriangle_inter_eq hsep hT1] at hmem
      exact hv1_not hmem
    obtain ⟨t₁, ht1, hex1⟩ := exists_exit_on_tri_edge hD1 hz1 hv_not_conv1
    set p_star : Plane := (1 - t₁) • z + t₁ • v
    have hp_int2 : p_star ∈ interior (convexHull ℝ ({a2, b2, c2} : Set Plane)) := by
      have hv_conv2 : v ∈ convexHull ℝ ({a2, b2, c2} : Set Plane) := by
        rw [← hT2s]; exact subset_convexHull ℝ _ hv2
      exact (convex_convexHull ℝ _).combo_interior_self_mem_interior hz2 hv_conv2
        (by linarith [ht1.2]) ht1.1.le (by ring)
    -- Extract the hit edge `{eA, eB} ⊆ T₁` with `p_star ∈ segment ℝ eA eB`
    have hedge1 : ∃ eA eB : Plane, eA ∈ T₁ ∧ eB ∈ T₁ ∧ eA ≠ eB ∧ p_star ∈ segment ℝ eA eB := by
      have ha1 : a1 ∈ T₁ := by rw [h1eq]; simp
      have hb1 : b1 ∈ T₁ := by rw [h1eq]; simp
      have hc1 : c1 ∈ T₁ := by rw [h1eq]; simp
      have hab1 : a1 ≠ b1 := fun h => by subst h; simp [det2] at hD1
      have hbc1 : b1 ≠ c1 := fun h => by subst h; simp only [det2, PiLp.sub_apply] at hD1; linarith
      have hca1 : c1 ≠ a1 := fun h => by subst h; simp [det2] at hD1
      rcases hex1 with h | h | h
      · exact ⟨a1, b1, ha1, hb1, hab1, h⟩
      · exact ⟨b1, c1, hb1, hc1, hbc1, h⟩
      · exact ⟨c1, a1, hc1, ha1, hca1, h⟩
    obtain ⟨eA, eB, heA1, heB1, heAB, hp_seg⟩ := hedge1
    -- `p_star ∉ A` because `p_star ∈ interior (conv T₂)` cannot be a vertex of `T₂`
    have hp_notA : p_star ∉ A := by
      intro hpA
      have hpT2 : p_star ∈ T₂ := by
        have hmem : p_star ∈ convexHull ℝ (T₂ : Set Plane) ∩ (A : Set Plane) :=
          ⟨by rw [hT2s]; exact interior_subset hp_int2, hpA⟩
        rwa [convexHull_unitTriangle_inter_eq hsep hT2] at hmem
      have ⟨h1p, h2p, h3p⟩ := mem_interior_tri_det_pos hD2 hp_int2
      rw [h2eq] at hpT2
      rcases Finset.mem_insert.1 hpT2 with h | hpT2
      · rw [h, sub_self] at h1p; simp [det2] at h1p
      · rcases Finset.mem_insert.1 hpT2 with h | hpT2
        · rw [h, sub_self] at h2p; simp [det2] at h2p
        · rw [Finset.mem_singleton.1 hpT2, sub_self] at h3p; simp [det2] at h3p
    have hp_open : p_star ∈ openSegment ℝ eA eB := by
      rcases hp_seg with ⟨α, β, hα, hβ, hsum, hpeq⟩
      have hαp : 0 < α := lt_of_le_of_ne hα fun h => by
        have hβ1 : β = 1 := by linarith
        rw [← h, zero_smul, zero_add, hβ1, one_smul] at hpeq
        exact hp_notA (hpeq ▸ (mem_unitTriangles_iff.1 hT1).1 heB1)
      have hβp : 0 < β := lt_of_le_of_ne hβ fun h => by
        have hα1 : α = 1 := by linarith
        rw [← h, zero_smul, add_zero, hα1, one_smul] at hpeq
        exact hp_notA (hpeq ▸ (mem_unitTriangles_iff.1 hT1).1 heA1)
      exact ⟨α, β, hαp, hβp, hsum, hpeq⟩
    -- Since `|T₁ ∩ T₂| ≤ 1`, at least one of `eA, eB` lies outside `T₂`!
    have hex_w : ∃ w : Plane, (w = eA ∨ w = eB) ∧ w ∉ T₂ := by
      by_contra h; push Not at h
      have heA2 : eA ∈ T₁ ∩ T₂ := Finset.mem_inter.2 ⟨heA1, h eA (Or.inl rfl)⟩
      have heB2 : eB ∈ T₁ ∩ T₂ := Finset.mem_inter.2 ⟨heB1, h eB (Or.inr rfl)⟩
      have h2le : 2 ≤ (T₁ ∩ T₂).card := by
        have hsub : ({eA, eB} : Finset Plane) ⊆ T₁ ∩ T₂ := by
          intro x hx; rcases Finset.mem_insert.1 hx with rfl | hx
          · exact heA2
          · rw [Finset.mem_singleton.1 hx]; exact heB2
        have := Finset.card_le_card hsub
        rw [Finset.card_pair heAB] at this; exact this
      omega
    obtain ⟨w, hw_or, hw_not2⟩ := hex_w
    have hwA : w ∈ A := by
      rcases hw_or with rfl | rfl
      · exact (mem_unitTriangles_iff.1 hT1).1 heA1
      · exact (mem_unitTriangles_iff.1 hT1).1 heB1
    have hw_not_conv2 : w ∉ convexHull ℝ ({a2, b2, c2} : Set Plane) := by
      intro hwH
      have hmem : w ∈ convexHull ℝ (T₂ : Set Plane) ∩ (A : Set Plane) := ⟨by rwa [hT2s], hwA⟩
      rw [convexHull_unitTriangle_inter_eq hsep hT2] at hmem
      exact hw_not2 hmem
    -- Second affine exit from `p_star ∈ interior (conv T₂)` to `w ∉ conv T₂`!
    obtain ⟨t₂, ht2, hex2⟩ := exists_exit_on_tri_edge hD2 hp_int2 hw_not_conv2
    set q_star : Plane := (1 - t₂) • p_star + t₂ • w
    have hq_open1 : q_star ∈ openSegment ℝ eA eB := by
      rcases hp_open with ⟨α, β, hα, hβ, hsum, hpeq⟩
      rcases hw_or with rfl | rfl
      · refine ⟨(1 - t₂) * α + t₂, (1 - t₂) * β, by nlinarith only [ht2.1, ht2.2, hα],
          by nlinarith only [ht2.2, hβ], by linear_combination (1 - t₂) * hsum, ?_⟩
        dsimp [q_star]; rw [← hpeq]; module
      · refine ⟨(1 - t₂) * α, (1 - t₂) * β + t₂, by nlinarith only [ht2.2, hα],
          by nlinarith only [ht2.1, ht2.2, hβ], by linear_combination (1 - t₂) * hsum, ?_⟩
        dsimp [q_star]; rw [← hpeq]; module
    have hedge2 : ∃ fA fB : Plane, fA ∈ T₂ ∧ fB ∈ T₂ ∧ fA ≠ fB ∧ q_star ∈ segment ℝ fA fB := by
      have ha2 : a2 ∈ T₂ := by rw [h2eq]; simp
      have hb2 : b2 ∈ T₂ := by rw [h2eq]; simp
      have hc2 : c2 ∈ T₂ := by rw [h2eq]; simp
      have hab2 : a2 ≠ b2 := fun h => by subst h; simp [det2] at hD2
      have hbc2 : b2 ≠ c2 := fun h => by subst h; simp only [det2, PiLp.sub_apply] at hD2; linarith
      have hca2 : c2 ≠ a2 := fun h => by subst h; simp [det2] at hD2
      rcases hex2 with h | h | h
      · exact ⟨a2, b2, ha2, hb2, hab2, h⟩
      · exact ⟨b2, c2, hb2, hc2, hbc2, h⟩
      · exact ⟨c2, a2, hc2, ha2, hca2, h⟩
    obtain ⟨fA, fB, hfA2, hfB2, hfAB, hq_seg2⟩ := hedge2
    have hq_open2 : q_star ∈ openSegment ℝ fA fB := by
      rcases hq_seg2 with ⟨α, β, hα, hβ, hsum, hqeq⟩
      have hd_e : dist eA eB = 1 := (mem_unitTriangles_iff.1 hT1).2.2 eA heA1 eB heB1 heAB
      have hαp : 0 < α := lt_of_le_of_ne hα fun h => by
        have hβ1 : β = 1 := by linarith
        rw [← h, zero_smul, zero_add, hβ1, one_smul] at hqeq
        exact not_mem_openSegment_of_unitEdge hsep ((mem_unitTriangles_iff.1 hT1).1 heA1)
          ((mem_unitTriangles_iff.1 hT1).1 heB1) hd_e ((mem_unitTriangles_iff.1 hT2).1 hfB2)
          (hqeq ▸ hq_open1)
      have hβp : 0 < β := lt_of_le_of_ne hβ fun h => by
        have hα1 : α = 1 := by linarith
        rw [← h, zero_smul, add_zero, hα1, one_smul] at hqeq
        exact not_mem_openSegment_of_unitEdge hsep ((mem_unitTriangles_iff.1 hT1).1 heA1)
          ((mem_unitTriangles_iff.1 hT1).1 heB1) hd_e ((mem_unitTriangles_iff.1 hT2).1 hfA2)
          (hqeq ▸ hq_open1)
      exact ⟨α, β, hαp, hβp, hsum, hqeq⟩
    have hedge_ne : s(eA, eB) ≠ s(fA, fB) := by
      intro hEq
      rcases Sym2.eq_iff.1 hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hw_or with rfl | rfl
        · exact hw_not2 hfA2
        · exact hw_not2 hfB2
      · rcases hw_or with rfl | rfl
        · exact hw_not2 hfB2
        · exact hw_not2 hfA2
    have he1_mem : s(eA, eB) ∈ incidentUnitEdges A A :=
      mem_incidentUnitEdges_iff.2 ⟨(mem_unitTriangles_iff.1 hT1).1 heA1,
        (mem_unitTriangles_iff.1 hT1).1 heB1, heAB,
        (mem_unitTriangles_iff.1 hT1).2.2 eA heA1 eB heB1 heAB,
        Or.inl ((mem_unitTriangles_iff.1 hT1).1 heA1)⟩
    have he2_mem : s(fA, fB) ∈ incidentUnitEdges A A :=
      mem_incidentUnitEdges_iff.2 ⟨(mem_unitTriangles_iff.1 hT2).1 hfA2,
        (mem_unitTriangles_iff.1 hT2).1 hfB2, hfAB,
        (mem_unitTriangles_iff.1 hT2).2.2 fA hfA2 fB hfB2 hfAB,
        Or.inl ((mem_unitTriangles_iff.1 hT2).1 hfA2)⟩
    have hdisj := disjoint_openSegment_of_unitEdges hsep he1_mem he2_mem hedge_ne rfl rfl
    exact Set.disjoint_left.1 hdisj hq_open1 hq_open2

/-! ### 4. Unit-Triangle Area Packing Upper Bound (`(√3 / 4) * |T₁(A)| ≤ polyArea P`) -/

private def planeToProdK3 : Plane ≃ᵐ ℝ × ℝ where
  toFun p := (p 0, p 1)
  invFun x := !₂[x.1, x.2]
  left_inv p := by apply plane_ext_k3 <;> simp
  right_inv x := by ext <;> simp
  measurable_toFun :=
    (MeasurableEquiv.finTwoArrow (α := ℝ)).measurable.comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 => ℝ)).measurable
  measurable_invFun :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.measurable

private lemma volume_plane_eq_prod_k3 (S : Set Plane) :
    volume S = volume (planeToProdK3 '' S) := by
  have hmp : MeasurePreserving planeToProdK3 (volume : Measure Plane) (volume : Measure (ℝ × ℝ)) := by
    have h : (planeToProdK3 : Plane → ℝ × ℝ) = (MeasurableEquiv.finTwoArrow (α := ℝ)) ∘ WithLp.ofLp := rfl
    rw [h]
    exact (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  have h := hmp.measure_preimage_emb planeToProdK3.measurableEmbedding (planeToProdK3 '' S)
  rwa [Set.preimage_image_eq _ planeToProdK3.injective] at h

private lemma volume_image_add_left_k3 (p₀ : Plane) (S : Set Plane) :
    volume ((fun y => p₀ + y) '' S) = volume S := by
  have heq : (fun y => p₀ + y) '' S = (fun y => (-p₀) + y) ⁻¹' S := by
    ext x; simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hy, rfl⟩; simpa using hy
    · intro hx; exact ⟨(-p₀) + x, hx, by abel⟩
  rw [heq, MeasureTheory.measure_preimage_add]

private lemma integral_one_sub_zero_one_k3 : ∫ x in (0 : ℝ)..1, (1 - x) = 1 / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => x - x ^ 2 / 2)
    (f' := fun x => 1 - x) (a := 0) (b := 1)
    (fun x _ => by
      have h1 : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) ((2 : ℝ) * x ^ (2 - 1) / 2) x := by
        simpa using (hasDerivAt_pow 2 x).div_const 2
      convert h1.sub h2 using 1; norm_num)
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)
  rw [h]; norm_num

private lemma volume_unitTriangle_closed_k3 :
    volume ({p : Plane | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}) = ENNReal.ofReal (1 / 2) := by
  rw [volume_plane_eq_prod_k3]
  set T : Set (ℝ × ℝ) := {q | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}
  have himg : planeToProdK3 '' {p : Plane | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1} = T := by
    ext ⟨x, y⟩; simp only [Set.mem_image, Set.mem_ofPred_eq, T]
    constructor
    · rintro ⟨p, hp, hpeq⟩
      have hx : p 0 = x := congrArg Prod.fst hpeq
      have hy : p 1 = y := congrArg Prod.snd hpeq
      rwa [← hx, ← hy]
    · rintro h
      refine ⟨!₂[x, y], by simpa using h, ?_⟩
      change ((!₂[x, y] : Plane) 0, (!₂[x, y] : Plane) 1) = (x, y); simp
  rw [himg]
  have hmeas : MeasurableSet T :=
    (isClosed_le continuous_const continuous_fst).measurableSet.inter
      ((isClosed_le continuous_const continuous_snd).measurableSet.inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet)
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' T) =
      if x ∈ Set.Icc (0 : ℝ) 1 then ENNReal.ofReal (1 - x) else 0 := fun x => by
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · simp only [hx, ↓reduceIte]
      have hset : Prod.mk x ⁻¹' T = Set.Icc 0 (1 - x) := by
        ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc, T]
        exact ⟨fun ⟨_, h2, h3⟩ => ⟨h2, by linarith⟩, fun ⟨h2, h3⟩ => ⟨hx.1, h2, by linarith⟩⟩
      rw [hset, Real.volume_Icc, sub_zero]
    · simp only [hx, ↓reduceIte]
      have hset : Prod.mk x ⁻¹' T = ∅ := by
        ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, T]
        rintro ⟨h1, h2, h3⟩; exact hx ⟨h1, by linarith⟩
      rw [hset, measure_empty]
  simp_rw [hslice]
  have hint : ∫⁻ x, (if x ∈ Set.Icc (0 : ℝ) 1 then ENNReal.ofReal (1 - x) else 0) =
      ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (1 - x) := by
    rw [← lintegral_indicator measurableSet_Icc]
    congr 1; ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx]
  have hint1 : IntegrableOn (fun x : ℝ => 1 - x) (Set.Icc 0 1) volume :=
    (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc
  rw [hint, ← ofReal_integral_eq_lintegral_ofReal hint1
    (ae_restrict_of_forall_mem measurableSet_Icc fun x hx => sub_nonneg.2 hx.2),
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_one_sub_zero_one_k3]

private lemma volume_unitTriangle_open_k3 :
    volume ({p : Plane | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1}) = ENNReal.ofReal (1 / 2) := by
  rw [volume_plane_eq_prod_k3]
  set T : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2 ∧ q.1 + q.2 < 1}
  have himg : planeToProdK3 '' {p : Plane | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1} = T := by
    ext ⟨x, y⟩; simp only [Set.mem_image, Set.mem_ofPred_eq, T]
    constructor
    · rintro ⟨p, hp, hpeq⟩
      have hx : p 0 = x := congrArg Prod.fst hpeq
      have hy : p 1 = y := congrArg Prod.snd hpeq
      rwa [← hx, ← hy]
    · rintro h
      refine ⟨!₂[x, y], by simpa using h, ?_⟩
      change ((!₂[x, y] : Plane) 0, (!₂[x, y] : Plane) 1) = (x, y); simp
  rw [himg]
  have hmeas : MeasurableSet T :=
    (isOpen_lt continuous_const continuous_fst).measurableSet.inter
      ((isOpen_lt continuous_const continuous_snd).measurableSet.inter
        (isOpen_lt (continuous_fst.add continuous_snd) continuous_const).measurableSet)
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' T) =
      if x ∈ Set.Ioo (0 : ℝ) 1 then ENNReal.ofReal (1 - x) else 0 := fun x => by
    by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1
    · simp only [hx, ↓reduceIte]
      have hset : Prod.mk x ⁻¹' T = Set.Ioo 0 (1 - x) := by
        ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioo, T]
        exact ⟨fun ⟨_, h2, h3⟩ => ⟨h2, by linarith⟩, fun ⟨h2, h3⟩ => ⟨hx.1, h2, by linarith⟩⟩
      rw [hset, Real.volume_Ioo, sub_zero]
    · simp only [hx, ↓reduceIte]
      have hset : Prod.mk x ⁻¹' T = ∅ := by
        ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, T]
        rintro ⟨h1, h2, h3⟩; exact hx ⟨h1, by linarith⟩
      rw [hset, measure_empty]
  simp_rw [hslice]
  have hint : ∫⁻ x, (if x ∈ Set.Ioo (0 : ℝ) 1 then ENNReal.ofReal (1 - x) else 0) =
      ∫⁻ x in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (1 - x) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    congr 1; ext x; by_cases hx : x ∈ Set.Ioo (0 : ℝ) 1 <;> simp [hx]
  have hint1 : IntegrableOn (fun x : ℝ => 1 - x) (Set.Ioo 0 1) volume :=
    ((continuous_const.sub continuous_id).continuousOn.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  rw [hint, ← ofReal_integral_eq_lintegral_ofReal hint1
    (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => sub_nonneg.2 hx.2.le),
    MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_one_sub_zero_one_k3]

private lemma volume_triangle_le_k3 (a b c : Plane) (hD : 0 < det2 (b - a) (c - a)) :
    volume (convexHull ℝ ({a, b, c} : Set Plane)) ≤ ENNReal.ofReal (det2 (b - a) (c - a) / 2) := by
  let u : Plane := b - a
  let v : Plane := c - a
  let f : Plane →ₗ[ℝ] Plane :=
    { toFun := fun z => (z 0) • u + (z 1) • v
      map_add' := fun x y => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hf_apply : ∀ z : Plane, f z = (z 0) • u + (z 1) • v := fun _ => rfl
  set U : Set Plane := {p : Plane | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1}
  have hsub : convexHull ℝ ({a, b, c} : Set Plane) ⊆ (fun y => a + y) '' (f '' U) := by
    intro x hx
    have ⟨h1, h2, h3⟩ := (mem_convexHull_tri_iff hD).1 hx
    set D : ℝ := det2 u v
    set s0 : ℝ := det2 (a - c) (x - c) / D
    set s1 : ℝ := det2 (b - a) (x - a) / D
    refine ⟨f !₂[s0, s1], ⟨!₂[s0, s1], ?_, rfl⟩, ?_⟩
    · refine ⟨by simpa using div_nonneg h3 hD.le, by simpa using div_nonneg h1 hD.le, ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, s0, s1]
      have hnum : det2 (a - c) (x - c) + det2 (b - a) (x - a) = D - det2 (c - b) (x - b) := by
        dsimp only [D, u, v]; simp only [det2, PiLp.sub_apply]; ring
      rw [← add_div, hnum, div_le_one hD]; linarith
    · apply plane_ext_k3
      · have h0 : D * ((a 0 + (s0 * u 0 + s1 * v 0)) - x 0) = 0 := by
          dsimp only [s0, s1]
          rw [mul_sub, mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hD.ne',
            mul_div_cancel₀ _ hD.ne']
          dsimp only [D, u, v]; simp only [det2, PiLp.sub_apply]; ring
        have hd := (mul_eq_zero.1 h0).resolve_left hD.ne'
        rw [PiLp.add_apply, hf_apply]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
      · have h1' : D * ((a 1 + (s0 * u 1 + s1 * v 1)) - x 1) = 0 := by
          dsimp only [s0, s1]
          rw [mul_sub, mul_add, mul_add, ← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hD.ne',
            mul_div_cancel₀ _ hD.ne']
          dsimp only [D, u, v]; simp only [det2, PiLp.sub_apply]; ring
        have hd := (mul_eq_zero.1 h1').resolve_left hD.ne'
        rw [PiLp.add_apply, hf_apply]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
  have hdet : LinearMap.det f = det2 u v := by
    let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hB_repr : ∀ (z : Plane) (i : Fin 2), B.repr z i = z i := fun _ _ => rfl
    have hB_vec : ∀ (j k : Fin 2), (B j) k = if k = j then 1 else 0 := fun j k => by
      simp [B, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
    rw [← LinearMap.det_toMatrix B f, Matrix.det_fin_two]
    have h00 : (LinearMap.toMatrix B B f) 0 0 = u 0 := by
      rw [LinearMap.toMatrix_apply, hB_repr, hf_apply]
      simp [hB_vec]
    have h10 : (LinearMap.toMatrix B B f) 1 0 = u 1 := by
      rw [LinearMap.toMatrix_apply, hB_repr, hf_apply]
      simp [hB_vec]
    have h01 : (LinearMap.toMatrix B B f) 0 1 = v 0 := by
      rw [LinearMap.toMatrix_apply, hB_repr, hf_apply]
      simp [hB_vec]
    have h11 : (LinearMap.toMatrix B B f) 1 1 = v 1 := by
      rw [LinearMap.toMatrix_apply, hB_repr, hf_apply]
      simp [hB_vec]
    rw [h00, h10, h01, h11, det2]; ring
  calc volume (convexHull ℝ ({a, b, c} : Set Plane))
      ≤ volume ((fun y => a + y) '' (f '' U)) := measure_mono hsub
    _ = ENNReal.ofReal (det2 u v / 2) := by
      rw [volume_image_add_left_k3, MeasureTheory.Measure.addHaar_image_linearMap, hdet,
        abs_of_pos hD, volume_unitTriangle_closed_k3, ← ENNReal.ofReal_mul hD.le]
      congr 1; ring

/-- Open-simplex lower bound: every unit equilateral triangle `T` has
`ENNReal.ofReal (√3 / 4) ≤ volume (interior (convexHull ℝ T))` (zero frontier measure-zero lemmas!). -/
private lemma volume_interior_unitTriangle_ge_k3 {A T : Finset Plane} (hT : T ∈ unitTriangles A) :
    ENNReal.ofReal (Real.sqrt 3 / 4) ≤ volume (interior (convexHull ℝ (T : Set Plane))) := by
  obtain ⟨a, b, c, hTeq, hDeq, hD⟩ := exists_oriented_unitTriangle hT
  have hTs : (T : Set Plane) = {a, b, c} := by rw [hTeq]; simp
  rw [hTs]
  let u : Plane := b - a
  let v : Plane := c - a
  let f : Plane →ₗ[ℝ] Plane :=
    { toFun := fun z => (z 0) • u + (z 1) • v
      map_add' := fun x y => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
  have hf_apply : ∀ z : Plane, f z = (z 0) • u + (z 1) • v := fun _ => rfl
  set Uo : Set Plane := {p : Plane | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 1}
  have hUo_open : IsOpen Uo :=
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
      ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).inter
        (isOpen_lt ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)) continuous_const))
  have hdet : LinearMap.det f = det2 u v := by
    let B := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hB_repr : ∀ (z : Plane) (i : Fin 2), B.repr z i = z i := fun _ _ => rfl
    have hB_vec : ∀ (j k : Fin 2), (B j) k = if k = j then 1 else 0 := fun j k => by
      simp [B, EuclideanSpace.basisFun_apply, PiLp.single_apply, eq_comm]
    rw [← LinearMap.det_toMatrix B f, Matrix.det_fin_two]
    have h00 : (LinearMap.toMatrix B B f) 0 0 = u 0 := by
      rw [LinearMap.toMatrix_apply, hB_repr, hf_apply]; simp [hB_vec]
    have h10 : (LinearMap.toMatrix B B f) 1 0 = u 1 := by
      rw [LinearMap.toMatrix_apply, hB_repr, hf_apply]; simp [hB_vec]
    have h01 : (LinearMap.toMatrix B B f) 0 1 = v 0 := by
      rw [LinearMap.toMatrix_apply, hB_repr, hf_apply]; simp [hB_vec]
    have h11 : (LinearMap.toMatrix B B f) 1 1 = v 1 := by
      rw [LinearMap.toMatrix_apply, hB_repr, hf_apply]; simp [hB_vec]
    rw [h00, h10, h01, h11, det2]; ring
  have hfinv_open : IsOpen ((fun y => a + y) '' (f '' Uo)) := by
    -- Explicit linear inverse `g` makes `y ↦ a + f y` a homeomorphism!
    set D : ℝ := det2 u v
    let g : Plane → Plane := fun y => !₂[det2 y v / D, det2 u y / D]
    have hg_cont : Continuous g := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => ?_)
      fin_cases i
      · change Continuous fun y : Plane => (y 0 * v 1 - y 1 * v 0) / D
        exact (((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0).mul continuous_const).sub
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).mul continuous_const)).div_const D
      · change Continuous fun y : Plane => (u 0 * y 1 - u 1 * y 0) / D
        exact ((continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1)).sub
          (continuous_const.mul (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0))).div_const D
    have hpre : (fun y => a + y) '' (f '' Uo) = (fun x => g (x - a)) ⁻¹' Uo := by
      ext x; simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        have hg_left : g (a + f z - a) = z := by
          rw [add_sub_cancel_left]
          apply plane_ext_k3
          · simp only [g, det2, hf_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              Matrix.cons_val_zero]
            have hnum : (z 0 * u 0 + z 1 * v 0) * v 1 - (z 0 * u 1 + z 1 * v 1) * v 0 = z 0 * D := by
              dsimp only [D]; simp only [det2]; ring
            rw [hnum, mul_div_cancel_right₀ _ hD.ne']
          · simp only [g, det2, hf_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
              Matrix.cons_val_one, Matrix.cons_val_zero]
            have hnum : u 0 * (z 0 * u 1 + z 1 * v 1) - u 1 * (z 0 * u 0 + z 1 * v 0) = z 1 * D := by
              dsimp only [D]; simp only [det2]; ring
            rw [hnum, mul_div_cancel_right₀ _ hD.ne']
        rwa [hg_left]
      · intro hgx
        refine ⟨f (g (x - a)), ⟨g (x - a), hgx, rfl⟩, ?_⟩
        apply plane_ext_k3
        · have h0 : D * (a 0 + (det2 (x - a) v / D * u 0 + det2 u (x - a) / D * v 0) - x 0) = 0 := by
            rw [mul_sub, mul_add, mul_add, ← mul_assoc, ← mul_assoc,
              mul_div_cancel₀ _ hD.ne', mul_div_cancel₀ _ hD.ne']
            dsimp only [D]; simp only [det2, PiLp.sub_apply]; ring
          have hd := (mul_eq_zero.1 h0).resolve_left hD.ne'
          rw [PiLp.add_apply, hf_apply]
          simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
        · have h1 : D * (a 1 + (det2 (x - a) v / D * u 1 + det2 u (x - a) / D * v 1) - x 1) = 0 := by
            rw [mul_sub, mul_add, mul_add, ← mul_assoc, ← mul_assoc,
              mul_div_cancel₀ _ hD.ne', mul_div_cancel₀ _ hD.ne']
            dsimp only [D]; simp only [det2, PiLp.sub_apply]; ring
          have hd := (mul_eq_zero.1 h1).resolve_left hD.ne'
          rw [PiLp.add_apply, hf_apply]
          simp only [g, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    rw [hpre]
    exact hUo_open.preimage (hg_cont.comp (continuous_id.sub continuous_const))
  have hsub_conv : (fun y => a + y) '' (f '' Uo) ⊆ convexHull ℝ ({a, b, c} : Set Plane) := by
    rintro _ ⟨_, ⟨z, ⟨hz0, hz1, hz01⟩, rfl⟩, rfl⟩
    rw [mem_convexHull_tri_iff hD]
    have hre1 : det2 (b - a) (a + f z - a) = z 1 * det2 u v := by
      rw [hf_apply]; simp only [det2, u, v, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]; ring
    have hre2 : det2 (c - b) (a + f z - b) = (1 - z 0 - z 1) * det2 u v := by
      rw [hf_apply]; simp only [det2, u, v, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]; ring
    have hre3 : det2 (a - c) (a + f z - c) = z 0 * det2 u v := by
      rw [hf_apply]; simp only [det2, u, v, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul]; ring
    rw [hre1, hre2, hre3]
    exact ⟨mul_nonneg hz1.le hD.le, mul_nonneg (by linarith) hD.le, mul_nonneg hz0.le hD.le⟩
  have hsub_int : (fun y => a + y) '' (f '' Uo) ⊆ interior (convexHull ℝ ({a, b, c} : Set Plane)) :=
    interior_maximal hsub_conv hfinv_open
  calc ENNReal.ofReal (Real.sqrt 3 / 4)
      = volume ((fun y => a + y) '' (f '' Uo)) := by
        rw [volume_image_add_left_k3, MeasureTheory.Measure.addHaar_image_linearMap, hdet,
          abs_of_pos hD, volume_unitTriangle_open_k3, ← ENNReal.ofReal_mul hD.le, hDeq]
        congr 1; ring
    _ ≤ volume (interior (convexHull ℝ ({a, b, c} : Set Plane))) := measure_mono hsub_int

/-- Self-contained fan-triangulation volume upper bound reusing public `Eleven.cyclicPoly_support_pos`. -/
private lemma volume_convexHull_le_polyArea_k3 {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m) :
    volume (convexHull ℝ (E : Set Plane)) ≤ ENNReal.ofReal (polyArea P) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  have htri_pos : ∀ k : Fin (m - 2),
      0 < det2 (P.v ⟨k.1 + 1, by omega⟩ - P.v ⟨0, hm0⟩)
               (P.v ⟨k.1 + 2, by omega⟩ - P.v ⟨0, hm0⟩) := fun k => by
    have hnext : cyclicNext hm0 ⟨k.1 + 1, by omega⟩ = ⟨k.1 + 2, by omega⟩ := Fin.ext (by
      simp [cyclicNext, Nat.mod_eq_of_lt (show k.1 + 2 < m by omega)])
    have hre : det2 (P.v ⟨k.1 + 1, by omega⟩ - P.v ⟨0, hm0⟩)
                    (P.v ⟨k.1 + 2, by omega⟩ - P.v ⟨0, hm0⟩) =
        det2 (P.v (cyclicNext hm0 ⟨k.1 + 1, by omega⟩) - P.v ⟨k.1 + 1, by omega⟩)
             (P.v ⟨0, hm0⟩ - P.v ⟨k.1 + 1, by omega⟩) := by
      rw [hnext]; simp only [det2, PiLp.sub_apply]; ring
    rw [hre]
    exact Eleven.cyclicPoly_support_pos P ⟨k.1 + 1, by omega⟩ ⟨0, hm0⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by rw [hnext]; intro h; have := congrArg Fin.val h; dsimp at this; omega)
  have hcover : convexHull ℝ (E : Set Plane) ⊆
      ⋃ k : Fin (m - 2),
        convexHull ℝ ({P.v ⟨0, hm0⟩, P.v ⟨k.1 + 1, by omega⟩, P.v ⟨k.1 + 2, by omega⟩} : Set Plane) := by
    intro y hy
    set S : Finset (Fin (m - 2)) :=
      Finset.univ.filter fun k : Fin (m - 2) =>
        0 ≤ det2 (P.v ⟨k.1 + 1, by omega⟩ - P.v ⟨0, hm0⟩) (y - P.v ⟨0, hm0⟩)
    have h0S : (⟨0, by omega⟩ : Fin (m - 2)) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have hnext : cyclicNext hm0 ⟨0, hm0⟩ = ⟨1, by omega⟩ := Fin.ext (by
        simp [cyclicNext, Nat.mod_eq_of_lt (show 1 < m by omega)])
      simpa [hnext] using P.support_nonneg ⟨0, hm0⟩ y hy
    set k : Fin (m - 2) := S.max' ⟨⟨0, by omega⟩, h0S⟩
    have hk_mem : k ∈ S := Finset.max'_mem S _
    refine Set.mem_iUnion.2 ⟨k, (mem_convexHull_tri_iff (htri_pos k)).2 ⟨?_, ?_, ?_⟩⟩
    · exact (Finset.mem_filter.1 hk_mem).2
    · have hnext : cyclicNext hm0 ⟨k.1 + 1, by omega⟩ = ⟨k.1 + 2, by omega⟩ := Fin.ext (by
        simp [cyclicNext, Nat.mod_eq_of_lt (show k.1 + 2 < m by omega)])
      simpa [hnext] using P.support_nonneg ⟨k.1 + 1, by omega⟩ y hy
    · by_cases hlast : k.1 + 2 = m - 1
      · have hnext : cyclicNext hm0 ⟨k.1 + 2, by omega⟩ = ⟨0, hm0⟩ := Fin.ext (by
          simp [cyclicNext, show k.1 + 2 + 1 = m by omega])
        simpa [hnext] using P.support_nonneg ⟨k.1 + 2, by omega⟩ y hy
      · have hk'_not : (⟨k.1 + 1, by omega⟩ : Fin (m - 2)) ∉ S := fun hm' => by
          have hle : (⟨k.1 + 1, by omega⟩ : Fin (m - 2)) ≤ k := Finset.le_max' S _ hm'
          have : k.1 + 1 ≤ k.1 := hle; omega
        have hneg : det2 (P.v ⟨k.1 + 2, by omega⟩ - P.v ⟨0, hm0⟩) (y - P.v ⟨0, hm0⟩) < 0 := by
          by_contra hge; push Not at hge
          exact hk'_not (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge⟩)
        have hre : det2 (P.v ⟨0, hm0⟩ - P.v ⟨k.1 + 2, by omega⟩) (y - P.v ⟨k.1 + 2, by omega⟩) =
            -det2 (P.v ⟨k.1 + 2, by omega⟩ - P.v ⟨0, hm0⟩) (y - P.v ⟨0, hm0⟩) := by
          simp only [det2, PiLp.sub_apply]; ring
        linarith
  calc volume (convexHull ℝ (E : Set Plane))
      ≤ volume (⋃ k : Fin (m - 2),
          convexHull ℝ ({P.v ⟨0, hm0⟩, P.v ⟨k.1 + 1, by omega⟩, P.v ⟨k.1 + 2, by omega⟩} : Set Plane)) :=
        measure_mono hcover
    _ ≤ ∑ k : Fin (m - 2),
          volume (convexHull ℝ ({P.v ⟨0, hm0⟩, P.v ⟨k.1 + 1, by omega⟩, P.v ⟨k.1 + 2, by omega⟩} : Set Plane)) :=
        measure_iUnion_fintype_le _ _
    _ ≤ ∑ k : Fin (m - 2),
          ENNReal.ofReal (det2 (P.v ⟨k.1 + 1, by omega⟩ - P.v ⟨0, hm0⟩)
                               (P.v ⟨k.1 + 2, by omega⟩ - P.v ⟨0, hm0⟩) / 2) :=
        Finset.sum_le_sum fun k _ => volume_triangle_le_k3 _ _ _ (htri_pos k)
    _ = ENNReal.ofReal (polyArea P) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by linarith [htri_pos k])]
        rfl

/-- **Unconditional Unit-Triangle Area Packing Bound (`sqrt_three_div_four_mul_card_unitTriangles_le_polyArea`):**
For every unit-separated `A` contained in `convexHull ℝ E` for a convex polygon `P : CyclicPoly E m`,
`(√3 / 4) * (unitTriangles A).card ≤ polyArea P`. -/
theorem sqrt_three_div_four_mul_card_unitTriangles_le_polyArea {A E : Finset Plane} {m : ℕ}
    (hsep : IsSeparated' 1 (A : Set Plane))
    (hsub : (A : Set Plane) ⊆ convexHull ℝ (E : Set Plane))
    (P : CyclicPoly E m) :
    (Real.sqrt 3 / 4) * ((unitTriangles A).card : ℝ) ≤ polyArea P := by
  have hsub_u : (⋃ T ∈ unitTriangles A, interior (convexHull ℝ (T : Set Plane))) ⊆
      convexHull ℝ (E : Set Plane) := by
    intro x hx
    rcases Set.mem_iUnion₂.1 hx with ⟨T, hT, hxT⟩
    have hTsub : (T : Set Plane) ⊆ (A : Set Plane) := Finset.coe_subset.2 (mem_unitTriangles_iff.1 hT).1
    exact convexHull_min (hTsub.trans hsub) (convex_convexHull ℝ _) (interior_subset hxT)
  have hdisj : Set.PairwiseDisjoint (unitTriangles A : Set (Finset Plane))
      (fun T => interior (convexHull ℝ (T : Set Plane))) := fun T₁ h1 T₂ h2 hne =>
    disjoint_interior_convexHull_of_ne_unitTriangles hsep h1 h2 hne
  have hvol_le : ENNReal.ofReal ((Real.sqrt 3 / 4) * ((unitTriangles A).card : ℝ)) ≤
      ENNReal.ofReal (polyArea P) := by
    calc ENNReal.ofReal ((Real.sqrt 3 / 4) * ((unitTriangles A).card : ℝ))
        = ∑ _T ∈ unitTriangles A, ENNReal.ofReal (Real.sqrt 3 / 4) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ∑ T ∈ unitTriangles A, volume (interior (convexHull ℝ (T : Set Plane))) :=
          Finset.sum_le_sum fun T hT => volume_interior_unitTriangle_ge_k3 hT
      _ = volume (⋃ T ∈ unitTriangles A, interior (convexHull ℝ (T : Set Plane))) :=
          (measure_biUnion_finset hdisj (fun _ _ => isOpen_interior.measurableSet)).symm
      _ ≤ volume (convexHull ℝ (E : Set Plane)) := measure_mono hsub_u
      _ ≤ ENNReal.ofReal (polyArea P) := volume_convexHull_le_polyArea_k3 P
  have hpoly_nn : 0 ≤ polyArea P := by
    unfold polyArea
    refine Finset.sum_nonneg fun k _ => ?_
    have hm := P.hm; have hm0 : 0 < m := by omega
    have hnext : cyclicNext hm0 ⟨k.1 + 1, by omega⟩ = ⟨k.1 + 2, by omega⟩ := Fin.ext (by
      simp [cyclicNext, Nat.mod_eq_of_lt (show k.1 + 2 < m by omega)])
    have hre : det2 (P.v ⟨k.1 + 1, by omega⟩ - P.v ⟨0, hm0⟩)
                    (P.v ⟨k.1 + 2, by omega⟩ - P.v ⟨0, hm0⟩) =
        det2 (P.v (cyclicNext hm0 ⟨k.1 + 1, by omega⟩) - P.v ⟨k.1 + 1, by omega⟩)
             (P.v ⟨0, hm0⟩ - P.v ⟨k.1 + 1, by omega⟩) := by
      rw [hnext]; simp only [det2, PiLp.sub_apply]; ring
    rw [hre]
    have hpos := Eleven.cyclicPoly_support_pos P ⟨k.1 + 1, by omega⟩ ⟨0, hm0⟩
      (by intro h; have := congrArg Fin.val h; dsimp at this; omega)
      (by rw [hnext]; intro h; have := congrArg Fin.val h; dsimp at this; omega)
    linarith
  exact (ENNReal.ofReal_le_ofReal_iff hpoly_nn).1 hvol_le

end Erdos103
