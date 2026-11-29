module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Release
public import Erdos103.Eisenstein
public import Erdos103.BoxBM
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Triangular-Lattice Minimiser Bridge Theorem

Self-contained `sorry`-free Lean 4 formalization of the **Triangular-Lattice Minimiser
Bridge Theorem** (motivated by Erdős's `[Er94b]` discussion, recorded at
`erdosproblems.com/99`, cf. `/103`, of the relationship between diameter minimisers and
the triangular lattice) via polygon-free **Route Ω**:

> **Theorem (`eventually_h_eq_top_of_triangularLattice_minimiser`):**
> For all sufficiently large `n : ℕ`, if there exists an `n`-point diameter minimiser
> `A : Finset Plane` (`IsMinimiser n A`) congruent to a subset of the unit triangular
> lattice `A₂ = ℤ e₁ + ℤ e₂`, then `Erdos103.h n = ⊤` (infinitely many pairwise
> incongruent `n`-point diameter minimisers).

Proof architecture (zero polygons, zero Pick's theorem, zero Steiner formula, zero
angle sorting):
1. **Parallelogram Injectivity (`card_diamPaired_le_normFinset`):** Diametrally-paired
   vertices of `X ⊆ A₂` inject into `{z : EisensteinInt | natNorm z = M}` where `M = D²`.
2. **Exact Lattice-Averaging Bound `(Ω1)` (`pi_div_four_mul_minDiam_sq_le`):**
   `(π / 4) * minDiam n ^ 2 ≤ (√3 / 2) * n` for every `n : ℕ`.
3. **2D Box Brunn–Minkowski `(Ω2)` (`BoxBM.unitSquareUnion_symm_volume_le`):**
   `√3 / 2 * n ≤ volume ((2⁻¹ : ℝ) • (U - U))`.
4. **Angle-Free Polar Support Bound `(Ω3)–(Ω5)`:**
   Using `Real.lintegral_comp_polarCoord_symm`, `c(θ) := sup_{w ∈ Φ̂} ⟨w, u_θ⟩`, and
   Jordan's inequality `Real.mul_le_sin`, we obtain
   `∫_{-π}^{π} c(θ)² dθ ≤ 2π - π / (9 |Φ̂|²)`, forcing `M ≤ 144² · k⁸` (`k = |ext(conv X)|`).
5. **Eisenstein Growth & Frontier Release `(Ω6)–(Ω7)`:**
   Combining `M ≤ 144² · k⁸` with `r_{A₂}(M)⁹ ≤ C · M` (`Eisenstein.lean`) yields
   `k > r_{A₂}(M) ≥ |S_diam(X)|` for all large `n`; pigeonhole produces an extreme hull
   point without a diametral partner, and `exists_diam_partner_of_frontier` (`Release.lean`)
   concludes `Erdos103.h n = ⊤`.
-/

open MeasureTheory Set
open scoped Pointwise BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

/-! ### Section 1: Coordinates, Triangular Lattice `A₂`, and Isometry Invariance -/

/-- Convert `Plane = EuclideanSpace ℝ (Fin 2)` to an ordered pair `ℝ × ℝ`. -/
def toPair (p : Plane) : ℝ × ℝ := (p 0, p 1)

/-- Convert an ordered pair `ℝ × ℝ` to `Plane = EuclideanSpace ℝ (Fin 2)`. -/
def ofPair (p : ℝ × ℝ) : Plane := !₂[p.1, p.2]

@[simp] lemma ofPair_apply_zero (p : ℝ × ℝ) : (ofPair p) 0 = p.1 := rfl
@[simp] lemma ofPair_apply_one (p : ℝ × ℝ) : (ofPair p) 1 = p.2 := rfl
@[simp] lemma toPair_ofPair (p : ℝ × ℝ) : toPair (ofPair p) = p := rfl

lemma ofPair_toPair (p : Plane) : ofPair (toPair p) = p := by
  ext i
  fin_cases i <;> rfl

lemma ofPair_add (p q : ℝ × ℝ) : ofPair (p + q) = ofPair p + ofPair q := by
  ext i; fin_cases i <;> rfl

lemma ofPair_sub (p q : ℝ × ℝ) : ofPair (p - q) = ofPair p - ofPair q := by
  ext i; fin_cases i <;> rfl

lemma ofPair_smul (c : ℝ) (p : ℝ × ℝ) : ofPair (c • p) = c • ofPair p := by
  ext i; fin_cases i <;> rfl

lemma norm_sq_ofPair (p : ℝ × ℝ) : ‖ofPair p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

lemma inner_ofPair (p q : ℝ × ℝ) :
    inner ℝ (ofPair p) (ofPair q) = p.1 * q.1 + p.2 * q.2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

lemma inner_plane_eq (p q : Plane) :
    inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  rw [← ofPair_toPair p, ← ofPair_toPair q, inner_ofPair]
  rfl

lemma norm_sq_plane_eq (p : Plane) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← ofPair_toPair p, norm_sq_ofPair]
  rfl

lemma dist_sq_plane_eq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_plane_eq]
  simp

/-- Linear map `(s, t) ↦ s • v₁ + t • v₂` on `ℝ × ℝ`. -/
def latticeMap (v₁ v₂ : ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ where
  toFun p := (p.1 * v₁.1 + p.2 * v₂.1, p.1 * v₁.2 + p.2 * v₂.2)
  map_add' p q := by ext <;> dsimp <;> ring
  map_smul' c p := by ext <;> dsimp <;> ring

lemma det_latticeMap (v₁ v₂ : ℝ × ℝ) :
    LinearMap.det (latticeMap v₁ v₂) = v₁.1 * v₂.2 - v₂.1 * v₁.2 := by
  let e : (Fin 2 → ℝ) ≃ₗ[ℝ] (ℝ × ℝ) := LinearEquiv.finTwoArrow ℝ ℝ
  have hdet : LinearMap.det (latticeMap v₁ v₂) =
      LinearMap.det (e.symm.toLinearMap.comp ((latticeMap v₁ v₂).comp e.toLinearMap)) := by
    simpa [LinearEquiv.conj_apply] using (LinearMap.det_conj (latticeMap v₁ v₂) e.symm).symm
  rw [hdet, ← LinearMap.det_toMatrix' (e.symm.toLinearMap.comp ((latticeMap v₁ v₂).comp e.toLinearMap)),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix'_apply, latticeMap, e, LinearEquiv.finTwoArrow]

/-- The linear map generating the unit triangular lattice `A₂`: `(s, t) ↦ (s + t/2, (√3/2) t)`. -/
noncomputable def a2Map : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  latticeMap (1, 0) (1 / 2, Real.sqrt 3 / 2)

lemma a2Map_apply (p : ℝ × ℝ) :
    a2Map p = (p.1 + p.2 / 2, p.2 * (Real.sqrt 3 / 2)) := by
  ext
  · simp [a2Map, latticeMap]; ring
  · simp [a2Map, latticeMap]

lemma det_a2Map : LinearMap.det a2Map = Real.sqrt 3 / 2 := by
  rw [a2Map, det_latticeMap]
  ring

lemma a2Map_norm_sq (p : ℝ × ℝ) :
    (a2Map p).1 ^ 2 + (a2Map p).2 ^ 2 = p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 := by
  rw [a2Map_apply]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

lemma a2Map_injective : Function.Injective a2Map := by
  intro p q hpq
  have hsub : a2Map (p - q) = 0 := by rw [map_sub, hpq, sub_self]
  have h0 : (a2Map (p - q)).1 ^ 2 + (a2Map (p - q)).2 ^ 2 = 0 := by rw [hsub]; norm_num
  rw [a2Map_norm_sq] at h0
  have h4 : (2 * (p - q).1 + (p - q).2) ^ 2 + 3 * (p - q).2 ^ 2 = 0 := by linarith
  have h2 : (p - q).2 = 0 := by nlinarith
  have h1 : (p - q).1 = 0 := by nlinarith
  exact sub_eq_zero.1 (Prod.ext h1 h2)

lemma a2Vec_eq_ofPair_a2Map (p : ℤ × ℤ) :
    a2Vec p = ofPair (a2Map ((p.1 : ℝ), (p.2 : ℝ))) := by
  ext i
  fin_cases i <;> simp [a2Vec, ofPair, a2Map_apply]

lemma dist_a2Vec_sq (p q : ℤ × ℤ) :
    dist (a2Vec p) (a2Vec q) ^ 2 =
      (EisensteinInt.natNorm ⟨p.1 - q.1, p.2 - q.2⟩ : ℝ) := by
  rw [dist_eq_norm, a2Vec_eq_ofPair_a2Map, a2Vec_eq_ofPair_a2Map, ← ofPair_sub, ← map_sub,
    norm_sq_ofPair, a2Map_norm_sq]
  have hnat : ((EisensteinInt.natNorm ⟨p.1 - q.1, p.2 - q.2⟩ : ℤ) : ℝ) =
      ((EisensteinInt.normSq ⟨p.1 - q.1, p.2 - q.2⟩ : ℤ) : ℝ) := by
    rw [EisensteinInt.natNorm_coe]
  rw [← Int.cast_natCast, hnat]
  simp only [EisensteinInt.normSq, Prod.fst_sub, Prod.snd_sub]
  push_cast
  ring

lemma a2Vec_injective : Function.Injective a2Vec := by
  intro p q hpq
  have h0 : dist (a2Vec p) (a2Vec q) ^ 2 = 0 := by rw [hpq, dist_self]; norm_num
  rw [dist_a2Vec_sq] at h0
  have hn : EisensteinInt.natNorm ⟨p.1 - q.1, p.2 - q.2⟩ = 0 := by exact_mod_cast h0
  have hz : (⟨p.1 - q.1, p.2 - q.2⟩ : EisensteinInt) = 0 := EisensteinInt.natNorm_eq_zero.1 hn
  have h1 : p.1 - q.1 = 0 := congrArg EisensteinInt.re hz
  have h2 : p.2 - q.2 = 0 := congrArg EisensteinInt.im hz
  exact Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)

lemma one_le_dist_a2Vec {p q : ℤ × ℤ} (hpq : p ≠ q) :
    (1 : ℝ) ≤ dist (a2Vec p) (a2Vec q) := by
  have hz : (⟨p.1 - q.1, p.2 - q.2⟩ : EisensteinInt) ≠ 0 := by
    intro h
    apply hpq
    exact Prod.ext (sub_eq_zero.1 (congrArg EisensteinInt.re h))
      (sub_eq_zero.1 (congrArg EisensteinInt.im h))
  have hpos : 1 ≤ EisensteinInt.natNorm ⟨p.1 - q.1, p.2 - q.2⟩ :=
    EisensteinInt.natNorm_pos hz
  have hsq : (1 : ℝ) ≤ dist (a2Vec p) (a2Vec q) ^ 2 := by
    rw [dist_a2Vec_sq]
    exact_mod_cast hpos
  nlinarith [dist_nonneg (x := a2Vec p) (y := a2Vec q)]

lemma isMinimiser_image_isometry {n : ℕ} {A : Finset Plane} (hA : IsMinimiser n A)
    (f : Plane ≃ᵢ Plane) : IsMinimiser n (A.image f) := by
  have hcard : (A.image f).card = n := by
    rw [Finset.card_image_of_injective _ f.injective, hA.1.1]
  have hsep : IsSeparated' 1 ((A.image f : Finset Plane) : Set Plane) := by
    rw [isSeparated'_one_iff_dist]
    have hAsep := (isSeparated'_one_iff_dist _).1 hA.1.2
    intro p hp q hq hpq
    simp only [Finset.coe_image, mem_image, Finset.mem_coe] at hp hq
    rcases hp with ⟨x, hx, rfl⟩
    rcases hq with ⟨y, hy, rfl⟩
    rw [f.dist_eq]
    exact hAsep hx hy (fun h => hpq (congrArg f h))
  have hdiam : Metric.diam ((A.image f : Finset Plane) : Set Plane) =
      Metric.diam (A : Set Plane) := by
    rw [Finset.coe_image]
    exact f.isometry.diam_image (A : Set Plane)
  refine ⟨⟨hcard, hsep⟩, ?_⟩
  intro B hB
  change Metric.diam ((A.image f : Finset Plane) : Set Plane) ≤ Metric.diam (B : Set Plane)
  rw [hdiam]
  exact hA.2 hB

/-! ### Section 2: Lemma 1 — Parallelogram Injectivity -/

/-- The subset of vertices of `X` that participate in at least one diametral pair. -/
noncomputable def diamPaired (X : Finset Plane) : Finset Plane :=
  X.filter fun x => ∃ y ∈ X, dist x y = Metric.diam (X : Set Plane)

/-- **Lemma 1 (Parallelogram Injectivity):**
If `X ⊆ A₂` has squared diameter `M : ℕ`, then `|diamPaired X| ≤ |(normFinset M)|`. -/
theorem card_diamPaired_le_normFinset {X : Finset Plane} (hXsub : (X : Set Plane) ⊆ a2Lattice)
    {M : ℕ} (hM : Metric.diam (X : Set Plane) ^ 2 = (M : ℝ)) :
    (diamPaired X).card ≤ (EisensteinInt.normFinset M).card := by
  have hcoord : ∀ x : Plane, x ∈ X → ∃ p : ℤ × ℤ, a2Vec p = x := fun x hx => hXsub hx
  choose coord hcoord_eq using hcoord
  have hpartner : ∀ x ∈ diamPaired X, ∃ y ∈ X, dist x y = Metric.diam (X : Set Plane) :=
    fun x hx => (Finset.mem_filter.1 hx).2
  choose partner hpartner_mem hpartner_dist using hpartner
  let Φ : {x // x ∈ diamPaired X} → EisensteinInt := fun x =>
    let hxX : x.1 ∈ X := (Finset.mem_filter.1 x.2).1
    let p := coord x.1 hxX
    let q := coord (partner x.1 x.2) (hpartner_mem x.1 x.2)
    ⟨p.1 - q.1, p.2 - q.2⟩
  have hΦ_mem : ∀ x : {x // x ∈ diamPaired X}, Φ x ∈ EisensteinInt.normFinset M := by
    intro x
    rw [EisensteinInt.mem_normFinset]
    have hxX : x.1 ∈ X := (Finset.mem_filter.1 x.2).1
    have hyX : partner x.1 x.2 ∈ X := hpartner_mem x.1 x.2
    have hdist : dist x.1 (partner x.1 x.2) ^ 2 = (M : ℝ) := by
      rw [hpartner_dist x.1 x.2, hM]
    have h1 := dist_a2Vec_sq (coord x.1 hxX) (coord (partner x.1 x.2) hyX)
    rw [hcoord_eq x.1 hxX, hcoord_eq (partner x.1 x.2) hyX, hdist] at h1
    exact_mod_cast h1.symm
  have hΦ_inj : Function.Injective Φ := by
    intro x₁ x₂ heq
    apply Subtype.ext
    set u₁ := x₁.1
    set u₂ := x₂.1
    have hu₁ : u₁ ∈ X := (Finset.mem_filter.1 x₁.2).1
    have hu₂ : u₂ ∈ X := (Finset.mem_filter.1 x₂.2).1
    set v₁ := partner u₁ x₁.2
    set v₂ := partner u₂ x₂.2
    have hv₁ : v₁ ∈ X := hpartner_mem u₁ x₁.2
    have hv₂ : v₂ ∈ X := hpartner_mem u₂ x₂.2
    have hre : (coord u₁ hu₁).1 - (coord v₁ hv₁).1 = (coord u₂ hu₂).1 - (coord v₂ hv₂).1 :=
      congrArg EisensteinInt.re heq
    have him : (coord u₁ hu₁).2 - (coord v₁ hv₁).2 = (coord u₂ hu₂).2 - (coord v₂ hv₂).2 :=
      congrArg EisensteinInt.im heq
    have hvec_eq : u₁ - v₁ = u₂ - v₂ := by
      rw [← hcoord_eq u₁ hu₁, ← hcoord_eq v₁ hv₁, ← hcoord_eq u₂ hu₂, ← hcoord_eq v₂ hv₂]
      simp only [a2Vec_eq_ofPair_a2Map, ← ofPair_sub, ← map_sub]
      congr 2
      ext <;> dsimp <;> exact_mod_cast (by assumption)
    -- Parallelogram identity: `‖u₁ - v₂‖² + ‖u₂ - v₁‖² = 2‖u₁ - v₁‖² + 2‖u₁ - u₂‖²`
    have hpar : dist u₁ v₂ ^ 2 + dist u₂ v₁ ^ 2 =
        2 * dist u₁ v₁ ^ 2 + 2 * dist u₁ u₂ ^ 2 := by
      have h1 : u₁ - v₂ = (u₁ - v₁) + (u₁ - u₂) := by
        have : v₁ - v₂ = u₁ - u₂ := by
          have := congrArg (fun z => z + v₁ - u₂) hvec_eq
          abel_nf at this ⊢; exact this.symm
        calc u₁ - v₂ = (u₁ - v₁) + (v₁ - v₂) := by abel
          _ = (u₁ - v₁) + (u₁ - u₂) := by rw [this]
      have h2 : u₂ - v₁ = (u₁ - v₁) - (u₁ - u₂) := by abel
      rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, h1, h2]
      have hid := parallelogram_law_with_norm (𝕜 := ℝ) (u₁ - v₁) (u₁ - u₂)
      linarith
    have hle1 : dist u₁ v₂ ≤ Metric.diam (X : Set Plane) :=
      Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hu₁ hv₂
    have hle2 : dist u₂ v₁ ≤ Metric.diam (X : Set Plane) :=
      Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hu₂ hv₁
    have hD1 : dist u₁ v₁ = Metric.diam (X : Set Plane) := hpartner_dist u₁ x₁.2
    have hsq1 : dist u₁ v₂ ^ 2 ≤ Metric.diam (X : Set Plane) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hle1 2
    have hsq2 : dist u₂ v₁ ^ 2 ≤ Metric.diam (X : Set Plane) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg hle2 2
    have hdist0 : dist u₁ u₂ = 0 := by
      rw [hD1] at hpar
      have : dist u₁ u₂ ^ 2 ≤ 0 := by linarith
      nlinarith [sq_nonneg (dist u₁ u₂), dist_nonneg (x := u₁) (y := u₂)]
    exact dist_eq_zero.1 hdist0
  have hsub : (diamPaired X).attach.image Φ ⊆ EisensteinInt.normFinset M := by
    intro z hz
    rcases Finset.mem_image.1 hz with ⟨x, _, rfl⟩
    exact hΦ_mem x
  calc
    (diamPaired X).card = (diamPaired X).attach.card := (Finset.card_attach).symm
    _ = ((diamPaired X).attach.image Φ).card := (Finset.card_image_of_injective _ hΦ_inj).symm
    _ ≤ (EisensteinInt.normFinset M).card := Finset.card_le_card hsub

/-! ### Section 3: Polar Volume Bound and Exact Disk Area in `ℝ × ℝ` -/

private lemma lintegral_Ioc_ofReal_id_clean {R : ℝ} (hR : 0 ≤ R) :
    ∫⁻ r in Ioc (0 : ℝ) R, ENNReal.ofReal r = ENNReal.ofReal (R ^ 2 / 2) := by
  have hint : IntegrableOn (fun r : ℝ => r) (Ioc 0 R) volume :=
    (continuous_id.intervalIntegrable 0 R).1
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 R)] (fun r : ℝ => r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact hr.1.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg]
  congr 1
  rw [← intervalIntegral.integral_of_le hR]
  have hpow := integral_id (a := (0 : ℝ)) (b := R)
  linarith

/-- **Polar Area Upper Bound `(Ω3)`:**
If `S ⊆ ℝ × ℝ` is measurable and `ρ : ℝ → ℝ` is continuous and nonnegative such that
every `(r cos θ, r sin θ) ∈ S` (`r > 0`, `θ ∈ (-π, π)`) satisfies `r ≤ ρ θ`, then
`volume S ≤ ENNReal.ofReal ((1 / 2) * ∫ θ in Ioo (-π) π, ρ θ ^ 2)`. -/
theorem volume_le_polar_integral {S : Set (ℝ × ℝ)} (hS : MeasurableSet S)
    {ρ : ℝ → ℝ} (hρ_cont : Continuous ρ) (hρ_nn : ∀ θ, 0 ≤ ρ θ)
    (hbound : ∀ r > 0, ∀ θ ∈ Ioo (-Real.pi) Real.pi,
      (r * Real.cos θ, r * Real.sin θ) ∈ S → r ≤ ρ θ) :
    volume S ≤ ENNReal.ofReal ((1 / 2) * ∫ θ in Ioo (-Real.pi) Real.pi, ρ θ ^ 2) := by
  have hvol : volume S = ∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 * S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p) := by
    rw [← lintegral_indicator_one hS, ← lintegral_comp_polarCoord_symm]
    rfl
  rw [hvol]
  let g : ℝ × ℝ → ℝ≥0∞ := fun p =>
    if p.1 ≤ ρ p.2 then ENNReal.ofReal p.1 else 0
  have hle_pt : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 * S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p) ≤ g p := by
    intro ⟨r, θ⟩ hp
    rcases hp with ⟨hr, hθ⟩
    dsimp [g, polarCoord_symm_apply] at *
    by_cases hmem : (r * Real.cos θ, r * Real.sin θ) ∈ S
    · have hrρ : r ≤ ρ θ := hbound r hr θ hθ hmem
      simp [Set.indicator_of_mem hmem, hrρ]
    · simp [Set.indicator_of_notMem hmem]
  have hg_meas : Measurable g := by
    refine Measurable.ite ?_ (ENNReal.measurable_ofReal.comp measurable_fst) measurable_const
    exact measurableSet_le measurable_fst (hρ_cont.measurable.comp measurable_snd)
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  have hstep1 : ∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 * S.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p) ≤
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, g p := by
    rw [← htarget]
    exact setLIntegral_mono_ae' polarCoord.open_target.measurableSet
      (Filter.Eventually.of_forall hle_pt)
  have hstep2 : ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, g p =
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (ρ θ ^ 2 / 2) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_symm _ hg_meas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
    have heq : ∫⁻ r in Ioi (0 : ℝ), g (r, θ) = ∫⁻ r in Ioc (0 : ℝ) (ρ θ), ENNReal.ofReal r := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
      congr 1
      ext r
      by_cases h1 : 0 < r
      · by_cases h2 : r ≤ ρ θ
        · simp [g, h1, h2]
        · simp [g, h1, h2]
      · simp [g, h1]
    rw [heq, lintegral_Ioc_ofReal_id_clean (hρ_nn θ)]
  have hint_sq : IntegrableOn (fun θ => ρ θ ^ 2 / 2) (Ioo (-Real.pi) Real.pi) volume := by
    have hcomp : IsCompact (Icc (-Real.pi) Real.pi) := isCompact_Icc
    exact ((hρ_cont.pow 2).div_const 2).continuousOn.integrableOn_compact hcomp |>.mono_set
      Ioo_subset_Icc_self
  have hstep3 : ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal (ρ θ ^ 2 / 2) =
      ENNReal.ofReal ((1 / 2) * ∫ θ in Ioo (-Real.pi) Real.pi, ρ θ ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_sq
      (Filter.Eventually.of_forall fun θ => by positivity)]
    congr 1
    simp_rw [div_eq_mul_inv, mul_comm (ρ _ ^ 2) (2 : ℝ)⁻¹]
    rw [integral_const_mul]
    ring
  exact hstep1.trans (hstep2.trans hstep3).le

/-- Exact Lebesgue area of the Euclidean disk `{z : ℝ × ℝ | z.1² + z.2² ≤ R²}` in `ℝ × ℝ`. -/
theorem volume_disk_eq {R : ℝ} (hR : 0 ≤ R) :
    volume {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2} = ENNReal.ofReal (Real.pi * R ^ 2) := by
  set Dset : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2}
  have hDmeas : MeasurableSet Dset :=
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const |>.measurableSet
  have hvol : volume Dset = ∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 * Dset.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p) := by
    rw [← lintegral_indicator_one hDmeas, ← lintegral_comp_polarCoord_symm]
    rfl
  rw [hvol]
  let g : ℝ × ℝ → ℝ≥0∞ := fun p => if p.1 ≤ R then ENNReal.ofReal p.1 else 0
  have hcongr : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 * Dset.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p) = g p := by
    intro ⟨r, θ⟩ hp
    rcases hp with ⟨hr, _⟩
    have hr0 : 0 < r := hr
    have hnorm : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    have hiff : (r * Real.cos θ, r * Real.sin θ) ∈ Dset ↔ r ≤ R := by
      change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 ≤ R ^ 2 ↔ r ≤ R
      rw [hnorm]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    dsimp [g, polarCoord_symm_apply]
    by_cases hle : r ≤ R
    · simp [Set.indicator_of_mem (hiff.2 hle), hle]
    · simp [Set.indicator_of_notMem (mt hiff.1 hle), hle]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet hcongr]
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_le measurable_fst measurable_const)
      (ENNReal.measurable_ofReal.comp measurable_fst) measurable_const
  change ∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi, g p = _
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod_symm _ hg_meas.aemeasurable]
  have hinner : ∀ θ : ℝ, ∫⁻ r in Ioi (0 : ℝ), g (r, θ) = ENNReal.ofReal (R ^ 2 / 2) := by
    intro θ
    have heq : ∫⁻ r in Ioi (0 : ℝ), g (r, θ) = ∫⁻ r in Ioc (0 : ℝ) R, ENNReal.ofReal r := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
      congr 1; ext r
      by_cases h1 : 0 < r
      · by_cases h2 : r ≤ R <;> simp [g, h1, h2]
      · simp [g, h1]
    rw [heq, lintegral_Ioc_ofReal_id_clean hR]
  simp_rw [hinner]
  rw [setLIntegral_const, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-! ### Section 4: `(Ω1)` Exact Lattice-Averaging Upper Bound on `minDiam n` -/

/-- **Lemma 3a `(Ω1)` (Exact `A₂` Lattice-Averaging Upper Bound):**
For every `n : ℕ`, `(π / 4) * minDiam n ^ 2 ≤ (√3 / 2) * n`. -/
theorem pi_div_four_mul_minDiam_sq_le (n : ℕ) :
    (Real.pi / 4) * minDiam n ^ 2 ≤ (Real.sqrt 3 / 2) * (n : ℝ) := by
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : minDiam 0 = 0 := by
      apply le_antisymm _ (minDiam_nonneg 0)
      have hmem : (∅ : Finset Plane) ∈ separatedSets 0 := ⟨rfl, by simp [IsSeparated']⟩
      simpa using minDiam_le_of_mem hmem
    simp [h0]
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  set R : ℝ := Real.sqrt ((Real.sqrt 3 / (2 * Real.pi)) * (n : ℝ))
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_sq : R ^ 2 = (Real.sqrt 3 / (2 * Real.pi)) * (n : ℝ) :=
    Real.sq_sqrt (by positivity)
  set Dset : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2}
  set E : Set (ℝ × ℝ) := a2Map ⁻¹' Dset
  have hDmeas : MeasurableSet Dset :=
    isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const |>.measurableSet
  have hEmeas : MeasurableSet E := hDmeas.preimage a2Map.continuous_of_finiteDimensional.measurable
  -- Compute `volume E = ENNReal.ofReal n` via `addHaar_image_linearMap`
  have hE_vol : volume E = ENNReal.ofReal (n : ℝ) := by
    have hsurj : Function.Surjective a2Map := LinearMap.surjective_of_injective a2Map_injective
    have himg : a2Map '' E = Dset := Set.image_preimage_eq Dset hsurj
    have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
      Measure.prod.instIsAddHaarMeasure _ _
    have h1 := Measure.addHaar_image_linearMap (volume : Measure (ℝ × ℝ)) a2Map E
    rw [himg, volume_disk_eq hR_nonneg, det_a2Map, abs_of_pos (by positivity)] at h1
    have hpiR : Real.pi * R ^ 2 = (Real.sqrt 3 / 2) * (n : ℝ) := by
      rw [hR_sq]; field_simp [Real.pi_ne_zero]
    rw [hpiR, ENNReal.ofReal_mul (by positivity)] at h1
    have hpos : ENNReal.ofReal (Real.sqrt 3 / 2) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith [Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)]
    have htop : ENNReal.ofReal (Real.sqrt 3 / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    exact (ENNReal.mul_right_inj hpos htop).1 h1.symm
  -- Cover `E` by finitely many integer unit squares `p + [0, 1)²`
  set K : ℤ := ⌈2 * R⌉ + 2
  have hK_nonneg : 0 ≤ K := by
    have : (0 : ℤ) ≤ ⌈2 * R⌉ := Int.ceil_nonneg (by positivity)
    omega
  set idx : Finset (ℤ × ℤ) := Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K
  set Q0 : Set (ℝ × ℝ) := Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1
  have hQ0_meas : MeasurableSet Q0 := measurableSet_Ico.prod measurableSet_Ico
  have hQ0_vol : volume Q0 = 1 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
    norm_num
  have hE_cover : E ⊆ ⋃ p ∈ idx, (fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) '' Q0 := by
    intro ⟨s, t⟩ hst
    have hnorm : s ^ 2 + s * t + t ^ 2 ≤ R ^ 2 := by
      rw [← a2Map_norm_sq (s, t)]; exact hst
    have h4 : (2 * s + t) ^ 2 + 3 * t ^ 2 ≤ 4 * R ^ 2 := by linarith
    have ht_sq : t ^ 2 ≤ 4 * R ^ 2 := by nlinarith
    have hs_sq : s ^ 2 ≤ 4 * R ^ 2 := by
      have : 3 * s ^ 2 + (s + 2 * t) ^ 2 ≤ 4 * R ^ 2 := by linarith
      nlinarith
    have habs_s : |s| ≤ 2 * R := by
      rw [abs_le]; constructor <;> nlinarith
    have habs_t : |t| ≤ 2 * R := by
      rw [abs_le]; constructor <;> nlinarith
    set a : ℤ := ⌊s⌋
    set b : ℤ := ⌊t⌋
    have ha_lo : -K ≤ a := by
      have h1 : -(2 * R) ≤ s := (abs_le.1 habs_s).1
      have h2 : (a : ℝ) > s - 1 := Int.sub_one_lt_floor s
      have h3 : (⌈2 * R⌉ : ℝ) ≥ 2 * R := Int.le_ceil _
      have h4 : ((-K : ℤ) : ℝ) ≤ (a : ℝ) := by
        simp only [K, Int.cast_neg, Int.cast_add, Int.cast_ofNat]
        linarith
      exact_mod_cast h4
    have ha_hi : a ≤ K := by
      have h1 : s ≤ 2 * R := (abs_le.1 habs_s).2
      have h2 : (a : ℝ) ≤ s := Int.floor_le s
      have h3 : (⌈2 * R⌉ : ℝ) ≥ 2 * R := Int.le_ceil _
      have h4 : (a : ℝ) ≤ (K : ℝ) := by
        simp only [K, Int.cast_add, Int.cast_ofNat]; linarith
      exact_mod_cast h4
    have hb_lo : -K ≤ b := by
      have h1 : -(2 * R) ≤ t := (abs_le.1 habs_t).1
      have h2 : (b : ℝ) > t - 1 := Int.sub_one_lt_floor t
      have h3 : (⌈2 * R⌉ : ℝ) ≥ 2 * R := Int.le_ceil _
      have h4 : ((-K : ℤ) : ℝ) ≤ (b : ℝ) := by
        simp only [K, Int.cast_neg, Int.cast_add, Int.cast_ofNat]; linarith
      exact_mod_cast h4
    have hb_hi : b ≤ K := by
      have h1 : t ≤ 2 * R := (abs_le.1 habs_t).2
      have h2 : (b : ℝ) ≤ t := Int.floor_le t
      have h3 : (⌈2 * R⌉ : ℝ) ≥ 2 * R := Int.le_ceil _
      have h4 : (b : ℝ) ≤ (K : ℝ) := by
        simp only [K, Int.cast_add, Int.cast_ofNat]; linarith
      exact_mod_cast h4
    refine mem_iUnion₂.2 ⟨(a, b), Finset.mem_product.2
      ⟨Finset.mem_Icc.2 ⟨ha_lo, ha_hi⟩, Finset.mem_Icc.2 ⟨hb_lo, hb_hi⟩⟩, ?_⟩
    refine ⟨(s - a, t - b), ⟨⟨sub_nonneg.2 (Int.floor_le s),
      sub_lt_iff_lt_add'.2 (Int.lt_floor_add_one s)⟩,
      ⟨sub_nonneg.2 (Int.floor_le t), sub_lt_iff_lt_add'.2 (Int.lt_floor_add_one t)⟩⟩, ?_⟩
    ext <;> dsimp <;> ring
  -- Express `volume E` via the counting function `count(x) = #{p ∈ idx | x + p ∈ E}` on `Q0`
  have hsum_le : volume E ≤
      ∫⁻ x in Q0, ((idx.filter fun p => x + ((p.1 : ℝ), (p.2 : ℝ)) ∈ E).card : ℝ≥0∞) := by
    have h1 : volume E ≤ ∑ p ∈ idx,
        volume (E ∩ ((fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) '' Q0)) := by
      calc
        volume E = volume (E ∩ ⋃ p ∈ idx, (fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) '' Q0) := by
          rw [Set.inter_eq_left.2 hE_cover]
        _ = volume (⋃ p ∈ idx, (E ∩ (fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) '' Q0)) := by
          rw [Set.inter_iUnion₂]
        _ ≤ ∑ p ∈ idx, volume (E ∩ (fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) '' Q0) :=
          measure_biUnion_finset_le _ _
    have h2 : ∀ p : ℤ × ℤ,
        volume (E ∩ (fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) '' Q0) =
        ∫⁻ x in Q0, ((fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) ⁻¹' E).indicator 1 x := by
      intro p
      set sh : ℝ × ℝ := ((p.1 : ℝ), (p.2 : ℝ))
      have himg : E ∩ (fun x : ℝ × ℝ => x + sh) '' Q0 =
          (fun x : ℝ × ℝ => x + (-sh)) ⁻¹' (((fun x : ℝ × ℝ => x + sh) ⁻¹' E) ∩ Q0) := by
        ext z
        simp only [mem_inter_iff, mem_image, mem_preimage]
        constructor
        · rintro ⟨hzE, ⟨x, hxQ, rfl⟩⟩
          have : x + sh + -sh = x := by abel
          rw [this]
          exact ⟨hzE, hxQ⟩
        · rintro ⟨hzE, hzQ⟩
          refine ⟨by simpa using hzE, ⟨z + -sh, hzQ, by abel⟩⟩
      rw [himg]
      have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
        Measure.prod.instIsAddHaarMeasure _ _
      rw [measure_preimage_add_right volume (-sh)]
      have hm : MeasurableSet ((fun x : ℝ × ℝ => x + sh) ⁻¹' E) :=
        hEmeas.preimage (measurable_id.add_const sh)
      rw [← lintegral_indicator_one (hm.inter hQ0_meas), ← lintegral_indicator hQ0_meas]
      congr 1; ext x
      by_cases h1 : x ∈ Q0 <;> by_cases h2 : x + sh ∈ E <;> simp [h1, h2]
    have h3 : ∑ p ∈ idx,
        ∫⁻ x in Q0, ((fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) ⁻¹' E).indicator 1 x =
        ∫⁻ x in Q0, ∑ p ∈ idx,
          ((fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) ⁻¹' E).indicator 1 x := by
      rw [lintegral_finsetSum]
      intro p _
      exact measurable_const.indicator (hEmeas.preimage (measurable_id.add_const _))
    have h4 : ∀ x : ℝ × ℝ,
        ∑ p ∈ idx, ((fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) ⁻¹' E).indicator (1 : ℝ × ℝ → ℝ≥0∞) x =
        ((idx.filter fun p => x + ((p.1 : ℝ), (p.2 : ℝ)) ∈ E).card : ℝ≥0∞) := by
      intro x
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hp : x + ((p.1 : ℝ), (p.2 : ℝ)) ∈ E <;> simp [hp]
    calc
      volume E ≤ ∑ p ∈ idx,
          volume (E ∩ (fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) '' Q0) := h1
      _ = ∑ p ∈ idx,
          ∫⁻ x in Q0, ((fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) ⁻¹' E).indicator 1 x := by
        refine Finset.sum_congr rfl fun p _ => h2 p
      _ = ∫⁻ x in Q0, ∑ p ∈ idx,
          ((fun x : ℝ × ℝ => x + ((p.1 : ℝ), (p.2 : ℝ))) ⁻¹' E).indicator 1 x := h3
      _ = ∫⁻ x in Q0, ((idx.filter fun p => x + ((p.1 : ℝ), (p.2 : ℝ)) ∈ E).card : ℝ≥0∞) := by
        simp_rw [h4]
  -- Pigeonhole: there exists `x₀ ∈ Q0` with at least `n` shifted lattice points in `E`
  have hex : ∃ x₀ ∈ Q0, n ≤ (idx.filter fun p => x₀ + ((p.1 : ℝ), (p.2 : ℝ)) ∈ E).card := by
    by_contra hall
    push Not at hall
    have hle : ∫⁻ x in Q0, ((idx.filter fun p => x + ((p.1 : ℝ), (p.2 : ℝ)) ∈ E).card : ℝ≥0∞) ≤
        ∫⁻ _x in Q0, ((n - 1 : ℕ) : ℝ≥0∞) := by
      refine setLIntegral_mono_ae' hQ0_meas (Filter.Eventually.of_forall fun x hx => ?_)
      have hlt := hall x hx
      exact_mod_cast (by omega : (idx.filter fun p => x + ((p.1 : ℝ), (p.2 : ℝ)) ∈ E).card ≤ n - 1)
    rw [setLIntegral_const, hQ0_vol, mul_one] at hle
    have hcontra : (n : ℝ≥0∞) ≤ ((n - 1 : ℕ) : ℝ≥0∞) := by
      have : ENNReal.ofReal (n : ℝ) = (n : ℝ≥0∞) := ENNReal.ofReal_natCast n
      rw [hE_vol, this] at hsum_le
      exact hsum_le.trans hle
    have hnat : n ≤ n - 1 := Nat.cast_le.1 hcontra
    omega
  obtain ⟨x₀, _, hx₀_card⟩ := hex
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hx₀_card
  set B : Finset Plane := S.image a2Vec
  have hBcard : B.card = n := by
    rw [Finset.card_image_of_injective _ a2Vec_injective, hScard]
  have hBsep : IsSeparated' 1 (B : Set Plane) := by
    rw [isSeparated'_one_iff_dist]
    intro u hu v hv huv
    simp only [B, Finset.coe_image, mem_image, Finset.mem_coe] at hu hv
    rcases hu with ⟨p, _, rfl⟩
    rcases hv with ⟨q, _, rfl⟩
    exact one_le_dist_a2Vec (fun h => huv (congrArg a2Vec h))
  have hBmem : B ∈ separatedSets n := ⟨hBcard, hBsep⟩
  have hBdiam : Metric.diam (B : Set Plane) ≤ 2 * R := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun u hu v hv => ?_
    simp only [B, Finset.coe_image, mem_image, Finset.mem_coe] at hu hv
    rcases hu with ⟨p, hpS, rfl⟩
    rcases hv with ⟨q, hqS, rfl⟩
    have hpE : x₀ + ((p.1 : ℝ), (p.2 : ℝ)) ∈ E := (Finset.mem_filter.1 (hSsub hpS)).2
    have hqE : x₀ + ((q.1 : ℝ), (q.2 : ℝ)) ∈ E := (Finset.mem_filter.1 (hSsub hqS)).2
    set c : Plane := -ofPair (a2Map x₀)
    have hp_dist : dist (a2Vec p) c ≤ R := by
      have hsq : dist (a2Vec p) c ^ 2 ≤ R ^ 2 := by
        rw [dist_eq_norm, sub_neg_eq_add, a2Vec_eq_ofPair_a2Map, ← ofPair_add, ← map_add,
          norm_sq_ofPair]
        have : a2Map (((p.1 : ℝ), (p.2 : ℝ)) + x₀) = a2Map (x₀ + ((p.1 : ℝ), (p.2 : ℝ))) := by
          rw [add_comm]
        rw [this]
        exact hpE
      nlinarith [dist_nonneg (x := a2Vec p) (y := c)]
    have hq_dist : dist (a2Vec q) c ≤ R := by
      have hsq : dist (a2Vec q) c ^ 2 ≤ R ^ 2 := by
        rw [dist_eq_norm, sub_neg_eq_add, a2Vec_eq_ofPair_a2Map, ← ofPair_add, ← map_add,
          norm_sq_ofPair]
        have : a2Map (((q.1 : ℝ), (q.2 : ℝ)) + x₀) = a2Map (x₀ + ((q.1 : ℝ), (q.2 : ℝ))) := by
          rw [add_comm]
        rw [this]
        exact hqE
      nlinarith [dist_nonneg (x := a2Vec q) (y := c)]
    calc
      dist (a2Vec p) (a2Vec q) ≤ dist (a2Vec p) c + dist c (a2Vec q) := dist_triangle _ _ _
      _ = dist (a2Vec p) c + dist (a2Vec q) c := by rw [dist_comm c]
      _ ≤ R + R := add_le_add hp_dist hq_dist
      _ = 2 * R := by ring
  have hDle : minDiam n ≤ 2 * R := (minDiam_le_of_mem hBmem).trans hBdiam
  have hDsq : minDiam n ^ 2 ≤ 4 * R ^ 2 := by
    have h0 := minDiam_nonneg n
    nlinarith
  calc
    (Real.pi / 4) * minDiam n ^ 2 ≤ (Real.pi / 4) * (4 * R ^ 2) := by
      gcongr
    _ = Real.pi * R ^ 2 := by ring
    _ = (Real.sqrt 3 / 2) * (n : ℝ) := by
      rw [hR_sq]; field_simp [Real.pi_ne_zero]

/-! ### Section 5: `(Ω5)` Angle-Free `Finset.sup'` Cosine-Squared Integral Deficit -/

/-- Support cosine `c(θ) = sup_{w ∈ Φ} ⟨w, (cos θ, sin θ)⟩` over a nonempty finite set of directions. -/
noncomputable def supCos (Φ : Finset Plane) (hΦ : Φ.Nonempty) (θ : ℝ) : ℝ :=
  Φ.sup' hΦ fun w => w 0 * Real.cos θ + w 1 * Real.sin θ

lemma continuous_supCos (Φ : Finset Plane) (hΦ : Φ.Nonempty) : Continuous (supCos Φ hΦ) := by
  unfold supCos
  refine hΦ.cons_induction (fun w => by simp only [Finset.sup'_singleton]; fun_prop) ?_
  intro w s _ hs ih
  simp only [Finset.sup'_cons hs]
  exact Continuous.sup (by fun_prop) ih

lemma supCos_le_one {Φ : Finset Plane} (hΦ : Φ.Nonempty)
    (hunit : ∀ w ∈ Φ, ‖w‖ = 1) (θ : ℝ) : supCos Φ hΦ θ ≤ 1 := by
  unfold supCos
  rw [Finset.sup'_le_iff]
  intro w hw
  have hcs : (w 0 * Real.cos θ + w 1 * Real.sin θ) ^ 2 ≤
      (w 0 ^ 2 + w 1 ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
    nlinarith [sq_nonneg (w 0 * Real.sin θ - w 1 * Real.cos θ)]
  have hw1 : w 0 ^ 2 + w 1 ^ 2 = 1 := by
    rw [← norm_sq_plane_eq, hunit w hw]; norm_num
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [hw1, hsc, mul_one] at hcs
  nlinarith

lemma supCos_nonneg {Φ : Finset Plane} (hΦ : Φ.Nonempty)
    (hsym : ∀ w ∈ Φ, -w ∈ Φ) (θ : ℝ) : 0 ≤ supCos Φ hΦ θ := by
  have ⟨w, hw⟩ := hΦ
  have h1 : w 0 * Real.cos θ + w 1 * Real.sin θ ≤ supCos Φ hΦ θ :=
    Finset.le_sup' (f := fun u : Plane => u 0 * Real.cos θ + u 1 * Real.sin θ) hw
  have h2 : (-w) 0 * Real.cos θ + (-w) 1 * Real.sin θ ≤ supCos Φ hΦ θ :=
    Finset.le_sup' (f := fun u : Plane => u 0 * Real.cos θ + u 1 * Real.sin θ) (hsym w hw)
  simp only [PiLp.neg_apply] at h2
  linarith

private lemma exists_angle_of_unit {w : Plane} (hw : ‖w‖ = 1) :
    ∃ φ : ℝ, -Real.pi < φ ∧ φ ≤ Real.pi ∧ w 0 = Real.cos φ ∧ w 1 = Real.sin φ := by
  let z : ℂ := ⟨w 0, w 1⟩
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have h1 : w 0 ^ 2 + w 1 ^ 2 = 1 := by rw [← norm_sq_plane_eq, hw]; norm_num
    have h2 : z.re * z.re + z.im * z.im = 1 := by dsimp [z]; linarith
    rw [h2, Real.sqrt_one]
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_norm; norm_num at hz_norm
  refine ⟨z.arg, Complex.neg_pi_lt_arg z, Complex.arg_le_pi z, ?_, ?_⟩
  · have h := Complex.cos_arg hz_ne
    rw [hz_norm, div_one] at h
    exact h.symm
  · have h := Complex.sin_arg z
    rw [hz_norm, div_one] at h
    exact h.symm

private lemma cos_gt_cos_imp_intervals {α η : ℝ} (hη0 : 0 < η)
    (hα1 : -2 * Real.pi < α) (hα2 : α < 2 * Real.pi) (hcos : Real.cos η < Real.cos α) :
    α ∈ Ioo (-2 * Real.pi - η) (-2 * Real.pi + η) ∪
        Ioo (-η) η ∪
        Ioo (2 * Real.pi - η) (2 * Real.pi + η) := by
  by_contra hnot
  simp only [mem_union, mem_Ioo, not_or, not_and_or, not_lt] at hnot
  rcases hnot with ⟨⟨hL, hM⟩, hR⟩
  have h1 : -2 * Real.pi + η ≤ α := by
    rcases hL with h | h
    · linarith
    · exact h
  have h2 : α ≤ 2 * Real.pi - η := by
    rcases hR with h | h
    · exact h
    · linarith
  have h3 : α ≤ -η ∨ η ≤ α := hM
  have hle : Real.cos α ≤ Real.cos η := by
    rcases h3 with hneg | hpos
    · rcases le_total α (-Real.pi) with hle_pi | hge_pi
      · have hshift : Real.cos α = Real.cos (α + 2 * Real.pi) := (Real.cos_add_two_pi α).symm
        rw [hshift]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hη0.le (by linarith) (by linarith)
      · have hshift : Real.cos α = Real.cos (-α) := (Real.cos_neg α).symm
        rw [hshift]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hη0.le (by linarith) (by linarith)
    · rcases le_total α Real.pi with hle_pi | hge_pi
      · exact Real.cos_le_cos_of_nonneg_of_le_pi hη0.le hle_pi hpos
      · have hshift : Real.cos α = Real.cos (2 * Real.pi - α) := by
          rw [← Real.cos_neg (2 * Real.pi - α), show -(2 * Real.pi - α) = α - 2 * Real.pi by ring,
            Real.cos_sub_two_pi]
        rw [hshift]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hη0.le (by linarith) (by linarith)
  linarith

/-- **Angle-Free Cosine-Squared Integral Deficit `(Ω5)`:**
For any nonempty symmetric finite set `Φ` of unit vectors in `ℝ²` (`N = |Φ|`),
`∫ θ in Ioo (-π) π, supCos Φ θ ^ 2 ≤ 2π - π / (9 N²)`. -/
theorem integral_supCos_sq_le {Φ : Finset Plane} (hΦ : Φ.Nonempty)
    (hunit : ∀ w ∈ Φ, ‖w‖ = 1) (hsym : ∀ w ∈ Φ, -w ∈ Φ) :
    ∫ θ in Ioo (-Real.pi) Real.pi, (supCos Φ hΦ θ) ^ 2 ≤
      2 * Real.pi - Real.pi / (9 * (Φ.card : ℝ) ^ 2) := by
  have hNpos : (0 : ℝ) < (Φ.card : ℝ) := Nat.cast_pos.2 hΦ.card_pos
  have hN1 : (1 : ℝ) ≤ (Φ.card : ℝ) := by exact_mod_cast hΦ.card_pos
  set η : ℝ := Real.pi / (6 * (Φ.card : ℝ))
  have hη0 : 0 < η := by positivity
  have hη_le : η ≤ Real.pi / 2 := by
    have h6 : (2 : ℝ) ≤ 6 * (Φ.card : ℝ) := by linarith
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h6
  -- For each `w ∈ Φ`, cover `{θ ∈ (-π, π) | ⟨w, u_θ⟩ > cos η}` by 3 open intervals of length `2η`
  let badBox : Plane → Set ℝ := fun w =>
    if hw : w ∈ Φ then
      let φ := (exists_angle_of_unit (hunit w hw)).choose
      Ioo (φ - 2 * Real.pi - η) (φ - 2 * Real.pi + η) ∪
      Ioo (φ - η) (φ + η) ∪
      Ioo (φ + 2 * Real.pi - η) (φ + 2 * Real.pi + η)
    else ∅
  have hbadBox_meas : ∀ w, MeasurableSet (badBox w) := by
    intro w
    dsimp only [badBox]
    split_ifs
    · exact (measurableSet_Ioo.union measurableSet_Ioo).union measurableSet_Ioo
    · exact MeasurableSet.empty
  have hbadBox_vol : ∀ w ∈ Φ, volume (badBox w) ≤ ENNReal.ofReal (6 * η) := by
    intro w hw
    dsimp only [badBox]
    rw [dite_eq_left hw]
    set φ := (exists_angle_of_unit (hunit w hw)).choose
    have h1 : volume (Ioo (φ - 2 * Real.pi - η) (φ - 2 * Real.pi + η)) = ENNReal.ofReal (2 * η) := by
      rw [Real.volume_Ioo]; congr 1; ring
    have h2 : volume (Ioo (φ - η) (φ + η)) = ENNReal.ofReal (2 * η) := by
      rw [Real.volume_Ioo]; congr 1; ring
    have h3 : volume (Ioo (φ + 2 * Real.pi - η) (φ + 2 * Real.pi + η)) = ENNReal.ofReal (2 * η) := by
      rw [Real.volume_Ioo]; congr 1; ring
    calc
      volume (Ioo (φ - 2 * Real.pi - η) (φ - 2 * Real.pi + η) ∪ Ioo (φ - η) (φ + η) ∪
          Ioo (φ + 2 * Real.pi - η) (φ + 2 * Real.pi + η))
        ≤ volume (Ioo (φ - 2 * Real.pi - η) (φ - 2 * Real.pi + η) ∪ Ioo (φ - η) (φ + η)) +
          volume (Ioo (φ + 2 * Real.pi - η) (φ + 2 * Real.pi + η)) := measure_union_le _ _
      _ ≤ volume (Ioo (φ - 2 * Real.pi - η) (φ - 2 * Real.pi + η)) +
          volume (Ioo (φ - η) (φ + η)) +
          volume (Ioo (φ + 2 * Real.pi - η) (φ + 2 * Real.pi + η)) := by
          gcongr; exact measure_union_le _ _
      _ = ENNReal.ofReal (2 * η) + ENNReal.ofReal (2 * η) + ENNReal.ofReal (2 * η) := by
          rw [h1, h2, h3]
      _ = ENNReal.ofReal (6 * η) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  set B : Set ℝ := ⋃ w ∈ Φ, badBox w
  have hB_meas : MeasurableSet B := Finset.measurableSet_biUnion Φ fun w _ => hbadBox_meas w
  have hB_vol : volume B ≤ ENNReal.ofReal Real.pi := by
    calc
      volume B ≤ ∑ w ∈ Φ, volume (badBox w) := measure_biUnion_finset_le Φ badBox
      _ ≤ ∑ _w ∈ Φ, ENNReal.ofReal (6 * η) := Finset.sum_le_sum hbadBox_vol
      _ = (Φ.card : ℝ≥0∞) * ENNReal.ofReal (6 * η) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((Φ.card : ℝ) * (6 * η)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ = ENNReal.ofReal Real.pi := by
          congr 1; dsimp [η]; field_simp [ne_of_gt hNpos]
  set G : Set ℝ := Ioo (-Real.pi) Real.pi \ B
  have hG_meas : MeasurableSet G := measurableSet_Ioo.diff hB_meas
  have hG_vol : ENNReal.ofReal Real.pi ≤ volume G := by
    have hcov : Ioo (-Real.pi) Real.pi ⊆ G ∪ B := fun θ hθ => by
      by_cases h : θ ∈ B
      · exact Or.inr h
      · exact Or.inl ⟨hθ, h⟩
    have hle : volume (Ioo (-Real.pi) Real.pi) ≤ volume G + volume B :=
      (measure_mono hcov).trans (measure_union_le G B)
    have h2pi : volume (Ioo (-Real.pi) Real.pi) = ENNReal.ofReal Real.pi + ENNReal.ofReal Real.pi := by
      rw [Real.volume_Ioo, ← ENNReal.ofReal_add Real.pi_pos.le Real.pi_pos.le]
      congr 1; ring
    rw [h2pi] at hle
    have hle2 : ENNReal.ofReal Real.pi + ENNReal.ofReal Real.pi ≤ volume G + ENNReal.ofReal Real.pi :=
      hle.trans (add_le_add_right hB_vol _)
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 hle2
  -- On `G`, `supCos Φ hΦ θ ≤ cos η`, hence `1 - supCos² ≥ sin² η ≥ 1 / (9 N²)`
  have hsin_ge : 1 / (3 * (Φ.card : ℝ)) ≤ Real.sin η := by
    have hJ := Real.mul_le_sin hη0.le hη_le
    have hcalc : (2 / Real.pi) * η = 1 / (3 * (Φ.card : ℝ)) := by
      dsimp [η]; field_simp [Real.pi_ne_zero, ne_of_gt hNpos]; ring
    linarith
  have hdef_on_G : ∀ θ ∈ G, 1 / (9 * (Φ.card : ℝ) ^ 2) ≤ 1 - (supCos Φ hΦ θ) ^ 2 := by
    intro θ hθ
    have hc_le : supCos Φ hΦ θ ≤ Real.cos η := by
      unfold supCos
      rw [Finset.sup'_le_iff]
      intro w hw
      by_contra hgt
      push Not at hgt
      have hspec := (exists_angle_of_unit (hunit w hw)).choose_spec
      set φ := (exists_angle_of_unit (hunit w hw)).choose
      have hdot : w 0 * Real.cos θ + w 1 * Real.sin θ = Real.cos (θ - φ) := by
        rw [hspec.2.2.1, hspec.2.2.2, Real.cos_sub]; ring
      rw [hdot] at hgt
      have hα1 : -2 * Real.pi < θ - φ := by linarith [hθ.1.1, hspec.2.1]
      have hα2 : θ - φ < 2 * Real.pi := by linarith [hθ.1.2, hspec.1]
      have hint := cos_gt_cos_imp_intervals hη0 hα1 hα2 hgt
      have hmemB : θ ∈ B := by
        refine mem_iUnion₂.2 ⟨w, hw, ?_⟩
        dsimp only [badBox]
        rw [dite_eq_left hw]
        simp only [mem_union, mem_Ioo] at hint ⊢
        rcases hint with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
        · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
        · exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
        · exact Or.inr ⟨by linarith, by linarith⟩
      exact hθ.2 hmemB
    have hc0 : 0 ≤ supCos Φ hΦ θ := supCos_nonneg hΦ hsym θ
    have hcsq : (supCos Φ hΦ θ) ^ 2 ≤ Real.cos η ^ 2 := pow_le_pow_left₀ hc0 hc_le 2
    have hsc : Real.sin η ^ 2 + Real.cos η ^ 2 = 1 := Real.sin_sq_add_cos_sq η
    have hsin_sq : (1 / (3 * (Φ.card : ℝ))) ^ 2 ≤ Real.sin η ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin_ge 2
    have h9 : (1 / (3 * (Φ.card : ℝ))) ^ 2 = 1 / (9 * (Φ.card : ℝ) ^ 2) := by ring
    linarith
  -- Integrate `1 - supCos² ≥ 0` over `Ioo (-π) π` and restrict to `G`
  have hcont_sq : Continuous (fun θ => (supCos Φ hΦ θ) ^ 2) := (continuous_supCos Φ hΦ).pow 2
  have hint_sq : IntegrableOn (fun θ => (supCos Φ hΦ θ) ^ 2) (Ioo (-Real.pi) Real.pi) volume :=
    hcont_sq.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  have hint_one : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hint_diff : IntegrableOn (fun θ => 1 - (supCos Φ hΦ θ) ^ 2) (Ioo (-Real.pi) Real.pi) volume :=
    hint_one.sub hint_sq
  have hnn_diff : ∀ θ, 0 ≤ 1 - (supCos Φ hΦ θ) ^ 2 := by
    intro θ
    have h0 := supCos_nonneg hΦ hsym θ
    have h1 := supCos_le_one hΦ hunit θ
    nlinarith
  have hG_real_vol : Real.pi ≤ (volume G).toReal := by
    have hfin : volume G ≠ ⊤ := ne_top_of_le_ne_top
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono sdiff_subset)
    calc
      Real.pi = (ENNReal.ofReal Real.pi).toReal := (ENNReal.toReal_ofReal Real.pi_pos.le).symm
      _ ≤ (volume G).toReal := ENNReal.toReal_mono hfin hG_vol
  have hdef_int : Real.pi / (9 * (Φ.card : ℝ) ^ 2) ≤
      ∫ θ in Ioo (-Real.pi) Real.pi, (1 - (supCos Φ hΦ θ) ^ 2) := by
    have hsubG : G ⊆ Ioo (-Real.pi) Real.pi := sdiff_subset
    have hmono1 : ∫ θ in G, (1 / (9 * (Φ.card : ℝ) ^ 2)) ≤
        ∫ θ in G, (1 - (supCos Φ hΦ θ) ^ 2) := by
      refine setIntegral_mono_on ?_ (hint_diff.mono_set hsubG) hG_meas hdef_on_G
      exact integrableOn_const (ne_top_of_le_ne_top
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top) (measure_mono hsubG))
    have hmono2 : ∫ θ in G, (1 - (supCos Φ hΦ θ) ^ 2) ≤
        ∫ θ in Ioo (-Real.pi) Real.pi, (1 - (supCos Φ hΦ θ) ^ 2) :=
      setIntegral_mono_set hint_diff (Filter.Eventually.of_forall hnn_diff)
        (Filter.Eventually.of_forall hsubG)
    have hconst : ∫ _θ in G, (1 / (9 * (Φ.card : ℝ) ^ 2)) =
        (volume G).toReal * (1 / (9 * (Φ.card : ℝ) ^ 2)) := by
      rw [setIntegral_const, Measure.real_def, smul_eq_mul]
    calc
      Real.pi / (9 * (Φ.card : ℝ) ^ 2)
        = Real.pi * (1 / (9 * (Φ.card : ℝ) ^ 2)) := by ring
      _ ≤ (volume G).toReal * (1 / (9 * (Φ.card : ℝ) ^ 2)) := by gcongr
      _ = ∫ _θ in G, (1 / (9 * (Φ.card : ℝ) ^ 2)) := hconst.symm
      _ ≤ ∫ θ in Ioo (-Real.pi) Real.pi, (1 - (supCos Φ hΦ θ) ^ 2) := hmono1.trans hmono2
  have hsub_int : ∫ θ in Ioo (-Real.pi) Real.pi, (1 - (supCos Φ hΦ θ) ^ 2) =
      2 * Real.pi - ∫ θ in Ioo (-Real.pi) Real.pi, (supCos Φ hΦ θ) ^ 2 := by
    rw [integral_sub hint_one hint_sq, setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul, mul_one]
    ring
  linarith

/-! ### Section 6: Main Triangular-Lattice Minimiser Bridge Theorem -/

/-- Support inequality on convex hull extreme points: for any `x ∈ X` and direction `u`,
there exists an extreme point `a ∈ ext(conv X)` with `⟪x, u⟫ ≤ ⟪a, u⟫`. -/
private lemma exists_extreme_inner_ge {X : Finset Plane} (hXne : X.Nonempty) (u : Plane) :
    ∀ x ∈ X, ∃ a ∈ (convexHull ℝ (X : Set Plane)).extremePoints ℝ,
      inner ℝ x u ≤ inner ℝ a u := by
  set P : Set Plane := convexHull ℝ (X : Set Plane)
  set E : Set Plane := P.extremePoints ℝ
  have hPcomp : IsCompact P := X.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hEsub : E ⊆ (X : Set Plane) := extremePoints_convexHull_subset
  have hEfin : E.Finite := X.finite_toSet.subset hEsub
  have hKM : convexHull ℝ E = P := by
    have hcl := closure_convexHull_extremePoints hPcomp (convex_convexHull ℝ (X : Set Plane))
    rw [(hEfin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq] at hcl
    exact hcl
  have hEne : E.Nonempty := by
    by_contra hE0
    rw [Set.not_nonempty_iff_eq_empty] at hE0
    rw [hE0, convexHull_empty] at hKM
    obtain ⟨x₀, hx₀⟩ := hXne
    have : x₀ ∈ P := subset_convexHull ℝ (X : Set Plane) hx₀
    rw [← hKM] at this
    exact this
  let Ef : Finset Plane := hEfin.toFinset
  have hEf_ne : Ef.Nonempty := by
    obtain ⟨a, ha⟩ := hEne
    exact ⟨a, hEfin.mem_toFinset.2 ha⟩
  obtain ⟨a, haEf, ha_max⟩ := Ef.exists_max_image (fun z => inner ℝ z u) hEf_ne
  have haE : a ∈ E := hEfin.mem_toFinset.1 haEf
  intro x hx
  refine ⟨a, haE, ?_⟩
  have hxconv : x ∈ convexHull ℝ E := by
    rw [hKM]; exact subset_convexHull ℝ (X : Set Plane) hx
  have hhalf : convexHull ℝ E ⊆ {z : Plane | inner ℝ z u ≤ inner ℝ a u} := by
    refine convexHull_min (fun z hz => ha_max z (hEfin.mem_toFinset.2 hz)) ?_
    intro z₁ hz₁ z₂ hz₂ c₁ c₂ hc₁ hc₂ hsum
    change inner ℝ (c₁ • z₁ + c₂ • z₂) u ≤ inner ℝ a u
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h1 : c₁ * inner ℝ z₁ u ≤ c₁ * inner ℝ a u := mul_le_mul_of_nonneg_left hz₁ hc₁
    have h2 : c₂ * inner ℝ z₂ u ≤ c₂ * inner ℝ a u := mul_le_mul_of_nonneg_left hz₂ hc₂
    have h3 : (c₁ + c₂) * inner ℝ a u = inner ℝ a u := by rw [hsum, one_mul]
    linarith only [h1, h2, h3]
  exact hhalf hxconv

/-- **Triangular-Lattice Minimiser Bridge Theorem:**
For all sufficiently large `n : ℕ`, if an `n`-point diameter minimiser is congruent to a
subset of the unit triangular lattice `A₂`, then `Erdos103.h n = ⊤`.
*(Motivated by Erdős's `[Er94b]` discussion of minimisers and the triangular lattice;
no extra hypotheses; antecedent not known to be satisfiable for large `n`.)* -/
theorem eventually_h_eq_top_of_triangularLattice_minimiser :
    ∀ᶠ n in Filter.atTop,
      (∃ A : Finset Plane, IsMinimiser n A ∧ IsTriangularLatticeSubset A) → h n = ⊤ := by
  obtain ⟨Cdiv, hCdiv⟩ :
      ∃ C : ℕ, ∀ M : ℕ, 0 < M → (EisensteinInt.normFinset M).card ^ 9 ≤ C * M :=
    ⟨_, EisensteinInt.card_normFinset_pow_nine_le⟩
  set M_thresh : ℕ := 144 ^ 18 * Cdiv ^ 8 + 1
  -- Choose `N₀` so large that `n ≥ N₀` forces `n ≥ 4` and `M = D² ≥ M_thresh`
  set N₀ : ℕ := max 4 (4 * M_thresh + 20)
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn ⟨A, hAmin, f, hfsub⟩ => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hnM : 4 * M_thresh + 20 ≤ n := le_trans (le_max_right _ _) hn
  -- Replace `A` by its isometric image `X = A.image f ⊆ a2Lattice`
  set X : Finset Plane := A.image f
  have hXmin : IsMinimiser n X := isMinimiser_image_isometry hAmin f
  have hXsub : (X : Set Plane) ⊆ a2Lattice := by
    simpa [X, Finset.coe_image] using hfsub
  have hXcard : X.card = n := hXmin.1.1
  have hXne : X.Nonempty := Finset.card_pos.1 (by omega)
  set D : ℝ := Metric.diam (X : Set Plane)
  have hD_eq : D = minDiam n := hXmin.diam_eq
  -- Express `X = S.image a2Vec` for a finite set `S : Finset (ℤ × ℤ)` of cardinality `n`
  have hcoord : ∀ x : Plane, x ∈ X → ∃ p : ℤ × ℤ, a2Vec p = x := fun x hx => hXsub hx
  choose coord hcoord_eq using hcoord
  set S : Finset (ℤ × ℤ) := X.attach.image fun x => coord x.1 x.2
  have hScard : S.card = n := by
    have hinj : Function.Injective (fun x : {x // x ∈ X} => coord x.1 x.2) := by
      intro x₁ x₂ h
      dsimp only at h
      apply Subtype.ext
      rw [← hcoord_eq x₁.1 x₁.2, ← hcoord_eq x₂.1 x₂.2, h]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hXcard]
  have hS_to_X : ∀ p ∈ S, a2Vec p ∈ X := by
    intro p hp
    rcases Finset.mem_image.1 hp with ⟨x, _, rfl⟩
    rw [hcoord_eq x.1 x.2]; exact x.2
  -- Attain diameter `D` on a pair in `X`, yielding integer `M = D² ≥ 1`
  have hX_two : ∃ x ∈ X, ∃ y ∈ X, x ≠ y := Finset.one_lt_card.1 (by omega)
  have hD_ge_one : (1 : ℝ) ≤ D := by
    rcases hX_two with ⟨x, hx, y, hy, hxy⟩
    have hsep := (isSeparated'_one_iff_dist _).1 hXmin.1.2 hx hy hxy
    exact hsep.trans (Metric.dist_le_diam_of_mem X.finite_toSet.isBounded hx hy)
  have hD_pos : 0 < D := by linarith
  have hex_diam : ∃ x ∈ X, ∃ y ∈ X, dist x y = D := by
    obtain ⟨⟨x, y⟩, hxy_mem, hxy_max⟩ :=
      (X ×ˢ X).exists_max_image (fun pq => dist pq.1 pq.2) (hXne.product hXne)
    refine ⟨x, (Finset.mem_product.1 hxy_mem).1, y, (Finset.mem_product.1 hxy_mem).2, ?_⟩
    apply le_antisymm
      (Metric.dist_le_diam_of_mem X.finite_toSet.isBounded
        (Finset.mem_product.1 hxy_mem).1 (Finset.mem_product.1 hxy_mem).2)
    refine Metric.diam_le_of_forall_dist_le dist_nonneg fun a ha b hb => ?_
    exact hxy_max (a, b) (Finset.mem_product.2 ⟨ha, hb⟩)
  rcases hex_diam with ⟨xd, hxd, yd, hyd, hdiam_att⟩
  set M : ℕ := EisensteinInt.natNorm ⟨(coord xd hxd).1 - (coord yd hyd).1,
    (coord xd hxd).2 - (coord yd hyd).2⟩
  have hM_eq : D ^ 2 = (M : ℝ) := by
    rw [← hdiam_att, ← hcoord_eq xd hxd, ← hcoord_eq yd hyd, dist_a2Vec_sq]
  have hM_pos : 0 < M := by
    have : (1 : ℝ) ≤ (M : ℝ) := by rw [← hM_eq]; nlinarith only [hD_ge_one]
    exact_mod_cast (by linarith only [this] : (0 : ℝ) < (M : ℝ))
  -- Build extreme-point finset `Ef` (`k = Ef.card`) and unit chord-direction set `Φ` (`N ≤ k²`)
  set P : Set Plane := convexHull ℝ (X : Set Plane)
  set E : Set Plane := P.extremePoints ℝ
  have hEsub : E ⊆ (X : Set Plane) := extremePoints_convexHull_subset
  have hEfin : E.Finite := X.finite_toSet.subset hEsub
  set Ef : Finset Plane := hEfin.toFinset
  have hEf_sub : Ef ⊆ X := fun u hu => hEsub (hEfin.mem_toFinset.1 hu)
  have hEf_two : 1 < Ef.card := by
    by_contra hle1
    have hPcomp : IsCompact P := X.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
    have hKM : convexHull ℝ E = P := by
      have hcl := closure_convexHull_extremePoints hPcomp (convex_convexHull ℝ (X : Set Plane))
      rw [(hEfin.isCompact_convexHull (𝕜 := ℝ)).isClosed.closure_eq] at hcl
      exact hcl
    have hEcard : Ef.card ≤ 1 := by omega
    have hEsub_sing : E.Subsingleton := by
      intro a ha b hb
      exact Finset.card_le_one.1 hEcard a (hEfin.mem_toFinset.2 ha) b (hEfin.mem_toFinset.2 hb)
    have hPsub_sing : P.Subsingleton := by
      rw [← hKM]
      rcases hEsub_sing.eq_empty_or_singleton with h0 | ⟨c, hc⟩
      · rw [h0, convexHull_empty]; exact Set.subsingleton_empty
      · rw [hc, convexHull_singleton]; exact Set.subsingleton_singleton
    rcases hX_two with ⟨x, hx, y, hy, hxy⟩
    exact hxy (hPsub_sing (subset_convexHull ℝ (X : Set Plane) hx)
      (subset_convexHull ℝ (X : Set Plane) hy))
  set k : ℕ := Ef.card
  set pairs : Finset (Plane × Plane) := (Ef ×ˢ Ef).filter fun pq => pq.1 ≠ pq.2
  have hpairs_ne : pairs.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hEf_two
    exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨ha, hb⟩, hab⟩⟩
  let unitDir : Plane × Plane → Plane := fun pq => ‖pq.1 - pq.2‖⁻¹ • (pq.1 - pq.2)
  set Φ : Finset Plane := pairs.image unitDir
  have hΦ_ne : Φ.Nonempty := hpairs_ne.image _
  have hΦ_card : Φ.card ≤ k ^ 2 := by
    calc
      Φ.card ≤ pairs.card := Finset.card_image_le
      _ ≤ (Ef ×ˢ Ef).card := Finset.card_filter_le _ _
      _ = k ^ 2 := by rw [Finset.card_product, sq]
  have hΦ_unit : ∀ w ∈ Φ, ‖w‖ = 1 := by
    intro w hw
    rcases Finset.mem_image.1 hw with ⟨⟨a, b⟩, hab, rfl⟩
    have hne : a - b ≠ 0 := sub_ne_zero.2 (Finset.mem_filter.1 hab).2
    have hpos : 0 < ‖a - b‖ := norm_pos_iff.2 hne
    simp [unitDir, norm_smul, inv_mul_cancel₀ (ne_of_gt hpos)]
  have hΦ_sym : ∀ w ∈ Φ, -w ∈ Φ := by
    intro w hw
    rcases Finset.mem_image.1 hw with ⟨⟨a, b⟩, hab, rfl⟩
    have hmem := Finset.mem_filter.1 hab
    have hmem' : (b, a) ∈ pairs := Finset.mem_filter.2
      ⟨Finset.mem_product.2 ⟨(Finset.mem_product.1 hmem.1).2, (Finset.mem_product.1 hmem.1).1⟩,
        hmem.2.symm⟩
    refine Finset.mem_image.2 ⟨(b, a), hmem', ?_⟩
    simp only [unitDir, norm_sub_rev]
    rw [← smul_neg, neg_sub]
  -- Apply `(Ω2)` (`BoxBM`) and `a2Map` linear scaling to `W = a2Map '' (½ (U₀ - U₀))`
  set U₀ : Set (ℝ × ℝ) := BoxBM.unitSquareUnion S
  set W₀ : Set (ℝ × ℝ) := (2⁻¹ : ℝ) • (U₀ - U₀)
  set W : Set (ℝ × ℝ) := a2Map '' W₀
  have hW_meas : MeasurableSet W := by
    have hU₀_open : IsOpen U₀ := isOpen_biUnion fun p _ => (BoxBM.unitBox p).isOpen_toSet
    have hW₀_open : IsOpen W₀ := by
      have hsub_open : IsOpen (U₀ - U₀) := by
        rw [sub_eq_add_neg]; exact hU₀_open.add_right
      exact (Homeomorph.smulOfNeZero (2⁻¹ : ℝ) (by norm_num)).isOpenMap _ hsub_open
    have hbij : Function.Bijective a2Map :=
      ⟨a2Map_injective, LinearMap.surjective_of_injective a2Map_injective⟩
    let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      (LinearEquiv.ofBijective a2Map hbij).toContinuousLinearEquiv
    have heq : W = e '' W₀ := rfl
    rw [heq]
    exact (e.toHomeomorph.isOpenMap W₀ hW₀_open).measurableSet
  have hW_vol_ge : ENNReal.ofReal ((Real.sqrt 3 / 2) * (n : ℝ)) ≤ volume W := by
    have : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
      Measure.prod.instIsAddHaarMeasure _ _
    have h1 := Measure.addHaar_image_linearMap (volume : Measure (ℝ × ℝ)) a2Map W₀
    rw [det_a2Map, abs_of_pos (by positivity)] at h1
    have hBM := BoxBM.unitSquareUnion_symm_volume_le S
    rw [hScard] at hBM
    rw [show W = a2Map '' W₀ from rfl, h1, ENNReal.ofReal_mul (by positivity)]
    gcongr
  -- Show `(Ω4)`: every `(r cos θ, r sin θ) ∈ W` satisfies `r ≤ R(θ) = ½ (D * supCos θ + √3)`
  let Rfun : ℝ → ℝ := fun θ => (D * supCos Φ hΦ_ne θ + Real.sqrt 3) / 2
  have hRfun_cont : Continuous Rfun :=
    ((continuous_const.mul (continuous_supCos Φ hΦ_ne)).add continuous_const).div_const 2
  have hRfun_nn : ∀ θ, 0 ≤ Rfun θ := fun θ => by
    have h1 := supCos_nonneg hΦ_ne hΦ_sym θ
    have h2 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    dsimp [Rfun]; nlinarith only [hD_pos, h1, h2]
  have hW_radial : ∀ r > 0, ∀ θ ∈ Ioo (-Real.pi) Real.pi,
      (r * Real.cos θ, r * Real.sin θ) ∈ W → r ≤ Rfun θ := by
    intro r _ θ _ hmem
    rcases hmem with ⟨w0, ⟨d0, ⟨u0, hu0, v0, hv0, rfl⟩, rfl⟩, hEq⟩
    simp only [U₀, BoxBM.unitSquareUnion, mem_iUnion] at hu0 hv0
    rcases hu0 with ⟨p, hpS, hpBox⟩
    rcases hv0 with ⟨q, hqS, hqBox⟩
    set δ₁ : ℝ × ℝ := (u0.1 - (p.1 : ℝ), u0.2 - (p.2 : ℝ))
    set δ₂ : ℝ × ℝ := (v0.1 - (q.1 : ℝ), v0.2 - (q.2 : ℝ))
    have hδ₁_bnd : ‖ofPair (a2Map δ₁)‖ ≤ Real.sqrt 3 / 2 := by
      have hsq : ‖ofPair (a2Map δ₁)‖ ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by
        rw [norm_sq_ofPair, a2Map_norm_sq]
        have hx1 : -(1 / 2 : ℝ) < δ₁.1 := by dsimp [δ₁, BoxBM.unitBox, BoxBM.OpenBox.toSet] at hpBox ⊢; linarith [hpBox.1.1]
        have hx2 : δ₁.1 < 1 / 2 := by dsimp [δ₁, BoxBM.unitBox, BoxBM.OpenBox.toSet] at hpBox ⊢; linarith [hpBox.1.2]
        have hy1 : -(1 / 2 : ℝ) < δ₁.2 := by dsimp [δ₁, BoxBM.unitBox, BoxBM.OpenBox.toSet] at hpBox ⊢; linarith [hpBox.2.1]
        have hy2 : δ₁.2 < 1 / 2 := by dsimp [δ₁, BoxBM.unitBox, BoxBM.OpenBox.toSet] at hpBox ⊢; linarith [hpBox.2.2]
        have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        rw [h3]
        nlinarith only [hx1, hx2, hy1, hy2, sq_nonneg (δ₁.1 - δ₁.2), sq_nonneg (δ₁.1 + δ₁.2)]
      nlinarith only [hsq, norm_nonneg (ofPair (a2Map δ₁)), Real.sqrt_nonneg 3]
    have hδ₂_bnd : ‖ofPair (a2Map δ₂)‖ ≤ Real.sqrt 3 / 2 := by
      have hsq : ‖ofPair (a2Map δ₂)‖ ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by
        rw [norm_sq_ofPair, a2Map_norm_sq]
        have hx1 : -(1 / 2 : ℝ) < δ₂.1 := by dsimp [δ₂, BoxBM.unitBox, BoxBM.OpenBox.toSet] at hqBox ⊢; linarith [hqBox.1.1]
        have hx2 : δ₂.1 < 1 / 2 := by dsimp [δ₂, BoxBM.unitBox, BoxBM.OpenBox.toSet] at hqBox ⊢; linarith [hqBox.1.2]
        have hy1 : -(1 / 2 : ℝ) < δ₂.2 := by dsimp [δ₂, BoxBM.unitBox, BoxBM.OpenBox.toSet] at hqBox ⊢; linarith [hqBox.2.1]
        have hy2 : δ₂.2 < 1 / 2 := by dsimp [δ₂, BoxBM.unitBox, BoxBM.OpenBox.toSet] at hqBox ⊢; linarith [hqBox.2.2]
        have h3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        rw [h3]
        nlinarith only [hx1, hx2, hy1, hy2, sq_nonneg (δ₂.1 - δ₂.2), sq_nonneg (δ₂.1 + δ₂.2)]
      nlinarith only [hsq, norm_nonneg (ofPair (a2Map δ₂)), Real.sqrt_nonneg 3]
    set uθ : Plane := ofPair (Real.cos θ, Real.sin θ)
    have huθ_norm : ‖uθ‖ = 1 := by
      have hsq : ‖uθ‖ ^ 2 = 1 := by
        rw [norm_sq_ofPair]; linarith [Real.sin_sq_add_cos_sq θ]
      nlinarith only [hsq, norm_nonneg uθ]
    have hr_inner : r = inner ℝ (ofPair (r * Real.cos θ, r * Real.sin θ)) uθ := by
      rw [inner_ofPair]
      dsimp only
      have hsc := Real.sin_sq_add_cos_sq θ
      calc
        r = r * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by rw [hsc, mul_one]
        _ = r * Real.cos θ * Real.cos θ + r * Real.sin θ * Real.sin θ := by ring
    have hdecomp : ofPair (r * Real.cos θ, r * Real.sin θ) =
        (2⁻¹ : ℝ) • ((a2Vec p - a2Vec q) + (ofPair (a2Map δ₁) - ofPair (a2Map δ₂))) := by
      rw [← hEq]
      dsimp only
      have hu_eq : u0 = ((p.1 : ℝ), (p.2 : ℝ)) + δ₁ := by ext <;> dsimp [δ₁] <;> ring
      have hv_eq : v0 = ((q.1 : ℝ), (q.2 : ℝ)) + δ₂ := by ext <;> dsimp [δ₂] <;> ring
      have hsub_eq : u0 - v0 = (((p.1 : ℝ), (p.2 : ℝ)) - ((q.1 : ℝ), (q.2 : ℝ))) + (δ₁ - δ₂) := by
        rw [hu_eq, hv_eq]; abel
      rw [hsub_eq, map_smul, map_add, map_sub, map_sub, ofPair_smul, ofPair_add,
        ofPair_sub, ofPair_sub, a2Vec_eq_ofPair_a2Map, a2Vec_eq_ofPair_a2Map]
    -- Bound `⟪a2Vec p - a2Vec q, uθ⟫ ≤ D * supCos Φ hΦ_ne θ`
    obtain ⟨a, haE, ha_ge⟩ := exists_extreme_inner_ge hXne uθ (a2Vec p) (hS_to_X p hpS)
    obtain ⟨b, hbE, hb_ge⟩ := exists_extreme_inner_ge hXne (-uθ) (a2Vec q) (hS_to_X q hqS)
    have hdiff_le : inner ℝ (a2Vec p - a2Vec q) uθ ≤ inner ℝ (a - b) uθ := by
      rw [inner_sub_left, inner_sub_left]
      rw [inner_neg_right, inner_neg_right] at hb_ge
      linarith only [ha_ge, hb_ge]
    have hab_le : inner ℝ (a - b) uθ ≤ D * supCos Φ hΦ_ne θ := by
      by_cases hab : a = b
      · rw [hab, sub_self, inner_zero_left]
        exact mul_nonneg hD_pos.le (supCos_nonneg hΦ_ne hΦ_sym θ)
      · have hwΦ : unitDir (a, b) ∈ Φ := Finset.mem_image.2
          ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_product.2
            ⟨hEfin.mem_toFinset.2 haE, hEfin.mem_toFinset.2 hbE⟩, hab⟩, rfl⟩
        have hdot_le : inner ℝ (unitDir (a, b)) uθ ≤ supCos Φ hΦ_ne θ := by
          rw [inner_plane_eq]
          exact Finset.le_sup' (f := fun w : Plane => w 0 * Real.cos θ + w 1 * Real.sin θ) hwΦ
        have hnab_pos : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
        have hnab_le : ‖a - b‖ ≤ D := by
          rw [← dist_eq_norm]
          exact Metric.dist_le_diam_of_mem X.finite_toSet.isBounded (hEsub haE) (hEsub hbE)
        have hscale : inner ℝ (a - b) uθ = ‖a - b‖ * inner ℝ (unitDir (a, b)) uθ := by
          dsimp [unitDir]
          rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hnab_pos), one_mul]
        rw [hscale]
        by_cases hneg : inner ℝ (unitDir (a, b)) uθ ≤ 0
        · exact (mul_nonpos_of_nonneg_of_nonpos hnab_pos.le hneg).trans
            (mul_nonneg hD_pos.le (supCos_nonneg hΦ_ne hΦ_sym θ))
        · push Not at hneg
          exact (mul_le_mul_of_nonneg_left hdot_le hnab_pos.le).trans
            (mul_le_mul_of_nonneg_right hnab_le (supCos_nonneg hΦ_ne hΦ_sym θ))
    have hδ_inner : inner ℝ (ofPair (a2Map δ₁) - ofPair (a2Map δ₂)) uθ ≤ Real.sqrt 3 := by
      have hcs := real_inner_le_norm (ofPair (a2Map δ₁) - ofPair (a2Map δ₂)) uθ
      rw [huθ_norm, mul_one] at hcs
      have htri : ‖ofPair (a2Map δ₁) - ofPair (a2Map δ₂)‖ ≤
          ‖ofPair (a2Map δ₁)‖ + ‖ofPair (a2Map δ₂)‖ := norm_sub_le _ _
      linarith only [hcs, htri, hδ₁_bnd, hδ₂_bnd]
    rw [hr_inner, hdecomp, real_inner_smul_left, inner_add_left]
    dsimp [Rfun]
    linarith only [hdiff_le, hab_le, hδ_inner]
  -- Combine `(Ω2)` and `(Ω3)` in real inequalities
  have hpolar_enn := volume_le_polar_integral hW_meas hRfun_cont hRfun_nn hW_radial
  have hvol_chain : ENNReal.ofReal ((Real.sqrt 3 / 2) * (n : ℝ)) ≤
      ENNReal.ofReal ((1 / 2) * ∫ θ in Ioo (-Real.pi) Real.pi, Rfun θ ^ 2) :=
    hW_vol_ge.trans hpolar_enn
  have harea_le : (Real.sqrt 3 / 2) * (n : ℝ) ≤
      (1 / 2) * ∫ θ in Ioo (-Real.pi) Real.pi, Rfun θ ^ 2 := by
    have hnn : 0 ≤ (1 / 2) * ∫ θ in Ioo (-Real.pi) Real.pi, Rfun θ ^ 2 := by
      refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioo fun θ _ => sq_nonneg _)
    exact (ENNReal.ofReal_le_ofReal_iff hnn).1 hvol_chain
  -- Expand `∫ Rfun(θ)²` using `supCos ≤ 1` and `(Ω5)`
  have hc_cont : Continuous (supCos Φ hΦ_ne) := continuous_supCos Φ hΦ_ne
  have hint_c : IntegrableOn (supCos Φ hΦ_ne) (Ioo (-Real.pi) Real.pi) volume :=
    hc_cont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  have hint_c2 : IntegrableOn (fun θ => (supCos Φ hΦ_ne θ) ^ 2) (Ioo (-Real.pi) Real.pi) volume :=
    (hc_cont.pow 2).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioo_subset_Icc_self
  have hint_const : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo (-Real.pi) Real.pi) volume :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hvol_2pi : ∫ _θ in Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), smul_eq_mul, mul_one]; ring
  have hint_c_le : ∫ θ in Ioo (-Real.pi) Real.pi, supCos Φ hΦ_ne θ ≤ 2 * Real.pi := by
    rw [← hvol_2pi]
    exact setIntegral_mono_on hint_c hint_const measurableSet_Ioo fun θ _ =>
      supCos_le_one hΦ_ne hΦ_unit θ
  have hint_R_expand : ∫ θ in Ioo (-Real.pi) Real.pi, Rfun θ ^ 2 =
      (D ^ 2 / 4) * (∫ θ in Ioo (-Real.pi) Real.pi, (supCos Φ hΦ_ne θ) ^ 2) +
      (D * Real.sqrt 3 / 2) * (∫ θ in Ioo (-Real.pi) Real.pi, supCos Φ hΦ_ne θ) +
      (3 / 4) * (2 * Real.pi) := by
    have hpt : (fun θ => Rfun θ ^ 2) =
        (fun θ => ((D ^ 2 / 4) * (supCos Φ hΦ_ne θ) ^ 2 +
          (D * Real.sqrt 3 / 2) * supCos Φ hΦ_ne θ) + (3 / 4) * (1 : ℝ)) := by
      ext θ
      dsimp [Rfun]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith only [h3]
    have hint1 : IntegrableOn (fun θ => (D ^ 2 / 4) * (supCos Φ hΦ_ne θ) ^ 2)
        (Ioo (-Real.pi) Real.pi) volume := hint_c2.const_mul (D ^ 2 / 4)
    have hint2 : IntegrableOn (fun θ => (D * Real.sqrt 3 / 2) * supCos Φ hΦ_ne θ)
        (Ioo (-Real.pi) Real.pi) volume := hint_c.const_mul (D * Real.sqrt 3 / 2)
    have hint12 : IntegrableOn (fun θ => (D ^ 2 / 4) * (supCos Φ hΦ_ne θ) ^ 2 +
        (D * Real.sqrt 3 / 2) * supCos Φ hΦ_ne θ) (Ioo (-Real.pi) Real.pi) volume :=
      hint1.add hint2
    have hint3 : IntegrableOn (fun _ : ℝ => (3 / 4 : ℝ) * (1 : ℝ))
        (Ioo (-Real.pi) Real.pi) volume := hint_const.const_mul (3 / 4)
    rw [hpt, integral_add hint12 hint3, integral_add hint1 hint2,
      integral_const_mul, integral_const_mul, integral_const_mul, hvol_2pi]
  -- First derive a coarse lower bound `M ≥ M_thresh` from `n ≥ 4 * M_thresh + 20`
  have hM_ge_thresh : M_thresh ≤ M := by
    have hc2_le : ∫ θ in Ioo (-Real.pi) Real.pi, (supCos Φ hΦ_ne θ) ^ 2 ≤ 2 * Real.pi := by
      rw [← hvol_2pi]
      refine setIntegral_mono_on hint_c2 hint_const measurableSet_Ioo fun θ _ => ?_
      have h0 := supCos_nonneg hΦ_ne hΦ_sym θ
      have h1 := supCos_le_one hΦ_ne hΦ_unit θ
      nlinarith only [h0, h1]
    have hR_coarse : (1 / 2) * ∫ θ in Ioo (-Real.pi) Real.pi, Rfun θ ^ 2 ≤
        (Real.pi / 4) * (D + Real.sqrt 3) ^ 2 := by
      rw [hint_R_expand]
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hD2_nn : 0 ≤ D ^ 2 / 4 := by positivity
      have hDs_nn : 0 ≤ D * Real.sqrt 3 / 2 := by positivity
      have hstep : (D ^ 2 / 4) * (∫ θ in Ioo (-Real.pi) Real.pi, (supCos Φ hΦ_ne θ) ^ 2) +
          (D * Real.sqrt 3 / 2) * (∫ θ in Ioo (-Real.pi) Real.pi, supCos Φ hΦ_ne θ) +
          (3 / 4) * (2 * Real.pi) ≤
          (D ^ 2 / 4) * (2 * Real.pi) + (D * Real.sqrt 3 / 2) * (2 * Real.pi) +
          (3 / 4) * (2 * Real.pi) := by
        nlinarith only [hD2_nn, hDs_nn, hc2_le, hint_c_le]
      have halg : (1 / 2) * ((D ^ 2 / 4) * (2 * Real.pi) + (D * Real.sqrt 3 / 2) * (2 * Real.pi) +
          (3 / 4) * (2 * Real.pi)) = (Real.pi / 4) * (D + Real.sqrt 3) ^ 2 := by
        have : (D + Real.sqrt 3) ^ 2 = D ^ 2 + 2 * D * Real.sqrt 3 + 3 := by nlinarith only [h3]
        rw [this]; ring
      linarith only [hstep, halg]
    have hpi_le : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hpi_nn : 0 ≤ Real.pi := Real.pi_pos.le
    have hsqrt3_ge : (1.5 : ℝ) ≤ Real.sqrt 3 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hsq_bnd : (D + Real.sqrt 3) ^ 2 ≤ 2 * D ^ 2 + 6 := by
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      nlinarith only [h3, sq_nonneg (D - Real.sqrt 3)]
    have hn_le_M : (3 / 4 : ℝ) * (n : ℝ) ≤ 2 * (M : ℝ) + 6 := by
      rw [← hM_eq]
      have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have h1 : (3 / 4 : ℝ) * (n : ℝ) ≤ (Real.sqrt 3 / 2) * (n : ℝ) := by
        nlinarith only [hn_nn, hsqrt3_ge]
      have h2 : (Real.pi / 4) * (D + Real.sqrt 3) ^ 2 ≤ 2 * D ^ 2 + 6 := by
        nlinarith only [hpi_le, hpi_nn, hsq_bnd, sq_nonneg (D + Real.sqrt 3)]
      linarith only [h1, harea_le, hR_coarse, h2]
    have hnM_R : (4 * (M_thresh : ℝ) + 20) ≤ (n : ℝ) := by exact_mod_cast hnM
    have hMR : (M_thresh : ℝ) ≤ (M : ℝ) := by linarith only [hn_le_M, hnM_R]
    exact_mod_cast hMR
  -- Now combine `(Ω1)` + `(Ω5)` to get `M ≤ 144² * k⁸`
  have hdef_c2 := integral_supCos_sq_le hΦ_ne hΦ_unit hΦ_sym
  have hOm1 : (Real.pi / 4) * D ^ 2 ≤ (Real.sqrt 3 / 2) * (n : ℝ) := by
    rw [hD_eq]; exact pi_div_four_mul_minDiam_sq_le n
  have hN_pos : (0 : ℝ) < (Φ.card : ℝ) := Nat.cast_pos.2 hΦ_ne.card_pos
  have hcancel : (Real.pi * D ^ 2) / (72 * (Φ.card : ℝ) ^ 2) ≤
      (Real.pi * Real.sqrt 3 / 2) * D + (3 * Real.pi / 4) := by
    have h1 : (Real.pi / 4) * D ^ 2 ≤
        (1 / 2) * ((D ^ 2 / 4) * (2 * Real.pi - Real.pi / (9 * (Φ.card : ℝ) ^ 2)) +
          (D * Real.sqrt 3 / 2) * (2 * Real.pi) + (3 / 4) * (2 * Real.pi)) := by
      have hD2 : 0 ≤ D ^ 2 / 4 := by positivity
      have hDs : 0 ≤ D * Real.sqrt 3 / 2 := by positivity
      have hstep : (D ^ 2 / 4) * (∫ θ in Ioo (-Real.pi) Real.pi, (supCos Φ hΦ_ne θ) ^ 2) +
          (D * Real.sqrt 3 / 2) * (∫ θ in Ioo (-Real.pi) Real.pi, supCos Φ hΦ_ne θ) +
          (3 / 4) * (2 * Real.pi) ≤
          (D ^ 2 / 4) * (2 * Real.pi - Real.pi / (9 * (Φ.card : ℝ) ^ 2)) +
          (D * Real.sqrt 3 / 2) * (2 * Real.pi) + (3 / 4) * (2 * Real.pi) := by
        nlinarith only [hD2, hDs, hdef_c2, hint_c_le]
      rw [hint_R_expand] at harea_le
      linarith only [hOm1, harea_le, hstep]
    have h2 : (1 / 2) * ((D ^ 2 / 4) * (2 * Real.pi - Real.pi / (9 * (Φ.card : ℝ) ^ 2)) +
        (D * Real.sqrt 3 / 2) * (2 * Real.pi) + (3 / 4) * (2 * Real.pi)) =
        (Real.pi / 4) * D ^ 2 - (Real.pi * D ^ 2) / (72 * (Φ.card : ℝ) ^ 2) +
        (Real.pi * Real.sqrt 3 / 2) * D + (3 * Real.pi / 4) := by ring
    linarith only [h1, h2]
  have hD_le_144N2 : D ≤ 144 * (Φ.card : ℝ) ^ 2 := by
    have hsqrt3_le : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hstep1 : D ^ 2 / (72 * (Φ.card : ℝ) ^ 2) ≤ 2 * D := by
      have hpi : Real.pi * (D ^ 2 / (72 * (Φ.card : ℝ) ^ 2)) ≤ Real.pi * (2 * D) := by
        have hrhs : (Real.pi * Real.sqrt 3 / 2) * D + (3 * Real.pi / 4) ≤ Real.pi * (2 * D) := by
          have hlin : (Real.sqrt 3 / 2) * D + 3 / 4 ≤ 2 * D := by
            nlinarith only [hsqrt3_le, hD_ge_one]
          nlinarith only [Real.pi_pos, hlin]
        have hlhs : Real.pi * (D ^ 2 / (72 * (Φ.card : ℝ) ^ 2)) =
            (Real.pi * D ^ 2) / (72 * (Φ.card : ℝ) ^ 2) := by ring
        linarith only [hcancel, hrhs, hlhs]
      exact le_of_mul_le_mul_left hpi Real.pi_pos
    have hstep2 : D ^ 2 ≤ 144 * (Φ.card : ℝ) ^ 2 * D := by
      have hden : 0 < 72 * (Φ.card : ℝ) ^ 2 := by positivity
      have hmul := (div_le_iff₀ hden).1 hstep1
      linarith only [hmul]
    nlinarith only [hstep2, hD_pos]
  have hM_le_k8 : M ≤ 144 ^ 2 * k ^ 8 := by
    have hNk : (Φ.card : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast hΦ_card
    have hD_le_k4 : D ≤ 144 * (k : ℝ) ^ 4 := by
      have hsq : (Φ.card : ℝ) ^ 2 ≤ ((k : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hNk 2
      have hk4 : ((k : ℝ) ^ 2) ^ 2 = (k : ℝ) ^ 4 := by ring
      linarith only [hD_le_144N2, hsq, hk4]
    have hM_R : (M : ℝ) ≤ (144 ^ 2 * k ^ 8 : ℕ) := by
      rw [← hM_eq]
      have hsq : D ^ 2 ≤ (144 * (k : ℝ) ^ 4) ^ 2 := pow_le_pow_left₀ hD_pos.le hD_le_k4 2
      push_cast
      linarith only [hsq, show (144 * (k : ℝ) ^ 4) ^ 2 = 144 ^ 2 * (k : ℝ) ^ 8 by ring]
    exact_mod_cast hM_R
  -- Compare `M ≤ 144² k⁸` against `r_{A₂}(M)⁹ ≤ Cdiv · M` using pure integer 72nd powers
  have hr9 : (EisensteinInt.normFinset M).card ^ 9 ≤ Cdiv * M := hCdiv M hM_pos
  have hr_lt_k : (EisensteinInt.normFinset M).card < k := by
    by_contra hge
    have hk_le : k ≤ (EisensteinInt.normFinset M).card := not_lt.1 hge
    have hM9 : M ^ 9 ≤ 144 ^ 18 * k ^ 72 := by
      calc
        M ^ 9 ≤ (144 ^ 2 * k ^ 8) ^ 9 := Nat.pow_le_pow_left hM_le_k8 9
        _ = 144 ^ 18 * k ^ 72 := by ring
    have hr72 : (EisensteinInt.normFinset M).card ^ 72 ≤ Cdiv ^ 8 * M ^ 8 := by
      calc
        (EisensteinInt.normFinset M).card ^ 72
          = ((EisensteinInt.normFinset M).card ^ 9) ^ 8 := by ring
        _ ≤ (Cdiv * M) ^ 8 := Nat.pow_le_pow_left hr9 8
        _ = Cdiv ^ 8 * M ^ 8 := by rw [mul_pow]
    have hstrict : 144 ^ 18 * Cdiv ^ 8 < M := by omega
    have hcontra1 : 144 ^ 18 * k ^ 72 < M ^ 9 := by
      calc
        144 ^ 18 * k ^ 72
          ≤ 144 ^ 18 * (EisensteinInt.normFinset M).card ^ 72 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk_le 72)
        _ ≤ 144 ^ 18 * (Cdiv ^ 8 * M ^ 8) := Nat.mul_le_mul_left _ hr72
        _ = (144 ^ 18 * Cdiv ^ 8) * M ^ 8 := by rw [mul_assoc]
        _ < M * M ^ 8 := Nat.mul_lt_mul_of_pos_right hstrict (Nat.pow_pos hM_pos)
        _ = M ^ 9 := by ring
    omega
  -- Pigeonhole: some extreme point `u ∈ Ef ⊆ X ∩ frontier (conv X)` has NO diametral partner!
  have hdiam_lt : (diamPaired X).card < Ef.card :=
    (card_diamPaired_le_normFinset hXsub hM_eq).trans_lt hr_lt_k
  have hnot_sub : ¬ Ef ⊆ diamPaired X := fun hsub =>
    not_le_of_gt hdiam_lt (Finset.card_le_card hsub)
  obtain ⟨u, huEf, hu_not_diam⟩ := Finset.not_subset.1 hnot_sub
  have huE : u ∈ P.extremePoints ℝ := hEfin.mem_toFinset.1 huEf
  have huX : u ∈ X := hEsub huE
  have hu_fr : u ∈ frontier P := mem_frontier_of_mem_extremePoints huE
  -- Apply `exists_diam_partner_of_frontier` (`Release.lean`) to conclude `h n = ⊤`!
  by_contra hne_top
  have hfin : h n < ⊤ := lt_top_iff_ne_top.2 hne_top
  have hncol : ¬ Collinear ℝ (X : Set Plane) := not_collinear_of_isMinimiser hn4 hXmin
  obtain ⟨w, hwX, hdw⟩ := exists_diam_partner_of_frontier (by omega) hfin hXmin hncol huX hu_fr
  exact hu_not_diam (Finset.mem_filter.2 ⟨huX, w, hwX, hdw⟩)

end Erdos103
