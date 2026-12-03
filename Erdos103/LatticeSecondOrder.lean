module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Bridge
public import Erdos103.Lattice
public import Erdos103.BezdekFodor8
public import Erdos103.VoronoiPacking
public import Erdos103.HullDefectScaling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Universal Second-Order Collapse for Unit-Separated Planar Lattices

Self-contained `sorry`-free Lean 4 formalization (zero `BoxBM`, zero 2D `volume` bridge) of the
universal one-sided $O(n^{-1/6})$ upper bound (`limsup ≤ 0`) on the second-order diameter defect
for finite subsets of **every** nondegenerate (full-rank) unit-separated planar lattice basis
$\Lambda = \mathbb{Z} v_1 + \mathbb{Z} v_2 \subset \mathbb{R}^2$ (where every nonzero integer
combination satisfies `‖a • v₁ + b • v₂‖ ≥ 1`; degenerate collinear `covolume = 0` bases are
handled separately in `SecondOrderBounds.lean` and `SharpOffLatticeAndStability.lean`).

## Main Results
1. **Pure-1D `w'³` Jump-Telescoping Cubic Isodiametric Deficit (`polyArea_isodiametric_cubic_deficit`):**
   Reusing `WidthPartition` and `two_mul_polyArea_le_half_sum_width_integral` from
   `Erdos103.HullDefectScaling` (no 2D strips or measure bridge), for every convex $m$-gon
   $P : \mathrm{CyclicPoly}\, E\, m$ of diameter $\le D$ ($D > 0$),
   $$\frac{1}{48 D} \sum_{i : \mathrm{Fin}\, m} \ell_i^3 \le \frac{\pi}{4} D^2 - \mathrm{polyArea}\, P.$$
   *(Quantitative polygonal refinement of Bieberbach 1915, parallel to classical circular-cap area
   deficits $\ell^3/(12 D)$ and Maggi–Ponsiglione–Pratelli 2014.)*
2. **Exact Lattice Triangle Pick's Theorem (`card_zTriangle_pick`, Pick 1899):**
   Proved via unimodular coset reduction (`|Q(p,q) ∩ ℤ²| = det(p,q)`), Bézout boundary counts, and
   centrally-symmetric parallelogram involution $z \mapsto p + q - z$ (zero bounding-box casework).
3. **Convex Lattice Polygon Pick Upper Bound (`card_convex_lattice_le_pick`, Pick 1899):**
   Fan-triangulation indicator telescoping around $P.v\, 0$ (using the pure-algebraic slope ordering
   $\sigma(w) = \langle w, u_1 \rangle / \det_2(u_1, w)$) yields
   $$|S| \le \frac{\mathrm{polyArea}\, P}{\mathrm{covolume}\, v_1\, v_2}
     + \frac{1}{2} \sum_{i : \mathrm{Fin}\, m} g_i + 1.$$
4. **Uniform Universal Lattice Second-Order Bound (`card_lattice_subset_le_isodiametric_plus_two_thirds`):**
   Combining Pick (1899) with the cubic isodiametric area deficit yields a **signed boundary
   correction** $\sum_{i : \mathrm{Fin}\, m} (\frac{1}{2} g_i - \frac{\|u_i\|^3}{96 D} g_i^3)$
   (note that the raw unsigned boundary count $\sum_i g_i$ can be linear $\Theta(D)$ on thin
   lattice rectangles and is *not* $O(D^{2/3})$). For $\mathrm{covolume} \le 2$, splitting edges at
   primitive-vector scale $R_0 = 2^K \in [D^{1/3}, 2 D^{1/3})$ bounds the signed sum by
   $O(D^{2/3})$: long-primitive edges ($\|u_i\| \ge R_0$) drop the negative cubic term and use
   $\frac{1}{2} g_i \le \ell_i / (2 R_0)$ with perimeter $\le \pi D$, while short-primitive edges
   ($\|u_i\| < R_0$) use pointwise optimization $\frac{1}{2} x - a x^3 \le (3 \sqrt{6 a})^{-1}$
   summed over dyadic shells (counted by an elementary $1/2$-grid injection without 2D measure).
   Together with the separate collinear branch $|S| \le D + 1$, the large-covolume branch
   $\mathrm{covolume} > 2$, and `Lattice.sqrt_three_div_two_le_covolume`, for **every**
   nondegenerate (full-rank) unit-separated planar lattice basis $\Lambda$ and every finite
   $S \subset \Lambda$ of diameter $\le D$ ($D \ge 1$):
   $$|S| \le \frac{\pi}{2 \sqrt{3}} D^2 + 4000 \, D^{2/3}.$$
   *(Related in theme to classical convex lattice-polygon geometry of Jarník 1926, Andrews 1963,
   Bárány–Prodromou 2006, and Bárány 2008, while bounding the signed Pick-minus-cubic-deficit sum
   directly with an explicit uniform constant across all nondegenerate unit-separated planar lattice
   bases.)*
5. **Universal Lattice Second-Order Defect Collapse (`lattice_configSecondOrderDefect_le` &
   `not_lattice_minimiser_of_secondOrderDefect_ge`):**
   For every nondegenerate (full-rank) unit-separated planar lattice basis $\Lambda$ and every
   finite $S \subset \Lambda$ with $|S| \ge 2$,
   $$c(S) := \sqrt{\frac{2 \sqrt{3}}{\pi} |S|} - \mathrm{diam}(S) \le 4500 \, |S|^{-1/6},$$
   so one-sided $\limsup c(S_n) \le 0$ uniformly across all full-rank unit-separated planar lattice
   bases. Consequently, any lower bound `secondOrderDefect n ≥ δ > 0` for $n > (4500 / \delta)^6$
   unconditionally rules out congruence of any $n$-point minimiser to a subset of **any** full-rank
   unit-separated planar lattice (including $A_2$, cf. Schürmann 2002) without assuming `h n < ⊤`.
-/

open MeasureTheory Set
open scoped BigOperators Real Classical

@[expose] public section

namespace Erdos103

open Erdos103.BezdekFodor8
open Erdos103.VoronoiPacking

/-! ### 1. Pure-1D `w'³` Jump-Telescoping Cubic Isodiametric Deficit -/

private lemma cube_sub_ge_quarter_sub_cube {a b : ℝ} (h : a ≤ b) :
    (b - a) ^ 3 / 4 ≤ b ^ 3 - a ^ 3 := by
  have h1 : b ^ 3 - a ^ 3 - (b - a) ^ 3 / 4 = (3 / 4 : ℝ) * (b - a) * (a + b) ^ 2 := by ring
  have h2 : 0 ≤ (3 / 4 : ℝ) * (b - a) * (a + b) ^ 2 := by
    have : 0 ≤ b - a := sub_nonneg.2 h
    positivity
  linarith

private lemma sum_cube_le_cube_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 3 ≤ (∑ i ∈ s, f i) ^ 3 := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith only [hfa, hfs, hih, sq_nonneg (f a), sq_nonneg (∑ i ∈ s, f i)]

private lemma widthPartition_fin_sum_sub {N : ℕ} (f : Fin (N + 1) → ℝ) :
    ∑ k : Fin N, (f k.succ - f k.castSucc) = f (Fin.last N) - f 0 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp_rw [Fin.succ_castSucc]
    rw [ih (fun k => f k.castSucc)]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    ring

private lemma widthPartition_inner_tVec_self (θ : ℝ) : inner ℝ (tVec θ) (tVec θ) = 1 := by
  rw [inner_plane_eq]
  simp only [tVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  have := Real.sin_sq_add_cos_sq θ
  nlinarith

/-- Cyclic predecessor index on `Fin r` (`0 ↦ r - 1`, `k + 1 ↦ k`). -/
private def cycPrevFin {r : ℕ} (hr : 0 < r) (k : Fin r) : Fin r :=
  if h : k.1 = 0 then ⟨r - 1, by omega⟩ else ⟨k.1 - 1, by omega⟩

private lemma cycPrevFin_val_zero {r : ℕ} (hr : 0 < r) {k : Fin r} (hk : k.1 = 0) :
    (cycPrevFin hr k).1 = r - 1 := by
  simp [cycPrevFin, hk]

private lemma cycPrevFin_val_ne_zero {r : ℕ} (hr : 0 < r) {k : Fin r} (hk : k.1 ≠ 0) :
    (cycPrevFin hr k).1 = k.1 - 1 := by
  simp [cycPrevFin, hk]

private lemma cycPrevFin_bijective {r : ℕ} (hr : 0 < r) : Function.Bijective (cycPrevFin hr) := by
  refine ⟨?_, ?_⟩
  · intro a b hab
    dsimp only [cycPrevFin] at hab
    split_ifs at hab with ha hb hb
    · exact Fin.ext (by omega)
    · exfalso; have := congrArg Fin.val hab; dsimp at this; omega
    · exfalso; have := congrArg Fin.val hab; dsimp at this; omega
    · exact Fin.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
  · intro b
    by_cases hb : b.1 + 1 < r
    · refine ⟨⟨b.1 + 1, hb⟩, ?_⟩
      dsimp only [cycPrevFin]
      have hne : b.1 + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte]
      exact Fin.ext (by simp)
    · refine ⟨⟨0, hr⟩, ?_⟩
      dsimp only [cycPrevFin]
      simp only [↓reduceDIte]
      exact Fin.ext (by dsimp; omega)

/-- **Pure-1D `w'³` Jump-Telescoping Cubic Isodiametric Deficit:**
For every convex `m`-gon `P : CyclicPoly E m` (`3 ≤ m`) of diameter `≤ D` (`0 < D`),
`(1 / (48 * D)) * ∑ i : Fin m, dist (P.v i) (P.v (cyclicNext _ i)) ^ 3 ≤ (π / 4) * D ^ 2 - polyArea P`. -/
theorem polyArea_isodiametric_cubic_deficit {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    {D : ℝ} (hD : 0 < D) (hdiam : ∀ x ∈ E, ∀ y ∈ E, dist x y ≤ D) :
    (1 / (48 * D)) * ∑ i : Fin m, dist (P.v i) (P.v (cyclicNext (by have := P.hm; omega) i)) ^ 3 ≤
      (Real.pi / 4) * D ^ 2 - polyArea P := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  obtain ⟨W⟩ := exists_widthPartition P
  have hr0 : 0 < W.r := by have := W.hr_ge2; omega
  let d : Fin W.r → Plane := fun k =>
    P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iNeg k))
  have hd_norm : ∀ k : Fin W.r, ‖d k‖ ≤ D := fun k => by
    dsimp only [d]
    rw [← dist_eq_norm]
    exact hdiam _ (P.v_mem _) _ (P.v_mem _)
  -- Step 1: `(π / 4) D² - polyArea P ≥ (1 / 4) * ∑ k, ∫_{β_k}^{β_{k+1}} ⟨d k, tVec θ⟩² dθ`.
  have hmain := two_mul_polyArea_le_half_sum_width_integral P W
  have hcont_u : ∀ k : Fin W.r, Continuous (fun θ => inner ℝ (d k) (uVec θ)) := fun k => by
    have : (fun θ => inner ℝ (d k) (uVec θ)) = fun θ => d k 0 * Real.cos θ + d k 1 * Real.sin θ := by
      ext θ; rw [inner_plane_eq]; simp [uVec]
    rw [this]
    exact (continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)
  have hcont_t : ∀ k : Fin W.r, Continuous (fun θ => inner ℝ (d k) (tVec θ)) := fun k => by
    have : (fun θ => inner ℝ (d k) (tVec θ)) =
        fun θ => d k 0 * (-Real.sin θ) + d k 1 * Real.cos θ := by
      ext θ; rw [inner_plane_eq]; simp [tVec]
    rw [this]
    exact (continuous_const.mul Real.continuous_sin.neg).add (continuous_const.mul Real.continuous_cos)
  have hstep1_arc : ∀ k : Fin W.r,
      (∫ θ in W.β k.castSucc..W.β k.succ,
        (inner ℝ (d k) (uVec θ) ^ 2 - inner ℝ (d k) (tVec θ) ^ 2)) ≤
      D ^ 2 * (W.β k.succ - W.β k.castSucc) -
        ∫ θ in W.β k.castSucc..W.β k.succ, inner ℝ (d k) (tVec θ) ^ 2 := by
    intro k
    have hab : W.β k.castSucc ≤ W.β k.succ := (W.hβ_strict Fin.castSucc_lt_succ).le
    have hcu2 : Continuous (fun θ => inner ℝ (d k) (uVec θ) ^ 2) := (hcont_u k).pow 2
    have hct2 : Continuous (fun θ => inner ℝ (d k) (tVec θ) ^ 2) := (hcont_t k).pow 2
    rw [intervalIntegral.integral_sub
      (hcu2.intervalIntegrable (μ := volume) _ _)
      (hct2.intervalIntegrable (μ := volume) _ _)]
    have hle : ∫ θ in W.β k.castSucc..W.β k.succ, inner ℝ (d k) (uVec θ) ^ 2 ≤
        ∫ _ in W.β k.castSucc..W.β k.succ, D ^ 2 := by
      refine intervalIntegral.integral_mono_on hab
        (hcu2.intervalIntegrable (μ := volume) _ _)
        (intervalIntegrable_const (μ := volume)) ?_
      intro θ _
      have hcs : |inner ℝ (d k) (uVec θ)| ≤ D := by
        calc |inner ℝ (d k) (uVec θ)|
            ≤ ‖d k‖ * ‖uVec θ‖ := abs_real_inner_le_norm _ _
          _ = ‖d k‖ := by rw [norm_uVec, mul_one]
          _ ≤ D := hd_norm k
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rwa [sq_abs] at hsq
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle
    linarith
  have htel_β : ∑ k : Fin W.r, (W.β k.succ - W.β k.castSucc) = Real.pi := by
    rw [widthPartition_fin_sum_sub W.β, W.hβ0, W.hβlast]; ring
  have harea_w' :
      (1 / 4 : ℝ) * ∑ k : Fin W.r,
        ∫ θ in W.β k.castSucc..W.β k.succ, inner ℝ (d k) (tVec θ) ^ 2 ≤
      (Real.pi / 4) * D ^ 2 - polyArea P := by
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => hstep1_arc k
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, htel_β] at hsum
    have hmain' : 2 * polyArea P ≤
        (1 / 2 : ℝ) * ∑ k : Fin W.r,
          ∫ θ in W.β k.castSucc..W.β k.succ,
            (inner ℝ (d k) (uVec θ) ^ 2 - inner ℝ (d k) (tVec θ) ^ 2) := hmain
    linarith
  -- Step 2: FTC on `F_k(θ) = ⟨d k, tVec θ⟩³` gives
  -- `⟨d k, tVec (β k)⟩³ - ⟨d k, tVec (β (k+1))⟩³ ≤ 3 * D * ∫_{β_k}^{β_{k+1}} ⟨d k, tVec θ⟩² dθ`.
  have hftc_arc : ∀ k : Fin W.r,
      inner ℝ (d k) (tVec (W.β k.castSucc)) ^ 3 - inner ℝ (d k) (tVec (W.β k.succ)) ^ 3 ≤
      3 * D * ∫ θ in W.β k.castSucc..W.β k.succ, inner ℝ (d k) (tVec θ) ^ 2 := by
    intro k
    have hab : W.β k.castSucc ≤ W.β k.succ := (W.hβ_strict Fin.castSucc_lt_succ).le
    have hderiv : ∀ θ ∈ Set.uIcc (W.β k.castSucc) (W.β k.succ),
        HasDerivAt (fun φ => inner ℝ (d k) (tVec φ) ^ 3)
          (-3 * inner ℝ (d k) (uVec θ) * inner ℝ (d k) (tVec θ) ^ 2) θ := fun θ _ => by
      have h1 := (hasDerivAt_inner_tVec (d k) θ).pow 3
      convert h1 using 1; ring
    have hint_f' : IntervalIntegrable
        (fun θ => -3 * inner ℝ (d k) (uVec θ) * inner ℝ (d k) (tVec θ) ^ 2)
        volume (W.β k.castSucc) (W.β k.succ) :=
      (((continuous_const.mul (hcont_u k)).mul ((hcont_t k).pow 2))).intervalIntegrable
        (μ := volume) _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_f'
    have hlb : ∫ θ in W.β k.castSucc..W.β k.succ, (-3 * D) * inner ℝ (d k) (tVec θ) ^ 2 ≤
        ∫ θ in W.β k.castSucc..W.β k.succ,
          -3 * inner ℝ (d k) (uVec θ) * inner ℝ (d k) (tVec θ) ^ 2 := by
      refine intervalIntegral.integral_mono_on hab
        ((continuous_const.mul ((hcont_t k).pow 2)).intervalIntegrable (μ := volume) _ _)
        hint_f' ?_
      intro θ _
      have hu_le : inner ℝ (d k) (uVec θ) ≤ D := by
        calc inner ℝ (d k) (uVec θ)
            ≤ |inner ℝ (d k) (uVec θ)| := le_abs_self _
          _ ≤ ‖d k‖ * ‖uVec θ‖ := abs_real_inner_le_norm _ _
          _ = ‖d k‖ := by rw [norm_uVec, mul_one]
          _ ≤ D := hd_norm k
      have hsq : 0 ≤ inner ℝ (d k) (tVec θ) ^ 2 := sq_nonneg _
      nlinarith only [hu_le, hsq]
    rw [intervalIntegral.integral_const_mul] at hlb
    linarith
  -- Step 3: Cyclic re-indexing of the boundary cubes `a_k = w'_k(β_k)` vs `b_k = w'_{prev k}(β_k)`.
  let leftVal : Fin W.r → ℝ := fun k => inner ℝ (d k) (tVec (W.β k.castSucc))
  let rightVal : Fin W.r → ℝ := fun k => inner ℝ (d k) (tVec (W.β k.succ))
  have hcyc_eq :
      ∑ k : Fin W.r, (leftVal k ^ 3 - rightVal k ^ 3) =
      ∑ k : Fin W.r, (leftVal k ^ 3 - rightVal (cycPrevFin hr0 k) ^ 3) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    congr 1
    exact (Fintype.sum_bijective (cycPrevFin hr0) (cycPrevFin_bijective hr0) _ _ (fun _ => rfl)).symm
  -- Step 4: Identify each jump `J_k = leftVal k - rightVal (cycPrevFin hr0 k)` as the fibre sum
  -- of edge lengths `ℓ_i` over `fold i = W.β k.castSucc`!
  let fold : Fin m → ℝ := fun i =>
    if W.α i.castSucc < W.α 0 + Real.pi then W.α i.castSucc else W.α i.castSucc - Real.pi
  let edgeLen : Fin m → ℝ := fun i => dist (P.v i) (P.v (cyclicNext hm0 i))
  have hfold_eq_pos : ∀ (k : Fin W.r) (i : Fin m),
      W.α i.castSucc < W.α 0 + Real.pi → (fold i = W.β k.castSucc ↔ W.α i.castSucc = W.β k.castSucc) :=
    fun k i hlt => by simp [fold, hlt]
  have hfold_eq_neg : ∀ (k : Fin W.r) (i : Fin m),
      ¬ (W.α i.castSucc < W.α 0 + Real.pi) →
      (fold i = W.β k.castSucc ↔ W.α i.castSucc = W.β k.castSucc + Real.pi) :=
    fun k i hge => by
      simp only [fold, hge, ↓reduceIte]
      constructor <;> intro h <;> linarith
  -- Auxiliary: helper identifying the unique `i : Fin m` with `W.α i.castSucc = x` (if any).
  have hα_inj : ∀ i₁ i₂ : Fin m, W.α i₁.castSucc = W.α i₂.castSucc → i₁ = i₂ := fun i₁ i₂ h =>
    Fin.castSucc_injective m (W.hα_strict.injective h)
  -- Auxiliary: adjacent `iPos` relation at `k > 0`.
  have hiPos_step : ∀ (k : Fin W.r) (hk : k.1 ≠ 0),
      let kp := cycPrevFin hr0 k
      (W.iPos k = W.iPos kp ∧ ∀ i : Fin m, W.α i.castSucc ≠ W.β k.castSucc) ∨
      (W.iPos k = cyclicNext hm0 (W.iPos kp) ∧ W.α (W.iPos k).castSucc = W.β k.castSucc) := by
    intro k hk kp
    have hkp_succ : kp.succ = k.castSucc := by
      apply Fin.ext; simp only [Fin.val_succ, Fin.val_castSucc, kp, cycPrevFin_val_ne_zero hr0 hk]; omega
    have h1 := W.hiPos_sub kp
    have h2 := W.hiPos_sub k
    rw [hkp_succ] at h1
    have hlt_β1 : W.β kp.castSucc < W.β k.castSucc := by
      rw [← hkp_succ]; exact W.hβ_strict Fin.castSucc_lt_succ
    have hlt_β2 : W.β k.castSucc < W.β k.succ := W.hβ_strict Fin.castSucc_lt_succ
    by_cases heq : W.β k.castSucc = W.α (W.iPos kp).succ
    · right
      -- Then `W.α (W.iPos kp).succ = W.β k.castSucc < W.α 0 + π < W.α (Fin.last m)`,
      -- so `(W.iPos kp).1 + 1 < m`, and `W.iPos k` must be `(W.iPos kp).1 + 1`!
      have hβ_lt_wrap : W.β k.castSucc < W.α (Fin.last m) := by
        have hlt_last : W.β k.castSucc < W.β (Fin.last W.r) := W.hβ_strict (Fin.castSucc_lt_last k)
        rw [W.hβlast] at hlt_last; linarith [W.hα_wrap, Real.pi_pos]
      have hlt_m : (W.iPos kp).1 + 1 < m := by
        by_contra hge
        have hlast : (W.iPos kp).succ = Fin.last m := Fin.ext (by dsimp; omega)
        rw [hlast] at heq; linarith
      have hnxt_val : (cyclicNext hm0 (W.iPos kp)).1 = (W.iPos kp).1 + 1 := by
        dsimp [cyclicNext]; rw [Nat.mod_eq_of_lt hlt_m]
      have hα_nxt : W.α (cyclicNext hm0 (W.iPos kp)).castSucc = W.β k.castSucc := by
        have hidx : (cyclicNext hm0 (W.iPos kp)).castSucc = (W.iPos kp).succ := Fin.ext (by simp [hnxt_val])
        rw [hidx, heq]
      have hidx_eq : W.iPos k = cyclicNext hm0 (W.iPos kp) := by
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have hle : (W.iPos k).succ ≤ (cyclicNext hm0 (W.iPos kp)).castSucc := by
            change (W.iPos k).1 + 1 ≤ (cyclicNext hm0 (W.iPos kp)).1; omega
          have := W.hα_strict.monotone hle
          linarith [h2.2, hα_nxt, hlt_β2]
        · have hle : (cyclicNext hm0 (W.iPos kp)).succ ≤ (W.iPos k).castSucc := by
            change (cyclicNext hm0 (W.iPos kp)).1 + 1 ≤ (W.iPos k).1; omega
          have h1' : W.α (cyclicNext hm0 (W.iPos kp)).castSucc < W.α (W.iPos k).castSucc :=
            W.hα_strict (show (cyclicNext hm0 (W.iPos kp)).castSucc < (W.iPos k).castSucc by
              change (cyclicNext hm0 (W.iPos kp)).1 < (W.iPos k).1; omega)
          linarith [h2.1, hα_nxt]
      exact ⟨hidx_eq, by rw [hidx_eq]; exact hα_nxt⟩
    · left
      have hstrict : W.β k.castSucc < W.α (W.iPos kp).succ := lt_of_le_of_ne h1.2 heq
      have hstrict2 : W.α (W.iPos kp).castSucc < W.β k.castSucc := lt_of_le_of_lt h1.1 hlt_β1
      have hidx_eq : W.iPos k = W.iPos kp := by
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have hle : (W.iPos k).succ ≤ (W.iPos kp).castSucc := by
            change (W.iPos k).1 + 1 ≤ (W.iPos kp).1; omega
          have := W.hα_strict.monotone hle
          linarith [h2.2, hstrict2, hlt_β2]
        · have hle : (W.iPos kp).succ ≤ (W.iPos k).castSucc := by
            change (W.iPos kp).1 + 1 ≤ (W.iPos k).1; omega
          have := W.hα_strict.monotone hle
          linarith [h2.1, hstrict]
      refine ⟨hidx_eq, fun i hi => ?_⟩
      -- `W.α (W.iPos kp).castSucc < W.α i.castSucc < W.α (W.iPos kp).succ`, impossible in `Fin (m+1)`!
      have hlt1 : (W.iPos kp).castSucc < i.castSucc := W.hα_strict.lt_iff_lt.1 (by linarith)
      have hlt2 : i.castSucc < (W.iPos kp).succ := W.hα_strict.lt_iff_lt.1 (by linarith)
      change (W.iPos kp).1 < i.1 at hlt1
      change i.1 < (W.iPos kp).1 + 1 at hlt2
      omega
  -- Auxiliary: adjacent `iNeg` relation at `k > 0`.
  have hiNeg_step : ∀ (k : Fin W.r) (hk : k.1 ≠ 0),
      let kp := cycPrevFin hr0 k
      (W.iNeg k = W.iNeg kp ∧ ∀ i : Fin m, W.α i.castSucc ≠ W.β k.castSucc + Real.pi) ∨
      (W.iNeg k = cyclicNext hm0 (W.iNeg kp) ∧ W.α (W.iNeg k).castSucc = W.β k.castSucc + Real.pi) := by
    intro k hk kp
    have hkp_succ : kp.succ = k.castSucc := by
      apply Fin.ext; simp only [Fin.val_succ, Fin.val_castSucc, kp, cycPrevFin_val_ne_zero hr0 hk]; omega
    have h1 := W.hiNeg_sub kp
    have h2 := W.hiNeg_sub k
    rw [hkp_succ] at h1
    have hlt_β1 : W.β kp.castSucc < W.β k.castSucc := by
      rw [← hkp_succ]; exact W.hβ_strict Fin.castSucc_lt_succ
    have hlt_β2 : W.β k.castSucc < W.β k.succ := W.hβ_strict Fin.castSucc_lt_succ
    by_cases heq : W.β k.castSucc + Real.pi = W.α (W.iNeg kp).succ
    · right
      have hβ_lt_wrap : W.β k.castSucc + Real.pi < W.α (Fin.last m) := by
        have hlt_last : W.β k.castSucc < W.β (Fin.last W.r) := W.hβ_strict (Fin.castSucc_lt_last k)
        rw [W.hβlast] at hlt_last; linarith [W.hα_wrap]
      have hlt_m : (W.iNeg kp).1 + 1 < m := by
        by_contra hge
        have hlast : (W.iNeg kp).succ = Fin.last m := Fin.ext (by dsimp; omega)
        rw [hlast] at heq; linarith
      have hnxt_val : (cyclicNext hm0 (W.iNeg kp)).1 = (W.iNeg kp).1 + 1 := by
        dsimp [cyclicNext]; rw [Nat.mod_eq_of_lt hlt_m]
      have hα_nxt : W.α (cyclicNext hm0 (W.iNeg kp)).castSucc = W.β k.castSucc + Real.pi := by
        have hidx : (cyclicNext hm0 (W.iNeg kp)).castSucc = (W.iNeg kp).succ := Fin.ext (by simp [hnxt_val])
        rw [hidx, heq]
      have hidx_eq : W.iNeg k = cyclicNext hm0 (W.iNeg kp) := by
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have hle : (W.iNeg k).succ ≤ (cyclicNext hm0 (W.iNeg kp)).castSucc := by
            change (W.iNeg k).1 + 1 ≤ (cyclicNext hm0 (W.iNeg kp)).1; omega
          have := W.hα_strict.monotone hle
          linarith [h2.2, hα_nxt, hlt_β2]
        · have h1' : W.α (cyclicNext hm0 (W.iNeg kp)).castSucc < W.α (W.iNeg k).castSucc :=
            W.hα_strict (show (cyclicNext hm0 (W.iNeg kp)).castSucc < (W.iNeg k).castSucc by
              change (cyclicNext hm0 (W.iNeg kp)).1 < (W.iNeg k).1; omega)
          linarith [h2.1, hα_nxt]
      exact ⟨hidx_eq, by rw [hidx_eq]; exact hα_nxt⟩
    · left
      have hstrict : W.β k.castSucc + Real.pi < W.α (W.iNeg kp).succ := lt_of_le_of_ne h1.2 heq
      have hstrict2 : W.α (W.iNeg kp).castSucc < W.β k.castSucc + Real.pi := by linarith [h1.1, hlt_β1]
      have hidx_eq : W.iNeg k = W.iNeg kp := by
        by_contra hne
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · have hle : (W.iNeg k).succ ≤ (W.iNeg kp).castSucc := by
            change (W.iNeg k).1 + 1 ≤ (W.iNeg kp).1; omega
          have := W.hα_strict.monotone hle
          linarith [h2.2, hstrict2, hlt_β2]
        · have hle : (W.iNeg kp).succ ≤ (W.iNeg k).castSucc := by
            change (W.iNeg kp).1 + 1 ≤ (W.iNeg k).1; omega
          have := W.hα_strict.monotone hle
          linarith [h2.1, hstrict]
      refine ⟨hidx_eq, fun i hi => ?_⟩
      have hlt1 : (W.iNeg kp).castSucc < i.castSucc := W.hα_strict.lt_iff_lt.1 (by linarith)
      have hlt2 : i.castSucc < (W.iNeg kp).succ := W.hα_strict.lt_iff_lt.1 (by linarith)
      change (W.iNeg kp).1 < i.1 at hlt1
      change i.1 < (W.iNeg kp).1 + 1 at hlt2
      omega
  -- Now prove the exact jump identity `leftVal k - rightVal (cycPrevFin hr0 k) = ∑_{fold i = β k} ℓ_i`!
  have hjump_eq : ∀ k : Fin W.r,
      leftVal k - rightVal (cycPrevFin hr0 k) =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => fold i = W.β k.castSucc), edgeLen i := by
    intro k
    have hβ_lt_pi : W.β k.castSucc < W.α 0 + Real.pi := by
      rw [← W.hβlast]; exact W.hβ_strict (Fin.castSucc_lt_last k)
    have hβ_ge0 : W.α 0 ≤ W.β k.castSucc := by
      rw [← W.hβ0]; exact W.hβ_strict.monotone (Fin.zero_le _)
    -- Split the fibre `{i | fold i = β k}` into `{i | α i = β k}` and `{i | α i = β k + π}`!
    have hfilt_split :
        Finset.univ.filter (fun i : Fin m => fold i = W.β k.castSucc) =
        Finset.univ.filter (fun i : Fin m => W.α i.castSucc = W.β k.castSucc) ∪
        Finset.univ.filter (fun i : Fin m => W.α i.castSucc = W.β k.castSucc + Real.pi) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases hlt : W.α i.castSucc < W.α 0 + Real.pi
      · rw [hfold_eq_pos k i hlt]
        constructor
        · intro h; exact Or.inl h
        · rintro (h | h)
          · exact h
          · linarith
      · rw [hfold_eq_neg k i hlt]
        constructor
        · intro h; exact Or.inr h
        · rintro (h | h)
          · linarith
          · exact h
    have hdisj : Disjoint
        (Finset.univ.filter (fun i : Fin m => W.α i.castSucc = W.β k.castSucc))
        (Finset.univ.filter (fun i : Fin m => W.α i.castSucc = W.β k.castSucc + Real.pi)) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; linarith [Real.pi_pos]
    rw [hfilt_split, Finset.sum_union hdisj]
    by_cases hk : k.1 = 0
    · -- Wrap case `k = 0`: `β 0 = α 0`, `kp = r - 1` (`kp.succ = Fin.last W.r`, `β (last r) = α 0 + π`).
      have hk0 : k = ⟨0, hr0⟩ := Fin.ext hk
      set kp := cycPrevFin hr0 k
      have hkp_last : kp.succ = Fin.last W.r := by
        apply Fin.ext; simp only [Fin.val_succ, Fin.val_last, kp, cycPrevFin_val_zero hr0 hk]; omega
      have hβk : W.β k.castSucc = W.α 0 := by
        have : k.castSucc = 0 := Fin.ext (by simp [hk])
        rw [this, W.hβ0]
      have hβkp : W.β kp.succ = W.α 0 + Real.pi := by rw [hkp_last, W.hβlast]
      -- `iPos k = 0` and `iNeg kp = m - 1` (so `cyclicNext (iNeg kp) = 0`)!
      have hiPos0 : W.iPos k = ⟨0, hm0⟩ := by
        have h1 := (W.hiPos_sub k).1
        rw [hβk] at h1
        have hle : (W.iPos k).castSucc ≤ 0 := W.hα_strict.le_iff_le.1 h1
        exact Fin.ext (Nat.eq_zero_of_le_zero hle)
      have hiNeg_last : W.iNeg kp = ⟨m - 1, by omega⟩ := by
        have h2 := (W.hiNeg_sub kp).2
        rw [hβkp] at h2
        have hge : Fin.last m ≤ (W.iNeg kp).succ := W.hα_strict.le_iff_le.1 (by linarith [W.hα_wrap])
        have hge' : m ≤ (W.iNeg kp).1 + 1 := hge
        exact Fin.ext (by dsimp; omega)
      have hnxt_last : cyclicNext hm0 (W.iNeg kp) = ⟨0, hm0⟩ := by
        rw [hiNeg_last]; apply Fin.ext; dsimp [cyclicNext]
        rw [show m - 1 + 1 = m by omega, Nat.mod_self]
      -- First sum `{i | α i = α 0}` is `{0}`, giving `edgeLen 0`!
      have hsum_pos :
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => W.α i.castSucc = W.β k.castSucc), edgeLen i =
          edgeLen ⟨0, hm0⟩ := by
        have hsing : Finset.univ.filter (fun i : Fin m => W.α i.castSucc = W.β k.castSucc) =
            {⟨0, hm0⟩} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          rw [hβk]
          exact ⟨fun h => hα_inj i ⟨0, hm0⟩ h, fun h => by rw [h]; rfl⟩
        rw [hsing, Finset.sum_singleton]
      -- Express `leftVal k - rightVal kp = inner (d k + d kp) (tVec (α 0))`!
      have hdiff_eq : leftVal k - rightVal kp =
          inner ℝ (P.v (cyclicNext hm0 ⟨0, hm0⟩) - P.v ⟨0, hm0⟩) (tVec (W.α 0)) +
          inner ℝ (P.v (cyclicNext hm0 (W.iPos kp)) - P.v (cyclicNext hm0 (W.iNeg k))) (tVec (W.α 0)) := by
        dsimp only [leftVal, rightVal, d]
        rw [hβk, hβkp, tVec_add_pi, inner_neg_right, sub_neg_eq_add, ← inner_add_left,
          ← inner_add_left, hiPos0, hnxt_last]
        congr 1; abel
      have hterm1 : inner ℝ (P.v (cyclicNext hm0 ⟨0, hm0⟩) - P.v ⟨0, hm0⟩) (tVec (W.α 0)) =
          edgeLen ⟨0, hm0⟩ := by
        rw [W.ht_edge ⟨0, hm0⟩, real_inner_smul_left]
        change edgeLen ⟨0, hm0⟩ * inner ℝ (tVec (W.α 0)) (tVec (W.α 0)) = edgeLen ⟨0, hm0⟩
        rw [widthPartition_inner_tVec_self, mul_one]
      -- Second sum `{i | α i = α 0 + π}` matches `P.v (nxt (iPos kp)) - P.v (nxt (iNeg k))`!
      have h1_pos := W.hiPos_sub kp
      have h2_neg := W.hiNeg_sub k
      rw [hβkp] at h1_pos
      rw [hβk] at h2_neg
      have hlt_βkp : W.β kp.castSucc < W.α 0 + Real.pi := by
        rw [← hβkp]; exact W.hβ_strict Fin.castSucc_lt_succ
      have hlt_βk : W.α 0 + Real.pi < W.β k.succ + Real.pi := by
        have := W.hβ_strict (Fin.castSucc_lt_succ (i := k))
        linarith [hβk]
      have hterm2 :
          inner ℝ (P.v (cyclicNext hm0 (W.iPos kp)) - P.v (cyclicNext hm0 (W.iNeg k))) (tVec (W.α 0)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => W.α i.castSucc = W.β k.castSucc + Real.pi),
            edgeLen i := by
        by_cases heq : W.α 0 + Real.pi = W.α (W.iPos kp).succ
        · have hlt_m : (W.iPos kp).1 + 1 < m := by
            by_contra hge
            have hlast : (W.iPos kp).succ = Fin.last m := Fin.ext (by dsimp; omega)
            rw [hlast] at heq; linarith [W.hα_wrap, Real.pi_pos]
          have hnxt_val : (cyclicNext hm0 (W.iPos kp)).1 = (W.iPos kp).1 + 1 := by
            dsimp [cyclicNext]; rw [Nat.mod_eq_of_lt hlt_m]
          have hα_nxt : W.α (cyclicNext hm0 (W.iPos kp)).castSucc = W.α 0 + Real.pi := by
            have hidx : (cyclicNext hm0 (W.iPos kp)).castSucc = (W.iPos kp).succ := Fin.ext (by simp [hnxt_val])
            rw [hidx, heq]
          have hiNeg_eq : W.iNeg k = cyclicNext hm0 (W.iPos kp) := by
            by_contra hne
            rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
            · have hle : (W.iNeg k).succ ≤ (cyclicNext hm0 (W.iPos kp)).castSucc := by
                change (W.iNeg k).1 + 1 ≤ (cyclicNext hm0 (W.iPos kp)).1; omega
              have := W.hα_strict.monotone hle
              linarith [h2_neg.2, hα_nxt, hlt_βk]
            · have h1' : W.α (cyclicNext hm0 (W.iPos kp)).castSucc < W.α (W.iNeg k).castSucc :=
                W.hα_strict (show (cyclicNext hm0 (W.iPos kp)).castSucc < (W.iNeg k).castSucc by
                  change (cyclicNext hm0 (W.iPos kp)).1 < (W.iNeg k).1; omega)
              linarith [h2_neg.1, hα_nxt]
          have hsing : Finset.univ.filter (fun i : Fin m => W.α i.castSucc = W.β k.castSucc + Real.pi) =
              {W.iNeg k} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            rw [hβk, ← hα_nxt, ← hiNeg_eq]
            exact ⟨fun h => hα_inj i (W.iNeg k) h, fun h => by rw [h]⟩
          rw [hsing, Finset.sum_singleton]
          have hsub : P.v (cyclicNext hm0 (W.iPos kp)) - P.v (cyclicNext hm0 (W.iNeg k)) =
              -(P.v (cyclicNext hm0 (W.iNeg k)) - P.v (W.iNeg k)) := by rw [← hiNeg_eq]; abel
          rw [hsub, inner_neg_left, W.ht_edge (W.iNeg k), real_inner_smul_left,
            show W.α (W.iNeg k).castSucc = W.α 0 + Real.pi by rw [hiNeg_eq, hα_nxt],
            tVec_add_pi, inner_neg_left, widthPartition_inner_tVec_self]
          dsimp [edgeLen]; ring
        · have hstrict : W.α 0 + Real.pi < W.α (W.iPos kp).succ := lt_of_le_of_ne h1_pos.2 heq
          have hstrict2 : W.α (W.iPos kp).castSucc < W.α 0 + Real.pi := by linarith [h1_pos.1, hlt_βkp]
          have hiNeg_eq : W.iNeg k = W.iPos kp := by
            by_contra hne
            rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
            · have hle : (W.iNeg k).succ ≤ (W.iPos kp).castSucc := by
                change (W.iNeg k).1 + 1 ≤ (W.iPos kp).1; omega
              have := W.hα_strict.monotone hle
              linarith [h2_neg.2, hstrict2, hlt_βk]
            · have hle : (W.iPos kp).succ ≤ (W.iNeg k).castSucc := by
                change (W.iPos kp).1 + 1 ≤ (W.iNeg k).1; omega
              have := W.hα_strict.monotone hle
              linarith [h2_neg.1, hstrict]
          have hemp : Finset.univ.filter (fun i : Fin m => W.α i.castSucc = W.β k.castSucc + Real.pi) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro i _ hi
            rw [hβk] at hi
            have hlt1 : (W.iPos kp).castSucc < i.castSucc := W.hα_strict.lt_iff_lt.1 (by linarith)
            have hlt2 : i.castSucc < (W.iPos kp).succ := W.hα_strict.lt_iff_lt.1 (by linarith)
            change (W.iPos kp).1 < i.1 at hlt1
            change i.1 < (W.iPos kp).1 + 1 at hlt2
            omega
          rw [hemp, Finset.sum_empty, hiNeg_eq, sub_self, inner_zero_left]
      rw [hdiff_eq, hterm1, hsum_pos, hterm2]
    · -- Interior case `k > 0`: `kp.succ = k.castSucc`, so `leftVal k - rightVal kp = inner (d k - d kp) (tVec (β k))`!
      set kp := cycPrevFin hr0 k
      have hkp_succ : kp.succ = k.castSucc := by
        apply Fin.ext; simp only [Fin.val_succ, Fin.val_castSucc, kp, cycPrevFin_val_ne_zero hr0 hk]; omega
      have hdiff_eq : leftVal k - rightVal kp =
          inner ℝ (P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iPos kp))) (tVec (W.β k.castSucc)) +
          inner ℝ (P.v (cyclicNext hm0 (W.iNeg kp)) - P.v (cyclicNext hm0 (W.iNeg k))) (tVec (W.β k.castSucc)) := by
        dsimp only [leftVal, rightVal, d]
        rw [hkp_succ, ← inner_sub_left, ← inner_add_left]
        congr 1; abel
      have hterm1 :
          inner ℝ (P.v (cyclicNext hm0 (W.iPos k)) - P.v (cyclicNext hm0 (W.iPos kp))) (tVec (W.β k.castSucc)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => W.α i.castSucc = W.β k.castSucc), edgeLen i := by
        rcases hiPos_step k hk with ⟨heq, hnone⟩ | ⟨hnxt, hαeq⟩
        · have hemp : Finset.univ.filter (fun i : Fin m => W.α i.castSucc = W.β k.castSucc) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro i _; exact hnone i
          rw [hemp, Finset.sum_empty, heq, sub_self, inner_zero_left]
        · have hsing : Finset.univ.filter (fun i : Fin m => W.α i.castSucc = W.β k.castSucc) =
              {W.iPos k} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            rw [← hαeq]
            exact ⟨fun h => hα_inj i (W.iPos k) h, fun h => by rw [h]⟩
          rw [hsing, Finset.sum_singleton, ← hnxt, W.ht_edge (W.iPos k), hαeq,
            real_inner_smul_left, widthPartition_inner_tVec_self, mul_one]
      have hterm2 :
          inner ℝ (P.v (cyclicNext hm0 (W.iNeg kp)) - P.v (cyclicNext hm0 (W.iNeg k))) (tVec (W.β k.castSucc)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => W.α i.castSucc = W.β k.castSucc + Real.pi),
            edgeLen i := by
        rcases hiNeg_step k hk with ⟨heq, hnone⟩ | ⟨hnxt, hαeq⟩
        · have hemp : Finset.univ.filter (fun i : Fin m => W.α i.castSucc = W.β k.castSucc + Real.pi) = ∅ := by
            rw [Finset.filter_eq_empty_iff]; intro i _; exact hnone i
          rw [hemp, Finset.sum_empty, heq, sub_self, inner_zero_left]
        · have hsing : Finset.univ.filter (fun i : Fin m => W.α i.castSucc = W.β k.castSucc + Real.pi) =
              {W.iNeg k} := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            rw [← hαeq]
            exact ⟨fun h => hα_inj i (W.iNeg k) h, fun h => by rw [h]⟩
          rw [hsing, Finset.sum_singleton]
          have hsub : P.v (cyclicNext hm0 (W.iNeg kp)) - P.v (cyclicNext hm0 (W.iNeg k)) =
              -(P.v (cyclicNext hm0 (W.iNeg k)) - P.v (W.iNeg k)) := by rw [← hnxt]; abel
          rw [hsub, inner_neg_left, W.ht_edge (W.iNeg k), hαeq, real_inner_smul_left,
            tVec_add_pi, inner_neg_left, widthPartition_inner_tVec_self]
          dsimp [edgeLen]; ring
      rw [hdiff_eq, hterm1, hterm2]
  -- Step 5: Assemble the cubic chain!
  have hJ_nn : ∀ k : Fin W.r, rightVal (cycPrevFin hr0 k) ≤ leftVal k := fun k => by
    have hnn : 0 ≤ leftVal k - rightVal (cycPrevFin hr0 k) := by
      rw [hjump_eq k]
      exact Finset.sum_nonneg fun i _ => dist_nonneg
    linarith
  have hcube_sum :
      (1 / 4 : ℝ) * ∑ k : Fin W.r, (leftVal k - rightVal (cycPrevFin hr0 k)) ^ 3 ≤
      3 * D * ∑ k : Fin W.r, ∫ θ in W.β k.castSucc..W.β k.succ, inner ℝ (d k) (tVec θ) ^ 2 := by
    have h1 : (1 / 4 : ℝ) * ∑ k : Fin W.r, (leftVal k - rightVal (cycPrevFin hr0 k)) ^ 3 ≤
        ∑ k : Fin W.r, (leftVal k ^ 3 - rightVal (cycPrevFin hr0 k) ^ 3) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      have hc := cube_sub_ge_quarter_sub_cube (hJ_nn k)
      linarith
    have h2 : ∑ k : Fin W.r, (leftVal k ^ 3 - rightVal k ^ 3) ≤
        3 * D * ∑ k : Fin W.r, ∫ θ in W.β k.castSucc..W.β k.succ, inner ℝ (d k) (tVec θ) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ => hftc_arc k
    rw [hcyc_eq] at h2
    exact h1.trans h2
  -- Step 6: `∑_i ℓ_i³ ≤ ∑_k J_k³` via `W.hfold_mem` (partition of `Fin m` across the `W.r` fibres)!
  have hfib_cube :
      ∑ i : Fin m, edgeLen i ^ 3 ≤
      ∑ k : Fin W.r, (leftVal k - rightVal (cycPrevFin hr0 k)) ^ 3 := by
    have hpart :
        ∑ i : Fin m, edgeLen i ^ 3 =
        ∑ k : Fin W.r,
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => fold i = W.β k.castSucc), edgeLen i ^ 3 := by
      choose kOf hkOf using W.hfold_mem
      have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin m)), kOf i ∈ (Finset.univ : Finset (Fin W.r)) :=
        fun _ _ => Finset.mem_univ _
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun k _ => ?_
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h; dsimp only [fold]; rw [← h, ← hkOf i]
      · intro h
        have hβ : W.β (kOf i).castSucc = W.β k.castSucc := (hkOf i).trans h
        exact Fin.castSucc_injective W.r (W.hβ_strict.injective hβ)
    rw [hpart]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hjump_eq k]
    exact sum_cube_le_cube_sum _ fun i _ => dist_nonneg
  -- Final arithmetic: `(1/(48 D)) ∑ ℓ_i³ ≤ (1/(48 D)) ∑ J_k³ ≤ (1/4) ∑ ∫ w'² ≤ (π/4) D² - polyArea P`!
  have h48 : 0 < 48 * D := by positivity
  have h1 : ∑ i : Fin m, edgeLen i ^ 3 ≤
      12 * D * ∑ k : Fin W.r, ∫ θ in W.β k.castSucc..W.β k.succ, inner ℝ (d k) (tVec θ) ^ 2 := by
    linarith
  have h2 : (1 / (48 * D)) * ∑ i : Fin m, edgeLen i ^ 3 ≤
      (1 / 4 : ℝ) * ∑ k : Fin W.r, ∫ θ in W.β k.castSucc..W.β k.succ, inner ℝ (d k) (tVec θ) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / (48 * D) by positivity)
    have hEq : (1 / (48 * D)) * (12 * D * ∑ k : Fin W.r,
        ∫ θ in W.β k.castSucc..W.β k.succ, inner ℝ (d k) (tVec θ) ^ 2) =
        (1 / 4 : ℝ) * ∑ k : Fin W.r,
          ∫ θ in W.β k.castSucc..W.β k.succ, inner ℝ (d k) (tVec θ) ^ 2 := by
      field_simp [hD.ne']; ring
    linarith
  exact h2.trans harea_w'

/-! ### 2. Exact Lattice Triangle Pick's Theorem (Unimodular Cosets + Involution) -/

/-- Exact integer 2D determinant `p.1 * q.2 - p.2 * q.1`. -/
def zDet (p q : ℤ × ℤ) : ℤ := p.1 * q.2 - p.2 * q.1

/-- Lattice step count `gcd(|p.1|, |p.2|)` along an integer vector `p : ℤ × ℤ`. -/
def zGcd (p : ℤ × ℤ) : ℕ := Nat.gcd p.1.natAbs p.2.natAbs

private lemma zDet_self (p : ℤ × ℤ) : zDet p p = 0 := by unfold zDet; ring
private lemma zDet_anticomm (p q : ℤ × ℤ) : zDet p q = -zDet q p := by unfold zDet; ring
private lemma zDet_add_left (p q r : ℤ × ℤ) : zDet (p + q) r = zDet p r + zDet q r := by
  unfold zDet; simp; ring
private lemma zDet_add_right (p q r : ℤ × ℤ) : zDet p (q + r) = zDet p q + zDet p r := by
  unfold zDet; simp; ring
private lemma zDet_sub_left (p q r : ℤ × ℤ) : zDet (p - q) r = zDet p r - zDet q r := by
  unfold zDet; simp; ring
private lemma zDet_sub_right (p q r : ℤ × ℤ) : zDet p (q - r) = zDet p q - zDet p r := by
  unfold zDet; simp; ring
private lemma zDet_neg_left (p q : ℤ × ℤ) : zDet (-p) q = -zDet p q := by unfold zDet; simp; ring
private lemma zDet_neg_right (p q : ℤ × ℤ) : zDet p (-q) = -zDet p q := by unfold zDet; simp; ring
private lemma zDet_smul_left (c : ℤ) (p q : ℤ × ℤ) : zDet (c • p) q = c * zDet p q := by
  unfold zDet; simp; ring
private lemma zDet_smul_right (c : ℤ) (p q : ℤ × ℤ) : zDet p (c • q) = c * zDet p q := by
  unfold zDet; simp; ring

private lemma zDet_cramer (p q z : ℤ × ℤ) :
    zDet p q • z = zDet z q • p + zDet p z • q := by
  ext <;> simp [zDet] <;> ring

private lemma zGcd_neg (p : ℤ × ℤ) : zGcd (-p) = zGcd p := by
  simp [zGcd]

private lemma zGcd_pos_of_ne_zero {p : ℤ × ℤ} (hp : p ≠ 0) : 0 < zGcd p := by
  unfold zGcd
  have h1 : p.1.natAbs ≠ 0 ∨ p.2.natAbs ≠ 0 := by
    by_contra h; push Not at h
    exact hp (Prod.ext (Int.natAbs_eq_zero.1 h.1) (Int.natAbs_eq_zero.1 h.2))
  rcases h1 with h | h
  · exact Nat.pos_of_ne_zero fun hg => h (Nat.eq_zero_of_gcd_eq_zero_left hg)
  · exact Nat.pos_of_ne_zero fun hg => h (Nat.eq_zero_of_gcd_eq_zero_right hg)

/-- Bounding box in `ℤ × ℤ` containing `[-B, B]²`. -/
def zBox (B : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B

private lemma mem_zBox_of_abs_le {B : ℤ} {z : ℤ × ℤ} (h1 : |z.1| ≤ B) (h2 : |z.2| ≤ B) :
    z ∈ zBox B := by
  rw [zBox, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  exact ⟨abs_le.1 h1, abs_le.1 h2⟩

private lemma zBox_bound_of_parallelogram {p q z : ℤ × ℤ} (hd : 0 < zDet p q)
    (h1 : 0 ≤ zDet z q) (h2 : zDet z q ≤ zDet p q)
    (h3 : 0 ≤ zDet p z) (h4 : zDet p z ≤ zDet p q) :
    |z.1| ≤ |p.1| + |q.1| ∧ |z.2| ≤ |p.2| + |q.2| := by
  have hc := zDet_cramer p q z
  have h1c : zDet p q * z.1 = zDet z q * p.1 + zDet p z * q.1 := by
    have := congrArg Prod.fst hc; simpa using this
  have h2c : zDet p q * z.2 = zDet z q * p.2 + zDet p z * q.2 := by
    have := congrArg Prod.snd hc; simpa using this
  have habs1 : zDet p q * |z.1| ≤ zDet p q * (|p.1| + |q.1|) := by
    calc zDet p q * |z.1|
        = |zDet p q| * |z.1| := by rw [abs_of_pos hd]
      _ = |zDet p q * z.1| := (abs_mul _ _).symm
      _ = |zDet z q * p.1 + zDet p z * q.1| := by rw [h1c]
      _ ≤ |zDet z q * p.1| + |zDet p z * q.1| := abs_add_le _ _
      _ = zDet z q * |p.1| + zDet p z * |q.1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h3]
      _ ≤ zDet p q * |p.1| + zDet p q * |q.1| := by
          nlinarith only [h2, h4, abs_nonneg p.1, abs_nonneg q.1]
      _ = zDet p q * (|p.1| + |q.1|) := by ring
  have habs2 : zDet p q * |z.2| ≤ zDet p q * (|p.2| + |q.2|) := by
    calc zDet p q * |z.2|
        = |zDet p q| * |z.2| := by rw [abs_of_pos hd]
      _ = |zDet p q * z.2| := (abs_mul _ _).symm
      _ = |zDet z q * p.2 + zDet p z * q.2| := by rw [h2c]
      _ ≤ |zDet z q * p.2| + |zDet p z * q.2| := abs_add_le _ _
      _ = zDet z q * |p.2| + zDet p z * |q.2| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h3]
      _ ≤ zDet p q * |p.2| + zDet p q * |q.2| := by
          nlinarith only [h2, h4, abs_nonneg p.2, abs_nonneg q.2]
      _ = zDet p q * (|p.2| + |q.2|) := by ring
  exact ⟨le_of_mul_le_mul_left habs1 hd, le_of_mul_le_mul_left habs2 hd⟩

/-- Bounding radius for closed parallelogram spanned by `p, q : ℤ × ℤ`. -/
def zParaBound (p q : ℤ × ℤ) : ℤ := |p.1| + |q.1| + |p.2| + |q.2|

private lemma mem_zBox_zParaBound_of_parallelogram {p q : ℤ × ℤ} (z : ℤ × ℤ) (hd : 0 < zDet p q)
    (h1 : 0 ≤ zDet z q) (h2 : zDet z q ≤ zDet p q)
    (h3 : 0 ≤ zDet p z) (h4 : zDet p z ≤ zDet p q) :
    z ∈ zBox (zParaBound p q) := by
  obtain ⟨hb1, hb2⟩ := zBox_bound_of_parallelogram hd h1 h2 h3 h4
  exact mem_zBox_of_abs_le (by dsimp [zParaBound]; linarith [abs_nonneg p.2, abs_nonneg q.2])
    (by dsimp [zParaBound]; linarith [abs_nonneg p.1, abs_nonneg q.1])

/-- Half-open fundamental lattice parallelogram `{z ∈ ℤ² | 0 ≤ det(z,q) < d ∧ 0 ≤ det(p,z) < d}`. -/
def zParallelogramOpen (p q : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (zBox (zParaBound p q)).filter fun z =>
    0 ≤ zDet z q ∧ zDet z q < zDet p q ∧ 0 ≤ zDet p z ∧ zDet p z < zDet p q

/-- Closed lattice parallelogram `{z ∈ ℤ² | 0 ≤ det(z,q) ≤ d ∧ 0 ≤ det(p,z) ≤ d}`. -/
def zParallelogramClosed (p q : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (zBox (zParaBound p q)).filter fun z =>
    0 ≤ zDet z q ∧ zDet z q ≤ zDet p q ∧ 0 ≤ zDet p z ∧ zDet p z ≤ zDet p q

/-- Closed lattice triangle `△(0, p, q) ∩ ℤ²`. -/
def zTriangle (p q : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (zBox (zParaBound p q)).filter fun z =>
    0 ≤ zDet z q ∧ 0 ≤ zDet p z ∧ zDet z q + zDet p z ≤ zDet p q

private lemma mem_zParallelogramOpen_iff {p q z : ℤ × ℤ} (hd : 0 < zDet p q) :
    z ∈ zParallelogramOpen p q ↔
      0 ≤ zDet z q ∧ zDet z q < zDet p q ∧ 0 ≤ zDet p z ∧ zDet p z < zDet p q := by
  simp only [zParallelogramOpen, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨h1, h2, h3, h4⟩
  obtain ⟨hb1, hb2⟩ := zBox_bound_of_parallelogram hd h1 h2.le h3 h4.le
  exact mem_zBox_of_abs_le (by dsimp [zParaBound]; linarith [abs_nonneg p.2, abs_nonneg q.2])
    (by dsimp [zParaBound]; linarith [abs_nonneg p.1, abs_nonneg q.1])

private lemma mem_zParallelogramClosed_iff {p q z : ℤ × ℤ} (hd : 0 < zDet p q) :
    z ∈ zParallelogramClosed p q ↔
      0 ≤ zDet z q ∧ zDet z q ≤ zDet p q ∧ 0 ≤ zDet p z ∧ zDet p z ≤ zDet p q := by
  simp only [zParallelogramClosed, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨h1, h2, h3, h4⟩
  obtain ⟨hb1, hb2⟩ := zBox_bound_of_parallelogram hd h1 h2 h3 h4
  exact mem_zBox_of_abs_le (by dsimp [zParaBound]; linarith [abs_nonneg p.2, abs_nonneg q.2])
    (by dsimp [zParaBound]; linarith [abs_nonneg p.1, abs_nonneg q.1])

private lemma mem_zTriangle_iff {p q z : ℤ × ℤ} (hd : 0 < zDet p q) :
    z ∈ zTriangle p q ↔ 0 ≤ zDet z q ∧ 0 ≤ zDet p z ∧ zDet z q + zDet p z ≤ zDet p q := by
  simp only [zTriangle, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨h1, h3, hsum⟩
  obtain ⟨hb1, hb2⟩ := zBox_bound_of_parallelogram hd h1 (by linarith) h3 (by linarith)
  exact mem_zBox_of_abs_le (by dsimp [zParaBound]; linarith [abs_nonneg p.2, abs_nonneg q.2])
    (by dsimp [zParaBound]; linarith [abs_nonneg p.1, abs_nonneg q.1])

/-- Canonical coset reduction of `z ∈ ℤ²` modulo `ℤ p + ℤ q` into `zParallelogramOpen p q`. -/
private def zReduce (p q z : ℤ × ℤ) : ℤ × ℤ :=
  z - (zDet z q / zDet p q) • p - (zDet p z / zDet p q) • q

private lemma zReduce_mem {p q : ℤ × ℤ} (hd : 0 < zDet p q) (z : ℤ × ℤ) :
    zReduce p q z ∈ zParallelogramOpen p q := by
  rw [mem_zParallelogramOpen_iff hd]
  have h1 : zDet (zReduce p q z) q = zDet z q % zDet p q := by
    dsimp [zReduce]
    rw [zDet_sub_left, zDet_sub_left, zDet_smul_left, zDet_smul_left, zDet_self, mul_zero, sub_zero]
    have hdiv := Int.mul_ediv_add_emod (zDet z q) (zDet p q)
    linarith
  have h2 : zDet p (zReduce p q z) = zDet p z % zDet p q := by
    dsimp [zReduce]
    rw [zDet_sub_right, zDet_sub_right, zDet_smul_right, zDet_smul_right, zDet_self, mul_zero, sub_zero]
    have hdiv := Int.mul_ediv_add_emod (zDet p z) (zDet p q)
    linarith
  rw [h1, h2]
  exact ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd,
    Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩

private lemma zReduce_eq_of_sub_mem {p q z₁ z₂ : ℤ × ℤ} (hd : 0 < zDet p q)
    (hz₁ : z₁ ∈ zParallelogramOpen p q) (hz₂ : z₂ ∈ zParallelogramOpen p q)
    (hlat : ∃ a b : ℤ, z₁ - z₂ = a • p + b • q) : z₁ = z₂ := by
  rcases hlat with ⟨a, b, hab⟩
  rw [mem_zParallelogramOpen_iff hd] at hz₁ hz₂
  have h1 : zDet (z₁ - z₂) q = a * zDet p q := by
    rw [hab, zDet_add_left, zDet_smul_left, zDet_smul_left, zDet_self, mul_zero, add_zero]
  have h2 : zDet p (z₁ - z₂) = b * zDet p q := by
    rw [hab, zDet_add_right, zDet_smul_right, zDet_smul_right, zDet_self, mul_zero, zero_add]
  rw [zDet_sub_left] at h1
  rw [zDet_sub_right] at h2
  have ha0 : a = 0 := by nlinarith only [h1, hz₁.1, hz₁.2.1, hz₂.1, hz₂.2.1, hd]
  have hb0 : b = 0 := by nlinarith only [h2, hz₁.2.2.1, hz₁.2.2.2, hz₂.2.2.1, hz₂.2.2.2, hd]
  rw [ha0, hb0, zero_smul, zero_smul, add_zero] at hab
  exact sub_eq_zero.1 hab

/-- Unimodular invariance of `|(zParallelogramOpen p q)|` whenever `(p, q)` and `(p', q')` span
the same sublattice of `ℤ²` with positive determinant. -/
private lemma card_zParallelogramOpen_eq_of_same_lattice {p q p' q' : ℤ × ℤ}
    (hd : 0 < zDet p q) (hd' : 0 < zDet p' q')
    (h1 : ∃ a b : ℤ, p' = a • p + b • q) (h2 : ∃ a b : ℤ, q' = a • p + b • q)
    (h3 : ∃ a b : ℤ, p = a • p' + b • q') (h4 : ∃ a b : ℤ, q = a • p' + b • q') :
    (zParallelogramOpen p q).card = (zParallelogramOpen p' q').card := by
  refine Finset.card_bij (fun z _ => zReduce p' q' z)
    (fun z _ => zReduce_mem hd' z) ?_ ?_
  · intro z₁ hz₁ z₂ hz₂ heq
    rcases h1 with ⟨a₁, b₁, hp'⟩; rcases h2 with ⟨a₂, b₂, hq'⟩
    have hsub : ∃ a b : ℤ, z₁ - z₂ = a • p + b • q := by
      have hdiff : z₁ - z₂ = (z₁ - zReduce p' q' z₁) - (z₂ - zReduce p' q' z₂) := by rw [heq]; abel
      have hrep : ∀ w : ℤ × ℤ, ∃ c d : ℤ, w - zReduce p' q' w = c • p' + d • q' := fun w =>
        ⟨zDet w q' / zDet p' q', zDet p' w / zDet p' q', by dsimp [zReduce]; abel⟩
      rcases hrep z₁ with ⟨c₁, d₁, hr₁⟩; rcases hrep z₂ with ⟨c₂, d₂, hr₂⟩
      refine ⟨(c₁ - c₂) * a₁ + (d₁ - d₂) * a₂, (c₁ - c₂) * b₁ + (d₁ - d₂) * b₂, ?_⟩
      rw [hdiff, hr₁, hr₂, hp', hq']; ext <;> simp <;> ring
    exact zReduce_eq_of_sub_mem hd hz₁ hz₂ hsub
  · intro w hw
    refine ⟨zReduce p q w, zReduce_mem hd w, ?_⟩
    rcases h3 with ⟨a₁, b₁, hp⟩; rcases h4 with ⟨a₂, b₂, hq⟩
    have hsub : ∃ a b : ℤ, zReduce p' q' (zReduce p q w) - w = a • p' + b • q' := by
      set c₁ : ℤ := -(zDet (zReduce p q w) q' / zDet p' q')
      set d₁ : ℤ := -(zDet p' (zReduce p q w) / zDet p' q')
      set c₂ : ℤ := -(zDet w q / zDet p q)
      set d₂ : ℤ := -(zDet p w / zDet p q)
      have h1' : zReduce p' q' (zReduce p q w) - zReduce p q w = c₁ • p' + d₁ • q' := by
        ext <;> simp [zReduce, c₁, d₁] <;> ring
      have h2' : zReduce p q w - w = c₂ • p + d₂ • q := by
        ext <;> simp [zReduce, c₂, d₂] <;> ring
      refine ⟨c₁ + c₂ * a₁ + d₂ * a₂, d₁ + c₂ * b₁ + d₂ * b₂, ?_⟩
      have hsum : zReduce p' q' (zReduce p q w) - w =
          (zReduce p' q' (zReduce p q w) - zReduce p q w) + (zReduce p q w - w) := by abel
      rw [hsum, h1', h2']
      have hp1 : p.1 = a₁ * p'.1 + b₁ * q'.1 := by simpa using congrArg Prod.fst hp
      have hp2 : p.2 = a₁ * p'.2 + b₁ * q'.2 := by simpa using congrArg Prod.snd hp
      have hq1 : q.1 = a₂ * p'.1 + b₂ * q'.1 := by simpa using congrArg Prod.fst hq
      have hq2 : q.2 = a₂ * p'.2 + b₂ * q'.2 := by simpa using congrArg Prod.snd hq
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, hp1, hq1]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hp2, hq2]; ring
    exact zReduce_eq_of_sub_mem hd' (zReduce_mem hd' _) hw hsub

/-- Base case `p = (a, 0)`, `q = (c, b)` (`a > 0, b > 0`): `|zParallelogramOpen p q| = a * b`. -/
private lemma card_zParallelogramOpen_upper_tri {a b c : ℤ} (ha : 0 < a) (hb : 0 < b) :
    (zParallelogramOpen (a, 0) (c, b)).card = (a * b).toNat := by
  have hd : zDet (a, 0) (c, b) = a * b := by unfold zDet; ring
  have hd_pos : 0 < zDet (a, 0) (c, b) := by rw [hd]; exact mul_pos ha hb
  -- Explicit bijection from `Fin a.toNat × Fin b.toNat` to `zParallelogramOpen (a, 0) (c, b)`:
  -- `(i, j) ↦ ((c * j + b - 1) / b + i, j)`.
  let x0 : ℤ → ℤ := fun y => (c * y + b - 1) / b
  have hx0_iff : ∀ (y x : ℤ), c * y ≤ b * x ↔ x0 y ≤ x := fun y x => by
    have hdiv := Int.mul_ediv_add_emod (c * y + b - 1) b
    have hmod0 : 0 ≤ (c * y + b - 1) % b := Int.emod_nonneg _ hb.ne'
    have hmod1 : (c * y + b - 1) % b < b := Int.emod_lt_of_pos _ hb
    dsimp only [x0]
    constructor
    · intro hle; nlinarith only [hle, hdiv, hmod0, hmod1, hb]
    · intro hle; nlinarith only [hle, hdiv, hmod0, hmod1, hb]
  let φ : Fin a.toNat × Fin b.toNat → ℤ × ℤ := fun ij => (x0 (ij.2 : ℤ) + (ij.1 : ℤ), (ij.2 : ℤ))
  have hmem : ∀ ij : Fin a.toNat × Fin b.toNat, φ ij ∈ zParallelogramOpen (a, 0) (c, b) := by
    intro ⟨i, j⟩
    rw [mem_zParallelogramOpen_iff hd_pos, hd]
    have hi : (0 : ℤ) ≤ (i : ℤ) ∧ (i : ℤ) < a := ⟨by omega, by omega⟩
    have hj : (0 : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) < b := ⟨by omega, by omega⟩
    have hdet1 : zDet (φ (i, j)) (c, b) = b * (x0 (j : ℤ) + (i : ℤ)) - c * (j : ℤ) := by
      dsimp [φ, zDet]; ring
    have hdet2 : zDet (a, 0) (φ (i, j)) = a * (j : ℤ) := by dsimp [φ, zDet]; ring
    rw [hdet1, hdet2]
    have hge : c * (j : ℤ) ≤ b * (x0 (j : ℤ) + (i : ℤ)) := (hx0_iff _ _).2 (by linarith)
    have hlt : b * (x0 (j : ℤ) + (i : ℤ)) < c * (j : ℤ) + a * b := by
      by_contra hnot; push Not at hnot
      have hge' : c * (j : ℤ) ≤ b * (x0 (j : ℤ) + (i : ℤ) - a) := by linarith
      have := (hx0_iff _ _).1 hge'
      linarith
    refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩
  have hcard : (zParallelogramOpen (a, 0) (c, b)).card = Fintype.card (Fin a.toNat × Fin b.toNat) := by
    symm
    refine Finset.card_bij (fun ij _ => φ ij) (fun ij _ => hmem ij) ?_ ?_
    · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
      have hj : (j₁ : ℤ) = (j₂ : ℤ) := congrArg Prod.snd heq
      have hj' : j₁ = j₂ := Fin.ext (by omega)
      subst hj'
      have hi : x0 (j₁ : ℤ) + (i₁ : ℤ) = x0 (j₁ : ℤ) + (i₂ : ℤ) := congrArg Prod.fst heq
      have hi' : (i₁ : ℤ) = (i₂ : ℤ) := by linarith
      exact Prod.ext (Fin.ext (by exact_mod_cast hi')) rfl
    · intro z hz
      rw [mem_zParallelogramOpen_iff hd_pos, hd] at hz
      have hdet1 : zDet z (c, b) = b * z.1 - c * z.2 := by dsimp [zDet]; ring
      have hdet2 : zDet (a, 0) z = a * z.2 := by dsimp [zDet]; ring
      rw [hdet1, hdet2] at hz
      have hj0 : 0 ≤ z.2 := by nlinarith only [hz.2.2.1, ha]
      have hj1 : z.2 < b := by nlinarith only [hz.2.2.2, ha]
      have hx_lo : x0 z.2 ≤ z.1 := (hx0_iff z.2 z.1).1 (by linarith)
      have hx_hi : z.1 < x0 z.2 + a := by
        by_contra hnot; push Not at hnot
        have h1 : c * z.2 ≤ b * (z.1 - a) := (hx0_iff z.2 (z.1 - a)).2 (by linarith)
        linarith
      refine ⟨(⟨(z.1 - x0 z.2).toNat, by omega⟩, ⟨z.2.toNat, by omega⟩), Finset.mem_univ _, ?_⟩
      have hzn : ((z.2.toNat : ℕ) : ℤ) = z.2 := Int.toNat_of_nonneg hj0
      have hxn : (((z.1 - x0 z.2).toNat : ℕ) : ℤ) = z.1 - x0 z.2 := Int.toNat_of_nonneg (by linarith)
      ext
      · dsimp [φ]; rw [hzn, hxn]; ring
      · dsimp [φ]; exact hzn
  rw [hcard, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  zify
  rw [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hb.le, Int.toNat_of_nonneg (mul_nonneg ha.le hb.le)]

/-- **Fundamental Parallelogram Lattice Point Count:**
For every `p, q : ℤ × ℤ` with `0 < zDet p q`, `|(zParallelogramOpen p q)| = (zDet p q).toNat`. -/
theorem card_zParallelogramOpen_eq_zDet (p q : ℤ × ℤ) (hd : 0 < zDet p q) :
    (zParallelogramOpen p q).card = (zDet p q).toNat := by
  -- Strong induction on `p.2.natAbs + q.2.natAbs` via Euclidean shear reduction!
  suffices h : ∀ N : ℕ, ∀ p q : ℤ × ℤ, p.2.natAbs + q.2.natAbs ≤ N → 0 < zDet p q →
      (zParallelogramOpen p q).card = (zDet p q).toNat from h (p.2.natAbs + q.2.natAbs) p q le_rfl hd
  intro N
  induction N with
  | zero =>
    intro p q hN hd0
    have hp2 : p.2 = 0 := Int.natAbs_eq_zero.1 (by omega)
    have hq2 : q.2 = 0 := Int.natAbs_eq_zero.1 (by omega)
    exfalso; unfold zDet at hd0; rw [hp2, hq2] at hd0; norm_num at hd0
  | succ N ih =>
    intro p q hN hd0
    by_cases hp2 : p.2 = 0
    · -- Base case `p.2 = 0`: ensure `p.1 > 0` and `q.2 > 0` (negating both if needed).
      have hdet : p.1 * q.2 = zDet p q := by unfold zDet; rw [hp2]; ring
      have hcases : (0 < p.1 ∧ 0 < q.2) ∨ (p.1 < 0 ∧ q.2 < 0) := by
        rcases lt_trichotomy p.1 0 with hlt | heq | hgt
        · right; exact ⟨hlt, by nlinarith only [hdet, hd0, hlt]⟩
        · exfalso; rw [heq, zero_mul] at hdet; linarith
        · left; exact ⟨hgt, by nlinarith only [hdet, hd0, hgt]⟩
      rcases hcases with ⟨hp1, hq2⟩ | ⟨hp1, hq2⟩
      · have hp_eq : p = (p.1, 0) := Prod.ext rfl hp2
        have hq_eq : q = (q.1, q.2) := Prod.ext rfl rfl
        rw [hp_eq, hq_eq, card_zParallelogramOpen_upper_tri hp1 hq2]
        congr 1; unfold zDet; ring
      · have hneg_det : zDet (-p) (-q) = zDet p q := by rw [zDet_neg_left, zDet_neg_right, neg_neg]
        have hsame := card_zParallelogramOpen_eq_of_same_lattice hd0 (by rw [hneg_det]; exact hd0)
          ⟨-1, 0, by simp⟩ ⟨0, -1, by simp⟩ ⟨-1, 0, by simp⟩ ⟨0, -1, by simp⟩
        rw [hsame]
        have hp_eq : -p = (-p.1, 0) := Prod.ext rfl (by simp [hp2])
        have hq_eq : -q = (-q.1, -q.2) := Prod.ext rfl rfl
        rw [hp_eq, hq_eq, card_zParallelogramOpen_upper_tri (by omega) (by omega)]
        congr 1; unfold zDet; rw [hp2]; ring
    · by_cases hq2 : q.2 = 0
      · -- Swap `(p, q) ↦ (q, -p)` so the first vector has second coordinate `0`!
        have hswap_det : zDet q (-p) = zDet p q := by rw [zDet_neg_right, zDet_anticomm, neg_neg]
        have hsame := card_zParallelogramOpen_eq_of_same_lattice hd0 (by rw [hswap_det]; exact hd0)
          ⟨0, 1, by simp⟩ ⟨-1, 0, by simp⟩ ⟨0, -1, by simp⟩ ⟨1, 0, by simp⟩
        rw [hsame, ← hswap_det]
        -- Now `(q, -p)` has `q.2 = 0`, apply the `p.2 = 0` logic directly!
        have hdet : q.1 * (-p).2 = zDet q (-p) := by unfold zDet; rw [hq2]; ring
        have hcases : (0 < q.1 ∧ 0 < (-p).2) ∨ (q.1 < 0 ∧ (-p).2 < 0) := by
          rcases lt_trichotomy q.1 0 with hlt | heq | hgt
          · right; exact ⟨hlt, by nlinarith only [hdet, hd0, hswap_det, hlt]⟩
          · exfalso; rw [heq, zero_mul] at hdet; linarith
          · left; exact ⟨hgt, by nlinarith only [hdet, hd0, hswap_det, hgt]⟩
        rcases hcases with ⟨hq1, hp2'⟩ | ⟨hq1, hp2'⟩
        · have h1 : q = (q.1, 0) := Prod.ext rfl hq2
          have h2 : -p = ((-p).1, (-p).2) := Prod.ext rfl rfl
          rw [h1, h2, card_zParallelogramOpen_upper_tri hq1 hp2']
          congr 1; unfold zDet; ring
        · have hneg_det : zDet (-q) p = zDet q (-p) := by
            rw [zDet_neg_left, zDet_neg_right]
          have hsame2 := card_zParallelogramOpen_eq_of_same_lattice (by rw [hswap_det]; exact hd0)
            (by rw [hneg_det, hswap_det]; exact hd0)
            ⟨-1, 0, by simp⟩ ⟨0, -1, by simp⟩ ⟨-1, 0, by simp⟩ ⟨0, -1, by simp⟩
          rw [hsame2, ← hneg_det]
          have h1 : -q = (-q.1, 0) := Prod.ext rfl (by simp [hq2])
          have h2 : p = (p.1, p.2) := Prod.ext rfl rfl
          rw [h1, h2, card_zParallelogramOpen_upper_tri (by omega) (by dsimp at hp2'; omega)]
          congr 1; unfold zDet; ring
      · -- Both `p.2 ≠ 0` and `q.2 ≠ 0`: Euclidean shear step reduces `p.2.natAbs + q.2.natAbs`!
        by_cases hle : p.2.natAbs ≤ q.2.natAbs
        · -- Make `p'.2 > 0` by negating both if `p.2 < 0`, then shear `q' ↦ q' - (q'.2 / p'.2) • p'`.
          let s : ℤ := if 0 < p.2 then 1 else -1
          have hs2 : s * s = 1 := by dsimp [s]; split_ifs <;> norm_num
          let p1 : ℤ × ℤ := s • p
          let q1 : ℤ × ℤ := s • q
          have hp1_pos : 0 < p1.2 := by dsimp [p1, s]; split_ifs with h <;> simp <;> omega
          have hd1 : zDet p1 q1 = zDet p q := by
            dsimp [p1, q1]; rw [zDet_smul_left, zDet_smul_right, ← mul_assoc, hs2, one_mul]
          let k : ℤ := q1.2 / p1.2
          let q2 : ℤ × ℤ := q1 - k • p1
          have hq2_snd : q2.2 = q1.2 % p1.2 := by
            change q1.2 - k * p1.2 = q1.2 % p1.2
            dsimp only [k]
            have := Int.mul_ediv_add_emod q1.2 p1.2; linarith
          have hq2_lt : q2.2.natAbs < p1.2.natAbs := by
            have h0 : 0 ≤ q2.2 := by rw [hq2_snd]; exact Int.emod_nonneg _ hp1_pos.ne'
            have h1 : q2.2 < p1.2 := by rw [hq2_snd]; exact Int.emod_lt_of_pos _ hp1_pos
            omega
          have hp1_abs : p1.2.natAbs = p.2.natAbs := by
            dsimp [p1, s]; split_ifs <;> simp
          have hdec : p1.2.natAbs + q2.2.natAbs ≤ N := by omega
          have hd2 : zDet p1 q2 = zDet p q := by
            calc zDet p1 q2 = zDet p1 q1 - zDet p1 (k • p1) := zDet_sub_right _ _ _
              _ = zDet p1 q1 - k * zDet p1 p1 := by rw [zDet_smul_right k p1 p1]
              _ = zDet p q := by rw [zDet_self, mul_zero, sub_zero, hd1]
          have hsame := card_zParallelogramOpen_eq_of_same_lattice hd0 (by rw [hd2]; exact hd0)
            ⟨s, 0, by simp [p1]⟩
            ⟨-k * s, s, by dsimp [q2, q1, p1]; ext <;> simp <;> ring⟩
            ⟨s, 0, by dsimp [p1]; ext <;> simp [← mul_assoc, hs2]⟩
            ⟨k * s, s, by
              dsimp only [q2, q1, p1]
              ext
              · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
                calc q.1 = (s * s) * q.1 := by rw [hs2, one_mul]
                  _ = k * s * (s * p.1) + s * (s * q.1 - k * (s * p.1)) := by ring
              · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
                calc q.2 = (s * s) * q.2 := by rw [hs2, one_mul]
                  _ = k * s * (s * p.2) + s * (s * q.2 - k * (s * p.2)) := by ring⟩
          rw [hsame, ← hd2]
          exact ih p1 q2 hdec (by rw [hd2]; exact hd0)
        · -- `q.2.natAbs < p.2.natAbs`: shear `p1` by `q1` instead!
          let s : ℤ := if 0 < q.2 then 1 else -1
          have hs2 : s * s = 1 := by dsimp [s]; split_ifs <;> norm_num
          let p1 : ℤ × ℤ := s • p
          let q1 : ℤ × ℤ := s • q
          have hq1_pos : 0 < q1.2 := by dsimp [q1, s]; split_ifs with h <;> simp <;> omega
          have hd1 : zDet p1 q1 = zDet p q := by
            dsimp [p1, q1]; rw [zDet_smul_left, zDet_smul_right, ← mul_assoc, hs2, one_mul]
          let k : ℤ := p1.2 / q1.2
          let p2 : ℤ × ℤ := p1 - k • q1
          have hp2_snd : p2.2 = p1.2 % q1.2 := by
            change p1.2 - k * q1.2 = p1.2 % q1.2
            dsimp only [k]
            have := Int.mul_ediv_add_emod p1.2 q1.2; linarith
          have hp2_lt : p2.2.natAbs < q1.2.natAbs := by
            have h0 : 0 ≤ p2.2 := by rw [hp2_snd]; exact Int.emod_nonneg _ hq1_pos.ne'
            have h1 : p2.2 < q1.2 := by rw [hp2_snd]; exact Int.emod_lt_of_pos _ hq1_pos
            omega
          have hq1_abs : q1.2.natAbs = q.2.natAbs := by
            dsimp [q1, s]; split_ifs <;> simp
          have hdec : p2.2.natAbs + q1.2.natAbs ≤ N := by omega
          have hd2 : zDet p2 q1 = zDet p q := by
            calc zDet p2 q1 = zDet p1 q1 - zDet (k • q1) q1 := zDet_sub_left _ _ _
              _ = zDet p1 q1 - k * zDet q1 q1 := by rw [zDet_smul_left k q1 q1]
              _ = zDet p q := by rw [zDet_self, mul_zero, sub_zero, hd1]
          have hsame := card_zParallelogramOpen_eq_of_same_lattice hd0 (by rw [hd2]; exact hd0)
            ⟨s, -k * s, by dsimp [p2, p1, q1]; ext <;> simp <;> ring⟩
            ⟨0, s, by simp [q1]⟩
            ⟨s, k * s, by
              dsimp only [p2, p1, q1]
              ext
              · simp only [Prod.fst_add, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]
                calc p.1 = (s * s) * p.1 := by rw [hs2, one_mul]
                  _ = s * (s * p.1 - k * (s * q.1)) + k * s * (s * q.1) := by ring
              · simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
                calc p.2 = (s * s) * p.2 := by rw [hs2, one_mul]
                  _ = s * (s * p.2 - k * (s * q.2)) + k * s * (s * q.2) := by ring⟩
            ⟨0, s, by dsimp [q1]; ext <;> simp [← mul_assoc, hs2]⟩
          rw [hsame, ← hd2]
          exact ih p2 q1 hdec (by rw [hd2]; exact hd0)

/-- Exact primitive factorization of any nonzero `p : ℤ × ℤ`: `p = (zGcd p : ℤ) • u` with
`zGcd u = 1`, and Bézout multiples characterize `{w : zDet p w = 0}`. -/
private lemma zPrimitive_factor {p : ℤ × ℤ} (hp : p ≠ 0) :
    ∃ u : ℤ × ℤ, p = (zGcd p : ℤ) • u ∧
      (∀ w : ℤ × ℤ, zDet p w = 0 ↔ ∃ j : ℤ, w = j • u) := by
  set g : ℕ := zGcd p
  have hg_pos : 0 < g := zGcd_pos_of_ne_zero hp
  have hg_ne : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have h1 : (g : ℤ) ∣ p.1 := Int.natCast_dvd.2 (Nat.gcd_dvd_left p.1.natAbs p.2.natAbs)
  have h2 : (g : ℤ) ∣ p.2 := Int.natCast_dvd.2 (Nat.gcd_dvd_right p.1.natAbs p.2.natAbs)
  rcases h1 with ⟨u1, hu1⟩
  rcases h2 with ⟨u2, hu2⟩
  refine ⟨(u1, u2), Prod.ext (by simp [hu1]) (by simp [hu2]), ?_⟩
  -- Show `Nat.gcd u1.natAbs u2.natAbs = 1`!
  have hcop : Nat.gcd u1.natAbs u2.natAbs = 1 := by
    have hmul : g * Nat.gcd u1.natAbs u2.natAbs = g := by
      have ha : p.1.natAbs = g * u1.natAbs := by
        rw [hu1, Int.natAbs_mul, Int.natAbs_natCast]
      have hb : p.2.natAbs = g * u2.natAbs := by
        rw [hu2, Int.natAbs_mul, Int.natAbs_natCast]
      rw [← Nat.gcd_mul_left, ← ha, ← hb]; rfl
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by linarith)
  -- Bézout coefficients `a * u1 + b * u2 = 1`!
  have hbez : ∃ a b : ℤ, a * u1 + b * u2 = 1 := by
    have h := Int.gcd_eq_gcd_ab u1 u2
    have hgcd1 : (Int.gcd u1 u2 : ℤ) = 1 := by
      change (Nat.gcd u1.natAbs u2.natAbs : ℤ) = 1
      rw [hcop]; rfl
    rw [hgcd1] at h
    exact ⟨Int.gcdA u1 u2, Int.gcdB u1 u2, by linarith⟩
  rcases hbez with ⟨a, b, hab⟩
  intro w
  constructor
  · intro hdet
    have hu_det : u1 * w.2 = u2 * w.1 := by
      have h0 : (g : ℤ) * (u1 * w.2 - u2 * w.1) = 0 := by
        unfold zDet at hdet; rw [hu1, hu2] at hdet; linarith
      have := (mul_eq_zero.1 h0).resolve_left hg_ne
      linarith
    refine ⟨a * w.1 + b * w.2, Prod.ext ?_ ?_⟩
    · simp only [Prod.smul_fst, smul_eq_mul]
      calc w.1 = (a * u1 + b * u2) * w.1 := by rw [hab, one_mul]
        _ = a * w.1 * u1 + b * (u2 * w.1) := by ring
        _ = a * w.1 * u1 + b * (u1 * w.2) := by rw [← hu_det]
        _ = (a * w.1 + b * w.2) * u1 := by ring
    · simp only [Prod.smul_snd, smul_eq_mul]
      calc w.2 = (a * u1 + b * u2) * w.2 := by rw [hab, one_mul]
        _ = a * (u1 * w.2) + b * w.2 * u2 := by ring
        _ = a * (u2 * w.1) + b * w.2 * u2 := by rw [hu_det]
        _ = (a * w.1 + b * w.2) * u2 := by ring
  · rintro ⟨j, rfl⟩
    unfold zDet; rw [hu1, hu2]; simp; ring

/-- Half-open boundary segment count: `#{z ∈ zBox B | det(p, z) = 0 ∧ 0 ≤ det(z, q) < det(p, q)} = zGcd p`. -/
private lemma card_zEdgeHalfOpen_eq_zGcd {p q : ℤ × ℤ} (hd : 0 < zDet p q) :
    ((zBox (zParaBound p q)).filter fun z =>
      zDet p z = 0 ∧ 0 ≤ zDet z q ∧ zDet z q < zDet p q).card = zGcd p := by
  have hp_ne : p ≠ 0 := by
    intro h0; rw [h0] at hd; unfold zDet at hd; simp at hd
  obtain ⟨u, hpu, hu_char⟩ := zPrimitive_factor hp_ne
  have hg_pos : 0 < (zGcd p : ℤ) := by exact_mod_cast zGcd_pos_of_ne_zero hp_ne
  have hdpq : zDet p q = (zGcd p : ℤ) * zDet u q := by
    conv_lhs => rw [hpu]
    exact zDet_smul_left _ _ _
  have hdu_pos : 0 < zDet u q := by
    nlinarith only [hdpq, hg_pos, hd]
  symm
  rw [← Fintype.card_fin (zGcd p), ← Finset.card_univ]
  refine Finset.card_bij (fun (j : Fin (zGcd p)) _ => (j : ℤ) • u) ?_ ?_ ?_
  · intro j _
    simp only [Finset.mem_filter]
    have hj0 : 0 ≤ (j : ℤ) := by omega
    have hj1 : (j : ℤ) < (zGcd p : ℤ) := by exact_mod_cast j.2
    have hdet0 : zDet p ((j : ℤ) • u) = 0 := (hu_char _).2 ⟨(j : ℤ), rfl⟩
    have hdetq : zDet ((j : ℤ) • u) q = (j : ℤ) * zDet u q := zDet_smul_left _ _ _
    have h1 : 0 ≤ zDet ((j : ℤ) • u) q := by rw [hdetq]; nlinarith
    have h2 : zDet ((j : ℤ) • u) q < zDet p q := by rw [hdetq, hdpq]; nlinarith
    exact ⟨mem_zBox_zParaBound_of_parallelogram ((j : ℤ) • u) hd h1 h2.le (by linarith) (by linarith),
      hdet0, h1, h2⟩
  · intro j₁ _ j₂ _ heq
    have h1 : (j₁ : ℤ) * zDet u q = (j₂ : ℤ) * zDet u q := by
      have := congrArg (fun w => zDet w q) heq
      rw [zDet_smul_left, zDet_smul_left] at this
      exact this
    have : (j₁ : ℤ) = (j₂ : ℤ) := mul_right_cancel₀ hdu_pos.ne' h1
    exact Fin.ext (by omega)
  · intro z hz
    simp only [Finset.mem_filter] at hz
    obtain ⟨j, rfl⟩ := (hu_char z).1 hz.2.1
    rw [zDet_smul_left, hdpq] at hz
    have hj0 : 0 ≤ j := by nlinarith only [hz.2.2.1, hdu_pos]
    have hj1 : j < (zGcd p : ℤ) := by nlinarith only [hz.2.2.2, hdu_pos]
    refine ⟨⟨j.toNat, by omega⟩, Finset.mem_univ _, ?_⟩
    congr 1; exact Int.toNat_of_nonneg hj0

/-- Closed segment lattice point count:
`#{z ∈ zBox B | det(p, z) = 0 ∧ 0 ≤ det(z, q) ≤ det(p, q)} = zGcd p + 1`. -/
private lemma card_zEdgeClosed_eq_zGcd_add_one {p q : ℤ × ℤ} (hd : 0 < zDet p q) :
    ((zBox (zParaBound p q)).filter fun z =>
      zDet p z = 0 ∧ 0 ≤ zDet z q ∧ zDet z q ≤ zDet p q).card = zGcd p + 1 := by
  have hsplit :
      ((zBox (zParaBound p q)).filter fun z =>
        zDet p z = 0 ∧ 0 ≤ zDet z q ∧ zDet z q ≤ zDet p q) =
      insert p ((zBox (zParaBound p q)).filter fun z =>
        zDet p z = 0 ∧ 0 ≤ zDet z q ∧ zDet z q < zDet p q) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hzb, h0, h1, h2⟩
      rcases lt_or_eq_of_le h2 with hlt | heq
      · exact Or.inr ⟨hzb, h0, h1, hlt⟩
      · left
        have hc := zDet_cramer p q z
        rw [h0, heq, zero_smul, add_zero] at hc
        have hx : zDet p q * z.1 = zDet p q * p.1 := by simpa using congrArg Prod.fst hc
        have hy : zDet p q * z.2 = zDet p q * p.2 := by simpa using congrArg Prod.snd hc
        exact Prod.ext (mul_left_cancel₀ hd.ne' hx) (mul_left_cancel₀ hd.ne' hy)
    · rintro (hzp | ⟨hzb, h0, h1, hlt⟩)
      · rw [hzp]
        exact ⟨mem_zBox_of_abs_le
          (by dsimp [zParaBound]; linarith [abs_nonneg q.1, abs_nonneg p.2, abs_nonneg q.2])
          (by dsimp [zParaBound]; linarith [abs_nonneg p.1, abs_nonneg q.1, abs_nonneg q.2]),
          zDet_self p, hd.le, le_rfl⟩
      · exact ⟨hzb, h0, h1, hlt.le⟩
  have hnotmem : p ∉ (zBox (zParaBound p q)).filter (fun z =>
      zDet p z = 0 ∧ 0 ≤ zDet z q ∧ zDet z q < zDet p q) := by
    simp
  rw [hsplit, Finset.card_insert_of_notMem hnotmem, card_zEdgeHalfOpen_eq_zGcd hd]

/-- Closed lattice parallelogram cardinality: `|P̄ ∩ ℤ²| = det(p, q) + zGcd p + zGcd q + 1`. -/
private lemma card_zParallelogramClosed_eq {p q : ℤ × ℤ} (hd : 0 < zDet p q) :
    (zParallelogramClosed p q).card = (zDet p q).toNat + zGcd p + zGcd q + 1 := by
  set S0 := zParallelogramOpen p q
  set S1 := (zBox (zParaBound p q)).filter fun z =>
    0 ≤ zDet z q ∧ zDet z q < zDet p q ∧ zDet p z = zDet p q
  set S2 := (zBox (zParaBound p q)).filter fun z =>
    zDet z q = zDet p q ∧ 0 ≤ zDet p z ∧ zDet p z < zDet p q
  set S3 : Finset (ℤ × ℤ) := {p + q}
  have hunion : zParallelogramClosed p q = S0 ∪ S1 ∪ S2 ∪ S3 := by
    ext z
    simp only [Finset.mem_union, S3, Finset.mem_singleton]
    rw [mem_zParallelogramClosed_iff hd]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      rcases lt_or_eq_of_le h2 with h2lt | h2eq <;> rcases lt_or_eq_of_le h4 with h4lt | h4eq
      · left; left; left; exact (mem_zParallelogramOpen_iff hd).2 ⟨h1, h2lt, h3, h4lt⟩
      · left; left; right
        exact Finset.mem_filter.2 ⟨mem_zBox_zParaBound_of_parallelogram z hd h1 h2 h3 h4, h1, h2lt, h4eq⟩
      · left; right
        exact Finset.mem_filter.2 ⟨mem_zBox_zParaBound_of_parallelogram z hd h1 h2 h3 h4, h2eq, h3, h4lt⟩
      · right
        have hc := zDet_cramer p q z
        rw [h2eq, h4eq] at hc
        have hx : zDet p q * z.1 = zDet p q * (p.1 + q.1) := by
          have := congrArg Prod.fst hc; simp at this; linarith
        have hy : zDet p q * z.2 = zDet p q * (p.2 + q.2) := by
          have := congrArg Prod.snd hc; simp at this; linarith
        exact Prod.ext (mul_left_cancel₀ hd.ne' hx) (mul_left_cancel₀ hd.ne' hy)
    · rintro (((hz | hz) | hz) | hz)
      · rw [mem_zParallelogramOpen_iff hd] at hz
        exact ⟨hz.1, hz.2.1.le, hz.2.2.1, hz.2.2.2.le⟩
      · simp only [S1, Finset.mem_filter] at hz
        exact ⟨hz.2.1, hz.2.2.1.le, by linarith, hz.2.2.2.le⟩
      · simp only [S2, Finset.mem_filter] at hz
        exact ⟨by linarith, hz.2.1.le, hz.2.2.1, hz.2.2.2.le⟩
      · rw [hz, zDet_add_left, zDet_self, add_zero, zDet_add_right, zDet_self, zero_add]
        exact ⟨hd.le, le_rfl, hd.le, le_rfl⟩
  have hS1_card : S1.card = zGcd p := by
    rw [← card_zEdgeHalfOpen_eq_zGcd hd]
    refine Finset.card_bij (fun z _ => z - q) ?_ (fun _ _ _ _ h => sub_left_inj.1 h) ?_
    · intro z hz
      simp only [S1, Finset.mem_filter] at hz
      have h1 : zDet p (z - q) = 0 := by rw [zDet_sub_right, hz.2.2.2, sub_self]
      have h2 : zDet (z - q) q = zDet z q := by rw [zDet_sub_left, zDet_self, sub_zero]
      exact Finset.mem_filter.2 ⟨mem_zBox_zParaBound_of_parallelogram (z - q) hd
        (by linarith) (by linarith) (by linarith) (by linarith), h1, by linarith, by linarith⟩
    · intro w hw
      simp only [Finset.mem_filter] at hw
      have h1 : zDet (w + q) q = zDet w q := by rw [zDet_add_left, zDet_self, add_zero]
      have h2 : zDet p (w + q) = zDet p q := by rw [zDet_add_right, hw.2.1, zero_add]
      exact ⟨w + q, Finset.mem_filter.2 ⟨mem_zBox_zParaBound_of_parallelogram (w + q) hd
        (by linarith) (by linarith) (by linarith) (by linarith), by linarith, by linarith, h2⟩,
        add_sub_cancel_right w q⟩
  have hS2_card : S2.card = zGcd q := by
    have hd' : 0 < zDet q (-p) := by rw [zDet_neg_right, zDet_anticomm, neg_neg]; exact hd
    rw [← card_zEdgeHalfOpen_eq_zGcd hd']
    refine Finset.card_bij (fun z _ => z - p) ?_ (fun _ _ _ _ h => sub_left_inj.1 h) ?_
    · intro z hz
      simp only [S2, Finset.mem_filter] at hz
      have h1 : zDet q (z - p) = 0 := by rw [zDet_sub_right, zDet_anticomm q z, zDet_anticomm q p]; linarith
      have h2 : zDet (z - p) (-p) = zDet p z := by
        rw [zDet_neg_right, zDet_sub_left, zDet_self, sub_zero, zDet_anticomm, neg_neg]
      have hdp : zDet q (-p) = zDet p q := by rw [zDet_neg_right, zDet_anticomm, neg_neg]
      exact Finset.mem_filter.2 ⟨mem_zBox_zParaBound_of_parallelogram (z - p) hd'
        (by linarith) (by linarith) (by linarith) (by linarith),
        h1, by linarith, by linarith⟩
    · intro w hw
      simp only [Finset.mem_filter] at hw
      have hdp : zDet q (-p) = zDet p q := by rw [zDet_neg_right, zDet_anticomm, neg_neg]
      have h1 : zDet (w + p) q = zDet p q := by
        rw [zDet_add_left, zDet_anticomm w q, hw.2.1, neg_zero, zero_add]
      have h2 : zDet p (w + p) = zDet w (-p) := by
        rw [zDet_add_right, zDet_self, add_zero, zDet_neg_right, zDet_anticomm]
      exact ⟨w + p, Finset.mem_filter.2 ⟨mem_zBox_zParaBound_of_parallelogram (w + p) hd
        (by linarith) (by linarith) (by linarith) (by linarith), h1, by linarith, by linarith⟩,
        add_sub_cancel_right w p⟩
  have hd01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]; intro z hz0 hz1
    rw [mem_zParallelogramOpen_iff hd] at hz0; simp only [S1, Finset.mem_filter] at hz1; linarith
  have hd012 : Disjoint (S0 ∪ S1) S2 := by
    rw [Finset.disjoint_left]; intro z hz01 hz2
    simp only [S2, Finset.mem_filter] at hz2
    rcases Finset.mem_union.1 hz01 with hz0 | hz1
    · rw [mem_zParallelogramOpen_iff hd] at hz0; linarith
    · simp only [S1, Finset.mem_filter] at hz1; linarith
  have hd0123 : Disjoint (S0 ∪ S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro z hz hz3
    rw [Finset.mem_singleton] at hz3; subst hz3
    have hzq : zDet (p + q) q = zDet p q := by rw [zDet_add_left, zDet_self, add_zero]
    have hpz : zDet p (p + q) = zDet p q := by rw [zDet_add_right, zDet_self, zero_add]
    rcases Finset.mem_union.1 hz with hz01 | hz2
    · rcases Finset.mem_union.1 hz01 with hz0 | hz1
      · rw [mem_zParallelogramOpen_iff hd] at hz0; linarith
      · simp only [S1, Finset.mem_filter] at hz1; linarith
    · simp only [S2, Finset.mem_filter] at hz2; linarith
  rw [hunion, Finset.card_union_of_disjoint hd0123, Finset.card_union_of_disjoint hd012,
    Finset.card_union_of_disjoint hd01, card_zParallelogramOpen_eq_zDet p q hd, hS1_card, hS2_card,
    Finset.card_singleton]

/-- **Exact Pick's Theorem for Any Nondegenerate Lattice Triangle `△(0, p, q)`:**
`2 * |zTriangle p q| = (zDet p q).toNat + zGcd p + zGcd q + zGcd (p - q) + 2`. -/
theorem card_zTriangle_pick {p q : ℤ × ℤ} (hd : 0 < zDet p q) :
    2 * (zTriangle p q).card = (zDet p q).toNat + zGcd p + zGcd q + zGcd (p - q) + 2 := by
  let T := zTriangle p q
  let T' := (zBox (zParaBound p q)).filter fun z =>
    zDet z q ≤ zDet p q ∧ zDet p z ≤ zDet p q ∧ zDet p q ≤ zDet z q + zDet p z
  have hT'_card : T'.card = T.card := by
    refine Finset.card_bij (fun z _ => (p + q) - z) ?_ (fun _ _ _ _ h => sub_right_inj.1 h) ?_
    · intro z hz
      simp only [T', Finset.mem_filter] at hz
      rw [mem_zTriangle_iff hd]
      have h1 : zDet ((p + q) - z) q = zDet p q - zDet z q := by
        rw [zDet_sub_left, zDet_add_left, zDet_self, add_zero]
      have h2 : zDet p ((p + q) - z) = zDet p q - zDet p z := by
        rw [zDet_sub_right, zDet_add_right, zDet_self, zero_add]
      exact ⟨by linarith, by linarith, by linarith⟩
    · intro w hw
      rw [mem_zTriangle_iff hd] at hw
      have h1 : zDet ((p + q) - w) q = zDet p q - zDet w q := by
        rw [zDet_sub_left, zDet_add_left, zDet_self, add_zero]
      have h2 : zDet p ((p + q) - w) = zDet p q - zDet p w := by
        rw [zDet_sub_right, zDet_add_right, zDet_self, zero_add]
      refine ⟨(p + q) - w, Finset.mem_filter.2 ⟨mem_zBox_zParaBound_of_parallelogram ((p + q) - w) hd
        (by linarith) (by linarith) (by linarith) (by linarith),
        by linarith, by linarith, by linarith⟩, by abel⟩
  have hunion : T ∪ T' = zParallelogramClosed p q := by
    ext z
    rw [Finset.mem_union, mem_zTriangle_iff hd, mem_zParallelogramClosed_iff hd]
    constructor
    · rintro (⟨h1, h2, h3⟩ | hz')
      · exact ⟨h1, by linarith, h2, by linarith⟩
      · simp only [T', Finset.mem_filter] at hz'
        exact ⟨by linarith, hz'.2.1, by linarith, hz'.2.2.1⟩
    · rintro ⟨h1, h2, h3, h4⟩
      by_cases hsum : zDet z q + zDet p z ≤ zDet p q
      · exact Or.inl ⟨h1, h3, hsum⟩
      · right
        exact Finset.mem_filter.2 ⟨mem_zBox_zParaBound_of_parallelogram z hd h1 h2 h3 h4,
          h2, h4, by linarith⟩
  have hinter : (T ∩ T').card = zGcd (p - q) + 1 := by
    have hd' : 0 < zDet (p - q) q := by rw [zDet_sub_left, zDet_self, sub_zero]; exact hd
    rw [← card_zEdgeClosed_eq_zGcd_add_one hd']
    refine Finset.card_bij (fun z _ => z - q) ?_ (fun _ _ _ _ h => sub_left_inj.1 h) ?_
    · intro z hz
      rw [Finset.mem_inter, mem_zTriangle_iff hd] at hz
      simp only [T', Finset.mem_filter] at hz
      have hsum : zDet z q + zDet p z = zDet p q := by linarith
      have h1 : zDet (p - q) (z - q) = 0 := by
        rw [zDet_sub_left, zDet_sub_right, zDet_sub_right, zDet_self, sub_zero, zDet_anticomm q z]
        linarith
      have h2 : zDet (z - q) q = zDet z q := by rw [zDet_sub_left, zDet_self, sub_zero]
      have hdp : zDet (p - q) q = zDet p q := by rw [zDet_sub_left, zDet_self, sub_zero]
      exact Finset.mem_filter.2 ⟨mem_zBox_zParaBound_of_parallelogram (z - q) hd'
        (by linarith) (by linarith) (by linarith) (by linarith),
        h1, by linarith, by linarith⟩
    · intro w hw
      simp only [Finset.mem_filter] at hw
      have hdp : zDet (p - q) q = zDet p q := by rw [zDet_sub_left, zDet_self, sub_zero]
      have h1 : zDet (w + q) q = zDet w q := by rw [zDet_add_left, zDet_self, add_zero]
      have h2 : zDet p (w + q) = zDet p q - zDet w q := by
        have h0 := hw.2.1
        rw [zDet_sub_left, zDet_anticomm q w] at h0
        rw [zDet_add_right]; linarith
      have hsum : zDet (w + q) q + zDet p (w + q) = zDet p q := by linarith
      refine ⟨w + q, Finset.mem_inter.2 ⟨(mem_zTriangle_iff hd).2 ⟨by linarith, by linarith, by linarith⟩,
        Finset.mem_filter.2 ⟨mem_zBox_zParaBound_of_parallelogram (w + q) hd
          (by linarith) (by linarith) (by linarith) (by linarith),
          by linarith, by linarith, by linarith⟩⟩, add_sub_cancel_right w q⟩
  have hie := Finset.card_union_add_card_inter T T'
  rw [hunion, card_zParallelogramClosed_eq hd, hT'_card, hinter] at hie
  dsimp only [T] at hie
  omega

/-! ### 3. Convex Lattice Polygon Pick Upper Bound via Fan-Indicator Telescoping -/

/-- Strict supporting-line inequality: for a `CyclicPoly E m` of extreme points (`v ∉ conv(E \ {v})`),
every vertex `P.v k` with `k ≠ i` and `k ≠ cyclicNext i` lies strictly on the positive side of edge `i`. -/
private lemma cyclicPoly_det2_edge_strict {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    (hExt : ∀ v ∈ E, v ∉ convexHull ℝ ((E.erase v : Finset Plane) : Set Plane))
    (i k : Fin m) (hki : k ≠ i) (hkn : k ≠ cyclicNext (by have := P.hm; omega) i) :
    0 < det2 (P.v (cyclicNext (by have := P.hm; omega) i) - P.v i) (P.v k - P.v i) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  have hge := P.support_nonneg i (P.v k) (subset_convexHull ℝ (E : Set Plane) (P.v_mem k))
  refine lt_of_le_of_ne hge (fun heq => ?_)
  -- `P.v k - P.v i` is collinear with `e = P.v (nxt i) - P.v i ≠ 0`!
  set e : Plane := P.v (cyclicNext hm0 i) - P.v i
  have he_ne : e ≠ 0 := sub_ne_zero.2 fun h => cyclicNext_ne_self (by omega) i (P.v_inj h)
  have he_sq : 0 < ‖e‖ ^ 2 := by positivity
  set t : ℝ := inner ℝ (P.v k - P.v i) e / ‖e‖ ^ 2
  have hcol : P.v k - P.v i = t • e := by
    apply plane_ext
    · have h0 : ‖e‖ ^ 2 * (P.v k - P.v i) 0 = inner ℝ (P.v k - P.v i) e * e 0 := by
        rw [norm_sq_plane_eq, inner_plane_eq]
        have hdet : e 0 * (P.v k - P.v i) 1 - e 1 * (P.v k - P.v i) 0 = 0 := heq.symm
        have hid : (e 0 ^ 2 + e 1 ^ 2) * (P.v k - P.v i) 0 -
            ((P.v k - P.v i) 0 * e 0 + (P.v k - P.v i) 1 * e 1) * e 0 =
            -e 1 * (e 0 * (P.v k - P.v i) 1 - e 1 * (P.v k - P.v i) 0) := by ring
        rw [hdet, mul_zero] at hid; linarith
      simp only [PiLp.smul_apply, smul_eq_mul, t]
      field_simp [he_sq.ne']; linarith
    · have h1 : ‖e‖ ^ 2 * (P.v k - P.v i) 1 = inner ℝ (P.v k - P.v i) e * e 1 := by
        rw [norm_sq_plane_eq, inner_plane_eq]
        have hdet : e 0 * (P.v k - P.v i) 1 - e 1 * (P.v k - P.v i) 0 = 0 := heq.symm
        have hid : (e 0 ^ 2 + e 1 ^ 2) * (P.v k - P.v i) 1 -
            ((P.v k - P.v i) 0 * e 0 + (P.v k - P.v i) 1 * e 1) * e 1 =
            e 0 * (e 0 * (P.v k - P.v i) 1 - e 1 * (P.v k - P.v i) 0) := by ring
        rw [hdet, mul_zero] at hid; linarith
      simp only [PiLp.smul_apply, smul_eq_mul, t]
      field_simp [he_sq.ne']; linarith
  -- Three distinct points `P.v i`, `P.v (nxt i)`, `P.v k` on a line: one lies in the segment of the other two!
  have ht0 : t ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hcol
    exact hki (P.v_inj (sub_eq_zero.1 hcol))
  have ht1 : t ≠ 1 := by
    intro h1; rw [h1, one_smul] at hcol
    have : P.v k = P.v (cyclicNext hm0 i) := by
      have := congrArg (· + P.v i) hcol; simpa [e] using this
    exact hkn (P.v_inj this)
  have hseg : ∀ {a b c : Plane}, a ∈ E → b ∈ E → c ∈ E → a ≠ c → b ≠ c →
      ∀ {s : ℝ}, 0 ≤ s → s ≤ 1 → c = (1 - s) • a + s • b → False := by
    intro a b c ha hb hc hac hbc s hs0 hs1 hcomb
    apply hExt c hc
    have ha' : a ∈ convexHull ℝ ((E.erase c : Finset Plane) : Set Plane) :=
      subset_convexHull ℝ _ (Finset.mem_erase.2 ⟨hac, ha⟩)
    have hb' : b ∈ convexHull ℝ ((E.erase c : Finset Plane) : Set Plane) :=
      subset_convexHull ℝ _ (Finset.mem_erase.2 ⟨hbc, hb⟩)
    have hmem : (1 - s) • a + s • b ∈ convexHull ℝ ((E.erase c : Finset Plane) : Set Plane) :=
      (convex_convexHull ℝ _) ha' hb' (a := 1 - s) (b := s) (by linarith) hs0 (by ring)
    rwa [← hcomb] at hmem
  rcases lt_or_gt_of_ne ht0 with hlt0 | hgt0
  · -- `t < 0`: `P.v i` lies between `P.v k` and `P.v (nxt i)`!
    set s : ℝ := (-t) / (1 - t)
    have hden : 0 < 1 - t := by linarith
    refine hseg (P.v_mem k) (P.v_mem (cyclicNext hm0 i)) (P.v_mem i)
      (fun h => hki (P.v_inj h)) (fun h => cyclicNext_ne_self (by omega) i (P.v_inj h))
      (s := s) (div_nonneg (by linarith) hden.le) (by rw [div_le_one hden]; linarith) ?_
    have hvk : P.v k = P.v i + t • (P.v (cyclicNext hm0 i) - P.v i) := by
      have := congrArg (· + P.v i) hcol; simpa [e, add_comm] using this
    rw [hvk]; apply plane_ext <;> simp [s] <;> field_simp [hden.ne'] <;> ring
  · rcases lt_or_gt_of_ne ht1 with hlt1 | hgt1
    · -- `0 < t < 1`: `P.v k` lies between `P.v i` and `P.v (nxt i)`!
      refine hseg (P.v_mem i) (P.v_mem (cyclicNext hm0 i)) (P.v_mem k)
        (fun h => hki (P.v_inj h.symm)) (fun h => hkn (P.v_inj h.symm))
        (s := t) hgt0.le hlt1.le ?_
      have hvk : P.v k = P.v i + t • (P.v (cyclicNext hm0 i) - P.v i) := by
        have := congrArg (· + P.v i) hcol; simpa [e, add_comm] using this
      rw [hvk]; apply plane_ext <;> simp <;> ring
    · -- `1 < t`: `P.v (nxt i)` lies between `P.v i` and `P.v k`!
      set s : ℝ := 1 / t
      refine hseg (P.v_mem i) (P.v_mem k) (P.v_mem (cyclicNext hm0 i))
        (fun h => cyclicNext_ne_self (by omega) i (P.v_inj h.symm)) (fun h => hkn (P.v_inj h))
        (s := s) (by positivity) (by rw [div_le_one hgt0]; linarith) ?_
      have hvk : P.v k = P.v i + t • (P.v (cyclicNext hm0 i) - P.v i) := by
        have := congrArg (· + P.v i) hcol; simpa [e, add_comm] using this
      rw [hvk]; apply plane_ext <;> simp [s] <;> field_simp [hgt0.ne'] <;> ring

/-- **Pure-Algebraic Fan Ordering Lemma (Zero Trig):**
For any strictly convex `P : CyclicPoly E m` of extreme points, every pair of fan rays
`1 ≤ j < j' < m` from `P.v 0` is positively oriented: `0 < det2 (P.v j - P.v 0) (P.v j' - P.v 0)`. -/
private lemma cyclicPoly_fan_det2_pos {E : Finset Plane} {m : ℕ} (P : CyclicPoly E m)
    (hExt : ∀ v ∈ E, v ∉ convexHull ℝ ((E.erase v : Finset Plane) : Set Plane))
    {j j' : Fin m} (hj : 1 ≤ j.1) (hjj' : j.1 < j'.1) :
    0 < det2 (P.v j - P.v ⟨0, by have := P.hm; omega⟩) (P.v j' - P.v ⟨0, by have := P.hm; omega⟩) := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  let u : Fin m → Plane := fun k => P.v k - P.v ⟨0, hm0⟩
  have hu1_pos : ∀ k : Fin m, 2 ≤ k.1 → 0 < det2 (u ⟨1, by omega⟩) (u k) := by
    intro k hk
    have h1 := cyclicPoly_det2_edge_strict P hExt ⟨0, hm0⟩ k
      (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      (fun h => by
        have := congrArg Fin.val h; dsimp [cyclicNext] at this
        rw [Nat.mod_eq_of_lt (show 0 + 1 < m by omega)] at this; omega)
    have hnxt : cyclicNext hm0 ⟨0, hm0⟩ = ⟨1, by omega⟩ := by
      apply Fin.ext; dsimp [cyclicNext]; rw [Nat.mod_eq_of_lt (by omega)]
    rwa [hnxt] at h1
  by_cases hj1 : j.1 = 1
  · have hjj : 2 ≤ j'.1 := by omega
    have : j = ⟨1, by omega⟩ := Fin.ext hj1
    rw [this]; exact hu1_pos j' hjj
  · -- Both `j.1 ≥ 2` and `j'.1 ≥ 3`: use the exact algebraic slope `σ(k) = ⟨u k, u 1⟩ / det2 (u 1) (u k)`!
    have hconsec : ∀ k : Fin m, 1 ≤ k.1 → (hk2 : k.1 + 1 < m) →
        0 < det2 (u k) (u ⟨k.1 + 1, hk2⟩) := by
      intro k hk1 hk2
      have h1 := cyclicPoly_det2_edge_strict P hExt k ⟨0, hm0⟩
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (fun h => by
          have := congrArg Fin.val h; dsimp [cyclicNext] at this
          rw [Nat.mod_eq_of_lt hk2] at this; omega)
      have hnxt : cyclicNext hm0 k = ⟨k.1 + 1, hk2⟩ := by
        apply Fin.ext; dsimp [cyclicNext]; rw [Nat.mod_eq_of_lt hk2]
      rw [hnxt] at h1
      have hEq : det2 (P.v ⟨k.1 + 1, hk2⟩ - P.v k) (P.v ⟨0, hm0⟩ - P.v k) =
          det2 (u k) (u ⟨k.1 + 1, hk2⟩) := by
        dsimp [u, det2]; ring
      rwa [hEq] at h1
    have hu1_sq : 0 < ‖u ⟨1, by omega⟩‖ ^ 2 := by
      have hne : u ⟨1, by omega⟩ ≠ 0 :=
        sub_ne_zero.2 fun h => by
          have := congrArg Fin.val (P.v_inj h); dsimp at this; omega
      positivity
    -- Algebraic identity: `‖u₁‖² * det2 a b = ⟨a, u₁⟩ det2 u₁ b - ⟨b, u₁⟩ det2 u₁ a`!
    have hslope_id : ∀ a b : Plane,
        ‖u ⟨1, by omega⟩‖ ^ 2 * det2 a b =
        inner ℝ a (u ⟨1, by omega⟩) * det2 (u ⟨1, by omega⟩) b -
        inner ℝ b (u ⟨1, by omega⟩) * det2 (u ⟨1, by omega⟩) a := fun a b => by
      rw [norm_sq_plane_eq, inner_plane_eq, inner_plane_eq]; unfold det2; ring
    let σ : Fin m → ℝ := fun k => inner ℝ (u k) (u ⟨1, by omega⟩) / det2 (u ⟨1, by omega⟩) (u k)
    have hσ_step : ∀ k : ℕ, (hk2 : 2 ≤ k) → (hkm : k + 1 < m) →
        σ ⟨k + 1, hkm⟩ < σ ⟨k, by omega⟩ := by
      intro k hk2 hkm
      have hd1 := hu1_pos ⟨k, by omega⟩ hk2
      have hd2 := hu1_pos ⟨k + 1, hkm⟩ (by dsimp; omega)
      have hc := hconsec ⟨k, by omega⟩ (by dsimp; omega) hkm
      have hid := hslope_id (u ⟨k, by omega⟩) (u ⟨k + 1, hkm⟩)
      have hpos : 0 < inner ℝ (u ⟨k, by omega⟩) (u ⟨1, by omega⟩) * det2 (u ⟨1, by omega⟩) (u ⟨k + 1, hkm⟩) -
          inner ℝ (u ⟨k + 1, hkm⟩) (u ⟨1, by omega⟩) * det2 (u ⟨1, by omega⟩) (u ⟨k, by omega⟩) := by
        nlinarith only [hid, hu1_sq, hc]
      dsimp only [σ]
      rw [div_lt_div_iff₀ hd2 hd1]; linarith
    have hσ_dec : ∀ d : ℕ, ∀ k : ℕ, 2 ≤ k → (hkd : k + d + 1 < m) →
        σ ⟨k + d + 1, hkd⟩ < σ ⟨k, by omega⟩ := by
      intro d
      induction d with
      | zero => intro k hk2 hkm; exact hσ_step k hk2 hkm
      | succ d ih =>
        intro k hk2 hkm
        exact (hσ_step (k + d + 1) (by omega) hkm).trans (ih k hk2 (by omega))
    have hσ_lt : σ j' < σ j := by
      have h1 := hσ_dec (j'.1 - j.1 - 1) j.1 (by omega) (by omega)
      have heq1 : (⟨j.1 + (j'.1 - j.1 - 1) + 1, by omega⟩ : Fin m) = j' := Fin.ext (by dsimp; omega)
      have heq2 : (⟨j.1, by omega⟩ : Fin m) = j := Fin.ext rfl
      rwa [heq1, heq2] at h1
    have hd1 := hu1_pos j (by omega)
    have hd2 := hu1_pos j' (by omega)
    have hnum : 0 < inner ℝ (u j) (u ⟨1, by omega⟩) * det2 (u ⟨1, by omega⟩) (u j') -
        inner ℝ (u j') (u ⟨1, by omega⟩) * det2 (u ⟨1, by omega⟩) (u j) := by
      dsimp only [σ] at hσ_lt
      rw [div_lt_div_iff₀ hd2 hd1] at hσ_lt; linarith
    have hid := hslope_id (u j) (u j')
    nlinarith only [hid, hu1_sq, hnum]

/-- **Convex Lattice Polygon Pick Upper Bound:**
For any positive-oriented basis `(v₁, v₂)` (`0 < det2 v₁ v₂`), any finite subset `S ⊆ planarLattice v₁ v₂`,
and any `P : CyclicPoly (extremePts S) m` (`3 ≤ m`) with integer vertex coordinates `V : Fin m → ℤ × ℤ`
satisfying `P.v i = (V i).1 • v₁ + (V i).2 • v₂`:
`(S.card : ℝ) ≤ polyArea P / covolume v₁ v₂ + (1 / 2) * ∑ i, zGcd (V (nxt i) - V i) + 1`. -/
theorem card_convex_lattice_le_pick {v₁ v₂ : Plane} (hdet_pos : 0 < det2 v₁ v₂)
    {S : Finset Plane} (hS : (S : Set Plane) ⊆ planarLattice v₁ v₂)
    {m : ℕ} (P : CyclicPoly (extremePts S) m)
    (V : Fin m → ℤ × ℤ)
    (hV : ∀ i : Fin m, P.v i = ((V i).1 : ℝ) • v₁ + ((V i).2 : ℝ) • v₂) :
    (S.card : ℝ) ≤ polyArea P / covolume v₁ v₂ +
      (1 / 2 : ℝ) * (∑ i : Fin m, (zGcd (V (cyclicNext (by have := P.hm; omega) i) - V i) : ℝ)) + 1 := by
  have hm := P.hm
  have hm0 : 0 < m := by omega
  let L : ℤ × ℤ → Plane := fun p => (p.1 : ℝ) • v₁ + (p.2 : ℝ) • v₂
  have hdet_L : ∀ a b : ℤ × ℤ, det2 (L a) (L b) = (zDet a b : ℝ) * det2 v₁ v₂ := fun a b => by
    dsimp [L, zDet, det2]; push_cast; ring
  have hL_sub : ∀ a b : ℤ × ℤ, L (a - b) = L a - L b := fun a b => by
    dsimp [L]; push_cast; module
  have hL_inj : Function.Injective L := by
    intro a b hab
    have h0 : L (a - b) = 0 := by rw [hL_sub, hab, sub_self]
    have h1 : det2 (L (a - b)) (L (0, 1)) = 0 := by rw [h0, det2_anticomm, det2_zero_right, neg_zero]
    have h2 : det2 (L (1, 0)) (L (a - b)) = 0 := by rw [h0, det2_zero_right]
    rw [hdet_L] at h1 h2
    have hz1 : (zDet (a - b) (0, 1) : ℝ) = 0 := (mul_eq_zero.1 h1).resolve_right hdet_pos.ne'
    have hz2 : (zDet (1, 0) (a - b) : ℝ) = 0 := (mul_eq_zero.1 h2).resolve_right hdet_pos.ne'
    have hx : a.1 - b.1 = 0 := by
      have : ((a.1 - b.1 : ℤ) : ℝ) = 0 := by simpa [zDet] using hz1
      exact_mod_cast this
    have hy : a.2 - b.2 = 0 := by
      have : ((a.2 - b.2 : ℤ) : ℝ) = 0 := by simpa [zDet] using hz2
      exact_mod_cast this
    exact Prod.ext (sub_eq_zero.1 hx) (sub_eq_zero.1 hy)
  -- Pull back `S` to `S_Z ⊆ ℤ × ℤ` shifted by `-V 0`!
  have hcoord : ∀ x ∈ S, ∃ p : ℤ × ℤ, L p = x := fun x hx => by
    rcases hS hx with ⟨⟨a, b⟩, rfl⟩; exact ⟨(a, b), rfl⟩
  choose zOf hzOf using hcoord
  let S_Z : Finset (ℤ × ℤ) := S.attach.image fun x => zOf x.1 x.2 - V ⟨0, hm0⟩
  have hSZ_card : S_Z.card = S.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro x y hxy
      have hsub : zOf x.1 x.2 = zOf y.1 y.2 := sub_left_inj.1 hxy
      exact Subtype.ext (by rw [← hzOf x.1 x.2, ← hzOf y.1 y.2, hsub])
  -- Define shifted integer vertices `U j = V j - V 0`, fan triangles `T_k`, and interior diagonals `D_k`.
  let U : Fin m → ℤ × ℤ := fun j => V j - V ⟨0, hm0⟩
  have hLU : ∀ j : Fin m, L (U j) = P.v j - P.v ⟨0, hm0⟩ := fun j => by
    dsimp [U]; rw [hL_sub]; dsimp [L]; rw [← hV j, ← hV ⟨0, hm0⟩]
  have hExt : ∀ v ∈ extremePts S,
      v ∉ convexHull ℝ (((extremePts S).erase v : Finset Plane) : Set Plane) :=
    fun v hv => notMem_convexHull_erase_of_mem_extremePts hv
  have hU_det_pos : ∀ {j j' : Fin m}, 1 ≤ j.1 → j.1 < j'.1 → 0 < zDet (U j) (U j') := by
    intro j j' hj hjj'
    have h1 := cyclicPoly_fan_det2_pos P hExt hj hjj'
    rw [← hLU j, ← hLU j', hdet_L] at h1
    have hR : (0 : ℝ) < (zDet (U j) (U j') : ℝ) := by nlinarith only [h1, hdet_pos]
    exact_mod_cast hR
  have hU_det : ∀ (a b : ℕ) (ha : a < m) (hb : b < m), 1 ≤ a → a < b →
      0 < zDet (U ⟨a, ha⟩) (U ⟨b, hb⟩) := fun a b ha hb h1 hab =>
    hU_det_pos (j := ⟨a, ha⟩) (j' := ⟨b, hb⟩) h1 hab
  let T : Fin (m - 2) → Finset (ℤ × ℤ) := fun k =>
    zTriangle (U ⟨k.1 + 1, by omega⟩) (U ⟨k.1 + 2, by omega⟩)
  let Dseg : Fin (m - 3) → Finset (ℤ × ℤ) := fun k =>
    (zBox (zParaBound (U ⟨k.1 + 2, by omega⟩) (U ⟨k.1 + 3, by omega⟩))).filter fun w =>
      zDet (U ⟨k.1 + 2, by omega⟩) w = 0 ∧
      0 ≤ zDet w (U ⟨k.1 + 3, by omega⟩) ∧
      zDet w (U ⟨k.1 + 3, by omega⟩) ≤ zDet (U ⟨k.1 + 2, by omega⟩) (U ⟨k.1 + 3, by omega⟩)
  -- Helper: `Dseg k ⊆ T k ∩ T (k+1)`!
  have hD_sub_left : ∀ k : Fin (m - 3), Dseg k ⊆ T ⟨k.1, by omega⟩ := by
    intro k w hw
    simp only [Dseg, Finset.mem_filter] at hw
    have hd1 := hU_det (k.1 + 1) (k.1 + 2) (by omega) (by omega) (by omega) (by omega)
    have hd2 := hU_det (k.1 + 2) (k.1 + 3) (by omega) (by omega) (by omega) (by omega)
    rw [mem_zTriangle_iff hd1]
    -- `w` is a nonnegative multiple `0 ≤ t ≤ 1` of `U (k+2)` (in Cramer form: `hd2 * w = zDet w u3 • u2`)!
    have hc := zDet_cramer (U ⟨k.1 + 2, by omega⟩) (U ⟨k.1 + 3, by omega⟩) w
    rw [hw.2.1, zero_smul, add_zero] at hc
    have hdet_r : zDet (U ⟨k.1 + 1, by omega⟩) w * zDet (U ⟨k.1 + 2, by omega⟩) (U ⟨k.1 + 3, by omega⟩) =
        zDet w (U ⟨k.1 + 3, by omega⟩) * zDet (U ⟨k.1 + 1, by omega⟩) (U ⟨k.1 + 2, by omega⟩) := by
      have h1 := congrArg (fun p => zDet (U ⟨k.1 + 1, by omega⟩) p) hc
      rw [zDet_smul_right, zDet_smul_right] at h1; linarith
    have hdet_w : zDet w (U ⟨k.1 + 2, by omega⟩) = 0 := by rw [zDet_anticomm, hw.2.1, neg_zero]
    have hge0 : 0 ≤ zDet (U ⟨k.1 + 1, by omega⟩) w := by nlinarith only [hdet_r, hw.2.2.1, hd1, hd2]
    have hle : zDet (U ⟨k.1 + 1, by omega⟩) w ≤ zDet (U ⟨k.1 + 1, by omega⟩) (U ⟨k.1 + 2, by omega⟩) := by
      nlinarith only [hdet_r, hw.2.2.2, hd1, hd2]
    exact ⟨by linarith, hge0, by linarith⟩
  have hD_sub_right : ∀ k : Fin (m - 3), Dseg k ⊆ T ⟨k.1 + 1, by omega⟩ := by
    intro k w hw
    simp only [Dseg, Finset.mem_filter] at hw
    have hd2 := hU_det (k.1 + 2) (k.1 + 3) (by omega) (by omega) (by omega) (by omega)
    rw [mem_zTriangle_iff hd2]
    exact ⟨hw.2.2.1, by linarith, by linarith⟩
  -- Key Fan Indicator Inequality on ALL `w ∈ U_all := S_Z ∪ ⋃ T_k`!
  let U_all : Finset (ℤ × ℤ) := S_Z ∪ Finset.univ.biUnion T
  have hT_sub_U : ∀ k : Fin (m - 2), T k ⊆ U_all := fun k =>
    (Finset.subset_biUnion_of_mem T (Finset.mem_univ k)).trans Finset.subset_union_right
  have hD_sub_U : ∀ k : Fin (m - 3), Dseg k ⊆ U_all := fun k =>
    (hD_sub_left k).trans (hT_sub_U ⟨k.1, by omega⟩)
  -- For EVERY `w ∈ U_all`: `1_{S_Z}(w) + ∑_k 1_{D_k}(w) ≤ ∑_k 1_{T_k}(w)`!
  have hind : ∀ w ∈ U_all,
      (if w ∈ S_Z then (1 : ℕ) else 0) +
        ∑ k : Fin (m - 3), (if w ∈ Dseg k then (1 : ℕ) else 0) ≤
      ∑ k : Fin (m - 2), (if w ∈ T k then (1 : ℕ) else 0) := by
    intro w _
    by_cases hw0 : w = 0
    · -- Case 1: `w = 0` lies in all `m - 2` triangles `T k` and all `m - 3` diagonals `Dseg k`.
      subst hw0
      have hTin : ∀ k : Fin (m - 2), (0 : ℤ × ℤ) ∈ T k := fun k => by
        have hd := hU_det (k.1 + 1) (k.1 + 2) (by omega) (by omega) (by omega) (by omega)
        rw [mem_zTriangle_iff hd]
        have hz1 : zDet 0 (U ⟨k.1 + 2, by omega⟩) = 0 := by unfold zDet; simp
        have hz2 : zDet (U ⟨k.1 + 1, by omega⟩) 0 = 0 := by unfold zDet; simp
        exact ⟨by linarith, by linarith, by linarith⟩
      have hsumT : ∑ k : Fin (m - 2), (if (0 : ℤ × ℤ) ∈ T k then (1 : ℕ) else 0) = m - 2 := by
        simp [hTin]
      have hsumD : ∑ k : Fin (m - 3), (if (0 : ℤ × ℤ) ∈ Dseg k then (1 : ℕ) else 0) ≤ m - 3 := by
        calc ∑ k : Fin (m - 3), (if (0 : ℤ × ℤ) ∈ Dseg k then (1 : ℕ) else 0)
            ≤ ∑ _ : Fin (m - 3), (1 : ℕ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> omega
          _ = m - 3 := by simp
      rw [hsumT]
      split_ifs <;> omega
    · -- Case 2: `w ≠ 0`. At most ONE `k : Fin (m - 3)` can have `w ∈ Dseg k` (since `U j` are pairwise non-collinear)!
      have hD_at_most_one : ∀ k₁ k₂ : Fin (m - 3), w ∈ Dseg k₁ → w ∈ Dseg k₂ → k₁ = k₂ := by
        intro k₁ k₂ hk₁ hk₂
        by_contra hne
        wlog hlt : k₁.1 < k₂.1 generalizing k₁ k₂
        · exact this k₂ k₁ hk₂ hk₁ (Ne.symm hne) (by have : k₁.1 ≠ k₂.1 := fun h => hne (Fin.ext h); omega)
        simp only [Dseg, Finset.mem_filter] at hk₁ hk₂
        have hd := hU_det (k₁.1 + 2) (k₂.1 + 2) (by omega) (by omega) (by omega) (by omega)
        have hc := zDet_cramer (U ⟨k₁.1 + 2, by omega⟩) (U ⟨k₂.1 + 2, by omega⟩) w
        rw [hk₁.2.1, zDet_anticomm w, hk₂.2.1, neg_zero, zero_smul, zero_smul, add_zero] at hc
        have hx : zDet (U ⟨k₁.1 + 2, by omega⟩) (U ⟨k₂.1 + 2, by omega⟩) * w.1 = 0 := by
          simpa using congrArg Prod.fst hc
        have hy : zDet (U ⟨k₁.1 + 2, by omega⟩) (U ⟨k₂.1 + 2, by omega⟩) * w.2 = 0 := by
          simpa using congrArg Prod.snd hc
        exact hw0 (Prod.ext ((mul_eq_zero.1 hx).resolve_left hd.ne')
          ((mul_eq_zero.1 hy).resolve_left hd.ne'))
      by_cases hexD : ∃ k₀ : Fin (m - 3), w ∈ Dseg k₀
      · -- Subcase 2a: `w ∈ Dseg k₀` (unique!) ⇒ `w ∈ T k₀` AND `w ∈ T (k₀ + 1)`, so RHS ≥ 2 ≥ LHS!
        rcases hexD with ⟨k₀, hk₀⟩
        have hsumD : ∑ k : Fin (m - 3), (if w ∈ Dseg k then (1 : ℕ) else 0) = 1 := by
          rw [Finset.sum_eq_single k₀]
          · simp [hk₀]
          · intro k _ hkne; simp only [ite_eq_right_iff, one_ne_zero, imp_false]
            intro hmem; exact hkne (hD_at_most_one k k₀ hmem hk₀)
          · intro h; exact (h (Finset.mem_univ k₀)).elim
        have hT1 : w ∈ T ⟨k₀.1, by omega⟩ := hD_sub_left k₀ hk₀
        have hT2 : w ∈ T ⟨k₀.1 + 1, by omega⟩ := hD_sub_right k₀ hk₀
        have hneT : (⟨k₀.1, by omega⟩ : Fin (m - 2)) ≠ ⟨k₀.1 + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hsub : ({⟨k₀.1, by omega⟩, ⟨k₀.1 + 1, by omega⟩} : Finset (Fin (m - 2))) ⊆ Finset.univ :=
          Finset.subset_univ _
        have hsumT : 2 ≤ ∑ k : Fin (m - 2), (if w ∈ T k then (1 : ℕ) else 0) := by
          calc 2 = (if w ∈ T ⟨k₀.1, by omega⟩ then 1 else 0) +
                   (if w ∈ T ⟨k₀.1 + 1, by omega⟩ then 1 else 0) := by simp [hT1, hT2]
            _ = ∑ k ∈ ({⟨k₀.1, by omega⟩, ⟨k₀.1 + 1, by omega⟩} : Finset (Fin (m - 2))),
                  (if w ∈ T k then (1 : ℕ) else 0) := by rw [Finset.sum_pair hneT]
            _ ≤ ∑ k : Fin (m - 2), (if w ∈ T k then (1 : ℕ) else 0) :=
                  Finset.sum_le_sum_of_subset hsub
        rw [hsumD]; split_ifs <;> omega
      · -- Subcase 2b: `w ∉ Dseg k` for all `k` ⇒ `∑ 1_{D_k}(w) = 0`.
        push Not at hexD
        have hsumD : ∑ k : Fin (m - 3), (if w ∈ Dseg k then (1 : ℕ) else 0) = 0 := by
          simp [hexD]
        rw [hsumD, add_zero]
        by_cases hwS : w ∈ S_Z
        · simp only [hwS, ↓reduceIte]
          -- Show `w ∈ T k` for some `k : Fin (m - 2)`!
          -- First note `p := L (w + V 0) ∈ S ⊆ convexHull E`, so `P.support_nonneg` holds for `p`!
          have hp_conv : L (w + V ⟨0, hm0⟩) ∈ convexHull ℝ ((extremePts S : Finset Plane) : Set Plane) := by
            simp only [S_Z, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hwS
            rcases hwS with ⟨x, hxS, hwx⟩
            have hEq : w + V ⟨0, hm0⟩ = zOf x hxS := by rw [← hwx]; abel
            rw [hEq, hzOf x hxS, ← convexHull_extremePts S]
            exact subset_convexHull ℝ (S : Set Plane) hxS
          -- Therefore `zDet (U 1) w ≥ 0` (edge 0) and `zDet w (U (m-1)) ≥ 0` (edge m-1),
          -- AND for every `k : Fin (m - 2)`, `zDet w (U (k+2)) + zDet (U (k+1)) w ≤ zDet (U (k+1)) (U (k+2))`!
          have hsupp : ∀ i : Fin m,
              0 ≤ zDet (U (cyclicNext hm0 i) - U i) (w - U i) := by
            intro i
            have h1 := P.support_nonneg i (L (w + V ⟨0, hm0⟩)) hp_conv
            have hdiff1 : P.v (cyclicNext hm0 i) - P.v i = L (U (cyclicNext hm0 i) - U i) := by
              rw [hL_sub, hLU, hLU]; abel
            have hdiff2 : L (w + V ⟨0, hm0⟩) - P.v i = L (w - U i) := by
              have hVi : P.v i = L (V i) := hV i
              rw [hVi, ← hL_sub]; congr 1; dsimp [U]; abel
            rw [hdiff1, hdiff2, hdet_L] at h1
            have hR : (0 : ℝ) ≤ (zDet (U (cyclicNext hm0 i) - U i) (w - U i) : ℝ) := by
              nlinarith only [h1, hdet_pos]
            exact_mod_cast hR
          have hs1 : 0 ≤ zDet (U ⟨1, by omega⟩) w := by
            have h0 := hsupp ⟨0, hm0⟩
            have hnxt : cyclicNext hm0 ⟨0, hm0⟩ = ⟨1, by omega⟩ := by
              apply Fin.ext; dsimp [cyclicNext]; rw [Nat.mod_eq_of_lt (by omega)]
            have hU0 : U ⟨0, hm0⟩ = 0 := sub_self _
            simpa [hnxt, hU0] using h0
          have hsm : zDet (U ⟨m - 1, by omega⟩) w ≤ 0 := by
            have h0 := hsupp ⟨m - 1, by omega⟩
            have hnxt : cyclicNext hm0 ⟨m - 1, by omega⟩ = ⟨0, hm0⟩ := by
              apply Fin.ext; dsimp [cyclicNext]; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
            have hU0 : U ⟨0, hm0⟩ = 0 := sub_self _
            rw [hnxt, hU0, zero_sub, zDet_neg_left, zDet_sub_right, zDet_self, sub_zero] at h0
            linarith
          -- Pick the largest `j ∈ {1, ..., m - 2}` with `0 ≤ zDet (U j) w`!
          let good : Finset (Fin (m - 2)) :=
            Finset.univ.filter fun k => 0 ≤ zDet (U ⟨k.1 + 1, by omega⟩) w
          have hgood_ne : good.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hs1⟩⟩
          let kmax : Fin (m - 2) := good.max' hgood_ne
          have hkmax_ge : 0 ≤ zDet (U ⟨kmax.1 + 1, by omega⟩) w :=
            (Finset.mem_filter.1 (Finset.max'_mem good hgood_ne)).2
          have hkmax_le : zDet (U ⟨kmax.1 + 2, by omega⟩) w ≤ 0 := by
            by_cases hlast : kmax.1 + 1 < m - 2
            · by_contra hgt; push Not at hgt
              have hmem : (⟨kmax.1 + 1, hlast⟩ : Fin (m - 2)) ∈ good :=
                Finset.mem_filter.2 ⟨Finset.mem_univ _, hgt.le⟩
              have hle := Finset.le_max' good _ hmem
              change kmax.1 + 1 ≤ kmax.1 at hle; omega
            · have heq : (⟨kmax.1 + 2, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [heq]; exact hsm
          -- Show `w ∈ T kmax`!
          have hwT : w ∈ T kmax := by
            have hd := hU_det (kmax.1 + 1) (kmax.1 + 2) (by omega) (by omega) (by omega) (by omega)
            rw [mem_zTriangle_iff hd]
            have hsup := hsupp ⟨kmax.1 + 1, by omega⟩
            have hnxt : cyclicNext hm0 ⟨kmax.1 + 1, by omega⟩ = ⟨kmax.1 + 2, by omega⟩ := by
              apply Fin.ext; dsimp [cyclicNext]; rw [Nat.mod_eq_of_lt (by omega)]
            rw [hnxt] at hsup
            have hEq : zDet (U ⟨kmax.1 + 2, by omega⟩ - U ⟨kmax.1 + 1, by omega⟩)
                (w - U ⟨kmax.1 + 1, by omega⟩) =
                zDet (U ⟨kmax.1 + 1, by omega⟩) (U ⟨kmax.1 + 2, by omega⟩) -
                zDet w (U ⟨kmax.1 + 2, by omega⟩) - zDet (U ⟨kmax.1 + 1, by omega⟩) w := by
              unfold zDet; simp; ring
            have hanti : zDet w (U ⟨kmax.1 + 2, by omega⟩) = -zDet (U ⟨kmax.1 + 2, by omega⟩) w :=
              zDet_anticomm _ _
            exact ⟨by linarith, hkmax_ge, by linarith⟩
          calc 1 = (if w ∈ T kmax then (1 : ℕ) else 0) := by simp [hwT]
            _ ≤ ∑ k : Fin (m - 2), (if w ∈ T k then (1 : ℕ) else 0) :=
              Finset.single_le_sum (f := fun k : Fin (m - 2) => if w ∈ T k then (1 : ℕ) else 0)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ kmax)
        · simp only [hwS, ↓reduceIte]; exact Nat.zero_le _
  -- Sum the indicator inequality over `w ∈ U_all`!
  have hsum_ind := Finset.sum_le_sum hind
  have hcard_eq_sum : ∀ (A : Finset (ℤ × ℤ)), A ⊆ U_all →
      ∑ w ∈ U_all, (if w ∈ A then (1 : ℕ) else 0) = A.card := fun A hA => by
    rw [Finset.sum_boole, Nat.cast_id]
    congr 1; exact Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.2 hA)
  rw [Finset.sum_add_distrib, Finset.sum_comm, Finset.sum_comm (s := U_all),
    hcard_eq_sum S_Z Finset.subset_union_left] at hsum_ind
  have hsum_D_eq : ∑ k : Fin (m - 3), ∑ w ∈ U_all, (if w ∈ Dseg k then (1 : ℕ) else 0) =
      ∑ k : Fin (m - 3), (Dseg k).card :=
    Finset.sum_congr rfl fun k _ => hcard_eq_sum (Dseg k) (hD_sub_U k)
  have hsum_T_eq : ∑ k : Fin (m - 2), ∑ w ∈ U_all, (if w ∈ T k then (1 : ℕ) else 0) =
      ∑ k : Fin (m - 2), (T k).card :=
    Finset.sum_congr rfl fun k _ => hcard_eq_sum (T k) (hT_sub_U k)
  rw [hsum_D_eq, hsum_T_eq, hSZ_card] at hsum_ind
  -- Plug in exact Pick for every `T k` and exact closed-segment count for every `Dseg k`!
  have hT_pick : ∀ k : Fin (m - 2),
      2 * (T k).card =
        (zDet (U ⟨k.1 + 1, by omega⟩) (U ⟨k.1 + 2, by omega⟩)).toNat +
        zGcd (U ⟨k.1 + 1, by omega⟩) + zGcd (U ⟨k.1 + 2, by omega⟩) +
        zGcd (V ⟨k.1 + 2, by omega⟩ - V ⟨k.1 + 1, by omega⟩) + 2 := fun k => by
    have hd := hU_det (k.1 + 1) (k.1 + 2) (by omega) (by omega) (by omega) (by omega)
    have h1 := card_zTriangle_pick hd
    have hdiff : U ⟨k.1 + 1, by omega⟩ - U ⟨k.1 + 2, by omega⟩ =
        -(V ⟨k.1 + 2, by omega⟩ - V ⟨k.1 + 1, by omega⟩) := by dsimp [U]; abel
    rw [hdiff, zGcd_neg] at h1
    exact h1
  have hD_cnt : ∀ k : Fin (m - 3), (Dseg k).card = zGcd (U ⟨k.1 + 2, by omega⟩) + 1 := fun k => by
    have hd := hU_det (k.1 + 2) (k.1 + 3) (by omega) (by omega) (by omega) (by omega)
    exact card_zEdgeClosed_eq_zGcd_add_one hd
  -- Cast to `ℝ` and simplify the telescoping sum of `zGcd (U j)` and `+ 2`!
  have hineqR : (2 : ℝ) * (S.card : ℝ) + (2 : ℝ) * ∑ k : Fin (m - 3), ((Dseg k).card : ℝ) ≤
      ∑ k : Fin (m - 2), ((2 * (T k).card : ℕ) : ℝ) := by
    have hnat : 2 * S.card + 2 * ∑ k : Fin (m - 3), (Dseg k).card ≤
        ∑ k : Fin (m - 2), (2 * (T k).card) := by
      rw [← Finset.mul_sum]; omega
    exact_mod_cast hnat
  -- Identity 1: `∑ k : Fin (m - 2), zDet (U (k+1)) (U (k+2)) = 2 * polyArea P / covolume v₁ v₂`!
  have hcov : covolume v₁ v₂ = det2 v₁ v₂ := by
    unfold covolume det2; rw [mul_comm (v₂ 0) (v₁ 1)]; exact abs_of_pos hdet_pos
  have harea_eq :
      ∑ k : Fin (m - 2), ((zDet (U ⟨k.1 + 1, by omega⟩) (U ⟨k.1 + 2, by omega⟩)).toNat : ℝ) =
      2 * polyArea P / covolume v₁ v₂ := by
    rw [hcov]
    have hfan : 2 * polyArea P =
        ∑ k : Fin (m - 2),
          det2 (P.v ⟨k.1 + 1, by omega⟩ - P.v ⟨0, hm0⟩)
               (P.v ⟨k.1 + 2, by omega⟩ - P.v ⟨0, hm0⟩) := by
      unfold polyArea; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hfan, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hLU ⟨k.1 + 1, by omega⟩, ← hLU ⟨k.1 + 2, by omega⟩, hdet_L, mul_div_cancel_right₀ _ hdet_pos.ne']
    have hd := hU_det (k.1 + 1) (k.1 + 2) (by omega) (by omega) (by omega) (by omega)
    have hto : (((zDet (U ⟨k.1 + 1, by omega⟩) (U ⟨k.1 + 2, by omega⟩)).toNat : ℤ) : ℝ) =
        (zDet (U ⟨k.1 + 1, by omega⟩) (U ⟨k.1 + 2, by omega⟩) : ℝ) := by
      rw [Int.toNat_of_nonneg hd.le]
    simpa only [Int.cast_natCast] using hto
  -- Identity 2: Boundary telescoping!
  have hbdy_eq :
      (∑ k : Fin (m - 2), ((zGcd (U ⟨k.1 + 1, by omega⟩) : ℝ) +
          (zGcd (U ⟨k.1 + 2, by omega⟩) : ℝ) +
          (zGcd (V ⟨k.1 + 2, by omega⟩ - V ⟨k.1 + 1, by omega⟩) : ℝ) + 2)) -
      2 * (∑ k : Fin (m - 3), ((zGcd (U ⟨k.1 + 2, by omega⟩) : ℝ) + 1)) =
      (∑ i : Fin m, (zGcd (V (cyclicNext hm0 i) - V i) : ℝ)) + 2 := by
    let gU : ℕ → ℝ := fun j => if h : j < m then (zGcd (U ⟨j, h⟩) : ℝ) else 0
    let gE : ℕ → ℝ := fun j => if h : j < m then (zGcd (V (cyclicNext hm0 ⟨j, h⟩) - V ⟨j, h⟩) : ℝ) else 0
    have hleft :
        ∑ k : Fin (m - 2), (zGcd (U ⟨k.1 + 1, by omega⟩) : ℝ) =
        (zGcd (U ⟨1, by omega⟩) : ℝ) + ∑ k : Fin (m - 3), (zGcd (U ⟨k.1 + 2, by omega⟩) : ℝ) := by
      calc ∑ k : Fin (m - 2), (zGcd (U ⟨k.1 + 1, by omega⟩) : ℝ)
          = ∑ k : Fin (m - 2), gU (k.1 + 1) :=
            Finset.sum_congr rfl fun k _ => by simp [gU, show k.1 + 1 < m by omega]
        _ = ∑ j ∈ Finset.range (m - 2), gU (j + 1) := Fin.sum_univ_eq_sum_range (fun j => gU (j + 1)) (m - 2)
        _ = gU 1 + ∑ j ∈ Finset.range (m - 3), gU (j + 2) := by
            rw [show m - 2 = (m - 3) + 1 by omega, Finset.sum_range_succ', add_comm]
        _ = (zGcd (U ⟨1, by omega⟩) : ℝ) + ∑ k : Fin (m - 3), gU (k.1 + 2) := by
            rw [Fin.sum_univ_eq_sum_range (fun j => gU (j + 2)) (m - 3)]
            simp [gU, show 1 < m by omega]
        _ = (zGcd (U ⟨1, by omega⟩) : ℝ) + ∑ k : Fin (m - 3), (zGcd (U ⟨k.1 + 2, by omega⟩) : ℝ) := by
            congr 1; exact Finset.sum_congr rfl fun k _ => by simp [gU, show k.1 + 2 < m by omega]
    have hright :
        ∑ k : Fin (m - 2), (zGcd (U ⟨k.1 + 2, by omega⟩) : ℝ) =
        (∑ k : Fin (m - 3), (zGcd (U ⟨k.1 + 2, by omega⟩) : ℝ)) + (zGcd (U ⟨m - 1, by omega⟩) : ℝ) := by
      calc ∑ k : Fin (m - 2), (zGcd (U ⟨k.1 + 2, by omega⟩) : ℝ)
          = ∑ k : Fin (m - 2), gU (k.1 + 2) :=
            Finset.sum_congr rfl fun k _ => by simp [gU, show k.1 + 2 < m by omega]
        _ = ∑ j ∈ Finset.range (m - 2), gU (j + 2) := Fin.sum_univ_eq_sum_range (fun j => gU (j + 2)) (m - 2)
        _ = (∑ j ∈ Finset.range (m - 3), gU (j + 2)) + gU (m - 1) := by
            rw [show m - 2 = (m - 3) + 1 by omega, Finset.sum_range_succ,
              show m - 3 + 2 = m - 1 by omega]
        _ = (∑ k : Fin (m - 3), gU (k.1 + 2)) + (zGcd (U ⟨m - 1, by omega⟩) : ℝ) := by
            rw [Fin.sum_univ_eq_sum_range (fun j => gU (j + 2)) (m - 3)]
            simp [gU, show m - 1 < m by omega]
        _ = (∑ k : Fin (m - 3), (zGcd (U ⟨k.1 + 2, by omega⟩) : ℝ)) + (zGcd (U ⟨m - 1, by omega⟩) : ℝ) := by
            congr 1; exact Finset.sum_congr rfl fun k _ => by simp [gU, show k.1 + 2 < m by omega]
    have hperim_split :
        ∑ i : Fin m, (zGcd (V (cyclicNext hm0 i) - V i) : ℝ) =
        (zGcd (U ⟨1, by omega⟩) : ℝ) +
        (∑ k : Fin (m - 2), (zGcd (V ⟨k.1 + 2, by omega⟩ - V ⟨k.1 + 1, by omega⟩) : ℝ)) +
        (zGcd (U ⟨m - 1, by omega⟩) : ℝ) := by
      have h0 : gE 0 = (zGcd (U ⟨1, by omega⟩) : ℝ) := by
        simp only [gE, hm0, ↓reduceDIte]
        have hnxt : cyclicNext hm0 ⟨0, hm0⟩ = ⟨1, by omega⟩ := by
          apply Fin.ext; dsimp [cyclicNext]; rw [Nat.mod_eq_of_lt (by omega)]
        rw [hnxt]
      have hlast : gE (m - 1) = (zGcd (U ⟨m - 1, by omega⟩) : ℝ) := by
        simp only [gE, show m - 1 < m by omega, ↓reduceDIte]
        have hnxt : cyclicNext hm0 ⟨m - 1, by omega⟩ = ⟨0, hm0⟩ := by
          apply Fin.ext; dsimp [cyclicNext]; rw [show m - 1 + 1 = m by omega, Nat.mod_self]
        rw [hnxt, show V ⟨0, hm0⟩ - V ⟨m - 1, by omega⟩ = -U ⟨m - 1, by omega⟩ by dsimp [U]; abel,
          zGcd_neg]
      calc ∑ i : Fin m, (zGcd (V (cyclicNext hm0 i) - V i) : ℝ)
          = ∑ i : Fin m, gE i.1 := Finset.sum_congr rfl fun i _ => by simp [gE, i.2]
        _ = ∑ j ∈ Finset.range m, gE j := Fin.sum_univ_eq_sum_range gE m
        _ = (∑ j ∈ Finset.range (m - 1), gE j) + gE (m - 1) := by
            conv_lhs => rw [show m = (m - 1) + 1 by omega]
            exact Finset.sum_range_succ gE (m - 1)
        _ = gE 0 + (∑ j ∈ Finset.range (m - 2), gE (j + 1)) + gE (m - 1) := by
            have hs : ∑ j ∈ Finset.range (m - 1), gE j =
                gE 0 + ∑ j ∈ Finset.range (m - 2), gE (j + 1) := by
              conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega]
              rw [Finset.sum_range_succ', add_comm]
            rw [hs]
        _ = (zGcd (U ⟨1, by omega⟩) : ℝ) + (∑ k : Fin (m - 2), gE (k.1 + 1)) +
            (zGcd (U ⟨m - 1, by omega⟩) : ℝ) := by
            rw [h0, hlast, Fin.sum_univ_eq_sum_range (fun j => gE (j + 1)) (m - 2)]
        _ = (zGcd (U ⟨1, by omega⟩) : ℝ) +
            (∑ k : Fin (m - 2), (zGcd (V ⟨k.1 + 2, by omega⟩ - V ⟨k.1 + 1, by omega⟩) : ℝ)) +
            (zGcd (U ⟨m - 1, by omega⟩) : ℝ) := by
            congr 2; refine Finset.sum_congr rfl fun k _ => ?_
            simp only [gE, show k.1 + 1 < m by omega, ↓reduceDIte]
            have hnxt : cyclicNext hm0 ⟨k.1 + 1, by omega⟩ = ⟨k.1 + 2, by omega⟩ := by
              apply Fin.ext; dsimp [cyclicNext]; rw [Nat.mod_eq_of_lt (by omega)]
            rw [hnxt]
    have hconst : (∑ _ : Fin (m - 2), (2 : ℝ)) - 2 * (∑ _ : Fin (m - 3), (1 : ℝ)) = 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      have : ((m - 2 : ℕ) : ℝ) = ((m - 3 : ℕ) : ℝ) + 1 := by exact_mod_cast (show m - 2 = (m - 3) + 1 by omega)
      linarith
    simp_rw [Finset.sum_add_distrib]
    rw [hleft, hright, hperim_split]
    linarith [hconst]
  -- Combine `hineqR`, `hT_pick`, `hD_cnt`, `harea_eq`, and `hbdy_eq`!
  have hrhs_exp : ∑ k : Fin (m - 2), ((2 * (T k).card : ℕ) : ℝ) =
      2 * polyArea P / covolume v₁ v₂ +
      ∑ k : Fin (m - 2), ((zGcd (U ⟨k.1 + 1, by omega⟩) : ℝ) +
          (zGcd (U ⟨k.1 + 2, by omega⟩) : ℝ) +
          (zGcd (V ⟨k.1 + 2, by omega⟩ - V ⟨k.1 + 1, by omega⟩) : ℝ) + 2) := by
    rw [← harea_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hT_pick k]; push_cast; ring
  have hD_exp : ∑ k : Fin (m - 3), ((Dseg k).card : ℝ) =
      ∑ k : Fin (m - 3), ((zGcd (U ⟨k.1 + 2, by omega⟩) : ℝ) + 1) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hD_cnt k]; push_cast; rfl
  rw [hrhs_exp, hD_exp, mul_div_assoc] at hineqR
  linarith [hbdy_eq]

/-! ### 4. Grid Packing, Cubic Optimization, Dyadic Shells, & Universal Lattice Packing Bound -/

/-- **Elementary 1/2-Grid Packing Bound (Zero Measure Theory):**
Any finite unit-separated planar set `F` contained in the closed disk of radius `R ≥ 1` has
at most `123 * R ^ 2` points (via `(4 ⌈R⌉ + 3)² ≤ (11 R)² = 121 R² ≤ 123 R²`). -/
private lemma card_unitSeparated_ball_le {F : Finset Plane}
    (hsep : IsSeparated' 1 (F : Set Plane)) {R : ℝ} (hR : 1 ≤ R)
    (hball : ∀ u ∈ F, ‖u‖ ≤ R) :
    (F.card : ℝ) ≤ 123 * R ^ 2 := by
  set B : ℤ := 2 * Int.ceil R + 1
  have hB0 : 0 ≤ B := by
    have : (0 : ℤ) ≤ Int.ceil R := Int.ceil_nonneg (by linarith)
    omega
  let f : Plane → ℤ × ℤ := fun u => (Int.floor (2 * u 0), Int.floor (2 * u 1))
  have hmaps : Set.MapsTo f (F : Set Plane) (zBox B : Set (ℤ × ℤ)) := by
    intro u hu
    have hnu : ‖u‖ ≤ R := hball u hu
    have h0 : |u 0| ≤ R := by
      have hsq := norm_sq_plane_eq u
      have : |u 0| ^ 2 ≤ R ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (u 1), norm_nonneg u, hnu]
      nlinarith [abs_nonneg (u 0), hR]
    have h1 : |u 1| ≤ R := by
      have hsq := norm_sq_plane_eq u
      have : |u 1| ^ 2 ≤ R ^ 2 := by rw [sq_abs]; nlinarith [sq_nonneg (u 0), norm_nonneg u, hnu]
      nlinarith [abs_nonneg (u 1), hR]
    have hceil : R ≤ (Int.ceil R : ℝ) := Int.le_ceil R
    have hfl_bnd : ∀ t : ℝ, |t| ≤ R → |Int.floor (2 * t)| ≤ B := fun t ht => by
      have hlo : (-(2 * Int.ceil R + 1) : ℝ) ≤ (Int.floor (2 * t) : ℝ) := by
        have := Int.sub_one_lt_floor (2 * t)
        have := (abs_le.1 ht).1
        linarith
      have hhi : (Int.floor (2 * t) : ℝ) ≤ (2 * Int.ceil R + 1 : ℝ) := by
        have := Int.floor_le (2 * t)
        have := (abs_le.1 ht).2
        linarith
      have hloZ : -B ≤ Int.floor (2 * t) := by
        have : ((-B : ℤ) : ℝ) ≤ (Int.floor (2 * t) : ℝ) := by dsimp [B]; push_cast; linarith
        exact_mod_cast this
      have hhiZ : Int.floor (2 * t) ≤ B := by
        have : (Int.floor (2 * t) : ℝ) ≤ (B : ℝ) := by dsimp [B]; push_cast; linarith
        exact_mod_cast this
      exact abs_le.2 ⟨hloZ, hhiZ⟩
    exact Finset.mem_coe.2 (mem_zBox_of_abs_le (hfl_bnd (u 0) h0) (hfl_bnd (u 1) h1))
  have hinj : Set.InjOn f (F : Set Plane) := by
    intro u hu v hv heq
    by_contra hne
    have hdist : (1 : ℝ) ≤ dist u v := (isSeparated'_one_iff_dist (F : Set Plane)).1 hsep hu hv hne
    have hf0 : Int.floor (2 * u 0) = Int.floor (2 * v 0) := congrArg Prod.fst heq
    have hf1 : Int.floor (2 * u 1) = Int.floor (2 * v 1) := congrArg Prod.snd heq
    have hdiff0 : |u 0 - v 0| < 1 / 2 := by
      have h1 := Int.floor_le (2 * u 0); have h2 := Int.lt_floor_add_one (2 * u 0)
      have h3 := Int.floor_le (2 * v 0); have h4 := Int.lt_floor_add_one (2 * v 0)
      rw [hf0] at h1 h2; rw [abs_lt]; constructor <;> linarith
    have hdiff1 : |u 1 - v 1| < 1 / 2 := by
      have h1 := Int.floor_le (2 * u 1); have h2 := Int.lt_floor_add_one (2 * u 1)
      have h3 := Int.floor_le (2 * v 1); have h4 := Int.lt_floor_add_one (2 * v 1)
      rw [hf1] at h1 h2; rw [abs_lt]; constructor <;> linarith
    have hsq : dist u v ^ 2 < 1 := by
      rw [dist_sq_plane_eq]
      have hsq0 : (u 0 - v 0) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs (u 0 - v 0)]; nlinarith [abs_nonneg (u 0 - v 0), hdiff0]
      have hsq1 : (u 1 - v 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := by
        rw [← sq_abs (u 1 - v 1)]; nlinarith [abs_nonneg (u 1 - v 1), hdiff1]
      linarith
    nlinarith only [hdist, hsq]
  have hle_nat : F.card ≤ (zBox B).card := Finset.card_le_card_of_injOn f hmaps hinj
  have hbox_card : ((zBox B).card : ℝ) = (2 * (B : ℝ) + 1) ^ 2 := by
    dsimp [zBox]
    rw [Finset.card_product, Int.card_Icc]
    have hnonneg : 0 ≤ B + 1 - -B := by omega
    have hto : (((B + 1 - -B).toNat : ℤ) : ℝ) = (2 * (B : ℝ) + 1) := by
      rw [Int.toNat_of_nonneg hnonneg]; push_cast; ring
    push_cast; rw [show (((B + 1 - -B).toNat : ℕ) : ℝ) = 2 * (B : ℝ) + 1 by exact_mod_cast hto]; ring
  have hB_le : 2 * (B : ℝ) + 1 ≤ 11 * R := by
    have hceil_lt : (Int.ceil R : ℝ) < R + 1 := Int.ceil_lt_add_one R
    dsimp [B]; push_cast; linarith
  have hle_R : (F.card : ℝ) ≤ (2 * (B : ℝ) + 1) ^ 2 := by
    rw [← hbox_card]; exact_mod_cast hle_nat
  have h2B_nn : 0 ≤ 2 * (B : ℝ) + 1 := by
    have : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB0
    linarith
  nlinarith only [hle_R, hB_le, h2B_nn, hR]

/-- Pointwise cubic optimization: `(1/2) x - a x³ ≤ t / 3` whenever `6 a t² = 1` (`x ≥ 0, t ≥ 0`). -/
private lemma half_sub_cubic_le {x a t : ℝ} (hx : 0 ≤ x) (ht : 0 ≤ t) (ha : 0 ≤ a)
    (hrel : 6 * a * t ^ 2 = 1) :
    (1 / 2 : ℝ) * x - a * x ^ 3 ≤ t / 3 := by
  have hcube : 0 ≤ (x - t) ^ 2 * (x + 2 * t) := mul_nonneg (sq_nonneg _) (by linarith)
  have h1 : 3 * t ^ 2 * x - x ^ 3 ≤ 2 * t ^ 3 := by nlinarith only [hcube]
  have h2 := mul_le_mul_of_nonneg_left h1 ha
  have hL : a * (3 * t ^ 2 * x - x ^ 3) = (1 / 2 : ℝ) * x - a * x ^ 3 := by
    linear_combination (x / 2) * hrel
  have hR : a * (2 * t ^ 3) = t / 3 := by
    linear_combination (t / 3) * hrel
  linarith

/-- **1D Collinear Unit-Separated Bound:**
Any finite collinear unit-separated planar set `S` of diameter `≤ D` (`0 ≤ D`) has `|S| ≤ D + 1`. -/
private lemma card_collinear_unitSeparated_le {S : Finset Plane}
    (hsep : IsSeparated' 1 (S : Set Plane)) (hcol : Collinear ℝ (S : Set Plane))
    {D : ℝ} (hD : 0 ≤ D) (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    (S.card : ℝ) ≤ D + 1 := by
  by_cases h1 : S.card ≤ 1
  · have : (S.card : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith
  · push Not at h1
    obtain ⟨p₀, v, hsub⟩ := (collinear_iff_exists_forall_eq_smul_vadd _).1 hcol
    have hv_ne : v ≠ 0 := by
      intro hv0
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 h1
      obtain ⟨r₁, hr₁⟩ := hsub x hx
      obtain ⟨r₂, hr₂⟩ := hsub y hy
      rw [hv0, smul_zero, zero_vadd] at hr₁ hr₂
      exact hxy (hr₁.trans hr₂.symm)
    let e : Plane := (‖v‖⁻¹) • v
    have he_norm : ‖e‖ = 1 := by
      dsimp [e]; rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv_ne)]
    -- Coordinates `coord x = inner ℝ (x - p₀) e` preserve pairwise distances on the line!
    let coord : Plane → ℝ := fun x => inner ℝ (x - p₀) e
    have hdist_coord : ∀ x ∈ S, ∀ y ∈ S, dist x y = |coord x - coord y| := fun x hx y hy => by
      obtain ⟨r₁, hr₁⟩ := hsub x hx
      obtain ⟨r₂, hr₂⟩ := hsub y hy
      have hx' : x - p₀ = (r₁ * ‖v‖) • e := by
        rw [hr₁, vadd_eq_add, add_sub_cancel_right]; dsimp [e]
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv_ne), mul_one]
      have hy' : y - p₀ = (r₂ * ‖v‖) • e := by
        rw [hr₂, vadd_eq_add, add_sub_cancel_right]; dsimp [e]
        rw [smul_smul, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv_ne), mul_one]
      have hinner_e : inner ℝ e e = 1 := by
        rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
      have hcx : coord x = r₁ * ‖v‖ := by dsimp [coord]; rw [hx', real_inner_smul_left, hinner_e, mul_one]
      have hcy : coord y = r₂ * ‖v‖ := by dsimp [coord]; rw [hy', real_inner_smul_left, hinner_e, mul_one]
      rw [dist_eq_norm, show x - y = (x - p₀) - (y - p₀) by abel, hx', hy', ← sub_smul,
        norm_smul, Real.norm_eq_abs, he_norm, mul_one, hcx, hcy]
    -- Map `x ↦ Int.floor (coord x - m₀)` injects `S` into `{0, 1, ..., ⌊D⌋}`!
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨x₀, hx₀, hx₀_min⟩ := S.exists_min_image coord hSne
    let bucket : Plane → ℕ := fun x => Nat.floor (coord x - coord x₀)
    have hmaps : Set.MapsTo bucket (S : Set Plane) ((Finset.range (Nat.floor D + 1)) : Set ℕ) := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_range]
      have hge0 : 0 ≤ coord x - coord x₀ := sub_nonneg.2 (hx₀_min x hx)
      have hleD : coord x - coord x₀ ≤ D := by
        have hEq := hdist_coord x hx x₀ hx₀
        rw [abs_of_nonneg hge0] at hEq
        linarith [hdiam x hx x₀ hx₀]
      exact Nat.lt_succ_of_le (Nat.floor_mono hleD)
    have hinj : Set.InjOn bucket (S : Set Plane) := by
      intro x hx y hy heq
      by_contra hne
      have hd1 : (1 : ℝ) ≤ dist x y := (isSeparated'_one_iff_dist (S : Set Plane)).1 hsep hx hy hne
      rw [hdist_coord x hx y hy] at hd1
      have hx0 : 0 ≤ coord x - coord x₀ := sub_nonneg.2 (hx₀_min x hx)
      have hy0 : 0 ≤ coord y - coord x₀ := sub_nonneg.2 (hx₀_min y hy)
      have h1 := Nat.floor_le hx0; have h2 := Nat.lt_floor_add_one (coord x - coord x₀)
      have h3 := Nat.floor_le hy0; have h4 := Nat.lt_floor_add_one (coord y - coord x₀)
      dsimp only [bucket] at heq
      rw [heq] at h1 h2
      have hlt1 : |coord x - coord y| < 1 := by rw [abs_lt]; constructor <;> linarith
      linarith
    have hle := Finset.card_le_card_of_injOn bucket hmaps hinj
    rw [Finset.card_range] at hle
    have hleR : (S.card : ℝ) ≤ (Nat.floor D : ℝ) + 1 := by exact_mod_cast hle
    linarith [Nat.floor_le hD]

/-- **Sharp Covolume-Scaled Universal Lattice Bound (when `covolume v₁ v₂ ≤ 2`, including `A₂`):**
For any unit-separated planar lattice `Λ = planarLattice v₁ v₂` with `covolume v₁ v₂ ≤ 2` and any
finite `S ⊆ Λ` of diameter `≤ D` (`1 ≤ D`),
`(S.card : ℝ) ≤ (π / (4 * covolume v₁ v₂)) * D ^ 2 + 4000 * D ^ (2 / 3 : ℝ)`. -/
theorem card_lattice_subset_le_covolume_plus_two_thirds (v₁ v₂ : Plane)
    (hsep : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖)
    (hcov_le : covolume v₁ v₂ ≤ 2)
    {S : Finset Plane} (hS : (S : Set Plane) ⊆ planarLattice v₁ v₂)
    {D : ℝ} (hD : 1 ≤ D) (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    (S.card : ℝ) ≤ (Real.pi / (4 * covolume v₁ v₂)) * D ^ 2 + 4000 * D ^ (2 / 3 : ℝ) := by
  have hcov_ge : Real.sqrt 3 / 2 ≤ covolume v₁ v₂ := sqrt_three_div_two_le_covolume v₁ v₂ hsep
  have hcov_pos : 0 < covolume v₁ v₂ := lt_of_lt_of_le (by positivity) hcov_ge
  have hD_pos : 0 < D := by linarith
  -- Unit separation of `S` from `hsep`!
  have hS_sep : IsSeparated' 1 (S : Set Plane) := by
    rw [isSeparated'_one_iff_dist]
    intro x hx y hy hxy
    rcases hS hx with ⟨⟨a₁, b₁⟩, rfl⟩
    rcases hS hy with ⟨⟨a₂, b₂⟩, rfl⟩
    have hne : (a₁ - a₂, b₁ - b₂) ≠ (0, 0) := by
      intro h0
      have ha : a₁ = a₂ := sub_eq_zero.1 (congrArg Prod.fst h0)
      have hb : b₁ = b₂ := sub_eq_zero.1 (congrArg Prod.snd h0)
      exact hxy (by rw [ha, hb])
    have h := hsep (a₁ - a₂) (b₁ - b₂) hne
    rw [dist_eq_norm]
    convert h using 2; push_cast; module
  -- Handle collinear `S` in 5 lines!
  by_cases hcol : Collinear ℝ (S : Set Plane)
  · have hlin := card_collinear_unitSeparated_le hS_sep hcol hD_pos.le hdiam
    have hpi_cov : (1 / 3 : ℝ) ≤ Real.pi / (4 * covolume v₁ v₂) := by
      have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      rw [le_div_iff₀ (by positivity)]; linarith
    have hD23 : (1 : ℝ) ≤ D ^ (2 / 3 : ℝ) := Real.one_le_rpow hD (by norm_num)
    have hquad : D + 1 ≤ (1 / 3 : ℝ) * D ^ 2 + 4000 := by
      nlinarith only [sq_nonneg (D - 3), hD]
    have hmul : (1 / 3 : ℝ) * D ^ 2 ≤ (Real.pi / (4 * covolume v₁ v₂)) * D ^ 2 :=
      mul_le_mul_of_nonneg_right hpi_cov (sq_nonneg D)
    nlinarith only [hlin, hquad, hmul, hD23]
  · -- Non-collinear `S`: swap basis if `det2 v₁ v₂ < 0` so `det2 w₁ w₂ > 0`.
    suffices hpos_basis : ∀ w₁ w₂ : Plane,
        0 < det2 w₁ w₂ →
        (∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • w₁ + (b : ℝ) • w₂‖) →
        covolume w₁ w₂ ≤ 2 →
        (S : Set Plane) ⊆ planarLattice w₁ w₂ →
        (S.card : ℝ) ≤ (Real.pi / (4 * covolume w₁ w₂)) * D ^ 2 + 4000 * D ^ (2 / 3 : ℝ) by
      have hdet_ne : det2 v₁ v₂ ≠ 0 := by
        intro h0
        have : covolume v₁ v₂ = 0 := by
          unfold covolume; rw [mul_comm (v₂ 0) (v₁ 1)]; exact abs_eq_zero.2 h0
        linarith
      rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
      · have hcov_sw : covolume v₂ v₁ = covolume v₁ v₂ := by
          unfold covolume; rw [show v₂ 0 * v₁ 1 - v₁ 0 * v₂ 1 = -(v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1) by ring, abs_neg]
        rw [← hcov_sw]
        refine hpos_basis v₂ v₁ (by rw [det2_anticomm]; linarith) ?_ (by rw [hcov_sw]; exact hcov_le) ?_
        · intro a b hab
          have := hsep b a (fun h => hab (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
          rwa [add_comm]
        · intro x hx; rcases hS hx with ⟨⟨a, b⟩, rfl⟩; exact ⟨(b, a), by dsimp; rw [add_comm]⟩
      · exact hpos_basis v₁ v₂ hpos hsep hcov_le hS
    clear hcov_ge hcov_pos hcov_le hS hsep v₁ v₂
    intro v₁ v₂ hdet_pos hsep hcov_le hS
    have hcov_ge : Real.sqrt 3 / 2 ≤ covolume v₁ v₂ := sqrt_three_div_two_le_covolume v₁ v₂ hsep
    have hcov_pos : 0 < covolume v₁ v₂ := lt_of_lt_of_le (by positivity) hcov_ge
    -- Construct `P : CyclicPoly (extremePts S) m` (`3 ≤ m`) and pull back vertices to `V : Fin m → ℤ × ℤ`!
    have hm3 : 3 ≤ (extremePts S).card := three_le_card_extremePts_of_not_collinear hcol
    set m : ℕ := (extremePts S).card
    have hm0 : 0 < m := by omega
    obtain ⟨P⟩ := exists_cyclicPoly hm3 rfl (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
    have hV_ex : ∀ i : Fin m, ∃ p : ℤ × ℤ, P.v i = (p.1 : ℝ) • v₁ + (p.2 : ℝ) • v₂ := fun i => by
      rcases hS (extremePts_subset S (P.v_mem i)) with ⟨⟨a, b⟩, hab⟩
      exact ⟨(a, b), hab.symm⟩
    choose V hV using hV_ex
    -- Apply Pick + `w'³` cubic deficit!
    have hdiamE : ∀ x ∈ extremePts S, ∀ y ∈ extremePts S, dist x y ≤ D := fun x hx y hy =>
      hdiam x (extremePts_subset S hx) y (extremePts_subset S hy)
    have hpick := card_convex_lattice_le_pick hdet_pos hS P V hV
    have hcubic := polyArea_isodiametric_cubic_deficit P hD_pos hdiamE
    have hperim := polyPerim_le_pi_mul_diam P hD_pos.le hdiamE
    -- Extract primitive edge vectors `u i ∈ Λ \ {0}` with `P.v (nxt i) - P.v i = (g i : ℝ) • u i`!
    let ΔV : Fin m → ℤ × ℤ := fun i => V (cyclicNext hm0 i) - V i
    let g : Fin m → ℕ := fun i => zGcd (ΔV i)
    have hΔV_ne : ∀ i : Fin m, ΔV i ≠ 0 := fun i h0 => by
      have hEq : V (cyclicNext hm0 i) = V i := sub_eq_zero.1 h0
      have hvEq : P.v (cyclicNext hm0 i) = P.v i := by rw [hV, hV, hEq]
      exact cyclicNext_ne_self (by omega) i (P.v_inj hvEq)
    have hg_pos : ∀ i : Fin m, 0 < g i := fun i => zGcd_pos_of_ne_zero (hΔV_ne i)
    have hprim_ex : ∀ i : Fin m, ∃ w : ℤ × ℤ, ΔV i = (g i : ℤ) • w := fun i => by
      obtain ⟨w, hw, _⟩ := zPrimitive_factor (hΔV_ne i); exact ⟨w, hw⟩
    choose wPrim hwPrim using hprim_ex
    let uVecLat : Fin m → Plane := fun i => ((wPrim i).1 : ℝ) • v₁ + ((wPrim i).2 : ℝ) • v₂
    have hu_edge : ∀ i : Fin m,
        P.v (cyclicNext hm0 i) - P.v i = (g i : ℝ) • uVecLat i := fun i => by
      have h1 : P.v (cyclicNext hm0 i) - P.v i =
          ((ΔV i).1 : ℝ) • v₁ + ((ΔV i).2 : ℝ) • v₂ := by
        rw [hV, hV]; dsimp [ΔV]; push_cast; module
      rw [h1, hwPrim i]; dsimp [uVecLat]; push_cast; module
    have hu_norm_ge1 : ∀ i : Fin m, (1 : ℝ) ≤ ‖uVecLat i‖ := fun i => by
      have hw_ne : wPrim i ≠ 0 := fun h0 => by
        have := hwPrim i; rw [h0, smul_zero] at this; exact hΔV_ne i this
      exact hsep (wPrim i).1 (wPrim i).2 hw_ne
    have hlen_eq : ∀ i : Fin m,
        dist (P.v i) (P.v (cyclicNext hm0 i)) = (g i : ℝ) * ‖uVecLat i‖ := fun i => by
      rw [dist_comm, dist_eq_norm, hu_edge i, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    -- Pairwise distinctness of `uVecLat i` via strictly increasing edge angles `α : Fin (m+1) → ℝ`!
    obtain ⟨α, hα_strict, _, hα_wrap, ht_edge⟩ := cyclicPoly_edge_angles_public P
    have hu_inj : Function.Injective uVecLat := by
      intro i j hij
      have hti : uVecLat i = ‖uVecLat i‖ • tVec (α i.castSucc) := by
        have h1 := ht_edge i; rw [hu_edge i, hlen_eq i, mul_smul] at h1
        have hgne : (g i : ℝ) ≠ 0 := by exact_mod_cast (hg_pos i).ne'
        exact smul_right_injective Plane hgne h1
      have htj : uVecLat j = ‖uVecLat j‖ • tVec (α j.castSucc) := by
        have h1 := ht_edge j; rw [hu_edge j, hlen_eq j, mul_smul] at h1
        have hgne : (g j : ℝ) ≠ 0 := by exact_mod_cast (hg_pos j).ne'
        exact smul_right_injective Plane hgne h1
      have hteq : tVec (α i.castSucc) = tVec (α j.castSucc) := by
        have hnorm : ‖uVecLat i‖ = ‖uVecLat j‖ := by rw [hij]
        have hpos : ‖uVecLat i‖ ≠ 0 := by linarith [hu_norm_ge1 i]
        have h2 : ‖uVecLat i‖ • tVec (α i.castSucc) = ‖uVecLat i‖ • tVec (α j.castSucc) := by
          calc ‖uVecLat i‖ • tVec (α i.castSucc) = uVecLat i := hti.symm
            _ = uVecLat j := hij
            _ = ‖uVecLat j‖ • tVec (α j.castSucc) := htj
            _ = ‖uVecLat i‖ • tVec (α j.castSucc) := by rw [hnorm]
        exact smul_right_injective Plane hpos h2
      have hcos : Real.cos (α i.castSucc - α j.castSucc) = 1 := by
        have h := congrArg (inner ℝ (tVec (α j.castSucc))) hteq
        rw [widthPartition_inner_tVec_self] at h
        have hdot : inner ℝ (tVec (α j.castSucc)) (tVec (α i.castSucc)) =
            Real.cos (α i.castSucc - α j.castSucc) := by
          rw [inner_plane_eq]; simp only [tVec, Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [Real.cos_sub]; ring
        linarith
      have hdiff_lt : |α i.castSucc - α j.castSucc| < 2 * Real.pi := by
        have hi0 : α 0 ≤ α i.castSucc := hα_strict.monotone (Fin.zero_le _)
        have hi1 : α i.castSucc < α (Fin.last m) := hα_strict (Fin.castSucc_lt_last i)
        have hj0 : α 0 ≤ α j.castSucc := hα_strict.monotone (Fin.zero_le _)
        have hj1 : α j.castSucc < α (Fin.last m) := hα_strict (Fin.castSucc_lt_last j)
        rw [abs_lt]; constructor <;> linarith [hα_wrap]
      have hzero : α i.castSucc - α j.castSucc = 0 := by
        rcases (Real.cos_eq_one_iff _).1 hcos with ⟨k, hk⟩
        have hk0 : k = 0 := by
          by_contra hkne
          have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
          have h1 : 2 * Real.pi ≤ |(k : ℝ) * (2 * Real.pi)| := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
            nlinarith only [hk1, Real.pi_pos]
          rw [hk] at h1; linarith
        rw [hk0] at hk; simp at hk; exact hk.symm
      exact Fin.castSucc_injective m (hα_strict.injective (sub_eq_zero.1 hzero))
    -- Combine Pick + cubic deficit (`covolume ≤ 2 ⇒ 1 / (48 * covolume * D) ≥ 1 / (96 * D)`):
    have hmaster :
        (S.card : ℝ) ≤ (Real.pi / (4 * covolume v₁ v₂)) * D ^ 2 + 1 +
          ∑ i : Fin m, ((1 / 2 : ℝ) * (g i : ℝ) -
            (‖uVecLat i‖ ^ 3 / (96 * D)) * (g i : ℝ) ^ 3) := by
      have harea_ub : polyArea P / covolume v₁ v₂ ≤
          (Real.pi / (4 * covolume v₁ v₂)) * D ^ 2 -
          ∑ i : Fin m, (‖uVecLat i‖ ^ 3 / (96 * D)) * (g i : ℝ) ^ 3 := by
        have h1 : polyArea P ≤ (Real.pi / 4) * D ^ 2 -
            (1 / (48 * D)) * ∑ i : Fin m, ((g i : ℝ) * ‖uVecLat i‖) ^ 3 := by
          simp_rw [← hlen_eq]; linarith
        have hdiv := div_le_div_of_nonneg_right h1 hcov_pos.le
        have hterm_ge : ∑ i : Fin m, (‖uVecLat i‖ ^ 3 / (96 * D)) * (g i : ℝ) ^ 3 ≤
            ((1 / (48 * D)) * ∑ i : Fin m, ((g i : ℝ) * ‖uVecLat i‖) ^ 3) / covolume v₁ v₂ := by
          rw [mul_div_right_comm, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have hcoeff : 1 / (96 * D) ≤ 1 / (48 * D) / covolume v₁ v₂ := by
            rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
            nlinarith only [hcov_le, hD_pos]
          have hnn : 0 ≤ ((g i : ℝ) * ‖uVecLat i‖) ^ 3 := by positivity
          calc (‖uVecLat i‖ ^ 3 / (96 * D)) * (g i : ℝ) ^ 3
              = (1 / (96 * D)) * ((g i : ℝ) * ‖uVecLat i‖) ^ 3 := by ring
            _ ≤ (1 / (48 * D) / covolume v₁ v₂) * ((g i : ℝ) * ‖uVecLat i‖) ^ 3 :=
                mul_le_mul_of_nonneg_right hcoeff hnn
        have hpi_eq : ((Real.pi / 4) * D ^ 2) / covolume v₁ v₂ =
            (Real.pi / (4 * covolume v₁ v₂)) * D ^ 2 := by ring
        rw [sub_div, hpi_eq] at hdiv
        linarith
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      linarith
    -- Choose the smallest `K : ℕ` with `D ≤ 8 ^ K` (so `R₀ = 2 ^ K` satisfies `D^{1/3} ≤ R₀ < 2 D^{1/3}`!).
    have hexK : ∃ K : ℕ, D ≤ (8 : ℝ) ^ K := by
      refine ⟨Nat.ceil D, ?_⟩
      have h2 : ∀ k : ℕ, (k : ℝ) ≤ (8 : ℝ) ^ k := fun k => by
        induction k with
        | zero => norm_num
        | succ k ih =>
          rw [pow_succ]; push_cast
          have : (1 : ℝ) ≤ (8 : ℝ) ^ k := one_le_pow₀ (by norm_num)
          linarith
      exact (Nat.le_ceil D).trans (h2 (Nat.ceil D))
    classical
    set K : ℕ := Nat.find hexK
    have hDK_le : D ≤ (8 : ℝ) ^ K := Nat.find_spec hexK
    set R₀ : ℝ := (2 : ℝ) ^ K
    have hR₀_pos : 0 < R₀ := by positivity
    have hR₀_cube : D ≤ R₀ ^ 3 := by
      dsimp only [R₀]; rw [← pow_mul, show K * 3 = 3 * K by ring, pow_mul]; norm_num; exact hDK_le
    -- Split `Fin m` into `I_short = {i | ‖u_i‖ < R₀}` and `I_long = {i | R₀ ≤ ‖u_i‖}`!
    let I_short : Finset (Fin m) := Finset.univ.filter fun i => ‖uVecLat i‖ < R₀
    let I_long : Finset (Fin m) := Finset.univ.filter fun i => R₀ ≤ ‖uVecLat i‖
    have hsplit_sum :
        ∑ i : Fin m, ((1 / 2 : ℝ) * (g i : ℝ) - (‖uVecLat i‖ ^ 3 / (96 * D)) * (g i : ℝ) ^ 3) =
        (∑ i ∈ I_short, ((1 / 2 : ℝ) * (g i : ℝ) - (‖uVecLat i‖ ^ 3 / (96 * D)) * (g i : ℝ) ^ 3)) +
        (∑ i ∈ I_long, ((1 / 2 : ℝ) * (g i : ℝ) - (‖uVecLat i‖ ^ 3 / (96 * D)) * (g i : ℝ) ^ 3)) := by
      have hunion : (Finset.univ : Finset (Fin m)) = I_short ∪ I_long := by
        ext i; simp only [Finset.mem_univ, Finset.mem_union, I_short, I_long, Finset.mem_filter,
          true_and, true_iff]
        exact lt_or_ge _ _
      have hdisj : Disjoint I_short I_long := by
        rw [Finset.disjoint_filter]; intro i _ h1 h2; linarith
      conv_lhs => rw [hunion]
      exact Finset.sum_union hdisj
    -- Part A (Long edges): drop the negative cubic term; `(1/2) g_i ≤ ℓ_i / (2 R₀) ⇒ ≤ (π / 2) D^{2/3}`!
    have hlong_bnd :
        ∑ i ∈ I_long, ((1 / 2 : ℝ) * (g i : ℝ) - (‖uVecLat i‖ ^ 3 / (96 * D)) * (g i : ℝ) ^ 3) ≤
        (Real.pi / 2) * D ^ (2 / 3 : ℝ) := by
      have h1 : ∑ i ∈ I_long, ((1 / 2 : ℝ) * (g i : ℝ) - (‖uVecLat i‖ ^ 3 / (96 * D)) * (g i : ℝ) ^ 3) ≤
          (1 / (2 * R₀)) * polyPerim P := by
        calc ∑ i ∈ I_long, ((1 / 2 : ℝ) * (g i : ℝ) - (‖uVecLat i‖ ^ 3 / (96 * D)) * (g i : ℝ) ^ 3)
            ≤ ∑ i ∈ I_long, (1 / (2 * R₀)) * dist (P.v i) (P.v (cyclicNext hm0 i)) := by
              refine Finset.sum_le_sum fun i hi => ?_
              have hri : R₀ ≤ ‖uVecLat i‖ := (Finset.mem_filter.1 hi).2
              have hcub_nn : 0 ≤ (‖uVecLat i‖ ^ 3 / (96 * D)) * (g i : ℝ) ^ 3 := by positivity
              have hgi : (1 / 2 : ℝ) * (g i : ℝ) ≤ (1 / (2 * R₀)) * ((g i : ℝ) * ‖uVecLat i‖) := by
                rw [show (1 / (2 * R₀)) * ((g i : ℝ) * ‖uVecLat i‖) =
                    (1 / 2 : ℝ) * (g i : ℝ) * (‖uVecLat i‖ / R₀) by ring]
                have hrat : 1 ≤ ‖uVecLat i‖ / R₀ := (one_le_div hR₀_pos).2 hri
                nlinarith only [hrat, Nat.cast_nonneg (α := ℝ) (g i)]
              rw [hlen_eq i]; linarith
          _ ≤ ∑ i : Fin m, (1 / (2 * R₀)) * dist (P.v i) (P.v (cyclicNext hm0 i)) :=
              Finset.sum_le_univ_sum_of_nonneg fun i => by positivity
          _ = (1 / (2 * R₀)) * polyPerim P := by rw [← Finset.mul_sum]; rfl
      have h2 : (1 / (2 * R₀)) * polyPerim P ≤ (Real.pi / 2) * (D / R₀) := by
        have := mul_le_mul_of_nonneg_left hperim (show (0 : ℝ) ≤ 1 / (2 * R₀) by positivity)
        have hEq : (1 / (2 * R₀)) * (Real.pi * D) = (Real.pi / 2) * (D / R₀) := by ring
        linarith
      have hD_div_R₀ : D / R₀ ≤ D ^ (2 / 3 : ℝ) := by
        have h13 : D ^ (1 / 3 : ℝ) ≤ R₀ := by
          have hpow := Real.rpow_le_rpow hD_pos.le hR₀_cube (show (0 : ℝ) ≤ 1 / 3 by norm_num)
          rw [← Real.rpow_natCast R₀ 3, ← Real.rpow_mul hR₀_pos.le] at hpow
          norm_num at hpow; exact hpow
        have hdiv : D / R₀ ≤ D / D ^ (1 / 3 : ℝ) :=
          div_le_div_of_nonneg_left hD_pos.le (Real.rpow_pos_of_pos hD_pos _) h13
        have hEq : D / D ^ (1 / 3 : ℝ) = D ^ (2 / 3 : ℝ) := by
          rw [show D / D ^ (1 / 3 : ℝ) = D ^ (1 : ℝ) / D ^ (1 / 3 : ℝ) by rw [Real.rpow_one],
            ← Real.rpow_sub hD_pos]; norm_num
        linarith
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hD_div_R₀ (by positivity)))
    -- Part B (Short edges): dyadic shells `2^j ≤ ‖u_i‖ < 2^(j+1)` for `j < K`!
    have hshort_bnd :
        ∑ i ∈ I_short, ((1 / 2 : ℝ) * (g i : ℝ) - (‖uVecLat i‖ ^ 3 / (96 * D)) * (g i : ℝ) ^ 3) ≤
        3936 * D ^ (2 / 3 : ℝ) := by
      by_cases hK0 : K = 0
      · have hemp : I_short = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro i _; dsimp [R₀]; rw [hK0, pow_zero]; linarith [hu_norm_ge1 i]
        rw [hemp, Finset.sum_empty]; positivity
      · -- `K ≥ 1`: by minimality of `K`, `8 ^ (K - 1) < D`, so `R₀ ^ 3 < 8 * D`, i.e., `R₀ < 2 * D^{1/3}`!
        have hK_min : (8 : ℝ) ^ (K - 1) < D := by
          by_contra hle; push Not at hle
          have := Nat.find_min hexK (show K - 1 < K by omega)
          exact this hle
        have hR₀_lt : R₀ < 2 * D ^ (1 / 3 : ℝ) := by
          have h8 : R₀ ^ 3 < 8 * D := by
            dsimp [R₀]
            have h1 : ((2 : ℝ) ^ K) ^ 3 = 8 * (8 : ℝ) ^ (K - 1) := by
              rw [← pow_mul, show K * 3 = 3 * K by ring, pow_mul, show (2 : ℝ) ^ 3 = 8 by norm_num,
                ← pow_succ', show K - 1 + 1 = K by omega]
            linarith
          have hpow := Real.rpow_lt_rpow (by positivity) h8 (show (0 : ℝ) < 1 / 3 by norm_num)
          have hl : (R₀ ^ 3) ^ (1 / 3 : ℝ) = R₀ := by
            rw [← Real.rpow_natCast R₀ 3, ← Real.rpow_mul hR₀_pos.le]; norm_num
          have hr : (8 * D) ^ (1 / 3 : ℝ) = 2 * D ^ (1 / 3 : ℝ) := by
            rw [Real.mul_rpow (by norm_num) hD_pos.le]
            congr 1
            have : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
            rw [this, ← Real.rpow_natCast (2 : ℝ) 3, ← Real.rpow_mul (by norm_num)]; norm_num
          linarith
        -- Pointwise cubic bound on each short edge: `≤ (4 * √D) / (3 * r_i * √r_i)`!
        have hpt : ∀ i ∈ I_short,
            (1 / 2 : ℝ) * (g i : ℝ) - (‖uVecLat i‖ ^ 3 / (96 * D)) * (g i : ℝ) ^ 3 ≤
            (4 * Real.sqrt D) / (3 * (‖uVecLat i‖ * Real.sqrt ‖uVecLat i‖)) := by
          intro i _
          have hr_pos : 0 < ‖uVecLat i‖ := lt_of_lt_of_le zero_lt_one (hu_norm_ge1 i)
          set t : ℝ := 4 * Real.sqrt D / (‖uVecLat i‖ * Real.sqrt ‖uVecLat i‖)
          have hrel : 6 * (‖uVecLat i‖ ^ 3 / (96 * D)) * t ^ 2 = 1 := by
            dsimp only [t]
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hD_pos.le, Real.sq_sqrt hr_pos.le]
            field_simp [hD_pos.ne', hr_pos.ne']; ring
          have h := half_sub_cubic_le (Nat.cast_nonneg (g i)) (by positivity) (by positivity) hrel
          have ht3 : t / 3 = (4 * Real.sqrt D) / (3 * (‖uVecLat i‖ * Real.sqrt ‖uVecLat i‖)) := by
            dsimp [t]; ring
          linarith
        -- Partition `I_short` into `K` dyadic shells `shell j = {i ∈ I_short | 2^j ≤ ‖u_i‖ < 2^(j+1)}`!
        let shell : Fin K → Finset (Fin m) := fun j =>
          I_short.filter fun i => (2 : ℝ) ^ j.1 ≤ ‖uVecLat i‖ ∧ ‖uVecLat i‖ < (2 : ℝ) ^ (j.1 + 1)
        have hcover : I_short ⊆ Finset.univ.biUnion shell := by
          intro i hi
          have hr1 : 1 ≤ ‖uVecLat i‖ := hu_norm_ge1 i
          have hrK : ‖uVecLat i‖ < (2 : ℝ) ^ K := (Finset.mem_filter.1 hi).2
          have hex_j : ∃ j : ℕ, ‖uVecLat i‖ < (2 : ℝ) ^ (j + 1) := ⟨K, lt_of_lt_of_le hrK (by
            have : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ (K + 1) := by rw [pow_succ]; linarith [hR₀_pos]
            exact this)⟩
          set j0 : ℕ := Nat.find hex_j
          have hj0_lt : ‖uVecLat i‖ < (2 : ℝ) ^ (j0 + 1) := Nat.find_spec hex_j
          have hj0_ge : (2 : ℝ) ^ j0 ≤ ‖uVecLat i‖ := by
            by_cases h0 : j0 = 0
            · rw [h0, pow_zero]; exact hr1
            · by_contra hlt; push Not at hlt
              have hprev : ‖uVecLat i‖ < (2 : ℝ) ^ ((j0 - 1) + 1) := by
                rwa [show j0 - 1 + 1 = j0 by omega]
              exact Nat.find_min hex_j (show j0 - 1 < j0 by omega) hprev
          have hj0_K : j0 < K := by
            by_contra hge; push Not at hge
            have hpow : (2 : ℝ) ^ K ≤ (2 : ℝ) ^ j0 := pow_le_pow_right₀ (by norm_num) hge
            linarith
          exact Finset.mem_biUnion.2 ⟨⟨j0, hj0_K⟩, Finset.mem_univ _,
            Finset.mem_filter.2 ⟨hi, hj0_ge, hj0_lt⟩⟩
        -- Bound each shell `j`: `|shell j| ≤ 123 * (2^(j+1))^2 = 492 * 4^j` and summand `≤ (4 * √D) / (3 * 2^j * √(2^j))`!
        have hsqrt_pow2 : ∀ k : ℕ, Real.sqrt ((2 : ℝ) ^ k) = (Real.sqrt 2) ^ k := fun k =>
          (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2
            (by rw [← mul_pow, Real.mul_self_sqrt (by norm_num)])
        have hshell_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K)) shell := by
          intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro i hi₁ hi₂
          have h1 := (Finset.mem_filter.1 hi₁).2
          have h2 := (Finset.mem_filter.1 hi₂).2
          rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
          · have hpow : (2 : ℝ) ^ (j₁.1 + 1) ≤ (2 : ℝ) ^ j₂.1 :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
          · have hpow : (2 : ℝ) ^ (j₂.1 + 1) ≤ (2 : ℝ) ^ j₁.1 :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            linarith
        have hshell_bnd : ∀ j : Fin K,
            ∑ i ∈ shell j, (4 * Real.sqrt D) / (3 * (‖uVecLat i‖ * Real.sqrt ‖uVecLat i‖)) ≤
            656 * Real.sqrt D * (Real.sqrt 2) ^ j.1 := by
          intro j
          -- Card of `shell j` via `card_unitSeparated_ball_le` on `uVecLat '' shell j`!
          have hcard_j : ((shell j).card : ℝ) ≤ 123 * ((2 : ℝ) ^ (j.1 + 1)) ^ 2 := by
            let Fj : Finset Plane := (shell j).image uVecLat
            have hFj_card : Fj.card = (shell j).card :=
              Finset.card_image_of_injective _ hu_inj
            have hFj_sep : IsSeparated' 1 (Fj : Set Plane) := by
              rw [isSeparated'_one_iff_dist]
              intro x hx y hy hxy
              simp only [Fj, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
              rcases hx with ⟨i₁, _, rfl⟩; rcases hy with ⟨i₂, _, rfl⟩
              have hne : wPrim i₁ - wPrim i₂ ≠ 0 := by
                intro h0
                have hEq : wPrim i₁ = wPrim i₂ := sub_eq_zero.1 h0
                exact hxy (by dsimp [uVecLat]; rw [hEq])
              have h := hsep (wPrim i₁ - wPrim i₂).1 (wPrim i₁ - wPrim i₂).2 hne
              rw [dist_eq_norm]
              convert h using 2; dsimp [uVecLat]; push_cast; module
            have hR_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j.1 + 1) := one_le_pow₀ (by norm_num)
            have hball : ∀ u ∈ Fj, ‖u‖ ≤ (2 : ℝ) ^ (j.1 + 1) := by
              intro u hu
              rcases Finset.mem_image.1 hu with ⟨i, hi, rfl⟩
              exact (Finset.mem_filter.1 hi).2.2.le
            rw [← hFj_card]
            exact card_unitSeparated_ball_le hFj_sep hR_ge1 hball
          have hterm_j : ∀ i ∈ shell j,
              (4 * Real.sqrt D) / (3 * (‖uVecLat i‖ * Real.sqrt ‖uVecLat i‖)) ≤
              (4 * Real.sqrt D) / (3 * ((2 : ℝ) ^ j.1 * Real.sqrt ((2 : ℝ) ^ j.1))) := by
            intro i hi
            have hge : (2 : ℝ) ^ j.1 ≤ ‖uVecLat i‖ := (Finset.mem_filter.1 hi).2.1
            have h2pos : 0 < (2 : ℝ) ^ j.1 := by positivity
            have hsq : Real.sqrt ((2 : ℝ) ^ j.1) ≤ Real.sqrt ‖uVecLat i‖ := Real.sqrt_le_sqrt hge
            have hden : 3 * ((2 : ℝ) ^ j.1 * Real.sqrt ((2 : ℝ) ^ j.1)) ≤
                3 * (‖uVecLat i‖ * Real.sqrt ‖uVecLat i‖) := by
              have := mul_le_mul hge hsq (Real.sqrt_nonneg _) (by linarith)
              linarith
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden
          have hsum_j :
              ∑ i ∈ shell j, (4 * Real.sqrt D) / (3 * (‖uVecLat i‖ * Real.sqrt ‖uVecLat i‖)) ≤
              ((shell j).card : ℝ) *
                ((4 * Real.sqrt D) / (3 * ((2 : ℝ) ^ j.1 * Real.sqrt ((2 : ℝ) ^ j.1)))) := by
            calc ∑ i ∈ shell j, (4 * Real.sqrt D) / (3 * (‖uVecLat i‖ * Real.sqrt ‖uVecLat i‖))
                ≤ ∑ _ ∈ shell j, (4 * Real.sqrt D) / (3 * ((2 : ℝ) ^ j.1 * Real.sqrt ((2 : ℝ) ^ j.1))) :=
                  Finset.sum_le_sum hterm_j
              _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
          have hpow_simp :
              123 * ((2 : ℝ) ^ (j.1 + 1)) ^ 2 *
                ((4 * Real.sqrt D) / (3 * ((2 : ℝ) ^ j.1 * Real.sqrt ((2 : ℝ) ^ j.1)))) =
              656 * Real.sqrt D * (Real.sqrt 2) ^ j.1 := by
            have hrt : Real.sqrt ((2 : ℝ) ^ j.1) = (Real.sqrt 2) ^ j.1 := hsqrt_pow2 j.1
            have hsq' : ((Real.sqrt 2) ^ j.1) ^ 2 = (2 : ℝ) ^ j.1 := by
              rw [sq, ← mul_pow, Real.mul_self_sqrt (by norm_num)]
            have h2j : (2 : ℝ) ^ (j.1 + 1) = 2 * (2 : ℝ) ^ j.1 := by rw [pow_succ]; ring
            have hne1 : (2 : ℝ) ^ j.1 ≠ 0 := by positivity
            have hne2 : (Real.sqrt 2) ^ j.1 ≠ 0 := by positivity
            rw [hrt, h2j]
            field_simp [hne1, hne2]
            rw [hsq']; ring
          have hmul := mul_le_mul_of_nonneg_right hcard_j
            (show (0 : ℝ) ≤ (4 * Real.sqrt D) / (3 * ((2 : ℝ) ^ j.1 * Real.sqrt ((2 : ℝ) ^ j.1))) by positivity)
          linarith
        -- Sum geometric series `∑_{j < K} (√2)^j ≤ 3 * (√2)^K = 3 * √R₀`!
        have hgeom : ∑ j : Fin K, (Real.sqrt 2) ^ j.1 ≤ 3 * Real.sqrt R₀ := by
          have hsum_eq : ∑ j : Fin K, (Real.sqrt 2) ^ j.1 =
              ∑ j ∈ Finset.range K, (Real.sqrt 2) ^ j := Fin.sum_univ_eq_sum_range _ K
          rw [hsum_eq]
          have hmul := geom_sum_mul (Real.sqrt 2) K
          have hrt2_gt : (4 / 3 : ℝ) < Real.sqrt 2 := by
            have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
            nlinarith only [hsq, Real.sqrt_nonneg 2]
          have hrtK : (Real.sqrt 2) ^ K = Real.sqrt R₀ := (hsqrt_pow2 K).symm
          have hnn : 0 ≤ ∑ j ∈ Finset.range K, (Real.sqrt 2) ^ j :=
            Finset.sum_nonneg fun _ _ => by positivity
          nlinarith only [hmul, hrt2_gt, hrtK, hnn]
        -- Put all shells together and convert `√D * √R₀ ≤ 2 * D^{2/3}`!
        have hshells_all :
            ∑ i ∈ I_short, ((1 / 2 : ℝ) * (g i : ℝ) - (‖uVecLat i‖ ^ 3 / (96 * D)) * (g i : ℝ) ^ 3) ≤
            1968 * Real.sqrt D * Real.sqrt R₀ := by
          calc ∑ i ∈ I_short, ((1 / 2 : ℝ) * (g i : ℝ) - (‖uVecLat i‖ ^ 3 / (96 * D)) * (g i : ℝ) ^ 3)
              ≤ ∑ i ∈ I_short, (4 * Real.sqrt D) / (3 * (‖uVecLat i‖ * Real.sqrt ‖uVecLat i‖)) :=
                Finset.sum_le_sum hpt
            _ ≤ ∑ i ∈ Finset.univ.biUnion shell,
                  (4 * Real.sqrt D) / (3 * (‖uVecLat i‖ * Real.sqrt ‖uVecLat i‖)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => by positivity)
            _ = ∑ j : Fin K, ∑ i ∈ shell j,
                  (4 * Real.sqrt D) / (3 * (‖uVecLat i‖ * Real.sqrt ‖uVecLat i‖)) :=
                Finset.sum_biUnion hshell_disj
            _ ≤ ∑ j : Fin K, 656 * Real.sqrt D * (Real.sqrt 2) ^ j.1 :=
                Finset.sum_le_sum fun j _ => hshell_bnd j
            _ = 656 * Real.sqrt D * ∑ j : Fin K, (Real.sqrt 2) ^ j.1 := by rw [← Finset.mul_sum]
            _ ≤ 656 * Real.sqrt D * (3 * Real.sqrt R₀) :=
                mul_le_mul_of_nonneg_left hgeom (by positivity)
            _ = 1968 * Real.sqrt D * Real.sqrt R₀ := by ring
        have hprod_le : Real.sqrt D * Real.sqrt R₀ ≤ 2 * D ^ (2 / 3 : ℝ) := by
          have hrtR : Real.sqrt R₀ ≤ 2 * D ^ (1 / 6 : ℝ) := by
            have h1 : Real.sqrt R₀ ≤ Real.sqrt (2 * D ^ (1 / 3 : ℝ)) := Real.sqrt_le_sqrt hR₀_lt.le
            have h2 : Real.sqrt (2 * D ^ (1 / 3 : ℝ)) = Real.sqrt 2 * D ^ (1 / 6 : ℝ) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (D ^ (1 / 3 : ℝ)),
                ← Real.rpow_mul hD_pos.le]; norm_num
            have h3 : Real.sqrt 2 ≤ 2 := by
              have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
              nlinarith only [hsq, Real.sqrt_nonneg 2]
            have h4 : 0 ≤ D ^ (1 / 6 : ℝ) := by positivity
            nlinarith only [h1, h2, h3, h4]
          have hrtD : Real.sqrt D = D ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow D
          have hcomb : D ^ (1 / 2 : ℝ) * D ^ (1 / 6 : ℝ) = D ^ (2 / 3 : ℝ) := by
            rw [← Real.rpow_add hD_pos]; norm_num
          calc Real.sqrt D * Real.sqrt R₀
              ≤ Real.sqrt D * (2 * D ^ (1 / 6 : ℝ)) := mul_le_mul_of_nonneg_left hrtR (Real.sqrt_nonneg _)
            _ = 2 * (D ^ (1 / 2 : ℝ) * D ^ (1 / 6 : ℝ)) := by rw [hrtD]; ring
            _ = 2 * D ^ (2 / 3 : ℝ) := by rw [hcomb]
        nlinarith only [hshells_all, hprod_le]
    -- Final assembly: `1 + (π/2 + 3936) D^{2/3} ≤ 4000 D^{2/3}` since `D ≥ 1` and `π < 3.15`!
    have hD23 : (1 : ℝ) ≤ D ^ (2 / 3 : ℝ) := Real.one_le_rpow hD (by norm_num)
    have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith only [hmaster, hsplit_sum, hlong_bnd, hshort_bnd, hD23, hpi_lt]

/-- **Uniform Universal Lattice Packing Second-Order Bound (ALL Unit-Separated Planar Lattices):**
For EVERY unit-separated planar lattice `Λ = planarLattice v₁ v₂` (regardless of covolume!), EVERY
finite `S ⊆ Λ`, and EVERY `D ≥ 1` with `∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D`:
`(S.card : ℝ) ≤ (π / (2 * √3)) * D ^ 2 + 4000 * D ^ (2 / 3 : ℝ)`. -/
theorem card_lattice_subset_le_isodiametric_plus_two_thirds (v₁ v₂ : Plane)
    (hsep : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖)
    {S : Finset Plane} (hS : (S : Set Plane) ⊆ planarLattice v₁ v₂)
    {D : ℝ} (hD : 1 ≤ D) (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D) :
    (S.card : ℝ) ≤ (Real.pi / (2 * Real.sqrt 3)) * D ^ 2 + 4000 * D ^ (2 / 3 : ℝ) := by
  have hcov_ge : Real.sqrt 3 / 2 ≤ covolume v₁ v₂ := sqrt_three_div_two_le_covolume v₁ v₂ hsep
  have hcov_pos : 0 < covolume v₁ v₂ := lt_of_lt_of_le (by positivity) hcov_ge
  by_cases hcov_le : covolume v₁ v₂ ≤ 2
  · have h1 := card_lattice_subset_le_covolume_plus_two_thirds v₁ v₂ hsep hcov_le hS hD hdiam
    have hcoeff : Real.pi / (4 * covolume v₁ v₂) ≤ Real.pi / (2 * Real.sqrt 3) := by
      have hden : 2 * Real.sqrt 3 ≤ 4 * covolume v₁ v₂ := by linarith
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hden
    have hmul := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg D)
    linarith
  · -- Large covolume `covolume v₁ v₂ > 2`: Pick + `polyPerim ≤ π D` beats `(π / (2√3)) D²` directly!
    push Not at hcov_le
    have hS_sep : IsSeparated' 1 (S : Set Plane) := by
      rw [isSeparated'_one_iff_dist]
      intro x hx y hy hxy
      rcases hS hx with ⟨⟨a₁, b₁⟩, rfl⟩
      rcases hS hy with ⟨⟨a₂, b₂⟩, rfl⟩
      have hne : (a₁ - a₂, b₁ - b₂) ≠ (0, 0) := by
        intro h0
        exact hxy (by rw [sub_eq_zero.1 (congrArg Prod.fst h0), sub_eq_zero.1 (congrArg Prod.snd h0)])
      have h := hsep (a₁ - a₂) (b₁ - b₂) hne
      rw [dist_eq_norm]; convert h using 2; push_cast; module
    by_cases hcol : Collinear ℝ (S : Set Plane)
    · have hlin := card_collinear_unitSeparated_le hS_sep hcol (by linarith) hdiam
      have hD23 : (1 : ℝ) ≤ D ^ (2 / 3 : ℝ) := Real.one_le_rpow hD (by norm_num)
      have hcoeff : (1 / 2 : ℝ) ≤ Real.pi / (2 * Real.sqrt 3) := by
        have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
        have hrt3_lt : Real.sqrt 3 < 1.74 := by
          have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          nlinarith only [hsq, Real.sqrt_nonneg 3]
        rw [le_div_iff₀ (by positivity)]; linarith
      have hmul := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg D)
      nlinarith only [hlin, hmul, hD23, sq_nonneg (D - 1), hD]
    · -- Non-collinear `S` with `covolume > 2`: get `|S| ≤ (π / 8) D² + (π / 2) D + 1` via Pick!
      suffices hpick_large : (S.card : ℝ) ≤ (Real.pi / 8) * D ^ 2 + (Real.pi / 2) * D + 1 by
        have hD23 : (1 : ℝ) ≤ D ^ (2 / 3 : ℝ) := Real.one_le_rpow hD (by norm_num)
        have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
        have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
        have hrt3_lt : Real.sqrt 3 < 1.74 := by
          have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          nlinarith only [hsq, Real.sqrt_nonneg 3]
        have hgap : (1 / 2 : ℝ) ≤ Real.pi / (2 * Real.sqrt 3) - Real.pi / 8 := by
          have h1 : (0.9 : ℝ) ≤ Real.pi / (2 * Real.sqrt 3) := by
            rw [le_div_iff₀ (by positivity)]; linarith
          linarith
        -- `(π / 2) D + 1 ≤ (1 / 2) D² + 4000` for ALL `D ≥ 1`!
        have hquad : (Real.pi / 2) * D + 1 ≤ (1 / 2 : ℝ) * D ^ 2 + 4000 := by
          nlinarith only [sq_nonneg (D - 2), hpi_lt, hD]
        have hmul := mul_le_mul_of_nonneg_right hgap (sq_nonneg D)
        nlinarith only [hpick_large, hquad, hmul, hD23]
      -- Prove `|S| ≤ (π / 8) D² + (π / 2) D + 1` by orienting `(v₁, v₂)` positively and applying Pick!
      suffices hpos_basis : ∀ w₁ w₂ : Plane,
          0 < det2 w₁ w₂ →
          (∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • w₁ + (b : ℝ) • w₂‖) →
          2 < covolume w₁ w₂ →
          (S : Set Plane) ⊆ planarLattice w₁ w₂ →
          (S.card : ℝ) ≤ (Real.pi / 8) * D ^ 2 + (Real.pi / 2) * D + 1 by
        have hdet_ne : det2 v₁ v₂ ≠ 0 := by
          intro h0
          have : covolume v₁ v₂ = 0 := by
            unfold covolume; rw [mul_comm (v₂ 0) (v₁ 1)]; exact abs_eq_zero.2 h0
          linarith
        rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
        · have hcov_sw : covolume v₂ v₁ = covolume v₁ v₂ := by
            unfold covolume; rw [show v₂ 0 * v₁ 1 - v₁ 0 * v₂ 1 = -(v₁ 0 * v₂ 1 - v₂ 0 * v₁ 1) by ring, abs_neg]
          refine hpos_basis v₂ v₁ (by rw [det2_anticomm]; linarith) ?_ (by rw [hcov_sw]; exact hcov_le) ?_
          · intro a b hab
            have := hsep b a (fun h => hab (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)))
            rwa [add_comm]
          · intro x hx; rcases hS hx with ⟨⟨a, b⟩, rfl⟩; exact ⟨(b, a), by dsimp; rw [add_comm]⟩
        · exact hpos_basis v₁ v₂ hpos hsep hcov_le hS
      clear hcov_ge hcov_pos hcov_le hS hsep v₁ v₂
      intro v₁ v₂ hdet_pos hsep hcov_gt hS
      have hm3 : 3 ≤ (extremePts S).card := three_le_card_extremePts_of_not_collinear hcol
      set m : ℕ := (extremePts S).card
      have hm0 : 0 < m := by omega
      obtain ⟨P⟩ := exists_cyclicPoly hm3 rfl (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
      have hV_ex : ∀ i : Fin m, ∃ p : ℤ × ℤ, P.v i = (p.1 : ℝ) • v₁ + (p.2 : ℝ) • v₂ := fun i => by
        rcases hS (extremePts_subset S (P.v_mem i)) with ⟨⟨a, b⟩, hab⟩; exact ⟨(a, b), hab.symm⟩
      choose V hV using hV_ex
      have hdiamE : ∀ x ∈ extremePts S, ∀ y ∈ extremePts S, dist x y ≤ D := fun x hx y hy =>
        hdiam x (extremePts_subset S hx) y (extremePts_subset S hy)
      have hpick := card_convex_lattice_le_pick hdet_pos hS P V hV
      have harea := polyArea_le_isodiametric_deficit P (by linarith) hdiamE
      have hperim := polyPerim_le_pi_mul_diam P (by linarith) hdiamE
      -- `polyArea P ≤ (π / 4) D²` and `covolume > 2 ⇒ polyArea P / covolume ≤ (π / 8) D²`!
      have harea_le : polyArea P ≤ (Real.pi / 4) * D ^ 2 := by
        have hpos : 0 ≤ Real.pi ^ 3 / (32 * (m : ℝ) ^ 2) * D ^ 2 := by positivity
        linarith
      have harea_div : polyArea P / covolume v₁ v₂ ≤ (Real.pi / 8) * D ^ 2 := by
        have h1 : polyArea P / covolume v₁ v₂ ≤ ((Real.pi / 4) * D ^ 2) / covolume v₁ v₂ :=
          div_le_div_of_nonneg_right harea_le (by linarith)
        have h2 : ((Real.pi / 4) * D ^ 2) / covolume v₁ v₂ ≤ ((Real.pi / 4) * D ^ 2) / 2 :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hcov_gt.le
        linarith
      -- `zGcd (V (nxt i) - V i) ≤ dist (P.v i) (P.v (nxt i))` since every primitive vector has norm ≥ 1!
      have hgcd_le : ∑ i : Fin m, (zGcd (V (cyclicNext hm0 i) - V i) : ℝ) ≤ polyPerim P := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hΔ_ne : V (cyclicNext hm0 i) - V i ≠ 0 := fun h0 =>
          cyclicNext_ne_self (by omega) i (P.v_inj (by rw [hV, hV, sub_eq_zero.1 h0]))
        obtain ⟨w, hw, _⟩ := zPrimitive_factor hΔ_ne
        have hw_ne : w ≠ 0 := fun h0 => hΔ_ne (by rw [hw, h0, smul_zero])
        have hnorm1 : (1 : ℝ) ≤ ‖(w.1 : ℝ) • v₁ + (w.2 : ℝ) • v₂‖ := hsep w.1 w.2 hw_ne
        have hdist_eq : dist (P.v i) (P.v (cyclicNext hm0 i)) =
            (zGcd (V (cyclicNext hm0 i) - V i) : ℝ) * ‖(w.1 : ℝ) • v₁ + (w.2 : ℝ) • v₂‖ := by
          rw [dist_comm, dist_eq_norm, hV, hV]
          have hvec : ((V (cyclicNext hm0 i)).1 : ℝ) • v₁ + ((V (cyclicNext hm0 i)).2 : ℝ) • v₂ -
              (((V i).1 : ℝ) • v₁ + ((V i).2 : ℝ) • v₂) =
              (zGcd (V (cyclicNext hm0 i) - V i) : ℝ) • ((w.1 : ℝ) • v₁ + (w.2 : ℝ) • v₂) := by
            have h1 : (V (cyclicNext hm0 i) - V i).1 = (zGcd (V (cyclicNext hm0 i) - V i) : ℤ) * w.1 := by
              simpa using congrArg Prod.fst hw
            have h2 : (V (cyclicNext hm0 i) - V i).2 = (zGcd (V (cyclicNext hm0 i) - V i) : ℤ) * w.2 := by
              simpa using congrArg Prod.snd hw
            have h1R : ((V (cyclicNext hm0 i)).1 : ℝ) - ((V i).1 : ℝ) =
                (zGcd (V (cyclicNext hm0 i) - V i) : ℝ) * (w.1 : ℝ) := by exact_mod_cast h1
            have h2R : ((V (cyclicNext hm0 i)).2 : ℝ) - ((V i).2 : ℝ) =
                (zGcd (V (cyclicNext hm0 i) - V i) : ℝ) * (w.2 : ℝ) := by exact_mod_cast h2
            calc ((V (cyclicNext hm0 i)).1 : ℝ) • v₁ + ((V (cyclicNext hm0 i)).2 : ℝ) • v₂ -
                  (((V i).1 : ℝ) • v₁ + ((V i).2 : ℝ) • v₂)
                = (((V (cyclicNext hm0 i)).1 : ℝ) - ((V i).1 : ℝ)) • v₁ +
                  (((V (cyclicNext hm0 i)).2 : ℝ) - ((V i).2 : ℝ)) • v₂ := by module
              _ = ((zGcd (V (cyclicNext hm0 i) - V i) : ℝ) * (w.1 : ℝ)) • v₁ +
                  ((zGcd (V (cyclicNext hm0 i) - V i) : ℝ) * (w.2 : ℝ)) • v₂ := by rw [h1R, h2R]
              _ = _ := by module
          rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        rw [hdist_eq]
        nlinarith only [hnorm1, Nat.cast_nonneg (α := ℝ) (zGcd (V (cyclicNext hm0 i) - V i))]
      linarith

/-! ### 5. Universal Lattice Second-Order Defect Collapse & Minimiser Exclusion Bridge -/

/-- Second-order diameter defect `c(S) = √((2√3 / π) * |S|) - diam(S)` of any finite planar set `S`. -/
noncomputable def configSecondOrderDefect (S : Finset Plane) : ℝ :=
  Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * (S.card : ℝ)) - Metric.diam (S : Set Plane)

/-- For any `n`-point diameter minimiser `A`, `configSecondOrderDefect A = secondOrderDefect n`. -/
lemma configSecondOrderDefect_eq_secondOrderDefect {n : ℕ} {A : Finset Plane}
    (hA : IsMinimiser n A) :
    configSecondOrderDefect A = secondOrderDefect n := by
  unfold configSecondOrderDefect secondOrderDefect
  rw [hA.1.1, hA.diam_eq]

/-- **Universal One-Sided Second-Order Upper Bound for ALL Nondegenerate (Full-Rank)
Unit-Separated Planar Lattice Bases:**
For EVERY nondegenerate (full-rank) unit-separated planar lattice basis `Λ = planarLattice v₁ v₂`
(satisfying `∀ (a, b) ≠ (0, 0), 1 ≤ ‖a • v₁ + b • v₂‖`) and EVERY finite subset `S ⊆ Λ` with
`2 ≤ S.card`:
`configSecondOrderDefect S ≤ 4500 * (S.card : ℝ) ^ (-(1 / 6 : ℝ))`. -/
theorem lattice_configSecondOrderDefect_le (v₁ v₂ : Plane)
    (hsep : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖)
    {S : Finset Plane} (hS : (S : Set Plane) ⊆ planarLattice v₁ v₂)
    (hcard : 2 ≤ S.card) :
    configSecondOrderDefect S ≤ 4500 * (S.card : ℝ) ^ (-(1 / 6 : ℝ)) := by
  set n : ℝ := (S.card : ℝ)
  have hn_pos : 0 < n := by dsimp [n]; exact_mod_cast (show 0 < S.card by omega)
  set D : ℝ := Metric.diam (S : Set Plane)
  set D_thue : ℝ := Real.sqrt ((2 * Real.sqrt 3 / Real.pi) * n)
  have hD_ge1 : 1 ≤ D := by
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.1 (show 1 < S.card by omega)
    rcases hS hx with ⟨⟨a₁, b₁⟩, rfl⟩
    rcases hS hy with ⟨⟨a₂, b₂⟩, rfl⟩
    have hne : (a₁ - a₂, b₁ - b₂) ≠ (0, 0) := by
      intro h0
      exact hxy (by rw [sub_eq_zero.1 (congrArg Prod.fst h0), sub_eq_zero.1 (congrArg Prod.snd h0)])
    have h1 : (1 : ℝ) ≤ dist (((a₁ : ℝ) • v₁ + (b₁ : ℝ) • v₂)) (((a₂ : ℝ) • v₁ + (b₂ : ℝ) • v₂)) := by
      rw [dist_eq_norm]; convert hsep (a₁ - a₂) (b₁ - b₂) hne using 2; push_cast; module
    exact h1.trans (Metric.dist_le_diam_of_mem S.finite_toSet.isBounded hx hy)
  have hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ D := fun x hx y hy =>
    Metric.dist_le_diam_of_mem S.finite_toSet.isBounded hx hy
  by_cases hle : D_thue ≤ D
  · change D_thue - D ≤ 4500 * n ^ (-(1 / 6 : ℝ))
    have hpos : 0 ≤ 4500 * n ^ (-(1 / 6 : ℝ)) := by positivity
    linarith
  · push Not at hle
    have hD_pos : 0 < D := by linarith
    have hDt_pos : 0 < D_thue := by linarith
    have hpack := card_lattice_subset_le_isodiametric_plus_two_thirds v₁ v₂ hsep hS hD_ge1 hdiam
    -- Multiply `n ≤ (π / (2√3)) D² + 4000 D^{2/3}` by `2√3 / π`:
    have hratio_pos : 0 < 2 * Real.sqrt 3 / Real.pi := by positivity
    have hratio_lt : 2 * Real.sqrt 3 / Real.pi < 4500 / 4000 := by
      have hpi_gt : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
      have hrt3_lt : Real.sqrt 3 < 1.74 := by
        have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith only [hsq, Real.sqrt_nonneg 3]
      rw [div_lt_div_iff₀ Real.pi_pos (by norm_num)]; linarith
    have hsq_diff : D_thue ^ 2 - D ^ 2 ≤ 4500 * D ^ (2 / 3 : ℝ) := by
      have hDt_sq : D_thue ^ 2 = (2 * Real.sqrt 3 / Real.pi) * n :=
        Real.sq_sqrt (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hpack hratio_pos.le
      have hcancel : (2 * Real.sqrt 3 / Real.pi) * ((Real.pi / (2 * Real.sqrt 3)) * D ^ 2) = D ^ 2 := by
        have hrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
        field_simp [Real.pi_ne_zero, hrt3_ne]
      have hcoeff : (2 * Real.sqrt 3 / Real.pi) * 4000 ≤ 4500 := by linarith
      have hD23_nn : 0 ≤ D ^ (2 / 3 : ℝ) := by positivity
      have hterm : (2 * Real.sqrt 3 / Real.pi) * (4000 * D ^ (2 / 3 : ℝ)) ≤ 4500 * D ^ (2 / 3 : ℝ) := by
        nlinarith only [hcoeff, hD23_nn]
      rw [hDt_sq]
      linarith [mul_add (2 * Real.sqrt 3 / Real.pi) ((Real.pi / (2 * Real.sqrt 3)) * D ^ 2)
        (4000 * D ^ (2 / 3 : ℝ))]
    -- Since `D < D_thue`, `D^{2/3} ≤ D_thue^{2/3}` and `D_thue ≤ D_thue + D`!
    have hD23_le : D ^ (2 / 3 : ℝ) ≤ D_thue ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow hD_pos.le hle.le (by norm_num)
    have hdiff_le : D_thue - D ≤ 4500 * D_thue ^ (-(1 / 3 : ℝ)) := by
      have h1 : (D_thue - D) * D_thue ≤ (D_thue - D) * (D_thue + D) := by
        nlinarith only [hle, hD_pos]
      have h2 : (D_thue - D) * (D_thue + D) = D_thue ^ 2 - D ^ 2 := by ring
      have h3 : (D_thue - D) * D_thue ≤ 4500 * D_thue ^ (2 / 3 : ℝ) := by linarith
      have hdiv : D_thue - D ≤ 4500 * D_thue ^ (2 / 3 : ℝ) / D_thue :=
        (le_div_iff₀ hDt_pos).2 h3
      have hpow : D_thue ^ (2 / 3 : ℝ) / D_thue = D_thue ^ (-(1 / 3 : ℝ)) := by
        rw [show D_thue ^ (2 / 3 : ℝ) / D_thue = D_thue ^ (2 / 3 : ℝ) / D_thue ^ (1 : ℝ) by
            rw [Real.rpow_one], ← Real.rpow_sub hDt_pos]; norm_num
      rw [mul_div_assoc, hpow] at hdiv
      exact hdiv
    -- Finally, `2√3 / π ≥ 1 ⇒ D_thue ≥ n^{1/2} ⇒ D_thue^{-1/3} ≤ n^{-1/6}`!
    have hratio_ge1 : (1 : ℝ) ≤ 2 * Real.sqrt 3 / Real.pi := by
      have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
      have hrt3_gt : (1.73 : ℝ) < Real.sqrt 3 := by
        have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
        nlinarith only [hsq, Real.sqrt_nonneg 3]
      rw [one_le_div Real.pi_pos]; linarith
    have hDt_ge_rt : Real.sqrt n ≤ D_thue := by
      dsimp [D_thue]; apply Real.sqrt_le_sqrt; nlinarith only [hratio_ge1, hn_pos]
    have hpow_le : D_thue ^ (-(1 / 3 : ℝ)) ≤ n ^ (-(1 / 6 : ℝ)) := by
      have h1 : D_thue ^ (-(1 / 3 : ℝ)) ≤ (Real.sqrt n) ^ (-(1 / 3 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.2 hn_pos) hDt_ge_rt (by norm_num)
      have h2 : (Real.sqrt n) ^ (-(1 / 3 : ℝ)) = n ^ (-(1 / 6 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; norm_num
      linarith
    change D_thue - D ≤ 4500 * n ^ (-(1 / 6 : ℝ))
    linarith

/-- Specialization of `lattice_configSecondOrderDefect_le` to the triangular lattice `A₂`. -/
theorem a2_configSecondOrderDefect_le {S : Finset Plane}
    (hS : (S : Set Plane) ⊆ a2Lattice) (hcard : 2 ≤ S.card) :
    configSecondOrderDefect S ≤ 4500 * (S.card : ℝ) ^ (-(1 / 6 : ℝ)) := by
  let v₁ : Plane := !₂[1, 0]
  let v₂ : Plane := !₂[1 / 2, Real.sqrt 3 / 2]
  have hlat_eq : a2Lattice = planarLattice v₁ v₂ := by
    ext x; simp only [a2Lattice, planarLattice, Set.mem_range, Prod.exists]
    constructor
    · rintro ⟨a, b, rfl⟩; refine ⟨a, b, ?_⟩
      apply plane_ext
      · simp [a2Vec, v₁, v₂]; ring
      · simp [a2Vec, v₁, v₂]
    · rintro ⟨a, b, rfl⟩; refine ⟨a, b, ?_⟩
      apply plane_ext
      · simp [a2Vec, v₁, v₂]; ring
      · simp [a2Vec, v₁, v₂]
  have hsep : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖ := by
    intro a b hab
    have h1 := one_le_dist_a2Vec (p := (a, b)) (q := (0, 0)) hab
    have h0 : a2Vec (0, 0) = 0 := by apply plane_ext <;> simp [a2Vec]
    rw [h0, dist_zero_right] at h1
    have hvec : a2Vec (a, b) = (a : ℝ) • v₁ + (b : ℝ) • v₂ := by
      apply plane_ext
      · simp [a2Vec, v₁, v₂]; ring
      · simp [a2Vec, v₁, v₂]
    rwa [hvec] at h1
  rw [hlat_eq] at hS
  exact lattice_configSecondOrderDefect_le v₁ v₂ hsep hS hcard

/-- **Uniform One-Sided `limsup c_n(Λ) ≤ 0` Across ALL Nondegenerate (Full-Rank) Unit-Separated
Planar Lattice Bases:**
For every `ε > 0`, there is a single threshold `N₀` (independent of the lattice basis `(v₁, v₂)`)
such that for EVERY `n ≥ N₀`, EVERY nondegenerate (full-rank) unit-separated planar lattice basis
`Λ = planarLattice v₁ v₂`, and EVERY `n`-point subset `S ⊆ Λ`, `configSecondOrderDefect S < ε`. -/
theorem eventually_uniform_lattice_configSecondOrderDefect_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (v₁ v₂ : Plane),
      (∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖) →
      ∀ S : Finset Plane, S.card = n → (S : Set Plane) ⊆ planarLattice v₁ v₂ →
        configSecondOrderDefect S < ε := by
  refine ⟨max 2 (Nat.ceil ((4500 / ε) ^ 6) + 1), ?_⟩
  intro n hn v₁ v₂ hsep S hScard hSsub
  have h2 : 2 ≤ S.card := by omega
  have h1 := lattice_configSecondOrderDefect_le v₁ v₂ hsep hSsub h2
  rw [hScard] at h1
  have hn_gt : (4500 / ε) ^ 6 < (n : ℝ) := by
    have hge : ((Nat.ceil ((4500 / ε) ^ 6) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (le_max_right _ _) hn)
    have hceil : (4500 / ε) ^ 6 ≤ (Nat.ceil ((4500 / ε) ^ 6) : ℝ) := Nat.le_ceil _
    push_cast at hge; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h4500_lt : 4500 * (n : ℝ) ^ (-(1 / 6 : ℝ)) < ε := by
    have hpow := Real.rpow_lt_rpow (by positivity) hn_gt (show (0 : ℝ) < 1 / 6 by norm_num)
    have hl : ((4500 / ε) ^ 6) ^ (1 / 6 : ℝ) = 4500 / ε := by
      rw [← Real.rpow_natCast (4500 / ε) 6, ← Real.rpow_mul (by positivity)]; norm_num
    rw [hl] at hpow
    have hinv : (n : ℝ) ^ (-(1 / 6 : ℝ)) = ((n : ℝ) ^ (1 / 6 : ℝ))⁻¹ := Real.rpow_neg hn_pos.le _
    rw [hinv]
    have hmul : 4500 * ((n : ℝ) ^ (1 / 6 : ℝ))⁻¹ < 4500 * (4500 / ε)⁻¹ := by
      have hlt_inv := inv_strictAnti₀ (by positivity : 0 < 4500 / ε) hpow
      linarith
    have hEq : 4500 * (4500 / ε)⁻¹ = ε := by field_simp [hε.ne']
    linarith
  linarith

/-- **Unconditional Lattice-Minimiser Exclusion from a Positive Second-Order Defect Floor:**
If `secondOrderDefect n ≥ δ > 0` for `n > max 1 ⌈(4500 / δ)⁶⌉`, then NO `n`-point diameter minimiser
is congruent to a subset of ANY unit-separated planar lattice `Λ` (including `A₂`) — with **no**
`h n < ⊤` hypothesis required.

*Scale caveat:* This is an asymptotic bridge theorem. Because `(4500 / δ)⁶ ≈ 1.3 × 10²⁶` at
`δ = 0.2`, finite-`n` numerical witnesses (such as `n ≤ 1057`) **cannot** be combined with this
theorem to exclude lattice minimisers at accessible sizes. -/
theorem not_lattice_minimiser_of_secondOrderDefect_ge {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hn : max 2 (Nat.ceil ((4500 / δ) ^ 6) + 1) ≤ n)
    (hdef : δ ≤ secondOrderDefect n)
    (v₁ v₂ : Plane)
    (hsep : ∀ a b : ℤ, (a, b) ≠ (0, 0) → (1 : ℝ) ≤ ‖(a : ℝ) • v₁ + (b : ℝ) • v₂‖)
    {A : Finset Plane} (hA : IsMinimiser n A) (f : Plane ≃ᵢ Plane) :
    ¬ ((A.image f : Finset Plane) : Set Plane) ⊆ planarLattice v₁ v₂ := by
  intro hsub
  have hAf : IsMinimiser n (A.image f) := isMinimiser_image_isometry hA f
  have hcard : (A.image f).card = n := hAf.1.1
  have h1 := lattice_configSecondOrderDefect_le v₁ v₂ hsep hsub (by omega)
  rw [configSecondOrderDefect_eq_secondOrderDefect hAf, hcard] at h1
  have hn_gt : (4500 / δ) ^ 6 < (n : ℝ) := by
    have hge : ((Nat.ceil ((4500 / δ) ^ 6) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (le_trans (le_max_right _ _) hn)
    have hceil : (4500 / δ) ^ 6 ≤ (Nat.ceil ((4500 / δ) ^ 6) : ℝ) := Nat.le_ceil _
    push_cast at hge; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hpow := Real.rpow_lt_rpow (by positivity) hn_gt (show (0 : ℝ) < 1 / 6 by norm_num)
  have hl : ((4500 / δ) ^ 6) ^ (1 / 6 : ℝ) = 4500 / δ := by
    rw [← Real.rpow_natCast (4500 / δ) 6, ← Real.rpow_mul (by positivity)]; norm_num
  rw [hl] at hpow
  have hinv : (n : ℝ) ^ (-(1 / 6 : ℝ)) = ((n : ℝ) ^ (1 / 6 : ℝ))⁻¹ := Real.rpow_neg hn_pos.le _
  rw [hinv] at h1
  have hlt_inv := inv_strictAnti₀ (by positivity : 0 < 4500 / δ) hpow
  have hEq : 4500 * (4500 / δ)⁻¹ = δ := by field_simp [hδ.ne']
  linarith

end Erdos103
