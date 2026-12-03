module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.BezdekFodor8
public import Erdos103.HullDefectScaling
public import Erdos103.Tensegrity
public import Erdos103.Tensegrity2Local
public import Erdos103.GlobalRigidityAndHullSharp
public import Erdos103.UnitContactAndDegreeBounds
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic

/-!
# Erdős Problem 103 — $\mathfrak{se}(2)$ Infinitesimal Rigidity Sandwich, Public `|ext(A)| ≤ π D(n)`, and `+3`-Sharpened Maxwell Bounds (`InfinitesimalRigidityAndSharpMaxwell`)

Self-contained `sorry`-free formalization (zero edits to any frozen module):

1. **$\mathfrak{se}(2)$ Infinitesimal Rigidity Lower Bound & Sandwich (`2 ≤ A.card`, ZERO collinearity hypothesis;
   classical planar rigidity counts cf. Maxwell 1864, Laman 1970, Asimow–Roth 1978, Roth–Whiteley 1981):**
   - `three_le_finrank_bilateralFlex`: For every finite `A : Finset Plane` with `2 ≤ A.card`,
     the 3-dimensional Lie algebra $\mathfrak{se}(2)$ of rigid translations and infinitesimal
     rotations embeds injectively into `bilateralFlexSubspace A`, yielding
     `3 ≤ Module.finrank ℝ (bilateralFlexSubspace A)`.
   - `finrank_bilateralFlex_sandwich_of_h_lt_top`: For `2 ≤ n` and `h n < ⊤`,
     `3 ≤ Module.finrank ℝ (bilateralFlexSubspace A) ≤ (diamEdges A).card + 2` (hence
     `1 ≤ (diamEdges A).card`).
   - `two_mul_card_le_activeEdges_add_three_of_finrank_bilateralFlex_le_three` &
     `two_mul_card_sub_three_le_activeEdges_of_finrank_bilateralFlex_le_three`: Whenever
     `Module.finrank ℝ (bilateralFlexSubspace A) ≤ 3` (infinitesimal bilateral rigidity),
     `2 * A.card - 3 ≤ (incidentUnitEdges A A).card + (diamEdges A).card`.
2. **Public Unconditional Extreme-Point Bound (`∀ n ≥ 3`, Barbier 1860):**
   - `card_extremePts_le_pi_mul_minDiam`: `((extremePts A).card : ℝ) ≤ Real.pi * minDiam n`.
3. **`+3`-Upgraded Maxwell Unit-Strut Lower Bound & Sharp Two-Sided Sandwich (`∀ n ≥ 3`, `h n < ⊤`):**
   - `two_mul_card_sub_two_mul_extremePts_add_one_le_unitEdges_of_h_lt_top`:
     `2 * n - 2 * (extremePts A).card + 1 ≤ (incidentUnitEdges A A).card` (valid for ALL `3 ≤ n`,
     including the `A = extremePts A` case!).
   - `two_mul_card_sub_two_pi_diam_add_one_le_unitEdges_of_h_lt_top`:
     `2 * (n : ℝ) - 2 * Real.pi * minDiam n + 1 ≤ ((incidentUnitEdges A A).card : ℝ)`
     (strictly upgrading `GlobalRigidityAndHullSharp`'s `2n - 2πD - 2` by `+3`).
   - `card_unitEdges_sharp_sandwich_of_h_lt_top`: Two-sided Maxwell–Harborth sandwich combining
     the `+3`-upgraded lower bound with Cycle 21's Harborth upper bound.
-/

open scoped BigOperators Classical

@[expose] public section

namespace Erdos103

open Erdos103.BezdekFodor8

/-! ### 1. Exact $\mathfrak{se}(2)$ Lower Bound & `2n - 3` Infinitesimal Rigidity Theorem -/

private lemma inner_plane_ir (u v : Plane) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private def perp2IR (u : Plane) : Plane := !₂[-u 1, u 0]

private lemma inner_self_perp2IR (u : Plane) :
    inner ℝ u (perp2IR u) = 0 := by
  rw [inner_plane_ir]
  simp only [perp2IR, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma perp2IR_sub (p q : Plane) :
    perp2IR (p - q) = perp2IR p - perp2IR q := by
  ext i
  fin_cases i
  · simp [perp2IR]; ring
  · simp [perp2IR]

private lemma perp2IR_ne_zero {u : Plane} (hu : u ≠ 0) : perp2IR u ≠ 0 := by
  intro h
  apply hu
  ext i
  fin_cases i
  · have h1 : (perp2IR u) 1 = (0 : Plane) 1 := congrArg (fun v : Plane => v 1) h
    simpa [perp2IR] using h1
  · have h0 : (perp2IR u) 0 = (0 : Plane) 0 := congrArg (fun v : Plane => v 0) h
    have hu1 : -u 1 = 0 := by simpa [perp2IR] using h0
    change u 1 = 0
    linarith

private lemma mem_diamEdges_ir {A : Finset Plane} {p q : Plane} :
    s(p, q) ∈ diamEdges A ↔
      p ∈ A ∧ q ∈ A ∧ p ≠ q ∧ dist p q = Metric.diam (A : Set Plane) := by
  classical
  unfold diamEdges
  rw [Finset.mem_image]
  constructor
  · rintro ⟨⟨a, b⟩, hmem, heq⟩
    rcases Finset.mem_filter.1 hmem with ⟨hprod, hne, hd⟩
    rcases Finset.mem_product.1 hprod with ⟨ha, hb⟩
    rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, hne, hd⟩
    · exact ⟨hb, ha, hne.symm, by rw [dist_comm]; exact hd⟩
  · rintro ⟨hp, hq, hne, hd⟩
    exact ⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hp, hq⟩, hne, hd⟩, rfl⟩

/-- **$\mathfrak{se}(2)$ Infinitesimal Rigid-Motion Lower Bound (`∀ A`, `2 ≤ A.card`):**
Every finite planar set `A` with at least 2 points has `3 ≤ finrank ℝ (bilateralFlexSubspace A)`
(with ZERO non-collinearity hypothesis; sharp at `n = 2`). -/
theorem three_le_finrank_bilateralFlex {A : Finset Plane} (hA2 : 2 ≤ A.card) :
    3 ≤ Module.finrank ℝ (bilateralFlexSubspace A) := by
  have h1lt : 1 < A.card := by omega
  obtain ⟨p₀, hp₀, p₁, hp₁, hne⟩ := Finset.one_lt_card.1 h1lt
  let emb : (Plane × ℝ) →ₗ[ℝ] bilateralFlexSubspace A :=
    { toFun := fun ⟨u₀, α⟩ =>
        ⟨fun x : A => u₀ + α • perp2IR (x.1 - p₀), by
          refine ⟨fun p q _ _ => ?_, fun p q _ _ => ?_⟩
          · have hdiff : (u₀ + α • perp2IR (p.1 - p₀)) - (u₀ + α • perp2IR (q.1 - p₀)) =
                α • perp2IR (p.1 - q.1) := by
              have hsub : (p.1 - p₀) - (q.1 - p₀) = p.1 - q.1 := by abel
              rw [add_sub_add_left_eq_sub, ← smul_sub, ← perp2IR_sub, hsub]
            rw [hdiff, real_inner_smul_right, inner_self_perp2IR, mul_zero]
          · have hdiff : (u₀ + α • perp2IR (p.1 - p₀)) - (u₀ + α • perp2IR (q.1 - p₀)) =
                α • perp2IR (p.1 - q.1) := by
              have hsub : (p.1 - p₀) - (q.1 - p₀) = p.1 - q.1 := by abel
              rw [add_sub_add_left_eq_sub, ← smul_sub, ← perp2IR_sub, hsub]
            rw [hdiff, real_inner_smul_right, inner_self_perp2IR, mul_zero]⟩
      map_add' := fun ⟨u₀, α⟩ ⟨v₀, β⟩ => by
        apply Subtype.ext; ext x i
        simp only [Submodule.coe_add, Pi.add_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun r ⟨u₀, α⟩ => by
        apply Subtype.ext; ext x i
        simp only [SetLike.val_smul, Pi.smul_apply, Prod.smul_mk, RingHom.id_apply,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring }
  have hemb_inj : Function.Injective emb := by
    intro ⟨u₀, α⟩ ⟨v₀, β⟩ h
    have h0 : u₀ + α • perp2IR (p₀ - p₀) = v₀ + β • perp2IR (p₀ - p₀) :=
      congrFun (congrArg Subtype.val h) ⟨p₀, hp₀⟩
    have hp0_zero : perp2IR (p₀ - p₀) = 0 := by
      rw [sub_self]; ext i; fin_cases i <;> simp [perp2IR]
    have hu : u₀ = v₀ := by
      rw [hp0_zero, smul_zero, add_zero, smul_zero, add_zero] at h0
      exact h0
    have h1 : u₀ + α • perp2IR (p₁ - p₀) = v₀ + β • perp2IR (p₁ - p₀) :=
      congrFun (congrArg Subtype.val h) ⟨p₁, hp₁⟩
    rw [hu] at h1
    have hsmul : (α - β) • perp2IR (p₁ - p₀) = 0 := by
      have h1' : α • perp2IR (p₁ - p₀) = β • perp2IR (p₁ - p₀) := add_left_cancel h1
      rw [sub_smul, h1', sub_self]
    have hperp_ne : perp2IR (p₁ - p₀) ≠ 0 := perp2IR_ne_zero (sub_ne_zero.2 hne.symm)
    have hα : α = β := sub_eq_zero.1 ((smul_eq_zero.1 hsmul).resolve_right hperp_ne)
    exact Prod.ext hu hα
  have hdim_le : Module.finrank ℝ (Plane × ℝ) ≤ Module.finrank ℝ (bilateralFlexSubspace A) :=
    LinearMap.finrank_le_finrank_of_injective hemb_inj
  have hdim_dom : Module.finrank ℝ (Plane × ℝ) = 3 := by
    rw [Module.finrank_prod, Module.finrank_self]
    have hP : Module.finrank ℝ Plane = 2 := by simp [Plane]
    omega
  omega

/-- **Two-Sided Bilateral Flex Nullity Sandwich (`∀ n ≥ 2`, `h n < ⊤`):**
Combines `three_le_finrank_bilateralFlex` with `finrank_bilateralFlex_le_card_diamEdges_add_two_of_h_lt_top`. -/
theorem finrank_bilateralFlex_sandwich_of_h_lt_top {n : ℕ} (hn : 2 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    3 ≤ Module.finrank ℝ (bilateralFlexSubspace A) ∧
      Module.finrank ℝ (bilateralFlexSubspace A) ≤ (diamEdges A).card + 2 :=
  ⟨three_le_finrank_bilateralFlex (by rw [hA.1.1]; exact hn),
    finrank_bilateralFlex_le_card_diamEdges_add_two_of_h_lt_top (by omega) hh hA⟩

/-- Immediate corollary: every finite-multiplicity minimiser (`n ≥ 2`) has at least one diametral cable. -/
theorem one_le_card_diamEdges_of_h_lt_top {n : ℕ} (hn : 2 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    1 ≤ (diamEdges A).card := by
  have ⟨hlo, hhi⟩ := finrank_bilateralFlex_sandwich_of_h_lt_top hn hh hA
  omega

/-- **Maxwell `2n - 3` Infinitesimal Rigidity Edge-Count Theorem (`∀ A`, additive form):**
Whenever a finite planar point set `A` is bilaterally infinitesimally rigid
(`Module.finrank ℝ (bilateralFlexSubspace A) ≤ 3`), its active unit struts and diametral cables
satisfy `2 * A.card ≤ (incidentUnitEdges A A).card + (diamEdges A).card + 3`. -/
theorem two_mul_card_le_activeEdges_add_three_of_finrank_bilateralFlex_le_three
    {A : Finset Plane} (hrig : Module.finrank ℝ (bilateralFlexSubspace A) ≤ 3) :
    2 * A.card ≤ (incidentUnitEdges A A).card + (diamEdges A).card + 3 := by
  classical
  set Es : Finset (Sym2 Plane) := incidentUnitEdges A A
  set Ec : Finset (Sym2 Plane) := diamEdges A
  have hrepS : ∀ e : Es, ∃ pq : A × A,
      pq.1 ≠ pq.2 ∧ dist pq.1.1 pq.2.1 = 1 ∧ s(pq.1.1, pq.2.1) = e.1 := by
    intro e
    obtain ⟨pq, hmem, heq⟩ := Finset.mem_image.1 e.2
    rcases Finset.mem_filter.1 hmem with ⟨hprod, hne, hd1, _⟩
    rcases Finset.mem_product.1 hprod with ⟨hp, hq⟩
    exact ⟨(⟨pq.1, hp⟩, ⟨pq.2, hq⟩), fun h => hne (congrArg Subtype.val h), hd1, heq⟩
  choose repS hrepS_ne hrepS_d hrepS_eq using hrepS
  have hrepC : ∀ e : Ec, ∃ pq : A × A,
      pq.1 ≠ pq.2 ∧ dist pq.1.1 pq.2.1 = Metric.diam (A : Set Plane) ∧ s(pq.1.1, pq.2.1) = e.1 := by
    intro e
    obtain ⟨pq, hmem, heq⟩ := Finset.mem_image.1 e.2
    rcases Finset.mem_filter.1 hmem with ⟨hprod, hne, hd⟩
    rcases Finset.mem_product.1 hprod with ⟨hp, hq⟩
    exact ⟨(⟨pq.1, hp⟩, ⟨pq.2, hq⟩), fun h => hne (congrArg Subtype.val h), hd, heq⟩
  choose repC hrepC_ne hrepC_d hrepC_eq using hrepC
  let R : (A → Plane) →ₗ[ℝ] ((Es → ℝ) × (Ec → ℝ)) :=
    { toFun := fun v =>
        (fun e => inner ℝ ((repS e).1.1 - (repS e).2.1) (v (repS e).1 - v (repS e).2),
         fun e => inner ℝ ((repC e).1.1 - (repC e).2.1) (v (repC e).1 - v (repC e).2))
      map_add' := fun u w => by
        ext e <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        · have hsub : u (repS e).1 + w (repS e).1 - (u (repS e).2 + w (repS e).2) =
              (u (repS e).1 - u (repS e).2) + (w (repS e).1 - w (repS e).2) := by abel
          rw [hsub, inner_add_right]
        · have hsub : u (repC e).1 + w (repC e).1 - (u (repC e).2 + w (repC e).2) =
              (u (repC e).1 - u (repC e).2) + (w (repC e).1 - w (repC e).2) := by abel
          rw [hsub, inner_add_right]
      map_smul' := fun r u => by
        ext e <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        · rw [← smul_sub, real_inner_smul_right]
        · rw [← smul_sub, real_inner_smul_right] }
  have hker_le : LinearMap.ker R ≤ bilateralFlexSubspace A := by
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have hvS : ∀ e : Es, inner ℝ ((repS e).1.1 - (repS e).2.1) (v (repS e).1 - v (repS e).2) = 0 :=
      fun e => congrFun (congrArg Prod.fst hv) e
    have hvC : ∀ e : Ec, inner ℝ ((repC e).1.1 - (repC e).2.1) (v (repC e).1 - v (repC e).2) = 0 :=
      fun e => congrFun (congrArg Prod.snd hv) e
    refine ⟨fun p q hpq hd1 => ?_, fun p q hpq hd => ?_⟩
    · have hpq' : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
      have he : s(p.1, q.1) ∈ Es := mem_incidentUnitEdges_iff.2 ⟨p.2, q.2, hpq', hd1, Or.inl p.2⟩
      let e : Es := ⟨s(p.1, q.1), he⟩
      have h0 := hvS e
      rcases Sym2.eq_iff.1 (hrepS_eq e) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 : (repS e).1 = p := Subtype.ext h1
        have e2 : (repS e).2 = q := Subtype.ext h2
        rwa [e1, e2] at h0
      · have e1 : (repS e).1 = q := Subtype.ext h1
        have e2 : (repS e).2 = p := Subtype.ext h2
        rw [e1, e2] at h0
        have hsym : inner ℝ (p.1 - q.1) (v p - v q) = inner ℝ (q.1 - p.1) (v q - v p) := by
          rw [← neg_sub q.1 p.1, ← neg_sub (v q) (v p), inner_neg_left, inner_neg_right, neg_neg]
        rw [hsym, h0]
    · have hpq' : p.1 ≠ q.1 := fun h => hpq (Subtype.ext h)
      have he : s(p.1, q.1) ∈ Ec := mem_diamEdges_ir.2 ⟨p.2, q.2, hpq', hd⟩
      let e : Ec := ⟨s(p.1, q.1), he⟩
      have h0 := hvC e
      rcases Sym2.eq_iff.1 (hrepC_eq e) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have e1 : (repC e).1 = p := Subtype.ext h1
        have e2 : (repC e).2 = q := Subtype.ext h2
        rwa [e1, e2] at h0
      · have e1 : (repC e).1 = q := Subtype.ext h1
        have e2 : (repC e).2 = p := Subtype.ext h2
        rw [e1, e2] at h0
        have hsym : inner ℝ (p.1 - q.1) (v p - v q) = inner ℝ (q.1 - p.1) (v q - v p) := by
          rw [← neg_sub q.1 p.1, ← neg_sub (v q) (v p), inner_neg_left, inner_neg_right, neg_neg]
        rw [hsym, h0]
  have hker_dim : Module.finrank ℝ (LinearMap.ker R) ≤ 3 :=
    (Submodule.finrank_mono hker_le).trans hrig
  have hrng_dim : Module.finrank ℝ (LinearMap.range R) ≤ Es.card + Ec.card := by
    have h1 := Submodule.finrank_le (LinearMap.range R)
    have h2 : Module.finrank ℝ ((Es → ℝ) × (Ec → ℝ)) = Es.card + Ec.card := by
      rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi, Fintype.card_coe, Fintype.card_coe]
    omega
  have hdom_dim : Module.finrank ℝ (A → Plane) = 2 * A.card := by
    rw [Module.finrank_pi_fintype, Fintype.sum_congr _ _ (fun _ => show Module.finrank ℝ Plane = 2 by
      simp [Plane])]
    simp [mul_comm]
  have hrn := LinearMap.finrank_range_add_finrank_ker R
  omega

/-- Natural-subtraction form of the Maxwell `2n - 3` infinitesimal rigidity edge bound. -/
theorem two_mul_card_sub_three_le_activeEdges_of_finrank_bilateralFlex_le_three
    {A : Finset Plane} (hrig : Module.finrank ℝ (bilateralFlexSubspace A) ≤ 3) :
    2 * A.card - 3 ≤ (incidentUnitEdges A A).card + (diamEdges A).card := by
  have h := two_mul_card_le_activeEdges_add_three_of_finrank_bilateralFlex_le_three hrig
  omega

/-! ### 2. Public Unconditional `|ext(A)| ≤ π D(n)` & `+3`-Sharpened Maxwell Bounds -/

/-- **Unconditional Extreme-Point Upper Bound (`∀ n ≥ 3`):**
For every `n`-minimiser `A` (`n ≥ 3`), `((extremePts A).card : ℝ) ≤ Real.pi * minDiam n`.
(Publicly exports the `|ext| ≤ Perim ≤ π D` step previously internal to
`GlobalRigidityAndHullSharp.card_diamEdges_le_pi_mul_minDiam`.) -/
theorem card_extremePts_le_pi_mul_minDiam {n : ℕ} (hn : 3 ≤ n)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    ((extremePts A).card : ℝ) ≤ Real.pi * minDiam n := by
  have hncol : ¬ Collinear ℝ (A : Set Plane) := not_collinear_of_isMinimiser_three hn hA
  have hm3 : 3 ≤ (extremePts A).card := three_le_card_extremePts_of_not_collinear hncol
  obtain ⟨P⟩ := exists_cyclicPoly hm3 rfl (fun v hv => notMem_convexHull_erase_of_mem_extremePts hv)
  have hm0 : 0 < (extremePts A).card := by omega
  have hsep := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
  have hcard_le_perim : ((extremePts A).card : ℝ) ≤
      ∑ i : Fin (extremePts A).card, dist (P.v i) (P.v (cyclicNext hm0 i)) := by
    have h1 : ∀ i : Fin (extremePts A).card,
        (1 : ℝ) ≤ dist (P.v i) (P.v (cyclicNext hm0 i)) := fun i =>
      hsep (extremePts_subset A (P.v_mem i)) (extremePts_subset A (P.v_mem _))
        (fun h => (cyclicNext_ne_self (by omega) i).symm (P.v_inj h))
    calc ((extremePts A).card : ℝ)
        = ∑ _i : Fin (extremePts A).card, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin (extremePts A).card, dist (P.v i) (P.v (cyclicNext hm0 i)) :=
          Finset.sum_le_sum fun i _ => h1 i
  have hperim_le : (∑ i : Fin (extremePts A).card, dist (P.v i) (P.v (cyclicNext hm0 i))) ≤
      Real.pi * minDiam n := by
    rw [← hA.diam_eq]
    exact polyPerim_le_pi_mul_diam P Metric.diam_nonneg fun x hx y hy =>
      Metric.dist_le_diam_of_mem A.finite_toSet.isBounded (extremePts_subset A hx) (extremePts_subset A hy)
  exact hcard_le_perim.trans hperim_le

/-- **Extreme-Point-Sensitive `+3`-Upgraded Maxwell Unit-Strut Bound (`∀ n ≥ 3`, `h n < ⊤`):**
For every `n`-minimiser `A` (`n ≥ 3`) with `h n < ⊤`,
`2 * n - 2 * (extremePts A).card + 1 ≤ (incidentUnitEdges A A).card`
(valid uniformly under `h n < ⊤` for both `A = extremePts A` and `A ≠ extremePts A`, with zero `ℕ`
truncation since `extremePts A ⊆ A`). -/
theorem two_mul_card_sub_two_mul_extremePts_add_one_le_unitEdges_of_h_lt_top {n : ℕ}
    (hn : 3 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    2 * n - 2 * (extremePts A).card + 1 ≤ (incidentUnitEdges A A).card := by
  classical
  set I : Finset Plane := A \ extremePts A
  have hsub : extremePts A ⊆ A := extremePts_subset A
  have hI_card : I.card = n - (extremePts A).card := by
    rw [Finset.card_sdiff_of_subset hsub, hA.1.1]
  have hext_le : (extremePts A).card ≤ n := by
    rw [← hA.1.1]; exact Finset.card_le_card hsub
  by_cases hI : I.Nonempty
  · -- Interior nonempty: forces `4 ≤ n` because `3 ≤ |ext(A)|`
    have hncol : ¬ Collinear ℝ (A : Set Plane) := not_collinear_of_isMinimiser_three hn hA
    have hm3 : 3 ≤ (extremePts A).card := three_le_card_extremePts_of_not_collinear hncol
    have hI_pos : 1 ≤ I.card := Finset.one_le_card.2 hI
    have hn4 : 4 ≤ n := by omega
    have hpin := pinned_interior_maxwell_bound hn4 hh hA hI (Finset.Subset.refl I)
    have hmono : incidentUnitEdges A I ⊆ incidentUnitEdges A A := by
      intro e he
      induction e using Sym2.ind with
      | _ p q =>
        rcases mem_incidentUnitEdges_iff.1 he with ⟨hp, hq, hpq, hd1, _⟩
        exact mem_incidentUnitEdges_iff.2 ⟨hp, hq, hpq, hd1, Or.inl hp⟩
    have hcard_mono : (incidentUnitEdges A I).card ≤ (incidentUnitEdges A A).card :=
      Finset.card_le_card hmono
    omega
  · -- `A = extremePts A`: LHS = 1, and local jamming yields at least one unit strut!
    rw [Finset.not_nonempty_iff_eq_empty] at hI
    have hI0 : I.card = 0 := by rw [hI, Finset.card_empty]
    have hA_ne : A.Nonempty := Finset.card_pos.1 (by rw [hA.1.1]; omega)
    obtain ⟨p₀, hp₀⟩ := hA_ne
    obtain ⟨hN1_ne, _, _, _, _, _⟩ :=
      exists_pos_local_stress_every_vertex_of_h_lt_top hn hh hA hp₀
    obtain ⟨q₀, hq₀⟩ := hN1_ne
    have hq₀' : q₀ ∈ A ∧ q₀ ≠ p₀ ∧ dist p₀ q₀ = 1 := by
      simpa [unitNeighbors, Finset.mem_filter] using hq₀
    have he_mem : s(p₀, q₀) ∈ incidentUnitEdges A A :=
      mem_incidentUnitEdges_iff.2 ⟨hp₀, hq₀'.1, hq₀'.2.1.symm, hq₀'.2.2, Or.inl hp₀⟩
    have h1 : 1 ≤ (incidentUnitEdges A A).card := Finset.one_le_card.2 ⟨s(p₀, q₀), he_mem⟩
    omega

/-- **`+3`-Upgraded Global Maxwell Unit-Strut Lower Bound (`∀ n ≥ 3`, `h n < ⊤`):**
Strictly upgrades `GlobalRigidityAndHullSharp.two_mul_card_sub_two_pi_diam_le_unitEdges_of_h_lt_top`
by `+3`: `2 * n - 2 * π * minDiam n + 1 ≤ (incidentUnitEdges A A).card`. -/
theorem two_mul_card_sub_two_pi_diam_add_one_le_unitEdges_of_h_lt_top {n : ℕ}
    (hn : 3 ≤ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    2 * (n : ℝ) - 2 * Real.pi * minDiam n + 1 ≤ ((incidentUnitEdges A A).card : ℝ) := by
  have hext_le : (extremePts A).card ≤ n := by
    rw [← hA.1.1]; exact Finset.card_le_card (extremePts_subset A)
  have hnat := two_mul_card_sub_two_mul_extremePts_add_one_le_unitEdges_of_h_lt_top hn hh hA
  have hreal : 2 * (n : ℝ) - 2 * ((extremePts A).card : ℝ) + 1 ≤ ((incidentUnitEdges A A).card : ℝ) := by
    have hnat' : 2 * n + 1 ≤ (incidentUnitEdges A A).card + 2 * (extremePts A).card := by omega
    have hcast : (2 * n + 1 : ℝ) ≤ ((incidentUnitEdges A A).card : ℝ) + 2 * ((extremePts A).card : ℝ) := by
      exact_mod_cast hnat'
    linarith
  have hpi := card_extremePts_le_pi_mul_minDiam hn hA
  linarith

/-- **Upgraded Two-Sided Maxwell–Harborth Unit-Edge Sandwich (`∀ n ≥ 3`, `h n < ⊤`):**
Combines the `+3`-upgraded Maxwell lower bound with Cycle 21's Harborth upper bound. -/
theorem card_unitEdges_sharp_sandwich_of_h_lt_top {n : ℕ} (hn : 3 ≤ n) (hh : h n < ⊤)
    {A : Finset Plane} (hA : IsMinimiser n A) :
    2 * (n : ℝ) - 2 * Real.pi * minDiam n + 1 ≤ ((incidentUnitEdges A A).card : ℝ) ∧
      ((incidentUnitEdges A A).card : ℝ) <
        3 * (n : ℝ) - (Real.pi / (2 * Real.sqrt 3)) * (1 + 2 * secondOrderDefect n) * minDiam n + 1 :=
  ⟨two_mul_card_sub_two_pi_diam_add_one_le_unitEdges_of_h_lt_top hn hh hA,
    card_unitEdges_lt_three_mul_sub_diam_of_isMinimiser hn hA⟩

end Erdos103
