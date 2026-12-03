/-
Copyright (c) 2026 Mingyu Jeong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Erdos103.Defs
public import Erdos103.Minimiser
public import Erdos103.Plateau
public import Erdos103.PlateauCollapse
public import Erdos103.HullDefectScaling
public import Erdos103.Tensegrity2
public import Erdos103.WeylEquidistributionAndCavities
public import Erdos103.K3DomainsAndCrystallinity
public import Erdos103.ChiralWidthAndSymmetryObstruction
public import Erdos103.HullStabilizerAndCrystalQuotient
public import Erdos103.RelativeCrystalQuotientAndPocketLocalization
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-!
# Rotational Packing Obstructions, Dominant-Grain Crystallographic Restriction, & Universal Stabilizer Caps (`RotationalCrystallographicObstructions`)

Self-contained `sorry`-free formalization (Cycle 27 Track 27-1B; zero edits to frozen modules,
zero `native_decide`). Two distinct symmetry mechanisms are cleanly separated below:
- **Unit-saturation rotational packing obstructions (`h n < ⊤`, items 3–6):** pure packing geometry
  under `IsUnitSaturated A` (allowing `m ∈ {5, 7, 8, 9, 10, 11}`, not a lattice crystallographic
  restriction), proving `hullIsoCard A ≤ 22`.
- **Classical `A₂` crystallographic restriction (`zero h n < ⊤`, item 7):** uses the triangular
  lattice's order-`12` point group `D_6` (Barlow 1883; Fedorov 1891; Coxeter 1989) whenever a
  single `A₂` grain carries strictly more than half of `unitTriangles A`.

1. `rotVec` & `IsCmSymmetric`: planar rotation by angle `θ` (definitionally equal to
   `Erdos103.rot2`) and `C_m`-rotational symmetry around `c₀`.
2. `mod_eq_zero_or_one_and_mem_iff_of_isCmSymmetric`: exact free `ℤ / mℤ` orbit quantization
   (`∀ m ≥ 2`, zero `h n < ⊤` hypothesis): `(c₀ ∈ A ↔ A.card % m = 1) ∧ (A.card % m = 0 ∨ A.card % m = 1)`.
3. `not_isCmSymmetric_of_six_le_of_not_mod_one_of_h_lt_top`: universal hollow-center elimination
   via unit saturation (`∀ m ≥ 6`, `n % m ≠ 1`, `h n < ⊤`, `3 ≤ n`).
4. `not_isC6Symmetric_of_dvd_six_of_h_lt_top`: eliminates `C_6`/`D_6` for `6 ∣ n` (`h n < ⊤`),
   upgrading `ChiralWidthAndSymmetryObstruction` from `4/6` to **`5/6` of all positive integers**.
5. `not_isCmSymmetric_of_twelve_le_of_h_lt_top`: **sharp** filled- and hollow-center elimination
   for every `m ≥ 12` under `h n < ⊤` (`3 ≤ n`; sharp at `m = 11` at the unit-saturation level).
6. `hullIsoCard_minimiser_le_twenty_two_of_h_lt_top`: universal constant ambient stabilizer cap
   `hullIsoCard A ≤ 22` on every `n`-minimiser (`3 ≤ n`, `h n < ⊤`) — bounding the full point-set
   stabilizer `hullIsoCard A` (NOT `hullIsoCard (extremePts A)`).
7. `hullIsoCard_le_twelve_of_gt_half_unitTriangles`: unconditional (`zero h n < ⊤`) crystallographic
   bound `hullIsoCard A ≤ 12` (via `|D_6| = 12`) whenever a single `A₂`-embeddable grain `K₀ ⊆ A`
   satisfies `(unitTriangles A).card < 2 * (unitTriangles K₀).card`.
-/

open scoped BigOperators Real ENNReal Classical

@[expose] public section

namespace Erdos103

/-! ### 1. Public Definitions & Rotation Algebra (`rotVec = rot2`) -/

/-- Counter-clockwise planar rotation by angle `θ` (definitionally equal to `Erdos103.rot2`). -/
noncomputable def rotVec (θ : ℝ) (u : Plane) : Plane :=
  !₂[Real.cos θ * u 0 - Real.sin θ * u 1, Real.sin θ * u 0 + Real.cos θ * u 1]

/-- `C_m`-rotational symmetry of a finite point set `A` around center `c₀`. -/
def IsCmSymmetric (m : ℕ) (c₀ : Plane) (A : Finset Plane) : Prop :=
  ∀ x ∈ A, c₀ + rotVec (2 * Real.pi / (m : ℝ)) (x - c₀) ∈ A

private def det2 (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

private lemma rotVec_eq_rot2 (θ : ℝ) (u : Plane) : rotVec θ u = rot2 θ u := rfl

private lemma plane_ext_rc {u v : Plane} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

private lemma inner_plane_rc (u v : Plane) : inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_plane_rc (u : Plane) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  have h := real_inner_self_eq_norm_sq u
  rw [inner_plane_rc] at h
  linarith

private lemma rotVec_zero (u : Plane) : rotVec 0 u = u := rot2_zero u

private lemma rotVec_add (θ₁ θ₂ : ℝ) (u : Plane) :
    rotVec (θ₁ + θ₂) u = rotVec θ₁ (rotVec θ₂ u) := rot2_add θ₁ θ₂ u

private lemma rotVec_norm (θ : ℝ) (u : Plane) : ‖rotVec θ u‖ = ‖u‖ := rot2_norm θ u

private lemma rotVec_sub (θ : ℝ) (u v : Plane) :
    rotVec θ (u - v) = rotVec θ u - rotVec θ v := rot2_sub θ u v

private lemma rotVec_smul (θ r : ℝ) (u : Plane) :
    rotVec θ (r • u) = r • rotVec θ u := by
  apply plane_ext_rc <;>
    simp only [rotVec, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring

private lemma rotVec_two_pi (u : Plane) : rotVec (2 * Real.pi) u = u := by
  apply plane_ext_rc <;>
    simp [rotVec, Real.cos_two_pi, Real.sin_two_pi]

private lemma rotVec_add_two_pi (θ : ℝ) (u : Plane) : rotVec (θ + 2 * Real.pi) u = rotVec θ u := by
  rw [rotVec_add, rotVec_two_pi]

private lemma dist_rotVec_self (θ : ℝ) (u : Plane) :
    dist (rotVec θ u) u = 2 * ‖u‖ * |Real.sin (θ / 2)| := by
  have hsq : dist (rotVec θ u) u ^ 2 = (2 * ‖u‖ * |Real.sin (θ / 2)|) ^ 2 := by
    rw [dist_eq_norm, norm_sq_plane_rc]
    simp only [PiLp.sub_apply, rotVec, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hcs := Real.sin_sq_add_cos_sq θ
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h := Real.cos_two_mul' (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hnu : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := norm_sq_plane_rc u
    rw [mul_pow, mul_pow, sq_abs, hnu]
    linear_combination (u 0 ^ 2 + u 1 ^ 2) * hcs - 2 * (u 0 ^ 2 + u 1 ^ 2) * hcos
  have h1 : 0 ≤ dist (rotVec θ u) u := dist_nonneg
  have h2 : 0 ≤ 2 * ‖u‖ * |Real.sin (θ / 2)| := by positivity
  nlinarith only [hsq, h1, h2]

private lemma inner_rotVec_self (θ : ℝ) (u : Plane) :
    inner ℝ (rotVec θ u) u = Real.cos θ * ‖u‖ ^ 2 := by
  rw [inner_plane_rc, norm_sq_plane_rc]
  simp only [rotVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Ambient planar isometry rotating by `θ` around `c₀`. -/
private noncomputable def rotIso (c₀ : Plane) (θ : ℝ) : Plane ≃ᵢ Plane where
  toFun := fun x => c₀ + rotVec θ (x - c₀)
  invFun := fun x => c₀ + rotVec (-θ) (x - c₀)
  left_inv := fun x => by
    simp only [add_sub_cancel_left, ← rotVec_add, neg_add_cancel, rotVec_zero, add_sub_cancel]
  right_inv := fun x => by
    simp only [add_sub_cancel_left, ← rotVec_add, add_neg_cancel, rotVec_zero, add_sub_cancel]
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    rw [dist_eq_norm, dist_eq_norm,
      show (c₀ + rotVec θ (x - c₀)) - (c₀ + rotVec θ (y - c₀)) = rotVec θ (x - c₀) - rotVec θ (y - c₀) by abel,
      ← rotVec_sub, show (x - c₀) - (y - c₀) = x - y by abel, rotVec_norm]

private lemma rotIso_apply (c₀ : Plane) (θ : ℝ) (x : Plane) :
    rotIso c₀ θ x = c₀ + rotVec θ (x - c₀) := rfl

private lemma rotIso_iter (c₀ : Plane) (θ : ℝ) (k : ℕ) (x : Plane) :
    (rotIso c₀ θ)^[k] x = rotIso c₀ ((k : ℝ) * θ) x := by
  induction k generalizing x with
  | zero =>
    simp [rotIso, rotVec_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih]
    change c₀ + rotVec ((k : ℝ) * θ) ((c₀ + rotVec θ (x - c₀)) - c₀) =
      c₀ + rotVec (((k + 1 : ℕ) : ℝ) * θ) (x - c₀)
    rw [add_sub_cancel_left, ← rotVec_add]
    congr 2; push_cast; ring

private lemma rotIso_mem_of_isCmSymmetric {m : ℕ} {c₀ : Plane} {A : Finset Plane}
    (hsym : IsCmSymmetric m c₀ A) (k : ℕ) {x : Plane} (hx : x ∈ A) :
    rotIso c₀ ((k : ℝ) * (2 * Real.pi / (m : ℝ))) x ∈ A := by
  rw [← rotIso_iter]
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact hsym _ ih

private lemma rotIso_image_eq_of_isCmSymmetric {m : ℕ} {c₀ : Plane} {A : Finset Plane}
    (hsym : IsCmSymmetric m c₀ A) :
    (rotIso c₀ (2 * Real.pi / (m : ℝ))) '' (A : Set Plane) = (A : Set Plane) := by
  have hsub : A.image (rotIso c₀ (2 * Real.pi / (m : ℝ))) ⊆ A := by
    intro y hy
    rcases Finset.mem_image.1 hy with ⟨x, hx, rfl⟩
    exact hsym x hx
  have hcard : (A.image (rotIso c₀ (2 * Real.pi / (m : ℝ)))).card = A.card :=
    Finset.card_image_of_injective A (rotIso c₀ (2 * Real.pi / (m : ℝ))).injective
  have heq : A.image (rotIso c₀ (2 * Real.pi / (m : ℝ))) = A :=
    Finset.eq_of_subset_of_card_le hsub hcard.ge
  simpa [Finset.coe_image] using congrArg (fun S : Finset Plane => (S : Set Plane)) heq

private lemma dist_rotIso_self (c₀ : Plane) (θ : ℝ) (x : Plane) :
    dist (rotIso c₀ θ x) x = 2 * ‖x - c₀‖ * |Real.sin (θ / 2)| := by
  change dist (c₀ + rotVec θ (x - c₀)) x = _
  rw [dist_eq_norm, show c₀ + rotVec θ (x - c₀) - x = rotVec θ (x - c₀) - (x - c₀) by abel,
    ← dist_eq_norm, dist_rotVec_self]

/-! ### 2. Exact Free `ℤ / mℤ` Orbit Quantization (`∀ m ≥ 2`, Zero `h n < ⊤`) -/

/-- **Modulo-`m` Orbit Quantization (`∀ m ≥ 2`, Unconditional on `h n < ⊤`):**
Every finite `C_m`-symmetric point set `A` satisfies `(c₀ ∈ A ↔ A.card % m = 1)` and
`A.card % m = 0 ∨ A.card % m = 1`. -/
theorem mod_eq_zero_or_one_and_mem_iff_of_isCmSymmetric {m : ℕ} (hm : 2 ≤ m)
    {c₀ : Plane} {A : Finset Plane} (hsym : IsCmSymmetric m c₀ A) :
    (c₀ ∈ A ↔ A.card % m = 1) ∧ (A.card % m = 0 ∨ A.card % m = 1) := by
  classical
  set θ : ℝ := 2 * Real.pi / (m : ℝ)
  set B : Finset Plane := A.erase c₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hrot_ne : ∀ {x : Plane}, x ≠ c₀ → ∀ {k : ℕ}, 0 < k → k < m →
      rotIso c₀ ((k : ℝ) * θ) x ≠ x := by
    intro x hxc k hk0 hkm heq
    have hd := dist_rotIso_self c₀ ((k : ℝ) * θ) x
    rw [heq, dist_self] at hd
    have hnorm_pos : 0 < ‖x - c₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hxc)
    have hang_eq : ((k : ℝ) * θ) / 2 = (k : ℝ) * Real.pi / (m : ℝ) := by
      dsimp only [θ]; field_simp [hm_pos.ne']
    have hang_pos : 0 < ((k : ℝ) * θ) / 2 := by
      rw [hang_eq]
      have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk0
      positivity
    have hang_lt : ((k : ℝ) * θ) / 2 < Real.pi := by
      rw [hang_eq, div_lt_iff₀ hm_pos]
      have hkR : (k : ℝ) < (m : ℝ) := by exact_mod_cast hkm
      nlinarith [Real.pi_pos]
    have hsin_pos : 0 < Real.sin (((k : ℝ) * θ) / 2) := Real.sin_pos_of_pos_of_lt_pi hang_pos hang_lt
    have hprod_pos : 0 < 2 * ‖x - c₀‖ * |Real.sin (((k : ℝ) * θ) / 2)| := by
      rw [abs_of_pos hsin_pos]; positivity
    linarith
  have hrot_m : ∀ x : Plane, rotIso c₀ ((m : ℝ) * θ) x = x := fun x => by
    have hmθ : (m : ℝ) * θ = 2 * Real.pi := by dsimp only [θ]; field_simp [hm_pos.ne']
    change c₀ + rotVec ((m : ℝ) * θ) (x - c₀) = x
    rw [hmθ, rotVec_two_pi, add_sub_cancel]
  have hrot_add_eq : ∀ (a b : ℕ) (x : Plane),
      rotIso c₀ ((a : ℝ) * θ) (rotIso c₀ ((b : ℝ) * θ) x) = rotIso c₀ (((a + b : ℕ) : ℝ) * θ) x := by
    intro a b x
    change c₀ + rotVec ((a : ℝ) * θ) ((c₀ + rotVec ((b : ℝ) * θ) (x - c₀)) - c₀) =
      c₀ + rotVec (((a + b : ℕ) : ℝ) * θ) (x - c₀)
    rw [add_sub_cancel_left, ← rotVec_add]
    congr 2; push_cast; ring
  have hrot_mod : ∀ (k : ℕ) (x : Plane), rotIso c₀ ((k : ℝ) * θ) x = rotIso c₀ (((k % m : ℕ) : ℝ) * θ) x := by
    intro k x
    have hdiv : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
    conv_lhs => rw [hdiv]
    rw [← hrot_add_eq (m * (k / m)) (k % m) x]
    have hmul_id : ∀ q : ℕ, ∀ y : Plane, rotIso c₀ (((m * q : ℕ) : ℝ) * θ) y = y := by
      intro q
      induction q with
      | zero => intro y; simp [rotIso, rotVec_zero]
      | succ q ih =>
        intro y
        have hstep : m * (q + 1) = m + m * q := by ring
        rw [hstep, ← hrot_add_eq m (m * q) y, ih y, hrot_m y]
    exact hmul_id (k / m) _
  -- Partition `B` into `m`-element orbits.
  let orb : Plane → Finset Plane := fun x =>
    (Finset.range m).image (fun k : ℕ => rotIso c₀ ((k : ℝ) * θ) x)
  have horb_sub : ∀ x ∈ B, orb x ⊆ B := by
    intro x hx y hy
    rcases Finset.mem_image.1 hy with ⟨k, _, rfl⟩
    have hxA : x ∈ A := (Finset.mem_erase.1 hx).2
    have hxc : x ≠ c₀ := (Finset.mem_erase.1 hx).1
    refine Finset.mem_erase.2 ⟨?_, rotIso_mem_of_isCmSymmetric hsym k hxA⟩
    intro heq
    have hd := (rotIso c₀ ((k : ℝ) * θ)).dist_eq x c₀
    have hc_fix : rotIso c₀ ((k : ℝ) * θ) c₀ = c₀ := by
      change c₀ + rotVec _ (c₀ - c₀) = c₀
      rw [sub_self]
      have h0 : rotVec ((k : ℝ) * θ) 0 = 0 := by
        apply plane_ext_rc <;> simp [rotVec]
      rw [h0, add_zero]
    rw [heq, hc_fix, dist_self] at hd
    exact hxc (dist_eq_zero.1 hd.symm)
  have horb_card : ∀ x ∈ B, (orb x).card = m := by
    intro x hx
    have hxc : x ≠ c₀ := (Finset.mem_erase.1 hx).1
    have hinj : Set.InjOn (fun k : ℕ => rotIso c₀ ((k : ℝ) * θ) x) (Finset.range m : Set ℕ) := by
      intro j hj k hk heq
      have hjm : j < m := Finset.mem_range.1 (Finset.mem_coe.1 hj)
      have hkm : k < m := Finset.mem_range.1 (Finset.mem_coe.1 hk)
      by_contra hjk
      rcases lt_or_gt_of_ne hjk with hlt | hlt
      · have hdiff : rotIso c₀ (((k - j : ℕ) : ℝ) * θ) (rotIso c₀ ((j : ℝ) * θ) x) =
            rotIso c₀ ((j : ℝ) * θ) x := by
          rw [hrot_add_eq, show k - j + j = k by omega]; exact heq.symm
        have hne_c : rotIso c₀ ((j : ℝ) * θ) x ≠ c₀ :=
          (Finset.mem_erase.1 (horb_sub x hx (Finset.mem_image_of_mem _ (Finset.mem_range.2 hjm)))).1
        exact hrot_ne hne_c (by omega : 0 < k - j) (by omega : k - j < m) hdiff
      · have hdiff : rotIso c₀ (((j - k : ℕ) : ℝ) * θ) (rotIso c₀ ((k : ℝ) * θ) x) =
            rotIso c₀ ((k : ℝ) * θ) x := by
          rw [hrot_add_eq, show j - k + k = j by omega]; exact heq
        have hne_c : rotIso c₀ ((k : ℝ) * θ) x ≠ c₀ :=
          (Finset.mem_erase.1 (horb_sub x hx (Finset.mem_image_of_mem _ (Finset.mem_range.2 hkm)))).1
        exact hrot_ne hne_c (by omega : 0 < j - k) (by omega : j - k < m) hdiff
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have horb_self : ∀ x ∈ B, x ∈ orb x := fun x _ =>
    Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), by simp [rotIso, rotVec_zero]⟩
  have horb_eq_of_mem : ∀ {x y : Plane}, y ∈ orb x → orb y = orb x := by
    intro x y hy
    rcases Finset.mem_image.1 hy with ⟨j, _, rfl⟩
    ext z
    simp only [orb, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨k, _, rfl⟩
      refine ⟨(k + j) % m, Nat.mod_lt _ (by omega), ?_⟩
      rw [← hrot_mod, ← hrot_add_eq]
    · rintro ⟨k, hkm, rfl⟩
      refine ⟨(k + m - j % m) % m, Nat.mod_lt _ (by omega), ?_⟩
      rw [hrot_add_eq, hrot_mod]
      have hmod_eq : ((k + m - j % m) % m + j) % m = k := by
        have h1 : ((k + m - j % m) % m + j) % m = ((k + m - j % m) + j % m) % m := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_mod (k + m - j % m) j,
            Nat.add_mod (k + m - j % m) (j % m), Nat.mod_mod]
        rw [h1, show k + m - j % m + j % m = k + m by
          have : j % m < m := Nat.mod_lt _ (by omega); omega, Nat.add_mod_right, Nat.mod_eq_of_lt hkm]
      rw [hmod_eq]
  set Orbs : Finset (Finset Plane) := B.image orb
  have hB_eq : B = Orbs.biUnion id := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, Orbs, Finset.mem_image]
    constructor
    · intro hx; exact ⟨orb x, ⟨x, hx, rfl⟩, horb_self x hx⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, hx⟩; exact horb_sub y hy hx
  have hdisj : Set.PairwiseDisjoint (Orbs : Set (Finset Plane)) id := by
    intro O₁ hO₁ O₂ hO₂ hne
    rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hO₁) with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hO₂) with ⟨x₂, _, rfl⟩
    exact hne ((horb_eq_of_mem hz1).symm.trans (horb_eq_of_mem hz2))
  have hB_dvd : m ∣ B.card := by
    refine ⟨Orbs.card, ?_⟩
    conv_lhs => rw [hB_eq]
    rw [Finset.card_biUnion hdisj]
    have hall : ∑ O ∈ Orbs, O.card = ∑ _O ∈ Orbs, m := by
      refine Finset.sum_congr rfl fun O hO => ?_
      rcases Finset.mem_image.1 hO with ⟨x, hx, rfl⟩
      exact horb_card x hx
    simp only [id_eq]
    rw [hall, Finset.sum_const, smul_eq_mul, mul_comm]
  rcases hB_dvd with ⟨q, hq⟩
  by_cases hc : c₀ ∈ A
  · have hcard : B.card + 1 = A.card := Finset.card_erase_add_one hc
    have hmod1 : A.card % m = 1 := by
      have h1 : A.card = m * q + 1 := by omega
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    exact ⟨⟨fun _ => hmod1, fun _ => hc⟩, Or.inr hmod1⟩
  · have hcard : B.card = A.card := by dsimp only [B]; rw [Finset.erase_eq_of_notMem hc]
    have hmod0 : A.card % m = 0 := by
      have h1 : A.card = m * q := by omega
      rw [h1, Nat.mul_mod_right]
    exact ⟨⟨fun h => absurd h hc, fun h1 => by omega⟩, Or.inl hmod0⟩

/-! ### 3. Universal Hollow-Center Elimination (`m ≥ 6`) & `5/6` Modulo-6 `C₆` Obstruction -/

private lemma centroid_mem_convexHull_rc {A : Finset Plane} (hAne : A.Nonempty) :
    (A.card : ℝ)⁻¹ • ∑ x ∈ A, x ∈ convexHull ℝ (A : Set Plane) := by
  have hcard_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hAne
  have hsum : ∑ _x ∈ A, ((A.card : ℝ)⁻¹ : ℝ) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hcm := Finset.centerMass_mem_convexHull (t := A) (s := (A : Set Plane))
    (w := fun _ => (A.card : ℝ)⁻¹) (z := id)
    (fun _ _ => inv_nonneg.2 hcard_pos.le) (by linarith) (fun x hx => hx)
  have hcm_eq : A.centerMass (fun _ => (A.card : ℝ)⁻¹) id = (A.card : ℝ)⁻¹ • ∑ x ∈ A, x := by
    rw [Finset.centerMass, hsum, inv_one, one_smul, Finset.smul_sum]
    rfl
  simpa only [hcm_eq] using hcm

private lemma center_eq_centroid_of_isCmSymmetric {m : ℕ} (hm : 2 ≤ m) {c₀ : Plane}
    {A : Finset Plane} (hAne : A.Nonempty) (hsym : IsCmSymmetric m c₀ A) :
    c₀ = (A.card : ℝ)⁻¹ • ∑ x ∈ A, x := by
  set cA : Plane := (A.card : ℝ)⁻¹ • ∑ x ∈ A, x
  have hfix : rotIso c₀ (2 * Real.pi / (m : ℝ)) cA = cA :=
    isometry_fixes_centroid_rcq hAne (rotIso_image_eq_of_isCmSymmetric hsym)
  have hd := dist_rotIso_self c₀ (2 * Real.pi / (m : ℝ)) cA
  rw [hfix, dist_self] at hd
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hang_eq : (2 * Real.pi / (m : ℝ)) / 2 = Real.pi / (m : ℝ) := by ring
  have hsin_pos : 0 < Real.sin (Real.pi / (m : ℝ)) := by
    refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hm_pos) ?_
    rw [div_lt_iff₀ hm_pos]
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith [Real.pi_pos]
  rw [hang_eq, abs_of_pos hsin_pos] at hd
  have hnorm0 : ‖cA - c₀‖ = 0 := by nlinarith [norm_nonneg (cA - c₀), hsin_pos]
  exact (sub_eq_zero.1 (norm_eq_zero.1 hnorm0)).symm

/-- **Universal Hollow-Center `C_m` Obstruction (`∀ m ≥ 6, ∀ n ≥ 3, n % m ≠ 1, h n < ⊤`):**
No `n`-minimiser with `h n < ⊤` and `n % m ≠ 1` can be `C_m`-symmetric around any center `c₀`
for any `m ≥ 6`. -/
theorem not_isCmSymmetric_of_six_le_of_not_mod_one_of_h_lt_top {n m : ℕ}
    (hn : 3 ≤ n) (hm : 6 ≤ m) (hmod : n % m ≠ 1) (hh : h n < ⊤)
    {c₀ : Plane} {A : Finset Plane} (hA : IsMinimiser n A) :
    ¬ IsCmSymmetric m c₀ A := by
  intro hsym
  have hcard : A.card = n := hA.1.1
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hc0_not : c₀ ∉ A := by
    intro hc0
    exact hmod (by rw [← hcard]; exact (mod_eq_zero_or_one_and_mem_iff_of_isCmSymmetric (by omega) hsym).1.1 hc0)
  have hc0_eq : c₀ = (A.card : ℝ)⁻¹ • ∑ x ∈ A, x :=
    center_eq_centroid_of_isCmSymmetric (by omega) hAne hsym
  have hc0_hull : c₀ ∈ diamHull A :=
    convexHull_subset_diamHull A (hc0_eq ▸ centroid_mem_convexHull_rc hAne)
  have hsat := isUnitSaturated_of_isMinimiser_of_h_lt_top hn hh hA
  obtain ⟨y, hyA, hy_lt⟩ := hsat c₀ hc0_hull
  have hyc : y ≠ c₀ := fun heq => hc0_not (heq ▸ hyA)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm6 : (6 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi_le : Real.pi / (m : ℝ) ≤ Real.pi / 6 := by
    rw [div_le_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 6)]
    nlinarith [Real.pi_pos]
  have hsin_le : Real.sin (Real.pi / (m : ℝ)) ≤ 1 / 2 := by
    have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, div_pos Real.pi_pos hm_pos]) (by linarith [Real.pi_pos]) hpi_le
    rwa [Real.sin_pi_div_six] at h1
  have hsin_pos : 0 < Real.sin (Real.pi / (m : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hm_pos) (by linarith [Real.pi_pos])
  set Ry : Plane := rotIso c₀ (2 * Real.pi / (m : ℝ)) y
  have hRyA : Ry ∈ A := hsym y hyA
  have hRy_ne : Ry ≠ y := by
    intro heq
    have hd := dist_rotIso_self c₀ (2 * Real.pi / (m : ℝ)) y
    dsimp only [Ry] at heq
    rw [heq, dist_self, show (2 * Real.pi / (m : ℝ)) / 2 = Real.pi / (m : ℝ) by ring,
      abs_of_pos hsin_pos] at hd
    have hnp : 0 < ‖y - c₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hyc)
    nlinarith
  have hd_ge1 : 1 ≤ dist Ry y :=
    (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2 hRyA hyA hRy_ne
  have hd_eq : dist Ry y = 2 * ‖y - c₀‖ * Real.sin (Real.pi / (m : ℝ)) := by
    have h := dist_rotIso_self c₀ (2 * Real.pi / (m : ℝ)) y
    rwa [show (2 * Real.pi / (m : ℝ)) / 2 = Real.pi / (m : ℝ) by ring, abs_of_pos hsin_pos] at h
  have hnorm_ge1 : 1 ≤ dist c₀ y := by
    rw [dist_comm, dist_eq_norm]
    nlinarith [hd_ge1, hd_eq, hsin_le, norm_nonneg (y - c₀)]
  linarith

/-- **`5/6` Modulo-6 `C₆` Obstruction (`6 ∣ n`, `h n < ⊤`):**
Eliminates `C_6` (and hence `D_6`) symmetry on every `n`-minimiser with `6 ∣ n` under `h n < ⊤`,
upgrading `ChiralWidthAndSymmetryObstruction` from `4/6` to `5/6` of all positive integers. -/
theorem not_isC6Symmetric_of_dvd_six_of_h_lt_top {n : ℕ} (hn : 6 ≤ n)
    (hdvd : 6 ∣ n) (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    ¬ IsC6Symmetric A := by
  intro hc6
  have hcm : IsCmSymmetric 6 0 A := by
    intro x hx
    have hrot : (0 : Plane) + rotVec (2 * Real.pi / (6 : ℕ)) (x - 0) = rot60Vec x := by
      rw [zero_add, sub_zero, show (2 * Real.pi / ((6 : ℕ) : ℝ)) = Real.pi / 3 by push_cast; ring]
      apply plane_ext_rc <;>
        simp [rotVec, rot60Vec, Real.cos_pi_div_three, Real.sin_pi_div_three]
    rw [hrot]
    exact hc6 x hx
  have hmod : n % 6 ≠ 1 := by
    rcases hdvd with ⟨k, rfl⟩
    omega
  exact not_isCmSymmetric_of_six_le_of_not_mod_one_of_h_lt_top (by omega) le_rfl hmod hh hA hcm

/-! ### 4. Sharp `m ≥ 12` Filled- and Hollow-Center Elimination -/

private lemma seg_witness_contradiction {n : ℕ} (hn : 3 ≤ n) (hh : h n < ⊤)
    {c₀ : Plane} {A : Finset Plane} (hA : IsMinimiser n A) (hc₀ : c₀ ∈ A)
    (hge2 : ∀ y ∈ A.erase c₀, 2 ≤ ‖y - c₀‖) : False := by
  have hcard : A.card = n := hA.1.1
  have her_ne : (A.erase c₀).Nonempty := Finset.card_pos.1 (by
    have := Finset.card_erase_add_one hc₀; omega)
  obtain ⟨y₀, hy₀_er⟩ := her_ne
  have hy₀A : y₀ ∈ A := (Finset.mem_erase.1 hy₀_er).2
  set r : ℝ := ‖y₀ - c₀‖
  have hr2 : 2 ≤ r := hge2 y₀ hy₀_er
  have hr_pos : 0 < r := by linarith
  set z : Plane := (1 - r⁻¹) • c₀ + r⁻¹ • y₀
  have hz_hull : z ∈ diamHull A := by
    refine convexHull_subset_diamHull A ?_
    have h1 : 0 ≤ 1 - r⁻¹ := by
      have : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      linarith
    have h2 : 0 ≤ r⁻¹ := inv_nonneg.2 hr_pos.le
    exact convex_convexHull ℝ (A : Set Plane) (subset_convexHull ℝ _ hc₀)
      (subset_convexHull ℝ _ hy₀A) h1 h2 (by ring)
  have hz_dist_c₀ : dist z c₀ = 1 := by
    rw [dist_eq_norm, show z - c₀ = r⁻¹ • (y₀ - c₀) by dsimp only [z]; module,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr_pos)]
    exact inv_mul_cancel₀ hr_pos.ne'
  have hsat := isUnitSaturated_of_isMinimiser_of_h_lt_top hn hh hA
  obtain ⟨y, hyA, hy_lt⟩ := hsat z hz_hull
  by_cases hyc : y = c₀
  · rw [hyc, hz_dist_c₀] at hy_lt; linarith
  · have hy2 : 2 ≤ ‖y - c₀‖ := hge2 y (Finset.mem_erase.2 ⟨hyc, hyA⟩)
    have htri : dist y c₀ ≤ dist y z + dist z c₀ := dist_triangle y z c₀
    rw [dist_eq_norm, hz_dist_c₀, dist_comm y z] at htri
    linarith

private lemma planeToComplex_rotVec (θ : ℝ) (u : Plane) :
    (⟨(rotVec θ u) 0, (rotVec θ u) 1⟩ : ℂ) =
      Complex.exp (↑θ * Complex.I) * (⟨u 0, u 1⟩ : ℂ) := by
  apply Complex.ext
  · simp [rotVec, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  · simp [rotVec, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring

private lemma exists_rot_angle_between {u v : Plane} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ θ : ℝ, rotVec θ u = v := by
  let zu : ℂ := ⟨u 0, u 1⟩
  let zv : ℂ := ⟨v 0, v 1⟩
  have hnu : ‖zu‖ = 1 := by
    have hsq : ‖zu‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_plane_rc, hu]; norm_num
      dsimp only [zu]; linarith
    nlinarith [norm_nonneg zu]
  have hnv : ‖zv‖ = 1 := by
    have hsq : ‖zv‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : v 0 ^ 2 + v 1 ^ 2 = 1 := by rw [← norm_sq_plane_rc, hv]; norm_num
      dsimp only [zv]; linarith
    nlinarith [norm_nonneg zv]
  set w : ℂ := zv / zu
  have hnw : ‖w‖ = 1 := by rw [norm_div, hnv, hnu, div_one]
  refine ⟨w.arg, ?_⟩
  have hexp : Complex.exp (↑w.arg * Complex.I) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hnw, Complex.ofReal_one, one_mul] at h
    exact h
  have hmul : Complex.exp (↑w.arg * Complex.I) * zu = zv := by
    rw [hexp, div_mul_cancel₀ zv (norm_ne_zero_iff.1 (by linarith))]
  have hcmp := planeToComplex_rotVec w.arg u
  rw [hmul] at hcmp
  apply plane_ext_rc
  · exact congrArg Complex.re hcmp
  · exact congrArg Complex.im hcmp

private lemma cos_pi_div_twelve_facts :
    2 * Real.sin (Real.pi / 12) * Real.cos (Real.pi / 12) = 1 / 2 ∧
    0 < Real.sin (Real.pi / 12) ∧
    0 < Real.cos (Real.pi / 12) ∧
    Real.cos (Real.pi / 12) ^ 2 = (2 + Real.sqrt 3) / 4 ∧
    (965 / 1000 : ℝ) < Real.cos (Real.pi / 12) ∧
    (193 / 100 : ℝ) < 2 * Real.cos (Real.pi / 12) := by
  have hsin_pos : 0 < Real.sin (Real.pi / 12) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (Real.pi / 12) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hdouble : 2 * Real.sin (Real.pi / 12) * Real.cos (Real.pi / 12) = 1 / 2 := by
    have h := Real.sin_two_mul (Real.pi / 12)
    rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.sin_pi_div_six] at h
    linarith
  have hcos_sq : Real.cos (Real.pi / 12) ^ 2 = (2 + Real.sqrt 3) / 4 := by
    have h := Real.cos_two_mul (Real.pi / 12)
    rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six] at h
    linarith
  have hrt3 : (1732 / 1000 : ℝ) < Real.sqrt 3 := by
    have h1 : (1732 / 1000 : ℝ) ^ 2 < 3 := by norm_num
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hcos_gt : (965 / 1000 : ℝ) < Real.cos (Real.pi / 12) := by
    have hsq : (965 / 1000 : ℝ) ^ 2 < Real.cos (Real.pi / 12) ^ 2 := by linarith
    nlinarith [hcos_pos]
  exact ⟨hdouble, hsin_pos, hcos_pos, hcos_sq, hcos_gt, by linarith⟩

private lemma cos_odd_mul_pi_div_twelve_le (k : ℕ) (hk : k < 12) :
    Real.cos (((2 * (k : ℝ) - 1) * Real.pi) / 12) ≤ Real.cos (Real.pi / 12) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsym : ∀ x : ℝ, Real.cos (2 * Real.pi - x) = Real.cos x := fun x => by
    rw [Real.cos_two_pi_sub]
  have hmono : ∀ a : ℝ, Real.pi / 12 ≤ a → a ≤ Real.pi → Real.cos a ≤ Real.cos (Real.pi / 12) :=
    fun a h1 h2 => Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) h2 h1
  interval_cases k <;> push_cast
  · rw [show ((2 * (0 : ℝ) - 1) * Real.pi) / 12 = -(Real.pi / 12) by ring, Real.cos_neg]
  · rw [show ((2 * (1 : ℝ) - 1) * Real.pi) / 12 = Real.pi / 12 by ring]
  · exact hmono _ (by linarith) (by linarith)
  · exact hmono _ (by linarith) (by linarith)
  · exact hmono _ (by linarith) (by linarith)
  · exact hmono _ (by linarith) (by linarith)
  · exact hmono _ (by linarith) (by linarith)
  · rw [show ((2 * (7 : ℝ) - 1) * Real.pi) / 12 = 2 * Real.pi - 11 * Real.pi / 12 by ring, hsym]
    exact hmono _ (by linarith) (by linarith)
  · rw [show ((2 * (8 : ℝ) - 1) * Real.pi) / 12 = 2 * Real.pi - 9 * Real.pi / 12 by ring, hsym]
    exact hmono _ (by linarith) (by linarith)
  · rw [show ((2 * (9 : ℝ) - 1) * Real.pi) / 12 = 2 * Real.pi - 7 * Real.pi / 12 by ring, hsym]
    exact hmono _ (by linarith) (by linarith)
  · rw [show ((2 * (10 : ℝ) - 1) * Real.pi) / 12 = 2 * Real.pi - 5 * Real.pi / 12 by ring, hsym]
    exact hmono _ (by linarith) (by linarith)
  · rw [show ((2 * (11 : ℝ) - 1) * Real.pi) / 12 = 2 * Real.pi - 3 * Real.pi / 12 by ring, hsym]
    exact hmono _ (by linarith) (by linarith)

/-- **Sharp `m ≥ 12` Rotational Symmetry Obstruction (`∀ n ≥ 3, ∀ m ≥ 12, h n < ⊤`):**
No `n`-minimiser with `h n < ⊤` can be `C_m`-symmetric around any center `c₀` for any `m ≥ 12`
(both hollow- and filled-center cases; sharp at `m = 11` for unit saturation). -/
theorem not_isCmSymmetric_of_twelve_le_of_h_lt_top {n m : ℕ}
    (hn : 3 ≤ n) (hm : 12 ≤ m) (hh : h n < ⊤)
    {c₀ : Plane} {A : Finset Plane} (hA : IsMinimiser n A) :
    ¬ IsCmSymmetric m c₀ A := by
  intro hsym
  by_cases hmod : n % m ≠ 1
  · exact not_isCmSymmetric_of_six_le_of_not_mod_one_of_h_lt_top hn (by omega) hmod hh hA hsym
  push Not at hmod
  have hcard : A.card = n := hA.1.1
  have hc₀ : c₀ ∈ A :=
    (mod_eq_zero_or_one_and_mem_iff_of_isCmSymmetric (by omega) hsym).1.2 (by rwa [hcard])
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hsep := (isSeparated'_one_iff_dist (A : Set Plane)).1 hA.1.2
  have hrad_lb : ∀ y ∈ A.erase c₀, 1 ≤ 2 * ‖y - c₀‖ * Real.sin (Real.pi / (m : ℝ)) := by
    intro y hy
    have hyc : y ≠ c₀ := (Finset.mem_erase.1 hy).1
    have hyA : y ∈ A := (Finset.mem_erase.1 hy).2
    have hsin_pos : 0 < Real.sin (Real.pi / (m : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hm_pos) (by
        rw [div_lt_iff₀ hm_pos]; have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
        nlinarith [Real.pi_pos])
    set Ry := rotIso c₀ (2 * Real.pi / (m : ℝ)) y
    have hRyA : Ry ∈ A := hsym y hyA
    have hd_eq : dist Ry y = 2 * ‖y - c₀‖ * Real.sin (Real.pi / (m : ℝ)) := by
      have h := dist_rotIso_self c₀ (2 * Real.pi / (m : ℝ)) y
      rwa [show (2 * Real.pi / (m : ℝ)) / 2 = Real.pi / (m : ℝ) by ring, abs_of_pos hsin_pos] at h
    have hRy_ne : Ry ≠ y := by
      intro heq; rw [heq, dist_self] at hd_eq
      have hnp : 0 < ‖y - c₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hyc)
      nlinarith
    have hd1 := hsep hRyA hyA hRy_ne
    linarith
  by_cases hm13 : 13 ≤ m
  · -- Case `m ≥ 13`: `2 * sin(π/m) ≤ 2 * π / 13 < 1/2`, forcing `2 ≤ ‖y - c₀‖` on all `A.erase c₀`.
    refine seg_witness_contradiction hn hh hA hc₀ fun y hy => ?_
    have h1 := hrad_lb y hy
    have hm13R : (13 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm13
    have hsin_le : Real.sin (Real.pi / (m : ℝ)) ≤ Real.pi / (m : ℝ) :=
      Real.sin_le (by positivity)
    have hpi13 : Real.pi / (m : ℝ) < 1 / 4 := by
      rw [div_lt_iff₀ hm_pos]
      linarith [Real.pi_lt_d4]
    have hsin_lt : Real.sin (Real.pi / (m : ℝ)) < 1 / 4 := lt_of_le_of_lt hsin_le hpi13
    nlinarith [norm_nonneg (y - c₀)]
  · -- Sharp Case `m = 12`!
    have hm12 : m = 12 := by omega
    subst hm12
    rcases cos_pi_div_twelve_facts with ⟨hdouble, hsin_pos, hcos_pos, hcos_sq, hcos_gt, hr0_gt⟩
    set c : ℝ := Real.cos (Real.pi / 12)
    set r₀ : ℝ := 2 * c
    have hrad_r0 : ∀ y ∈ A.erase c₀, r₀ ≤ ‖y - c₀‖ := by
      intro y hy
      have h1 := hrad_lb y hy
      have hmul : 2 * Real.sin (Real.pi / 12) * ‖y - c₀‖ ≥ 1 := by
        have hcast : ((12 : ℕ) : ℝ) = 12 := by norm_num
        rw [hcast] at h1; linarith
      have h2 := mul_le_mul_of_nonneg_right hmul (by linarith : 0 ≤ 2 * c)
      have hrew : 2 * Real.sin (Real.pi / 12) * ‖y - c₀‖ * (2 * c) =
          (2 * (2 * Real.sin (Real.pi / 12) * c)) * ‖y - c₀‖ := by ring
      rw [hrew, hdouble] at h2
      dsimp only [r₀]; linarith
    have her_ne : (A.erase c₀).Nonempty := Finset.card_pos.1 (by
      have := Finset.card_erase_add_one hc₀; omega)
    obtain ⟨y₀, hy₀_er, hy₀_min⟩ := Finset.exists_min_image (A.erase c₀) (fun y => ‖y - c₀‖) her_ne
    set r : ℝ := ‖y₀ - c₀‖
    have hr_ge : r₀ ≤ r := hrad_r0 y₀ hy₀_er
    have hr_pos : 0 < r := by linarith
    by_cases hr2 : 2 ≤ r
    · exact seg_witness_contradiction hn hh hA hc₀ fun y hy => hr2.trans (hy₀_min y hy)
    · push Not at hr2
      set θ : ℝ := 2 * Real.pi / ((12 : ℕ) : ℝ)
      have hθ_eq : θ = Real.pi / 6 := by dsimp only [θ]; push_cast; ring
      set O₁ : Finset Plane := (Finset.range 12).image (fun k : ℕ => rotIso c₀ ((k : ℝ) * θ) y₀)
      have hy₀A : y₀ ∈ A := (Finset.mem_erase.1 hy₀_er).2
      have hO₁_sub : O₁ ⊆ A := by
        intro w hw
        rcases Finset.mem_image.1 hw with ⟨k, _, rfl⟩
        exact rotIso_mem_of_isCmSymmetric hsym k hy₀A
      -- Every `y ∈ A \ insert c₀ O₁` has `2 ≤ ‖y - c₀‖`!
      have houter : ∀ y ∈ A, y ≠ c₀ → y ∉ O₁ → 2 ≤ ‖y - c₀‖ := by
        intro y hyA hyc hyO
        by_contra hlt2
        push Not at hlt2
        set s : ℝ := ‖y - c₀‖
        have hs_ge : r ≤ s := hy₀_min y (Finset.mem_erase.2 ⟨hyc, hyA⟩)
        have hs_pos : 0 < s := by linarith
        set u₀ : Plane := r⁻¹ • (y₀ - c₀)
        set u : Plane := s⁻¹ • (y - c₀)
        have hu₀_norm : ‖u₀‖ = 1 := by
          dsimp only [u₀]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hr_pos),
            inv_mul_cancel₀ hr_pos.ne']
        have hu_norm : ‖u‖ = 1 := by
          dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs_pos),
            inv_mul_cancel₀ hs_pos.ne']
        obtain ⟨Δ, hΔ⟩ := exists_rot_angle_between hu_norm hu₀_norm
        -- Choose integer `q` nearest to `6 * Δ / π` so `|Δ - q * π/6| ≤ π/12`.
        set q : ℤ := ⌊6 * Δ / Real.pi + 1 / 2⌋
        have hq_lo : (q : ℝ) ≤ 6 * Δ / Real.pi + 1 / 2 := Int.floor_le _
        have hq_hi : 6 * Δ / Real.pi + 1 / 2 < (q : ℝ) + 1 := Int.lt_floor_add_one _
        set k : ℕ := (q % 12).toNat
        have hk_lt : k < 12 := by
          have h1 : 0 ≤ q % 12 := Int.emod_nonneg q (by norm_num)
          have h2 : q % 12 < 12 := Int.emod_lt_of_pos q (by norm_num)
          omega
        have hk_mod : ∃ mZ : ℤ, (k : ℝ) = (q : ℝ) - 12 * (mZ : ℝ) := by
          refine ⟨q / 12, ?_⟩
          have h1 : 0 ≤ q % 12 := Int.emod_nonneg q (by norm_num)
          have h2 : (k : ℤ) = q % 12 := Int.toNat_of_nonneg h1
          have h4 : (k : ℤ) = q - 12 * (q / 12) := by omega
          exact_mod_cast h4
        rcases hk_mod with ⟨mZ, hmZ⟩
        set y' : Plane := rotIso c₀ ((k : ℝ) * θ) y
        have hy'A : y' ∈ A := rotIso_mem_of_isCmSymmetric hsym k hyA
        have hy'_ne : y' ≠ y₀ := by
          intro heq
          apply hyO
          -- If `R^k y = y₀`, then `y = R^{(12 - k) % 12} y₀ ∈ O₁`!
          refine Finset.mem_image.2 ⟨(12 - k) % 12, Finset.mem_range.2 (Nat.mod_lt _ (by norm_num)), ?_⟩
          have h1 : rotIso c₀ ((((12 - k) % 12 : ℕ) : ℝ) * θ) y' = y := by
            change c₀ + rotVec ((((12 - k) % 12 : ℕ) : ℝ) * θ)
              ((c₀ + rotVec ((k : ℝ) * θ) (y - c₀)) - c₀) = y
            rw [add_sub_cancel_left, ← rotVec_add]
            have hsum_ang : (((12 - k) % 12 : ℕ) : ℝ) * θ + (k : ℝ) * θ =
                if k = 0 then 0 else 2 * Real.pi := by
              rw [hθ_eq]
              by_cases hk0 : k = 0
              · rw [hk0]; norm_num
              · simp only [hk0, ↓reduceIte]
                rw [Nat.mod_eq_of_lt (by omega)]
                have hkR : ((12 - k : ℕ) : ℝ) = 12 - (k : ℝ) := Nat.cast_sub (by omega)
                rw [hkR]; ring
            rw [hsum_ang]
            split_ifs
            · rw [rotVec_zero, add_sub_cancel]
            · rw [rotVec_two_pi, add_sub_cancel]
          rw [heq] at h1
          exact h1
        -- Compute `inner ℝ (y' - c₀) (y₀ - c₀) = s * r * cos(Δ - q * π/6) ≥ s * r * cos(π/12)`.
        have hrot_int : ∀ (t : ℤ) (w : Plane), rotVec ((t : ℝ) * (2 * Real.pi)) w = w := by
          intro t w
          have hct : Real.cos ((t : ℝ) * (2 * Real.pi)) = 1 := by simp
          have hst : Real.sin ((t : ℝ) * (2 * Real.pi)) = 0 := by
            have := Real.sin_add_int_mul_two_pi 0 t; simpa using this
          apply plane_ext_rc <;> simp [rotVec, hct, hst]
        set α : ℝ := Δ - (q : ℝ) * (Real.pi / 6)
        have hα_abs : |α| ≤ Real.pi / 12 := by
          rw [abs_le]
          have hpi : 0 < Real.pi := Real.pi_pos
          have hlo : (q : ℝ) * Real.pi ≤ 6 * Δ + Real.pi / 2 := by
            have := mul_le_mul_of_nonneg_right hq_lo hpi.le
            have hrw : (6 * Δ / Real.pi + 1 / 2) * Real.pi = 6 * Δ + Real.pi / 2 := by
              field_simp [hpi.ne']
            linarith
          have hhi : 6 * Δ + Real.pi / 2 < ((q : ℝ) + 1) * Real.pi := by
            have := mul_lt_mul_of_pos_right hq_hi hpi
            have hrw : (6 * Δ / Real.pi + 1 / 2) * Real.pi = 6 * Δ + Real.pi / 2 := by
              field_simp [hpi.ne']
            linarith
          dsimp only [α]; constructor <;> linarith
        have hy'_rot : rotVec α (s⁻¹ • (y' - c₀)) = u₀ := by
          have hy'sub : y' - c₀ = rotVec ((k : ℝ) * (Real.pi / 6)) (y - c₀) := by
            dsimp only [y']; rw [rotIso_apply, add_sub_cancel_left, hθ_eq]
          rw [hy'sub, ← rotVec_smul, ← rotVec_add]
          have hang : α + (k : ℝ) * (Real.pi / 6) = Δ + (-mZ : ℤ) * (2 * Real.pi) := by
            dsimp only [α]; rw [hmZ]; push_cast; ring
          rw [hang, rotVec_add, show ((-mZ : ℤ) : ℝ) * (2 * Real.pi) = ((-mZ : ℤ) : ℝ) * (2 * Real.pi) by rfl]
          rw [hrot_int (-mZ) u, hΔ]
        have hdot_u : inner ℝ (s⁻¹ • (y' - c₀)) u₀ = Real.cos α := by
          rw [← hy'_rot, real_inner_comm, inner_rotVec_self,
            show ‖s⁻¹ • (y' - c₀)‖ = 1 by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs_pos)]
              have hn' : ‖y' - c₀‖ = s := by
                dsimp only [y']; rw [rotIso_apply, add_sub_cancel_left, rotVec_norm]
              rw [hn', inv_mul_cancel₀ hs_pos.ne'], one_pow, mul_one]
        have hcos_ge : c ≤ Real.cos α := by
          have h1 : Real.cos (Real.pi / 12) ≤ Real.cos |α| :=
            Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg α) (by linarith [Real.pi_pos]) hα_abs
          rwa [Real.cos_abs] at h1
        have hdot_y : s * r * c ≤ inner ℝ (y' - c₀) (y₀ - c₀) := by
          have h1 : inner ℝ (y' - c₀) (y₀ - c₀) = s * r * Real.cos α := by
            have hy'eq : y' - c₀ = s • (s⁻¹ • (y' - c₀)) := by
              rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
            have hy0eq : y₀ - c₀ = r • u₀ := by
              dsimp only [u₀]; rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul]
            conv_lhs => rw [hy'eq, hy0eq]
            rw [real_inner_smul_left, real_inner_smul_right, hdot_u]; ring
          rw [h1]
          exact mul_le_mul_of_nonneg_left hcos_ge (by positivity)
        have hdist_sq : dist y' y₀ ^ 2 ≤ (s - r) ^ 2 + 2 * s * r * (1 - c) := by
          have hn' : ‖y' - c₀‖ = s := by
            dsimp only [y']; rw [rotIso_apply, add_sub_cancel_left, rotVec_norm]
          rw [dist_eq_norm, show y' - y₀ = (y' - c₀) - (y₀ - c₀) by abel, norm_sub_sq_real, hn']
          change s ^ 2 - 2 * inner ℝ (y' - c₀) (y₀ - c₀) + r ^ 2 ≤ _
          linarith
        have hlt1 : dist y' y₀ ^ 2 < 1 := by
          have hsr : (s - r) ^ 2 < (7 / 100 : ℝ) ^ 2 := by nlinarith
          have h2sr_lt : 2 * s * r < 8 := by nlinarith
          have hc_le1 : c ≤ 1 := Real.cos_le_one _
          have h2sr : 2 * s * r * (1 - c) < 8 * (35 / 1000 : ℝ) := by nlinarith
          linarith
        have hge1 : 1 ≤ dist y' y₀ := hsep hy'A hy₀A hy'_ne
        nlinarith
      -- Construct unit bisector witness `z = (1 - 2α)•c₀ + α•y₀ + α•y₁ ∈ convexHull ℝ A ⊆ diamHull A`!
      set y₁ : Plane := rotIso c₀ θ y₀
      have hy₁A : y₁ ∈ A := hsym y₀ hy₀A
      set α : ℝ := 1 / (2 * r * c)
      have hα_pos : 0 < α := by positivity
      have h2α_lt1 : 2 * α < 1 := by
        have h1 : 2 * r * c ≥ 4 * c ^ 2 := by dsimp only [r₀] at hr_ge; nlinarith
        have h4c : 1 < r * c := by nlinarith
        dsimp only [α]
        rw [show 2 * (1 / (2 * r * c)) = 1 / (r * c) by field_simp [hr_pos.ne', hcos_pos.ne'],
          div_lt_one (by positivity)]
        exact h4c
      set z : Plane := (1 - 2 * α) • c₀ + α • y₀ + α • y₁
      have hz_hull : z ∈ diamHull A := by
        refine convexHull_subset_diamHull A ?_
        set wmid : Plane := (1 / 2 : ℝ) • y₀ + (1 / 2 : ℝ) • y₁
        have hwmid : wmid ∈ convexHull ℝ (A : Set Plane) :=
          convex_convexHull ℝ (A : Set Plane) (subset_convexHull ℝ _ hy₀A)
            (subset_convexHull ℝ _ hy₁A) (by norm_num) (by norm_num) (by norm_num)
        have hz_eq : z = (1 - 2 * α) • c₀ + (2 * α) • wmid := by
          dsimp only [z, wmid]; module
        rw [hz_eq]
        exact convex_convexHull ℝ (A : Set Plane) (subset_convexHull ℝ _ hc₀) hwmid
          (by linarith) (by linarith) (by ring)
      -- Express `z - c₀ = rotVec (π / 12) (r⁻¹ • (y₀ - c₀))`!
      have hz_vec : z - c₀ = rotVec (Real.pi / 12) (r⁻¹ • (y₀ - c₀)) := by
        have hy₁_sub : y₁ - c₀ = rotVec (Real.pi / 6) (y₀ - c₀) := by
          dsimp only [y₁]; rw [rotIso_apply, add_sub_cancel_left, hθ_eq]
        have hzc : z - c₀ = α • ((y₀ - c₀) + (y₁ - c₀)) := by dsimp only [z]; module
        rw [hzc, hy₁_sub]
        have hsum_rot : (y₀ - c₀) + rotVec (Real.pi / 6) (y₀ - c₀) =
            (2 * c) • rotVec (Real.pi / 12) (y₀ - c₀) := by
          set v := rotVec (Real.pi / 12) (y₀ - c₀)
          have h1 : y₀ - c₀ = rotVec (-(Real.pi / 12)) v := by
            dsimp only [v]; rw [← rotVec_add, neg_add_cancel, rotVec_zero]
          have h2 : rotVec (Real.pi / 6) (y₀ - c₀) = rotVec (Real.pi / 12) v := by
            dsimp only [v]; rw [← rotVec_add]; congr 1; ring
          calc (y₀ - c₀) + rotVec (Real.pi / 6) (y₀ - c₀)
              = rotVec (-(Real.pi / 12)) v + rotVec (Real.pi / 12) v := by rw [h2, h1]
            _ = (2 * c) • v := by
                apply plane_ext_rc <;>
                  simp only [rotVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
                    Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_neg, Real.sin_neg, c] <;> ring
        rw [hsum_rot, smul_smul, rotVec_smul]
        congr 1
        dsimp only [α]
        field_simp [hr_pos.ne', hcos_pos.ne']
      have hz_dist_c₀ : dist z c₀ = 1 := by
        rw [dist_eq_norm, hz_vec, rotVec_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 hr_pos), inv_mul_cancel₀ hr_pos.ne']
      have hsat := isUnitSaturated_of_isMinimiser_of_h_lt_top hn hh hA
      obtain ⟨y, hyA, hy_lt⟩ := hsat z hz_hull
      by_cases hyc : y = c₀
      · rw [hyc, hz_dist_c₀] at hy_lt; linarith
      · by_cases hyO : y ∈ O₁
        · rcases Finset.mem_image.1 hyO with ⟨k, hk, rfl⟩
          have hk12 : k < 12 := Finset.mem_range.1 hk
          set yk := rotIso c₀ ((k : ℝ) * θ) y₀
          have hyk_sub : yk - c₀ = r • rotVec ((k : ℝ) * (Real.pi / 6)) (r⁻¹ • (y₀ - c₀)) := by
            dsimp only [yk]
            rw [rotIso_apply, add_sub_cancel_left, hθ_eq, rotVec_smul, smul_smul,
              mul_inv_cancel₀ hr_pos.ne', one_smul]
          have hdot_k : inner ℝ (yk - c₀) (z - c₀) = r * Real.cos (((2 * (k : ℝ) - 1) * Real.pi) / 12) := by
            set u := rotVec (Real.pi / 12) (r⁻¹ • (y₀ - c₀))
            have hu_norm : ‖u‖ = 1 := by
              rw [← hz_vec, ← dist_eq_norm]; exact hz_dist_c₀
            have hyk_u : yk - c₀ = r • rotVec (((2 * (k : ℝ) - 1) * Real.pi) / 12) u := by
              rw [hyk_sub]; dsimp only [u]; rw [← rotVec_add]; congr 2; ring
            rw [hyk_u, hz_vec, real_inner_smul_left, inner_rotVec_self, hu_norm, one_pow, mul_one]
          have hcos_le := cos_odd_mul_pi_div_twelve_le k hk12
          have hyk_norm : ‖yk - c₀‖ = r := by
            dsimp only [yk]; rw [rotIso_apply, add_sub_cancel_left, rotVec_norm]
          have hd_sq : 1 ≤ dist z yk ^ 2 := by
            rw [dist_eq_norm, show z - yk = (z - c₀) - (yk - c₀) by abel, norm_sub_sq_real,
              ← dist_eq_norm, hz_dist_c₀, hyk_norm, real_inner_comm (yk - c₀) (z - c₀), hdot_k]
            have hprod : r * Real.cos (((2 * (k : ℝ) - 1) * Real.pi) / 12) ≤ r * c :=
              mul_le_mul_of_nonneg_left hcos_le hr_pos.le
            dsimp only [r₀] at hr_ge
            nlinarith only [hr_pos, hr_ge, hprod]
          have hlt_yk : dist z yk < 1 := hy_lt
          nlinarith only [hd_sq, hlt_yk, dist_nonneg (x := z) (y := yk)]
        · have hy2 : 2 ≤ ‖y - c₀‖ := houter y hyA hyc hyO
          have htri : dist y c₀ ≤ dist y z + dist z c₀ := dist_triangle y z c₀
          rw [dist_eq_norm, hz_dist_c₀, dist_comm y z] at htri
          linarith

/-! ### 5. Universal Constant Stabilizer Cap (`hullIsoCard A ≤ 22`, `h n < ⊤`) -/

private lemma isometry_eq_of_eq_on_noncollinear_rc {E : Finset Plane}
    (hcol : ¬ Collinear ℝ (E : Set Plane)) {f g : Plane ≃ᵢ Plane}
    (heq : ∀ x ∈ E, f x = g x) : f = g := by
  have hE3 : ∃ c ∈ E, ∃ a ∈ E, ∃ b ∈ E, det2 (a - c) (b - c) ≠ 0 := by
    by_contra hnone
    push Not at hnone
    apply hcol
    rcases E.eq_empty_or_nonempty with rfl | ⟨c, hcE⟩
    · simp [collinear_empty]
    · by_cases h1 : ∀ a ∈ E, a = c
      · rw [collinear_iff_of_mem hcE]
        exact ⟨0, fun a ha => ⟨0, by simp [h1 a ha]⟩⟩
      · push Not at h1
        rcases h1 with ⟨a, haE, hac⟩
        rw [collinear_iff_of_mem hcE]
        refine ⟨a - c, fun b hbE => ?_⟩
        have hd0 : det2 (a - c) (b - c) = 0 := hnone c hcE a haE b hbE
        set u := a - c
        set v := b - c
        have hu_ne : u ≠ 0 := sub_ne_zero.2 hac
        have hu2 : u 0 ^ 2 + u 1 ^ 2 ≠ 0 := by
          rw [← norm_sq_plane_rc]; exact pow_ne_zero 2 (norm_ne_zero_iff.2 hu_ne)
        refine ⟨(u 0 * v 0 + u 1 * v 1) / (u 0 ^ 2 + u 1 ^ 2), ?_⟩
        apply plane_ext_rc
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hd0' : u 0 * v 1 - u 1 * v 0 = 0 := hd0
          have hv0 : b 0 = v 0 + c 0 := by simp [v]
          rw [hv0]
          congr 1
          change v 0 = (u 0 * v 0 + u 1 * v 1) / (u 0 ^ 2 + u 1 ^ 2) * u 0
          rw [div_mul_eq_mul_div, eq_div_iff hu2]
          linear_combination -(u 1) * hd0'
        · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          have hd0' : u 0 * v 1 - u 1 * v 0 = 0 := hd0
          have hv1 : b 1 = v 1 + c 1 := by simp [v]
          rw [hv1]
          congr 1
          change v 1 = (u 0 * v 0 + u 1 * v 1) / (u 0 ^ 2 + u 1 ^ 2) * u 1
          rw [div_mul_eq_mul_div, eq_div_iff hu2]
          linear_combination (u 0) * hd0'
  rcases hE3 with ⟨c, hcE, a, haE, b, hbE, hdet⟩
  apply IsometryEquiv.ext
  intro x
  let u := a - c; let v := b - c; let w := x - c
  let d := det2 u v; let s := det2 w v / d; let t := det2 u w / d
  have hd_ne : d ≠ 0 := hdet
  have hcomb : x = c + s • (a - c) + t • (b - c) := by
    apply plane_ext_rc
    · apply mul_left_cancel₀ hd_ne
      have hr : d * (c + s • (a - c) + t • (b - c)) 0 =
          d * c 0 + det2 w v * u 0 + det2 u w * v 0 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s, t]
        change d * (c 0 + det2 w v / d * u 0 + det2 u w / d * v 0) = _
        field_simp [hd_ne]
      rw [hr]; simp only [d, det2, u, v, w, PiLp.sub_apply]; ring
    · apply mul_left_cancel₀ hd_ne
      have hr : d * (c + s • (a - c) + t • (b - c)) 1 =
          d * c 1 + det2 w v * u 1 + det2 u w * v 1 := by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, s, t]
        change d * (c 1 + det2 w v / d * u 1 + det2 u w / d * v 1) = _
        field_simp [hd_ne]
      rw [hr]; simp only [d, det2, u, v, w, PiLp.sub_apply]; ring
  have haff : ∀ (φ : Plane ≃ᵢ Plane),
      φ (c + s • (a - c) + t • (b - c)) = φ c + s • (φ a - φ c) + t • (φ b - φ c) := fun φ => by
    let ψ := φ.toRealAffineIsometryEquiv
    have hψ : ∀ z : Plane, φ z = ψ.linear z + ψ 0 := fun z => by
      have h := ψ.map_vadd (0 : Plane) z
      rw [vadd_eq_add, add_zero, vadd_eq_add] at h; exact h
    rw [hψ, hψ c, hψ a, hψ b]
    simp only [map_add, map_smul, map_sub]; module
  rw [hcomb, haff f, haff g, heq c hcE, heq a haE, heq b hbE]

private lemma linearIsometry_det_eq_one_or_neg_one (L : Plane ≃ₗᵢ[ℝ] Plane) :
    let e₀ : Plane := EuclideanSpace.single 0 1
    let e₁ : Plane := EuclideanSpace.single 1 1
    (det2 (L e₀) (L e₁) = 1 ∧ (L e₁ 0 = -(L e₀ 1) ∧ L e₁ 1 = L e₀ 0)) ∨
    (det2 (L e₀) (L e₁) = -1 ∧ (L e₁ 0 = L e₀ 1 ∧ L e₁ 1 = -(L e₀ 0))) := by
  intro e₀ e₁
  have h0_norm : ‖L e₀‖ ^ 2 = 1 := by
    rw [L.norm_map, norm_sq_plane_rc]; simp [e₀]
  have h1_norm : ‖L e₁‖ ^ 2 = 1 := by
    rw [L.norm_map, norm_sq_plane_rc]; simp [e₁]
  have h01_orth : inner ℝ (L e₀) (L e₁) = 0 := by
    rw [L.inner_map_map, inner_plane_rc]; simp [e₀, e₁]
  rw [norm_sq_plane_rc] at h0_norm h1_norm
  rw [inner_plane_rc] at h01_orth
  have hdet_sq : det2 (L e₀) (L e₁) ^ 2 = 1 := by
    have hlag : (L e₀ 0 * L e₁ 0 + L e₀ 1 * L e₁ 1) ^ 2 + det2 (L e₀) (L e₁) ^ 2 =
        (L e₀ 0 ^ 2 + L e₀ 1 ^ 2) * (L e₁ 0 ^ 2 + L e₁ 1 ^ 2) := by
      dsimp only [det2]; ring
    rw [h01_orth, h0_norm, h1_norm] at hlag; linarith
  have hdet_or : det2 (L e₀) (L e₁) = 1 ∨ det2 (L e₀) (L e₁) = -1 := by
    rcases mul_eq_zero.1 (show (det2 (L e₀) (L e₁) - 1) * (det2 (L e₀) (L e₁) + 1) = 0 by linarith) with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  rcases hdet_or with hpos | hneg
  · left
    refine ⟨hpos, ?_, ?_⟩
    · dsimp only [det2] at hpos
      linear_combination -(L e₁ 0) * h0_norm + (L e₀ 0) * h01_orth - (L e₀ 1) * hpos
    · dsimp only [det2] at hpos
      linear_combination -(L e₁ 1) * h0_norm + (L e₀ 1) * h01_orth + (L e₀ 0) * hpos
  · right
    refine ⟨hneg, ?_, ?_⟩
    · dsimp only [det2] at hneg
      linear_combination -(L e₁ 0) * h0_norm + (L e₀ 0) * h01_orth - (L e₀ 1) * hneg
    · dsimp only [det2] at hneg
      linear_combination -(L e₁ 1) * h0_norm + (L e₀ 1) * h01_orth + (L e₀ 0) * hneg

private lemma det2_linear_comp (L₁ L₂ : Plane ≃ₗᵢ[ℝ] Plane) :
    let e₀ : Plane := EuclideanSpace.single 0 1
    let e₁ : Plane := EuclideanSpace.single 1 1
    det2 ((L₁.trans L₂) e₀) ((L₁.trans L₂) e₁) =
      det2 (L₁ e₀) (L₁ e₁) * det2 (L₂ e₀) (L₂ e₁) := by
  intro e₀ e₁
  have hdecomp : ∀ u : Plane, u = (u 0) • e₀ + (u 1) • e₁ := fun u => by
    apply plane_ext_rc <;> simp [e₀, e₁]
  have hcomp0 : (L₁.trans L₂) e₀ = (L₁ e₀ 0) • L₂ e₀ + (L₁ e₀ 1) • L₂ e₁ := by
    change L₂ (L₁ e₀) = _
    conv_lhs => rw [hdecomp (L₁ e₀)]
    simp only [map_add, map_smul]
  have hcomp1 : (L₁.trans L₂) e₁ = (L₁ e₁ 0) • L₂ e₀ + (L₁ e₁ 1) • L₂ e₁ := by
    change L₂ (L₁ e₁) = _
    conv_lhs => rw [hdecomp (L₁ e₁)]
    simp only [map_add, map_smul]
  rw [hcomp0, hcomp1]
  simp only [det2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma linear_eq_rotVec_of_det_pos {L : Plane ≃ₗᵢ[ℝ] Plane}
    (hdet : det2 (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) = 1) :
    ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ u : Plane, L u = rotVec θ u := by
  set e₀ : Plane := EuclideanSpace.single 0 1
  set e₁ : Plane := EuclideanSpace.single 1 1
  have hcases := linearIsometry_det_eq_one_or_neg_one L
  have hcoords : L e₁ 0 = -(L e₀ 1) ∧ L e₁ 1 = L e₀ 0 := by
    rcases hcases with ⟨_, hc⟩ | ⟨hneg, _⟩
    · exact hc
    · linarith
  have hn0 : ‖L e₀‖ = 1 := by
    rw [L.norm_map]; have hsq : ‖e₀‖ ^ 2 = 1 := by rw [norm_sq_plane_rc]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  have he0_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [norm_sq_plane_rc]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  obtain ⟨α, hα⟩ := exists_rot_angle_between he0_norm hn0
  -- Shift `α` into `[0, 2π)` via `θ := α - ⌊α / (2π)⌋ * (2π)`.
  set k : ℤ := ⌊α / (2 * Real.pi)⌋
  set θ : ℝ := α - (k : ℝ) * (2 * Real.pi)
  have h2pi : 0 < 2 * Real.pi := by positivity
  have hθ_mem : θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
    have hlo : (k : ℝ) ≤ α / (2 * Real.pi) := Int.floor_le _
    have hhi : α / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have h1 := mul_le_mul_of_nonneg_right hlo h2pi.le
    have h2 := mul_lt_mul_of_pos_right hhi h2pi
    rw [div_mul_cancel₀ _ h2pi.ne'] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hrot_eq : rotVec θ e₀ = L e₀ := by
    have hcs : Real.cos θ = Real.cos α ∧ Real.sin θ = Real.sin α := by
      dsimp only [θ]
      have hrew : α - (k : ℝ) * (2 * Real.pi) = α + ((-k : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [hrew, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
      exact ⟨rfl, rfl⟩
    rw [← hα]
    apply plane_ext_rc <;> simp [rotVec, hcs.1, hcs.2]
  have hcos : Real.cos θ = L e₀ 0 := by
    have h := congrArg (fun v : Plane => v 0) hrot_eq
    simpa [rotVec, e₀] using h
  have hsin : Real.sin θ = L e₀ 1 := by
    have h := congrArg (fun v : Plane => v 1) hrot_eq
    simpa [rotVec, e₀] using h
  refine ⟨θ, hθ_mem, fun u => ?_⟩
  have hu : u = (u 0) • e₀ + (u 1) • e₁ := by apply plane_ext_rc <;> simp [e₀, e₁]
  conv_lhs => rw [hu]
  rw [map_add, map_smul, map_smul]
  apply plane_ext_rc <;>
    simp only [rotVec, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, hcos, hsin, hcoords.1, hcoords.2] <;> ring

private lemma rotVec_angle_eq_of_Ico {θ₁ θ₂ : ℝ}
    (h₁ : θ₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) (h₂ : θ₂ ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (heq : ∀ u : Plane, rotVec θ₁ u = rotVec θ₂ u) : θ₁ = θ₂ := by
  have he0 := heq (EuclideanSpace.single 0 1)
  have hcos : Real.cos θ₁ = Real.cos θ₂ := by
    have h := congrArg (fun v : Plane => v 0) he0; simpa [rotVec] using h
  have hsin : Real.sin θ₁ = Real.sin θ₂ := by
    have h := congrArg (fun v : Plane => v 1) he0; simpa [rotVec] using h
  have hd : dist (rotVec (θ₁ - θ₂) (EuclideanSpace.single 0 1)) (EuclideanSpace.single 0 1) = 0 := by
    have hrot : rotVec (θ₁ - θ₂) (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
      apply plane_ext_rc
      · simp [rotVec, Real.cos_sub, hcos, hsin]
        nlinarith [Real.cos_sq_add_sin_sq θ₂]
      · simp [rotVec, Real.sin_sub, hcos, hsin]; ring
    rw [hrot, dist_self]
  rw [dist_rotVec_self] at hd
  have hn : ‖(EuclideanSpace.single 0 (1 : ℝ) : Plane)‖ = 1 := by
    have hsq : ‖(EuclideanSpace.single 0 (1 : ℝ) : Plane)‖ ^ 2 = 1 := by rw [norm_sq_plane_rc]; simp
    nlinarith [norm_nonneg (EuclideanSpace.single 0 (1 : ℝ) : Plane)]
  rw [hn, mul_one] at hd
  have hsin0 : Real.sin ((θ₁ - θ₂) / 2) = 0 := by
    have : |Real.sin ((θ₁ - θ₂) / 2)| = 0 := by linarith
    exact abs_eq_zero.1 this
  have hlo : -Real.pi < (θ₁ - θ₂) / 2 := by linarith [h₁.1, h₂.2]
  have hhi : (θ₁ - θ₂) / 2 < Real.pi := by linarith [h₁.2, h₂.1]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hneg : Real.sin ((θ₁ - θ₂) / 2) < 0 := by
      have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < -((θ₁ - θ₂) / 2)) (by linarith)
      rw [Real.sin_neg] at hpos; linarith
    linarith
  · have hpos := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < (θ₁ - θ₂) / 2) hhi
    linarith

/-- **Universal Constant Stabilizer Cap (`hullIsoCard A ≤ 22`, `∀ n ≥ 3, h n < ⊤`):**
Under `h n < ⊤`, the full point-set ambient isometry stabilizer of EVERY `n`-minimiser `A`
has order at most `22` (rotational subgroup order `≤ 11`, dihedral factor `≤ 2`).
*(Note: this bounds `hullIsoCard A`, the stabilizer of `A` itself, NOT `hullIsoCard (extremePts A)`.)* -/
theorem hullIsoCard_minimiser_le_twenty_two_of_h_lt_top {n : ℕ} (hn : 3 ≤ n)
    (hh : h n < ⊤) {A : Finset Plane} (hA : IsMinimiser n A) :
    hullIsoCard A ≤ 22 := by
  classical
  have hcard : A.card = n := hA.1.1
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hcol : ¬ Collinear ℝ (A : Set Plane) := not_collinear_of_isMinimiser_three hn hA
  set cA : Plane := (A.card : ℝ)⁻¹ • ∑ x ∈ A, x
  set S : Finset (Equiv.Perm A) :=
    Finset.univ.filter (fun σ : Equiv.Perm A =>
      ∃ f : Plane ≃ᵢ Plane, ∀ x : A, (σ x : Plane) = f x.1)
  let pickIso : Equiv.Perm A → Plane ≃ᵢ Plane := fun σ =>
    if hσ : ∃ f : Plane ≃ᵢ Plane, ∀ x : A, (σ x : Plane) = f x.1 then hσ.choose
    else IsometryEquiv.refl Plane
  have hpick_spec : ∀ σ ∈ S, ∀ x : A, (σ x : Plane) = pickIso σ x.1 := fun σ hσ => by
    have hex : ∃ f : Plane ≃ᵢ Plane, ∀ x : A, (σ x : Plane) = f x.1 := (Finset.mem_filter.1 hσ).2
    dsimp only [pickIso]; rw [dite_eq_left hex]; exact hex.choose_spec
  have hpick_inj : Set.InjOn pickIso (S : Set (Equiv.Perm A)) := by
    intro σ₁ h₁ σ₂ h₂ heq
    apply Equiv.ext; intro x; apply Subtype.ext
    rw [hpick_spec σ₁ h₁ x, hpick_spec σ₂ h₂ x, heq]
  set G : Finset (Plane ≃ᵢ Plane) := S.image pickIso
  have hG_card : hullIsoCard A = G.card := (Finset.card_image_of_injOn hpick_inj).symm
  have hG_pres : ∀ f ∈ G, f '' (A : Set Plane) = (A : Set Plane) := by
    intro f hf
    rcases Finset.mem_image.1 hf with ⟨σ, hσ, rfl⟩
    ext y
    constructor
    · rintro ⟨x, hxA, rfl⟩
      rw [← hpick_spec σ hσ ⟨x, hxA⟩]; exact (σ ⟨x, hxA⟩).2
    · intro hyA
      refine ⟨(σ.symm ⟨y, hyA⟩).1, (σ.symm ⟨y, hyA⟩).2, ?_⟩
      rw [← hpick_spec σ hσ (σ.symm ⟨y, hyA⟩)]; simp
  have hmem_G : ∀ f : Plane ≃ᵢ Plane, f '' (A : Set Plane) = (A : Set Plane) → f ∈ G := by
    intro f hf
    have hfA : ∀ x : A, f x.1 ∈ A := fun x => by
      have : f x.1 ∈ f '' (A : Set Plane) := ⟨x.1, x.2, rfl⟩; rwa [hf] at this
    have hfinvA : ∀ y : A, f.symm y.1 ∈ A := fun y => by
      have : y.1 ∈ f '' (A : Set Plane) := by rw [hf]; exact y.2
      rcases this with ⟨x, hxA, hfx⟩
      have : f.symm y.1 = x := by rw [← hfx, f.symm_apply_apply]
      rwa [this]
    let σ : Equiv.Perm A :=
      { toFun := fun x => ⟨f x.1, hfA x⟩
        invFun := fun y => ⟨f.symm y.1, hfinvA y⟩
        left_inv := fun x => Subtype.ext (f.symm_apply_apply x.1)
        right_inv := fun y => Subtype.ext (f.apply_symm_apply y.1) }
    have hσS : σ ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, f, fun _ => rfl⟩
    have hpeq : pickIso σ = f := isometry_eq_of_eq_on_noncollinear_rc hcol fun x hx => by
      have := hpick_spec σ hσS ⟨x, hx⟩; exact this.symm
    rw [← hpeq]; exact Finset.mem_image_of_mem pickIso hσS
  have hG_fix : ∀ f ∈ G, f cA = cA := fun f hf => isometry_fixes_centroid_rcq hAne (hG_pres f hf)
  set e₀ : Plane := EuclideanSpace.single 0 1
  set e₁ : Plane := EuclideanSpace.single 1 1
  let detLin : (Plane ≃ᵢ Plane) → ℝ := fun f =>
    det2 (f.toRealAffineIsometryEquiv.linearIsometryEquiv e₀)
         (f.toRealAffineIsometryEquiv.linearIsometryEquiv e₁)
  set Gpos : Finset (Plane ≃ᵢ Plane) := G.filter (fun f => detLin f = 1)
  set Gneg : Finset (Plane ≃ᵢ Plane) := G.filter (fun f => detLin f = -1)
  have hG_part : G = Gpos ∪ Gneg := by
    ext f
    simp only [Finset.mem_union, Gpos, Gneg, Finset.mem_filter]
    constructor
    · intro hf
      rcases linearIsometry_det_eq_one_or_neg_one f.toRealAffineIsometryEquiv.linearIsometryEquiv with
        ⟨h1, _⟩ | ⟨hm1, _⟩
      · exact Or.inl ⟨hf, h1⟩
      · exact Or.inr ⟨hf, hm1⟩
    · rintro (⟨hf, _⟩ | ⟨hf, _⟩) <;> exact hf
  have hGneg_le : Gneg.card ≤ Gpos.card := by
    rcases Gneg.eq_empty_or_nonempty with hemp | ⟨r₀, hr₀⟩
    · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
    · have hr₀G : r₀ ∈ G := (Finset.mem_filter.1 hr₀).1
      have hr₀det : detLin r₀ = -1 := (Finset.mem_filter.1 hr₀).2
      have hlin_trans : ∀ f g : Plane ≃ᵢ Plane,
          (f.trans g).toRealAffineIsometryEquiv.linearIsometryEquiv =
            f.toRealAffineIsometryEquiv.linearIsometryEquiv.trans
              g.toRealAffineIsometryEquiv.linearIsometryEquiv := fun f g => by
        apply LinearIsometryEquiv.ext; intro v
        have hlin_sub : ∀ (φ : Plane ≃ᵢ Plane) (u : Plane),
            φ.toRealAffineIsometryEquiv.linearIsometryEquiv u = φ u - φ 0 := fun φ u => by
          have hm := φ.toRealAffineIsometryEquiv.map_vadd (0 : Plane) u
          simp only [vadd_eq_add, add_zero] at hm
          change φ u = φ.toRealAffineIsometryEquiv.linearIsometryEquiv u + φ 0 at hm
          exact eq_sub_of_add_eq hm.symm
        have hlin_diff : ∀ (φ : Plane ≃ᵢ Plane) (a b : Plane),
            φ.toRealAffineIsometryEquiv.linearIsometryEquiv (a - b) = φ a - φ b := fun φ a b => by
          rw [map_sub, hlin_sub, hlin_sub]; abel
        rw [hlin_sub (f.trans g) v]
        simp only [LinearIsometryEquiv.trans_apply, hlin_sub f v, hlin_diff g]
        rfl
      have hmap : ∀ f ∈ Gneg, f.trans r₀ ∈ Gpos := by
        intro f hf
        have hfG : f ∈ G := (Finset.mem_filter.1 hf).1
        have hfdet : detLin f = -1 := (Finset.mem_filter.1 hf).2
        have hpres : (f.trans r₀) '' (A : Set Plane) = (A : Set Plane) := by
          change (r₀ ∘ f) '' (A : Set Plane) = (A : Set Plane)
          rw [Set.image_comp, hG_pres f hfG, hG_pres r₀ hr₀G]
        refine Finset.mem_filter.2 ⟨hmem_G _ hpres, ?_⟩
        dsimp only [detLin]
        rw [hlin_trans f r₀, det2_linear_comp]
        change detLin f * detLin r₀ = 1
        rw [hfdet, hr₀det]; norm_num
      have hinj : Set.InjOn (fun f : Plane ≃ᵢ Plane => f.trans r₀) (Gneg : Set (Plane ≃ᵢ Plane)) := by
        intro f₁ _ f₂ _ heq
        apply IsometryEquiv.ext; intro x
        exact r₀.injective (congrArg (fun h : Plane ≃ᵢ Plane => h x) heq)
      calc Gneg.card = (Gneg.image (fun f => f.trans r₀)).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Gpos.card := Finset.card_le_card fun g hg => by
            rcases Finset.mem_image.1 hg with ⟨f, hf, rfl⟩; exact hmap f hf
  have hG_le2 : G.card ≤ 2 * Gpos.card := by
    rw [hG_part]
    have hu := Finset.card_union_le Gpos Gneg
    omega
  -- Prove `Gpos.card ≤ 11` by minimal positive rotation angle!
  have hGpos_le : Gpos.card ≤ 11 := by
    by_contra hgt11
    have hm12 : 12 ≤ Gpos.card := by omega
    -- Associate each `f ∈ Gpos` with its unique angle `ang f ∈ [0, 2π)` such that `f = rotIso cA (ang f)`.
    have hex_ang : ∀ f ∈ Gpos, ∃ θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), f = rotIso cA θ := by
      intro f hf
      have hfG : f ∈ G := (Finset.mem_filter.1 hf).1
      have hfdet : detLin f = 1 := (Finset.mem_filter.1 hf).2
      obtain ⟨θ, hθ_mem, hθ_eq⟩ := linear_eq_rotVec_of_det_pos hfdet
      refine ⟨θ, hθ_mem, ?_⟩
      apply IsometryEquiv.ext; intro x
      have hfx : f x = f.toRealAffineIsometryEquiv.linearIsometryEquiv (x - cA) + cA := by
        have h := f.toRealAffineIsometryEquiv.map_vadd cA (x - cA)
        simp only [vadd_eq_add, sub_add_cancel] at h
        change f x = f.toRealAffineIsometryEquiv.linearIsometryEquiv (x - cA) + f cA at h
        rw [hG_fix f hfG] at h; exact h
      rw [hfx, hθ_eq (x - cA), add_comm]; rfl
    let ang : (Plane ≃ᵢ Plane) → ℝ := fun f =>
      if hf : f ∈ Gpos then (hex_ang f hf).choose else 0
    have hang_spec : ∀ f ∈ Gpos, ang f ∈ Set.Ico (0 : ℝ) (2 * Real.pi) ∧ f = rotIso cA (ang f) :=
      fun f hf => by dsimp only [ang]; rw [dite_eq_left hf]; exact (hex_ang f hf).choose_spec
    have hang_inj : Set.InjOn ang (Gpos : Set (Plane ≃ᵢ Plane)) := by
      intro f₁ h₁ f₂ h₂ heq
      rw [(hang_spec f₁ h₁).2, (hang_spec f₂ h₂).2, heq]
    -- Closure of `rotIso cA θ` in `Gpos` under angle addition and negation mod `2π`.
    have hrot_in_Gpos : ∀ θ : ℝ, (rotIso cA θ) '' (A : Set Plane) = (A : Set Plane) → rotIso cA θ ∈ Gpos := by
      intro θ hpres
      refine Finset.mem_filter.2 ⟨hmem_G _ hpres, ?_⟩
      have hlin_rot : ∀ u : Plane, (rotIso cA θ).toRealAffineIsometryEquiv.linearIsometryEquiv u = rotVec θ u := by
        intro u
        have h := (rotIso cA θ).toRealAffineIsometryEquiv.map_vadd cA u
        simp only [vadd_eq_add] at h
        change rotIso cA θ (u + cA) =
          (rotIso cA θ).toRealAffineIsometryEquiv.linearIsometryEquiv u + rotIso cA θ cA at h
        have h1 : rotIso cA θ (u + cA) = cA + rotVec θ u := by
          change cA + rotVec θ ((u + cA) - cA) = cA + rotVec θ u
          rw [add_sub_cancel_right]
        have h2 : rotIso cA θ cA = cA := by
          change cA + rotVec θ (cA - cA) = cA
          rw [sub_self]
          have h0 : rotVec θ 0 = 0 := by apply plane_ext_rc <;> simp [rotVec]
          rw [h0, add_zero]
        rw [h1, h2] at h
        have h3 := eq_sub_of_add_eq h.symm
        simpa [add_sub_cancel_left] using h3
      dsimp only [detLin]
      rw [hlin_rot e₀, hlin_rot e₁]
      simp [det2, rotVec, e₀, e₁]
      have hsc := Real.sin_sq_add_cos_sq θ
      linarith
    have hGpos_sub : ∀ {θ₁ θ₂ : ℝ},
        (rotIso cA θ₁) '' (A : Set Plane) = (A : Set Plane) →
        (rotIso cA θ₂) '' (A : Set Plane) = (A : Set Plane) →
        (rotIso cA (θ₁ - θ₂)) '' (A : Set Plane) = (A : Set Plane) := by
      intro θ₁ θ₂ h1 h2
      have hinv : (rotIso cA (-θ₂)) '' (A : Set Plane) = (A : Set Plane) := by
        have hsymm : rotIso cA (-θ₂) = (rotIso cA θ₂).symm := by
          apply IsometryEquiv.ext; intro x; rfl
        rw [hsymm]
        ext y
        constructor
        · rintro ⟨x, hxA, rfl⟩
          have hx' : x ∈ (rotIso cA θ₂) '' (A : Set Plane) := by rw [h2]; exact hxA
          rcases hx' with ⟨w, hwA, hfw⟩
          rw [← hfw, (rotIso cA θ₂).symm_apply_apply]; exact hwA
        · intro hyA
          have hmem : rotIso cA θ₂ y ∈ (rotIso cA θ₂) '' (A : Set Plane) := ⟨y, hyA, rfl⟩
          rw [h2] at hmem
          exact ⟨rotIso cA θ₂ y, hmem, (rotIso cA θ₂).symm_apply_apply y⟩
      have hcomp : rotIso cA (θ₁ - θ₂) = (rotIso cA (-θ₂)).trans (rotIso cA θ₁) := by
        apply IsometryEquiv.ext; intro x
        change cA + rotVec (θ₁ - θ₂) (x - cA) = cA + rotVec θ₁ ((cA + rotVec (-θ₂) (x - cA)) - cA)
        rw [add_sub_cancel_left, ← rotVec_add, sub_eq_add_neg]
      rw [hcomp]
      change ((rotIso cA θ₁) ∘ (rotIso cA (-θ₂))) '' (A : Set Plane) = (A : Set Plane)
      rw [Set.image_comp, hinv, h1]
    set Θ : Finset ℝ := Gpos.image ang
    have hΘ_card : Θ.card = Gpos.card := Finset.card_image_of_injOn hang_inj
    have h0_mem : (0 : ℝ) ∈ Θ := by
      have hid_pres : (rotIso cA 0) '' (A : Set Plane) = (A : Set Plane) := by
        have hid : rotIso cA 0 = IsometryEquiv.refl Plane := by
          apply IsometryEquiv.ext; intro x
          change cA + rotVec 0 (x - cA) = x
          rw [rotVec_zero, add_sub_cancel]
        rw [hid]; exact Set.image_id _
      have hidG : rotIso cA 0 ∈ Gpos := hrot_in_Gpos 0 hid_pres
      have h0eq : ang (rotIso cA 0) = 0 := by
        have hs := hang_spec (rotIso cA 0) hidG
        refine (rotVec_angle_eq_of_Ico hs.1 ⟨le_rfl, by positivity⟩ fun u => ?_)
        have h := congrArg (fun φ : Plane ≃ᵢ Plane => φ (cA + u) - cA) hs.2.symm
        simpa [rotIso, add_sub_cancel_left] using h
      exact h0eq ▸ Finset.mem_image_of_mem ang hidG
    set Θpos : Finset ℝ := Θ.erase 0
    have hΘpos_ne : Θpos.Nonempty := Finset.card_pos.1 (by
      have h1 := Finset.card_erase_add_one h0_mem
      change 0 < (Θ.erase 0).card
      omega)
    set θ₀ : ℝ := Θpos.min' hΘpos_ne
    have hθ₀_mem : θ₀ ∈ Θpos := Finset.min'_mem Θpos hΘpos_ne
    have hθ₀_pos : 0 < θ₀ := by
      have hne0 : θ₀ ≠ 0 := (Finset.mem_erase.1 hθ₀_mem).1
      rcases Finset.mem_image.1 (Finset.mem_erase.1 hθ₀_mem).2 with ⟨f, hf, hfeq⟩
      have hge0 : 0 ≤ θ₀ := hfeq ▸ (hang_spec f hf).1.1
      exact lt_of_le_of_ne hge0 hne0.symm
    have hθ₀_pres : (rotIso cA θ₀) '' (A : Set Plane) = (A : Set Plane) := by
      rcases Finset.mem_image.1 (Finset.mem_erase.1 hθ₀_mem).2 with ⟨f, hf, hfeq⟩
      have hf_eq := (hang_spec f hf).2
      rw [hfeq] at hf_eq
      rw [← hf_eq]
      exact hG_pres f (Finset.mem_filter.1 hf).1
    have hrot_iter_pres : ∀ k : ℕ, (rotIso cA ((k : ℝ) * θ₀)) '' (A : Set Plane) = (A : Set Plane) := by
      intro k
      induction k with
      | zero =>
        have hid : rotIso cA ((0 : ℕ) * θ₀) = IsometryEquiv.refl Plane := by
          apply IsometryEquiv.ext; intro x
          change cA + rotVec (((0 : ℕ) : ℝ) * θ₀) (x - cA) = x
          rw [Nat.cast_zero, zero_mul, rotVec_zero, add_sub_cancel]
        rw [hid]; exact Set.image_id _
      | succ k ih =>
        have hstep : rotIso cA (((k + 1 : ℕ) : ℝ) * θ₀) =
            (rotIso cA ((k : ℝ) * θ₀)).trans (rotIso cA θ₀) := by
          apply IsometryEquiv.ext; intro x
          change cA + rotVec (((k + 1 : ℕ) : ℝ) * θ₀) (x - cA) =
            cA + rotVec θ₀ ((cA + rotVec ((k : ℝ) * θ₀) (x - cA)) - cA)
          rw [add_sub_cancel_left, ← rotVec_add]; congr 2; push_cast; ring
        rw [hstep]
        change ((rotIso cA θ₀) ∘ (rotIso cA ((k : ℝ) * θ₀))) '' (A : Set Plane) = (A : Set Plane)
        rw [Set.image_comp, ih, hθ₀_pres]
    -- Every `φ ∈ Θ` and `2π` itself is an integer multiple of `θ₀` (by Euclidean division remainder `< θ₀`)!
    have hdiv_θ₀ : ∀ α : ℝ, 0 ≤ α → (rotIso cA α) '' (A : Set Plane) = (A : Set Plane) →
        ∃ k : ℕ, α = (k : ℝ) * θ₀ := by
      intro α hα0 hα_pres
      set k : ℕ := Nat.floor (α / θ₀)
      set rem : ℝ := α - (k : ℝ) * θ₀
      have hrem_nn : 0 ≤ rem := by
        have h1 : (k : ℝ) ≤ α / θ₀ := Nat.floor_le (div_nonneg hα0 hθ₀_pos.le)
        have h2 := mul_le_mul_of_nonneg_right h1 hθ₀_pos.le
        rw [div_mul_cancel₀ _ hθ₀_pos.ne'] at h2
        dsimp only [rem]; linarith
      have hrem_lt : rem < θ₀ := by
        have h1 : α / θ₀ < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 := mul_lt_mul_of_pos_right h1 hθ₀_pos
        rw [div_mul_cancel₀ _ hθ₀_pos.ne'] at h2
        dsimp only [rem]; linarith
      have hrem_lt2pi : rem < 2 * Real.pi := by
        rcases Finset.mem_image.1 (Finset.mem_erase.1 hθ₀_mem).2 with ⟨f, hf, hfeq⟩
        have hlt2 := (hang_spec f hf).1.2
        rw [hfeq] at hlt2; linarith
      have hrem_pres : (rotIso cA rem) '' (A : Set Plane) = (A : Set Plane) :=
        hGpos_sub hα_pres (hrot_iter_pres k)
      have hremG : rotIso cA rem ∈ Gpos := hrot_in_Gpos rem hrem_pres
      have hang_rem : ang (rotIso cA rem) = rem := by
        have hs := hang_spec (rotIso cA rem) hremG
        refine rotVec_angle_eq_of_Ico hs.1 ⟨hrem_nn, hrem_lt2pi⟩ fun u => ?_
        have h := congrArg (fun φ : Plane ≃ᵢ Plane => φ (cA + u) - cA) hs.2.symm
        simpa [rotIso, add_sub_cancel_left] using h
      have hrem0 : rem = 0 := by
        by_contra hne0
        have hrem_in : rem ∈ Θpos := Finset.mem_erase.2 ⟨hne0, hang_rem ▸ Finset.mem_image_of_mem ang hremG⟩
        have hmin := Finset.min'_le Θpos rem hrem_in
        linarith
      exact ⟨k, by linarith⟩
    have h2pi_pres : (rotIso cA (2 * Real.pi)) '' (A : Set Plane) = (A : Set Plane) := by
      have hid : rotIso cA (2 * Real.pi) = IsometryEquiv.refl Plane := by
        apply IsometryEquiv.ext; intro x
        change cA + rotVec (2 * Real.pi) (x - cA) = x
        rw [rotVec_two_pi, add_sub_cancel]
      rw [hid]; exact Set.image_id _
    obtain ⟨M, hM_eq⟩ := hdiv_θ₀ (2 * Real.pi) (by positivity) h2pi_pres
    -- Show `Θ = (Finset.range M).image (fun k => (k : ℝ) * θ₀)`, hence `M = Θ.card = Gpos.card ≥ 12`!
    have hΘ_eq : Θ = (Finset.range M).image (fun k : ℕ => (k : ℝ) * θ₀) := by
      ext φ
      simp only [Finset.mem_image, Finset.mem_range]
      constructor
      · intro hφ
        rcases Finset.mem_image.1 hφ with ⟨f, hf, rfl⟩
        have hpres : (rotIso cA (ang f)) '' (A : Set Plane) = (A : Set Plane) := by
          rw [← (hang_spec f hf).2]; exact hG_pres f (Finset.mem_filter.1 hf).1
        obtain ⟨k, hk_eq⟩ := hdiv_θ₀ (ang f) (hang_spec f hf).1.1 hpres
        have hkM : k < M := by
          have hlt2 := (hang_spec f hf).1.2
          rw [hk_eq, hM_eq] at hlt2
          have : (k : ℝ) < (M : ℝ) := lt_of_mul_lt_mul_right hlt2 hθ₀_pos.le
          exact_mod_cast this
        exact ⟨k, hkM, hk_eq.symm⟩
      · rintro ⟨k, hkM, rfl⟩
        have hlt2 : (k : ℝ) * θ₀ < 2 * Real.pi := by
          rw [hM_eq]
          exact mul_lt_mul_of_pos_right (by exact_mod_cast hkM) hθ₀_pos
        have hGmem : rotIso cA ((k : ℝ) * θ₀) ∈ Gpos := hrot_in_Gpos _ (hrot_iter_pres k)
        have hang_k : ang (rotIso cA ((k : ℝ) * θ₀)) = (k : ℝ) * θ₀ := by
          have hs := hang_spec _ hGmem
          refine rotVec_angle_eq_of_Ico hs.1 ⟨by positivity, hlt2⟩ fun u => ?_
          have h := congrArg (fun ψ : Plane ≃ᵢ Plane => ψ (cA + u) - cA) hs.2.symm
          simpa [rotIso, add_sub_cancel_left] using h
        exact hang_k ▸ Finset.mem_image_of_mem ang hGmem
    have hM_card : M = Gpos.card := by
      have hinj : Set.InjOn (fun k : ℕ => (k : ℝ) * θ₀) (Finset.range M : Set ℕ) := by
        intro a _ b _ heq
        exact_mod_cast mul_right_cancel₀ hθ₀_pos.ne' heq
      have hc : Θ.card = M := by
        rw [hΘ_eq, Finset.card_image_of_injOn hinj, Finset.card_range]
      omega
    have hM12 : 12 ≤ M := by omega
    have hθ₀_eq : 2 * Real.pi / (M : ℝ) = θ₀ := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
      rw [hM_eq, mul_div_cancel_left₀ _ hM_pos.ne']
    have hcm : IsCmSymmetric M cA A := by
      intro x hx
      rw [hθ₀_eq]
      have hmem : rotIso cA θ₀ x ∈ (rotIso cA θ₀) '' (A : Set Plane) := ⟨x, hx, rfl⟩
      rw [hθ₀_pres] at hmem
      exact hmem
    exact not_isCmSymmetric_of_twelve_le_of_h_lt_top hn hM12 hh hA hcm
  omega

/-! ### 6. Unconditional Dominant-Grain Stabilizer Cap (`hullIsoCard A ≤ 12`, Zero `h n < ⊤`) -/

/-- **Unconditional Dominant-Grain Stabilizer Cap (`hullIsoCard A ≤ 12`, Zero `h n < ⊤`):**
Whenever `A` is non-collinear and contains an `A₂`-embeddable subset `K₀ ⊆ A` covering strictly
more than half of `unitTriangles A` (`(unitTriangles A).card < 2 * (unitTriangles K₀).card`),
the ambient point-set stabilizer satisfies `hullIsoCard A ≤ 12` unconditionally. -/
theorem hullIsoCard_le_twelve_of_gt_half_unitTriangles {A K₀ : Finset Plane}
    (hncol : ¬ Collinear ℝ (A : Set Plane))
    (hK₀_sub : K₀ ⊆ A) (hK₀_a2 : IsTriangularLatticeSubset K₀)
    (hgt : (unitTriangles A).card < 2 * (unitTriangles K₀).card) :
    hullIsoCard A ≤ 12 := by
  classical
  have hAne : A.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.1 hemp] at hncol
    exact hncol (by simp [collinear_empty])
  set cA : Plane := (A.card : ℝ)⁻¹ • ∑ x ∈ A, x
  obtain ⟨φ₀, hφ₀⟩ := hK₀_a2
  set S : Finset (Equiv.Perm A) :=
    Finset.univ.filter (fun σ : Equiv.Perm A =>
      ∃ f : Plane ≃ᵢ Plane, ∀ x : A, (σ x : Plane) = f x.1)
  let pickIso : Equiv.Perm A → Plane ≃ᵢ Plane := fun σ =>
    if hσ : ∃ f : Plane ≃ᵢ Plane, ∀ x : A, (σ x : Plane) = f x.1 then hσ.choose
    else IsometryEquiv.refl Plane
  have hpick_spec : ∀ σ ∈ S, ∀ x : A, (σ x : Plane) = pickIso σ x.1 := fun σ hσ => by
    have hex : ∃ f : Plane ≃ᵢ Plane, ∀ x : A, (σ x : Plane) = f x.1 := (Finset.mem_filter.1 hσ).2
    dsimp only [pickIso]; rw [dite_eq_left hex]; exact hex.choose_spec
  have hpick_inj : Set.InjOn pickIso (S : Set (Equiv.Perm A)) := by
    intro σ₁ h₁ σ₂ h₂ heq
    apply Equiv.ext; intro x; apply Subtype.ext
    rw [hpick_spec σ₁ h₁ x, hpick_spec σ₂ h₂ x, heq]
  set G : Finset (Plane ≃ᵢ Plane) := S.image pickIso
  have hG_pres : ∀ f ∈ G, f '' (A : Set Plane) = (A : Set Plane) := by
    intro f hf
    rcases Finset.mem_image.1 hf with ⟨σ, hσ, rfl⟩
    ext y
    constructor
    · rintro ⟨x, hxA, rfl⟩
      rw [← hpick_spec σ hσ ⟨x, hxA⟩]; exact (σ ⟨x, hxA⟩).2
    · intro hyA
      refine ⟨(σ.symm ⟨y, hyA⟩).1, (σ.symm ⟨y, hyA⟩).2, ?_⟩
      rw [← hpick_spec σ hσ (σ.symm ⟨y, hyA⟩)]; simp
  have hG_fix : ∀ f ∈ G, f cA = cA := fun f hf => isometry_fixes_centroid_rcq hAne (hG_pres f hf)
  let conjLin : (Plane ≃ᵢ Plane) → (Plane ≃ₗᵢ[ℝ] Plane) := fun f =>
    (φ₀.symm.toRealAffineIsometryEquiv.linearIsometryEquiv.trans
      f.toRealAffineIsometryEquiv.linearIsometryEquiv).trans
      φ₀.toRealAffineIsometryEquiv.linearIsometryEquiv
  have hex_pq : ∀ f ∈ G, ∃ pq ∈ a2BasisPairs_rcq,
      conjLin f (a2Vec (1, 0)) = a2Vec pq.1 ∧
      conjLin f (a2Vec (0, 1)) = a2Vec pq.2 := by
    intro f hf
    set imgT₀ : Finset (Finset Plane) := (unitTriangles K₀).image (Finset.image f)
    have himgT₀_card : imgT₀.card = (unitTriangles K₀).card :=
      Finset.card_image_of_injective _ fun _ _ heq => Finset.image_injective f.injective heq
    have himgT₀_sub : imgT₀ ⊆ unitTriangles A := by
      intro t' ht'
      rcases Finset.mem_image.1 ht' with ⟨t, ht, rfl⟩
      exact image_unitTriangle_mem_rcq (hG_pres f hf) (unitTriangles_mono_rcq hK₀_sub ht)
    have hT₀_sub : unitTriangles K₀ ⊆ unitTriangles A := unitTriangles_mono_rcq hK₀_sub
    have hinter_ne : (imgT₀ ∩ unitTriangles K₀).Nonempty := by
      by_contra hnot
      have hdisj : Disjoint imgT₀ (unitTriangles K₀) := Finset.disjoint_iff_inter_eq_empty.2
        (Finset.not_nonempty_iff_eq_empty.1 hnot)
      have hu := Finset.card_le_card (Finset.union_subset himgT₀_sub hT₀_sub)
      rw [Finset.card_union_of_disjoint hdisj, himgT₀_card] at hu
      omega
    obtain ⟨t', ht'⟩ := hinter_ne
    rcases Finset.mem_image.1 (Finset.mem_inter.1 ht').1 with ⟨t, htK₀, rfl⟩
    have htK₀' : t.image f ∈ unitTriangles K₀ := (Finset.mem_inter.1 ht').2
    set h : Plane ≃ᵢ Plane := (φ₀.symm.trans f).trans φ₀
    set τ : Finset Plane := t.image φ₀
    have ht_sub : t ⊆ K₀ := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 htK₀).1).1
    have ht_card : t.card = 3 := (Finset.mem_powersetCard.1 (Finset.mem_filter.1 htK₀).1).2
    have ht_dist : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → dist x y = 1 := (Finset.mem_filter.1 htK₀).2
    have hτ_card : τ.card = 3 := by rw [Finset.card_image_of_injective _ φ₀.injective, ht_card]
    have hτ_dist : ∀ u ∈ τ, ∀ v ∈ τ, u ≠ v → dist u v = 1 := by
      intro u hu v hv huv
      rcases Finset.mem_image.1 hu with ⟨x, hxt, rfl⟩
      rcases Finset.mem_image.1 hv with ⟨y, hyt, rfl⟩
      rw [φ₀.dist_eq]
      exact ht_dist x hxt y hyt fun he => huv (congrArg φ₀ he)
    have hτ_a2 : (τ : Set Plane) ⊆ a2Lattice := by
      intro u hu; rcases Finset.mem_image.1 hu with ⟨x, hxt, rfl⟩
      exact hφ₀ ⟨x, ht_sub hxt, rfl⟩
    have himg_a2 : h '' (τ : Set Plane) ⊆ a2Lattice := by
      intro w hw; rcases hw with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.1 hu with ⟨x, hxt, rfl⟩
      have hx_K₀ : f x ∈ K₀ :=
        (Finset.mem_powersetCard.1 (Finset.mem_filter.1 htK₀').1).1 (Finset.mem_image_of_mem f hxt)
      have hsimp : h (φ₀ x) = φ₀ (f x) := by
        change φ₀ (f (φ₀.symm (φ₀ x))) = φ₀ (f x); rw [φ₀.symm_apply_apply]
      rw [hsimp]; exact hφ₀ ⟨f x, hx_K₀, rfl⟩
    obtain ⟨pq, hpq, h1, h2⟩ := linear_maps_e1_e2_to_a2BasisPairs_rcq hτ_card hτ_dist hτ_a2 himg_a2
    have hlin_comp : ∀ v : Plane, h.toRealAffineIsometryEquiv.linearIsometryEquiv v = conjLin f v := by
      intro v
      have hlin_sub : ∀ (φ : Plane ≃ᵢ Plane) (u : Plane),
          φ.toRealAffineIsometryEquiv.linearIsometryEquiv u = φ u - φ 0 := fun φ u => by
        have hm := φ.toRealAffineIsometryEquiv.map_vadd (0 : Plane) u
        simp only [vadd_eq_add, add_zero] at hm
        change φ u = φ.toRealAffineIsometryEquiv.linearIsometryEquiv u + φ 0 at hm
        exact eq_sub_of_add_eq hm.symm
      have hlin_diff : ∀ (φ : Plane ≃ᵢ Plane) (a b : Plane),
          φ.toRealAffineIsometryEquiv.linearIsometryEquiv (a - b) = φ a - φ b := fun φ a b => by
        rw [map_sub, hlin_sub, hlin_sub]; abel
      dsimp only [conjLin, LinearIsometryEquiv.trans_apply]
      rw [hlin_sub h v, hlin_sub φ₀.symm v, hlin_diff f, hlin_diff φ₀]
      rfl
    exact ⟨pq, hpq, by rwa [← hlin_comp], by rwa [← hlin_comp]⟩
  rcases G.eq_empty_or_nonempty with hGemp | ⟨f₀, hf₀⟩
  · have : hullIsoCard A = G.card := (Finset.card_image_of_injOn hpick_inj).symm
    rw [this, hGemp, Finset.card_empty]; omega
  · obtain ⟨pq₀, _, _, _⟩ := hex_pq f₀ hf₀
    let encode : (Plane ≃ᵢ Plane) → ((ℤ × ℤ) × (ℤ × ℤ)) := fun f =>
      if hf : f ∈ G then (hex_pq f hf).choose else pq₀
    have henc_spec : ∀ f ∈ G, encode f ∈ a2BasisPairs_rcq ∧
        conjLin f (a2Vec (1, 0)) = a2Vec (encode f).1 ∧
        conjLin f (a2Vec (0, 1)) = a2Vec (encode f).2 := fun f hf => by
      dsimp only [encode]; rw [dite_eq_left hf]; exact (hex_pq f hf).choose_spec
    have henc_inj : Set.InjOn encode (G : Set (Plane ≃ᵢ Plane)) := by
      intro f₁ h1 f₂ h2 heq
      obtain ⟨_, h1a, h1b⟩ := henc_spec f₁ (Finset.mem_coe.1 h1)
      obtain ⟨_, h2a, h2b⟩ := henc_spec f₂ (Finset.mem_coe.1 h2)
      rw [heq] at h1a h1b
      have hL_eq : conjLin f₁ = conjLin f₂ :=
        linearIsometry_eq_of_eq_on_e1_e2_rcq (h1a.trans h2a.symm) (h1b.trans h2b.symm)
      have hflin_eq : f₁.toRealAffineIsometryEquiv.linearIsometryEquiv =
          f₂.toRealAffineIsometryEquiv.linearIsometryEquiv := by
        apply LinearIsometryEquiv.ext; intro v
        have hcomp := congrArg (fun (L : Plane ≃ₗᵢ[ℝ] Plane) =>
          L (φ₀.toRealAffineIsometryEquiv.linearIsometryEquiv v)) hL_eq
        dsimp only [conjLin, LinearIsometryEquiv.trans_apply] at hcomp
        have hφ_inv : φ₀.symm.toRealAffineIsometryEquiv.linearIsometryEquiv
            (φ₀.toRealAffineIsometryEquiv.linearIsometryEquiv v) = v := by
          have hlin_sub : ∀ (φ : Plane ≃ᵢ Plane) (u : Plane),
              φ.toRealAffineIsometryEquiv.linearIsometryEquiv u = φ u - φ 0 := fun φ u => by
            have hm := φ.toRealAffineIsometryEquiv.map_vadd (0 : Plane) u
            simp only [vadd_eq_add, add_zero] at hm
            change φ u = φ.toRealAffineIsometryEquiv.linearIsometryEquiv u + φ 0 at hm
            exact eq_sub_of_add_eq hm.symm
          have hlin_diff : ∀ (φ : Plane ≃ᵢ Plane) (a b : Plane),
              φ.toRealAffineIsometryEquiv.linearIsometryEquiv (a - b) = φ a - φ b := fun φ a b => by
            rw [map_sub, hlin_sub, hlin_sub]; abel
          rw [hlin_sub φ₀ v, hlin_diff φ₀.symm, φ₀.symm_apply_apply, φ₀.symm_apply_apply, sub_zero]
        rw [hφ_inv] at hcomp
        exact φ₀.toRealAffineIsometryEquiv.linearIsometryEquiv.injective hcomp
      exact isometry_eq_of_linear_and_fixed_rcq
        (hG_fix f₁ (Finset.mem_coe.1 h1)) (hG_fix f₂ (Finset.mem_coe.1 h2)) hflin_eq
    calc hullIsoCard A = G.card := (Finset.card_image_of_injOn hpick_inj).symm
      _ = (G.image encode).card := (Finset.card_image_of_injOn henc_inj).symm
      _ ≤ a2BasisPairs_rcq.card := Finset.card_le_card fun z hz => by
          rcases Finset.mem_image.1 hz with ⟨f, hf, rfl⟩; exact (henc_spec f hf).1
      _ = 12 := card_a2BasisPairs_rcq

end Erdos103
