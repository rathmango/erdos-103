module

public import Mathlib.Algebra.EuclideanDomain.Basic
public import Mathlib.Algebra.EuclideanDomain.Field
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Factorization.PrimePow
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic

/-!
# Erdős Problem 103 — Eisenstein Integers & Divisor Bounds for `A₂`

Self-contained `sorry`-free formalization of the ring of Eisenstein integers
`ℤ[ζ]` (`ζ = (1 + i√3)/2`, `ζ² = ζ - 1`) whose algebraic norm
`N(a + bζ) = a² + ab + b²` coincides identically with the squared Euclidean norm
`‖a e₁ + b e₂‖²` on the unit triangular lattice `A₂`.

Main results:
1. `EisensteinInt` equipped with `CommRing`, `IsDomain`, and `EuclideanDomain`
   (pure integer Euclidean division `N(r) ≤ 3/4 · N(w) < N(w)`).
2. Exact unit classification: `IsUnit z ↔ natNorm z = 1`, with exactly `6` units.
3. Uniform representation bound (no quadratic reciprocity or mod-3 split needed):
   `∀ M > 0, (normFinset M).card ≤ 6 * M.divisors.card`.
4. Elementary divisor power bounds:
   - `card_divisors_pow_nine_le` / `card_normFinset_pow_nine_le`:
     `∀ M > 0, M.divisors.card ^ 9 ≤ (14 ^ 9) ^ 256 * M` and
     `(normFinset M).card ^ 9 ≤ 6 ^ 9 * (14 ^ 9) ^ 256 * M`.
   - `exists_card_divisors_pow_le` / `exists_card_normFinset_pow_le`:
     symbolic arbitrary-exponent power bounds `∀ r : ℕ, ∃ C ≥ 1, ∀ M > 0, (normFinset M).card ^ r ≤ C * M`
     (used with `r = 250` in `Erdos103/DefectBridge.lean`).
-/

@[expose] public section

namespace Erdos103

/-- The ring of Eisenstein integers `ℤ[ζ]` with `ζ² = ζ - 1`, represented by coordinates `(re, im)`
corresponding to `re + im * ζ`. Its norm `re² + re * im + im²` matches the squared Euclidean length
in the triangular lattice `A₂ = ℤ e₁ + ℤ e₂`. -/
@[ext]
structure EisensteinInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq

namespace EisensteinInt

instance : Zero EisensteinInt := ⟨⟨0, 0⟩⟩
instance : One EisensteinInt := ⟨⟨1, 0⟩⟩
instance : Add EisensteinInt := ⟨fun z w => ⟨z.re + w.re, z.im + w.im⟩⟩
instance : Neg EisensteinInt := ⟨fun z => ⟨-z.re, -z.im⟩⟩
instance : Sub EisensteinInt := ⟨fun z w => ⟨z.re - w.re, z.im - w.im⟩⟩
instance : Mul EisensteinInt :=
  ⟨fun z w => ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re + z.im * w.im⟩⟩

@[simp] lemma zero_re : (0 : EisensteinInt).re = 0 := rfl
@[simp] lemma zero_im : (0 : EisensteinInt).im = 0 := rfl
@[simp] lemma one_re : (1 : EisensteinInt).re = 1 := rfl
@[simp] lemma one_im : (1 : EisensteinInt).im = 0 := rfl
@[simp] lemma add_re (z w : EisensteinInt) : (z + w).re = z.re + w.re := rfl
@[simp] lemma add_im (z w : EisensteinInt) : (z + w).im = z.im + w.im := rfl
@[simp] lemma neg_re (z : EisensteinInt) : (-z).re = -z.re := rfl
@[simp] lemma neg_im (z : EisensteinInt) : (-z).im = -z.im := rfl
@[simp] lemma sub_re (z w : EisensteinInt) : (z - w).re = z.re - w.re := rfl
@[simp] lemma sub_im (z w : EisensteinInt) : (z - w).im = z.im - w.im := rfl
@[simp] lemma mul_re (z w : EisensteinInt) :
    (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] lemma mul_im (z w : EisensteinInt) :
    (z * w).im = z.re * w.im + z.im * w.re + z.im * w.im := rfl

instance : CommRing EisensteinInt where
  add := (· + ·)
  add_assoc a b c := by ext <;> simp <;> ring
  zero := 0
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  neg := Neg.neg
  sub := (· - ·)
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp <;> ring
  mul := (· * ·)
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one := 1
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring

@[simp] lemma natCast_re (n : ℕ) : ((n : EisensteinInt)).re = (n : ℤ) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih]

@[simp] lemma natCast_im (n : ℕ) : ((n : EisensteinInt)).im = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih]

@[simp] lemma intCast_re (n : ℤ) : ((n : EisensteinInt)).re = n := by
  cases n with
  | ofNat k => simp
  | negSucc k => simp [Int.negSucc_eq]

@[simp] lemma intCast_im (n : ℤ) : ((n : EisensteinInt)).im = 0 := by
  cases n with
  | ofNat k => simp
  | negSucc k => simp

/-- Complex conjugation on `ℤ[ζ]`: `conj (a + bζ) = (a + b) - bζ`. -/
def conj : EisensteinInt →+* EisensteinInt where
  toFun z := ⟨z.re + z.im, -z.im⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp <;> ring

@[simp] lemma conj_re (z : EisensteinInt) : (conj z).re = z.re + z.im := rfl
@[simp] lemma conj_im (z : EisensteinInt) : (conj z).im = -z.im := rfl

@[simp] lemma conj_conj (z : EisensteinInt) : conj (conj z) = z := by
  ext <;> simp

@[simp] lemma conj_natCast (n : ℕ) : conj (n : EisensteinInt) = n := by
  ext <;> simp

/-- Integer-valued norm `N(a + bζ) = a² + ab + b²`. -/
def normSq (z : EisensteinInt) : ℤ :=
  z.re * z.re + z.re * z.im + z.im * z.im

lemma normSq_nonneg (z : EisensteinInt) : 0 ≤ normSq z := by
  unfold normSq
  have h : 4 * (z.re * z.re + z.re * z.im + z.im * z.im) =
      (2 * z.re + z.im) ^ 2 + 3 * z.im ^ 2 := by ring
  nlinarith

lemma normSq_eq_zero {z : EisensteinInt} : normSq z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    have h : (2 * z.re + z.im) ^ 2 + 3 * z.im ^ 2 = 0 := by
      unfold normSq at hz; linarith
    have him : z.im = 0 := by nlinarith
    have hre : z.re = 0 := by nlinarith
    exact EisensteinInt.ext hre him
  · rintro rfl; simp [normSq]

lemma normSq_mul (z w : EisensteinInt) : normSq (z * w) = normSq z * normSq w := by
  simp only [normSq, mul_re, mul_im]
  ring

lemma normSq_conj (z : EisensteinInt) : normSq (conj z) = normSq z := by
  simp only [normSq, conj_re, conj_im]
  ring

@[simp] lemma normSq_one : normSq 1 = 1 := by simp [normSq]
@[simp] lemma normSq_zero : normSq 0 = 0 := by simp [normSq]

lemma normSq_natCast (n : ℕ) : normSq (n : EisensteinInt) = (n : ℤ) ^ 2 := by
  simp [normSq, sq]

lemma mul_conj (z : EisensteinInt) : z * conj z = (normSq z : EisensteinInt) := by
  ext
  · simp [normSq]; ring
  · simp; ring

/-- Natural-number norm `natNorm z = (normSq z).toNat`. -/
def natNorm (z : EisensteinInt) : ℕ :=
  (normSq z).toNat

@[simp] lemma natNorm_coe (z : EisensteinInt) : (natNorm z : ℤ) = normSq z :=
  Int.toNat_of_nonneg (normSq_nonneg z)

lemma natNorm_mul (z w : EisensteinInt) : natNorm (z * w) = natNorm z * natNorm w := by
  apply Int.ofNat.inj
  simp [normSq_mul]

@[simp] lemma natNorm_zero : natNorm 0 = 0 := by simp [natNorm]
@[simp] lemma natNorm_one : natNorm 1 = 1 := by simp [natNorm]

@[simp] lemma natNorm_conj (z : EisensteinInt) : natNorm (conj z) = natNorm z := by
  simp [natNorm, normSq_conj]

@[simp] lemma natNorm_natCast (n : ℕ) : natNorm (n : EisensteinInt) = n ^ 2 := by
  apply Int.ofNat.inj
  simp [normSq_natCast]

lemma natNorm_eq_zero {z : EisensteinInt} : natNorm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    apply normSq_eq_zero.1
    rw [← natNorm_coe, h]
    rfl
  · rintro rfl; exact natNorm_zero

lemma natNorm_pos {z : EisensteinInt} (hz : z ≠ 0) : 0 < natNorm z :=
  Nat.pos_of_ne_zero (mt natNorm_eq_zero.1 hz)

lemma mul_conj_natNorm (z : EisensteinInt) : z * conj z = (natNorm z : EisensteinInt) := by
  rw [mul_conj]
  ext <;> simp

instance : Nontrivial EisensteinInt where
  exists_pair_ne := ⟨0, 1, fun h => by have := congrArg re h; simp at this⟩

instance : NoZeroDivisors EisensteinInt where
  eq_zero_or_eq_zero_of_mul_eq_zero {z w} hzw := by
    have h0 : natNorm (z * w) = 0 := by rw [hzw, natNorm_zero]
    rw [natNorm_mul, mul_eq_zero] at h0
    exact h0.imp natNorm_eq_zero.1 natNorm_eq_zero.1

instance : IsDomain EisensteinInt := NoZeroDivisors.to_isDomain _

/-! ### Euclidean Domain Structure (Pure Integer Rounding) -/

/-- Nearest-integer quotient `round(x / d)` for `d > 0`, satisfying `4 * (x - q * d)^2 ≤ d^2`. -/
def roundDiv (x d : ℤ) : ℤ :=
  (2 * x + d) / (2 * d)

private lemma four_mul_sub_roundDiv_sq_le (x : ℤ) {d : ℤ} (hd : 0 < d) :
    4 * (x - roundDiv x d * d) ^ 2 ≤ d ^ 2 := by
  unfold roundDiv
  have h2d : 0 < 2 * d := by omega
  set q := (2 * x + d) / (2 * d)
  set r := (2 * x + d) % (2 * d)
  have hqr : 2 * d * q + r = 2 * x + d := by
    have := Int.emod_add_mul_ediv (2 * x + d) (2 * d)
    linarith
  have hr0 : 0 ≤ r := Int.emod_nonneg (2 * x + d) (ne_of_gt h2d)
  have hr1 : r < 2 * d := Int.emod_lt_of_pos (2 * x + d) h2d
  have hdiff : 2 * (x - q * d) = r - d := by linarith
  have hsq : (r - d) ^ 2 ≤ d ^ 2 := by nlinarith
  nlinarith

def eDiv (z w : EisensteinInt) : EisensteinInt :=
  if w = 0 then 0
  else
    let d := normSq w
    let p := z * conj w
    ⟨roundDiv p.re d, roundDiv p.im d⟩

def eMod (z w : EisensteinInt) : EisensteinInt :=
  z - w * eDiv z w

private lemma normSq_eMod_lt (z : EisensteinInt) {w : EisensteinInt} (hw : w ≠ 0) :
    normSq (eMod z w) < normSq w := by
  have hd : 0 < normSq w := lt_of_le_of_ne (normSq_nonneg w) (Ne.symm (mt normSq_eq_zero.1 hw))
  set d := normSq w
  set p := z * conj w
  set q := eDiv z w
  have hq : q = ⟨roundDiv p.re d, roundDiv p.im d⟩ := by simp [q, eDiv, hw, d, p]
  have hmul : eMod z w * conj w = ⟨p.re - roundDiv p.re d * d, p.im - roundDiv p.im d * d⟩ := by
    have hw_conj : w * conj w = (d : EisensteinInt) := mul_conj w
    calc
      eMod z w * conj w = (z - w * q) * conj w := rfl
      _ = z * conj w - q * (w * conj w) := by ring
      _ = p - q * (d : EisensteinInt) := by rw [hw_conj]
      _ = ⟨p.re - roundDiv p.re d * d, p.im - roundDiv p.im d * d⟩ := by
        rw [hq]; ext <;> simp
  set ru := p.re - roundDiv p.re d * d
  set rv := p.im - roundDiv p.im d * d
  have hru : 4 * ru ^ 2 ≤ d ^ 2 := four_mul_sub_roundDiv_sq_le p.re hd
  have hrv : 4 * rv ^ 2 ≤ d ^ 2 := four_mul_sub_roundDiv_sq_le p.im hd
  have hnorm_prod : normSq (eMod z w) * d = ru * ru + ru * rv + rv * rv := by
    have h1 := congrArg normSq hmul
    rw [normSq_mul, normSq_conj] at h1
    simpa [normSq, d, ru, rv] using h1
  have hineq : 8 * (ru * ru + ru * rv + rv * rv) ≤ 6 * d ^ 2 := by
    have hcross : 2 * (ru * rv) ≤ ru ^ 2 + rv ^ 2 := by nlinarith [sq_nonneg (ru - rv)]
    nlinarith
  have hstrict : normSq (eMod z w) * d < d * d := by nlinarith
  nlinarith

noncomputable instance : EuclideanDomain EisensteinInt where
  quotient := eDiv
  quotient_zero z := by simp [eDiv]
  remainder := eMod
  quotient_mul_add_remainder_eq z w := by simp [eMod]
  r z w := natNorm z < natNorm w
  r_wellFounded := InvImage.wf natNorm wellFounded_lt
  remainder_lt z w hw := by
    have hlt := normSq_eMod_lt z hw
    have : (natNorm (eMod z w) : ℤ) < (natNorm w : ℤ) := by simpa using hlt
    exact_mod_cast this
  mul_left_not_lt z w hw := by
    show ¬ natNorm (z * w) < natNorm z
    rw [natNorm_mul, not_lt]
    exact Nat.le_mul_of_pos_right (natNorm z) (natNorm_pos hw)

/-! ### Units and Exact Norm-1 Count -/

lemma isUnit_iff_natNorm_eq_one {z : EisensteinInt} : IsUnit z ↔ natNorm z = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : natNorm (u : EisensteinInt) * natNorm (↑u⁻¹ : EisensteinInt) = 1 := by
      rw [← natNorm_mul, Units.mul_inv, natNorm_one]
    exact Nat.eq_one_of_mul_eq_one_right h1
  · intro h
    refine isUnit_iff_exists_inv.2 ⟨conj z, ?_⟩
    rw [mul_conj_natNorm, h]
    simp

/-- The exact 6-element Finset of units in `ℤ[ζ]`. -/
def unitsFinset : Finset EisensteinInt :=
  {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨1, -1⟩, ⟨-1, 1⟩}

lemma card_unitsFinset : unitsFinset.card = 6 := by decide

lemma mem_unitsFinset_iff {z : EisensteinInt} : z ∈ unitsFinset ↔ natNorm z = 1 := by
  constructor
  · intro hz
    simp only [unitsFinset, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro h
    have hsq : (2 * z.re + z.im) ^ 2 + 3 * z.im ^ 2 = 4 := by
      have h1 : normSq z = 1 := by rw [← natNorm_coe, h]; rfl
      unfold normSq at h1
      linarith
    have him_lo : -1 ≤ z.im := by nlinarith
    have him_hi : z.im ≤ 1 := by nlinarith
    have him_cases : z.im = -1 ∨ z.im = 0 ∨ z.im = 1 := by omega
    rcases him_cases with him | him | him
    · have hre_lo : 0 ≤ z.re := by nlinarith
      have hre_hi : z.re ≤ 1 := by nlinarith
      have hre_cases : z.re = 0 ∨ z.re = 1 := by omega
      rcases hre_cases with hre | hre <;>
        · have : z = ⟨z.re, z.im⟩ := rfl
          rw [this, hre, him]
          decide
    · have hre_lo : -1 ≤ z.re := by nlinarith
      have hre_hi : z.re ≤ 1 := by nlinarith
      have hre_ne : z.re ≠ 0 := by intro h0; nlinarith
      have hre_cases : z.re = -1 ∨ z.re = 1 := by omega
      rcases hre_cases with hre | hre <;>
        · have : z = ⟨z.re, z.im⟩ := rfl
          rw [this, hre, him]
          decide
    · have hre_lo : -1 ≤ z.re := by nlinarith
      have hre_hi : z.re ≤ 0 := by nlinarith
      have hre_cases : z.re = -1 ∨ z.re = 0 := by omega
      rcases hre_cases with hre | hre <;>
        · have : z = ⟨z.re, z.im⟩ := rfl
          rw [this, hre, him]
          decide

/-! ### Finite Norm Level Sets `normFinset M` -/

lemma coord_bounds_of_natNorm_eq {z : EisensteinInt} {M : ℕ} (h : natNorm z = M) :
    -2 * (M : ℤ) - 2 ≤ z.re ∧ z.re ≤ 2 * (M : ℤ) + 2 ∧
    -2 * (M : ℤ) - 2 ≤ z.im ∧ z.im ≤ 2 * (M : ℤ) + 2 := by
  have h1 : normSq z = (M : ℤ) := by rw [← natNorm_coe, h]
  have h2 : (2 * z.re + z.im) ^ 2 + 3 * z.im ^ 2 = 4 * (M : ℤ) := by
    unfold normSq at h1; linarith
  have hM0 : (0 : ℤ) ≤ M := Int.natCast_nonneg M
  have him_sq : z.im ^ 2 ≤ 4 * (M : ℤ) := by nlinarith
  have hre_sq : (2 * z.re + z.im) ^ 2 ≤ 4 * (M : ℤ) := by nlinarith
  have him_le : z.im ≤ 2 * (M : ℤ) + 2 := by nlinarith
  have him_ge : -2 * (M : ℤ) - 2 ≤ z.im := by nlinarith
  have hsum_le : 2 * z.re + z.im ≤ 2 * (M : ℤ) + 2 := by nlinarith
  have hsum_ge : -2 * (M : ℤ) - 2 ≤ 2 * z.re + z.im := by nlinarith
  refine ⟨by omega, by omega, him_ge, him_le⟩

/-- The finite set of all Eisenstein integers of norm `M`. -/
noncomputable def normFinset (M : ℕ) : Finset EisensteinInt :=
  let B : ℤ := 2 * (M : ℤ) + 2
  let rng := Finset.Icc (-B) B
  (rng ×ˢ rng).image (fun p => ⟨p.1, p.2⟩) |>.filter (fun z => natNorm z = M)

@[simp] lemma mem_normFinset {z : EisensteinInt} {M : ℕ} :
    z ∈ normFinset M ↔ natNorm z = M := by
  unfold normFinset
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_product, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro h
  obtain ⟨h1, h2, h3, h4⟩ := coord_bounds_of_natNorm_eq h
  refine ⟨(z.re, z.im), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, rfl⟩

lemma card_normFinset_one : (normFinset 1).card = 6 := by
  have heq : normFinset 1 = unitsFinset := by
    ext z
    rw [mem_normFinset, mem_unitsFinset_iff]
  rw [heq, card_unitsFinset]

/-! ### Uniform Divisor Bound `r_{A₂}(M) ≤ 6 · τ(M)` -/

private lemma prime_of_natNorm_prime {π : EisensteinInt} {p : ℕ}
    (hp : p.Prime) (hπ : natNorm π = p) : Prime π := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · rw [isUnit_iff_natNorm_eq_one, hπ]
    exact hp.ne_one
  · intro a b hab
    have hmul : natNorm a * natNorm b = p := by
      rw [← natNorm_mul, ← hab, hπ]
    rcases (Nat.dvd_prime hp).1 ⟨natNorm b, hmul.symm⟩ with ha1 | hap
    · left; exact isUnit_iff_natNorm_eq_one.2 ha1
    · right
      rw [hap] at hmul
      have hb1 : natNorm b = 1 := by
        have hp0 : 0 < p := hp.pos
        nlinarith
      exact isUnit_iff_natNorm_eq_one.2 hb1

private lemma prime_natCast_of_not_exists_norm {p : ℕ} (hp : p.Prime)
    (hno : ¬ ∃ π : EisensteinInt, natNorm π = p) : Prime (p : EisensteinInt) := by
  rw [← UniqueFactorizationMonoid.irreducible_iff_prime]
  refine ⟨?_, ?_⟩
  · rw [isUnit_iff_natNorm_eq_one, natNorm_natCast]
    have := hp.two_le
    nlinarith
  · intro a b hab
    have hmul : natNorm a * natNorm b = p ^ 2 := by
      rw [← natNorm_mul, ← hab, natNorm_natCast]
    have hdvd : natNorm a ∣ p ^ 2 := ⟨natNorm b, hmul.symm⟩
    rw [Nat.dvd_prime_pow hp] at hdvd
    rcases hdvd with ⟨i, hi, hai⟩
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl | rfl
    · left; exact isUnit_iff_natNorm_eq_one.2 (by simpa using hai)
    · exfalso; exact hno ⟨a, by simpa using hai⟩
    · right
      rw [hai] at hmul
      have hp2 : 0 < p ^ 2 := pow_pos hp.pos 2
      have hb1 : natNorm b = 1 := by nlinarith
      exact isUnit_iff_natNorm_eq_one.2 hb1

private lemma dvd_or_conj_dvd_of_prime_norm {π z : EisensteinInt} {p : ℕ}
    (hp : p.Prime) (hπ : natNorm π = p) (hdvd : p ∣ natNorm z) :
    π ∣ z ∨ conj π ∣ z := by
  have hprime : Prime π := prime_of_natNorm_prime hp hπ
  have hπ_dvd_p : π ∣ (p : EisensteinInt) := ⟨conj π, by rw [mul_conj_natNorm, hπ]⟩
  have hp_dvd_zz : (p : EisensteinInt) ∣ z * conj z := by
    rw [mul_conj_natNorm]
    rcases hdvd with ⟨k, hk⟩
    exact ⟨(k : EisensteinInt), by rw [hk]; push_cast; rfl⟩
  rcases hprime.dvd_or_dvd (hπ_dvd_p.trans hp_dvd_zz) with h1 | h2
  · exact Or.inl h1
  · right
    rcases h2 with ⟨w, hw⟩
    refine ⟨conj w, ?_⟩
    have := congrArg conj hw
    simpa [map_mul] using this

private lemma exists_split_factor_of_prime_norm {π : EisensteinInt} {p : ℕ}
    (hp : p.Prime) (hπ : natNorm π = p) (K : ℕ) :
    ∀ e : ℕ, ∀ z : EisensteinInt, natNorm z = p ^ e * K →
      ∃ j < e + 1, ∃ w : EisensteinInt, natNorm w = K ∧ z = π ^ j * conj π ^ (e - j) * w := by
  intro e
  induction e with
  | zero =>
    intro z hz
    exact ⟨0, Nat.zero_lt_one, z, by simpa using hz, by simp⟩
  | succ e ih =>
    intro z hz
    have hdvd : p ∣ natNorm z := ⟨p ^ e * K, by rw [hz, pow_succ']; ring⟩
    rcases dvd_or_conj_dvd_of_prime_norm hp hπ hdvd with ⟨z', rfl⟩ | ⟨z', rfl⟩
    · have hz' : natNorm z' = p ^ e * K := by
        rw [natNorm_mul, hπ, pow_succ'] at hz
        exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
      obtain ⟨j, hj, w, hw, rfl⟩ := ih z' hz'
      refine ⟨j + 1, by omega, w, hw, ?_⟩
      have hsub : e + 1 - (j + 1) = e - j := by omega
      rw [hsub, pow_succ']
      ring
    · have hz' : natNorm z' = p ^ e * K := by
        rw [natNorm_mul, natNorm_conj, hπ, pow_succ'] at hz
        exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
      obtain ⟨j, hj, w, hw, rfl⟩ := ih z' hz'
      refine ⟨j, by omega, w, hw, ?_⟩
      have hsub : e + 1 - j = (e - j) + 1 := by omega
      rw [hsub, pow_succ']
      ring

private lemma card_normFinset_split_prime_pow {p : ℕ} (hp : p.Prime)
    (hex : ∃ π : EisensteinInt, natNorm π = p) (e K : ℕ) :
    (normFinset (p ^ e * K)).card ≤ (e + 1) * (normFinset K).card := by
  rcases hex with ⟨π, hπ⟩
  let f : ℕ × EisensteinInt → EisensteinInt :=
    fun pw => π ^ pw.1 * conj π ^ (e - pw.1) * pw.2
  have hsub : normFinset (p ^ e * K) ⊆ (Finset.range (e + 1) ×ˢ normFinset K).image f := by
    intro z hz
    rw [mem_normFinset] at hz
    obtain ⟨j, hj, w, hw, rfl⟩ := exists_split_factor_of_prime_norm hp hπ K e z hz
    exact Finset.mem_image.2 ⟨(j, w),
      Finset.mem_product.2 ⟨Finset.mem_range.2 hj, mem_normFinset.2 hw⟩, rfl⟩
  calc
    (normFinset (p ^ e * K)).card
      ≤ ((Finset.range (e + 1) ×ˢ normFinset K).image f).card := Finset.card_le_card hsub
    _ ≤ (Finset.range (e + 1) ×ˢ normFinset K).card := Finset.card_image_le
    _ = (e + 1) * (normFinset K).card := by rw [Finset.card_product, Finset.card_range]

private lemma card_normFinset_inert_prime_pow {p : ℕ} (hp : p.Prime)
    (hno : ¬ ∃ π : EisensteinInt, natNorm π = p) {K : ℕ} (hK : ¬ p ∣ K) :
    ∀ e : ℕ, (normFinset (p ^ e * K)).card ≤ (normFinset K).card := by
  intro e
  induction e using Nat.strong_induction_on with
  | ind e ih =>
    match e with
    | 0 => simp
    | 1 =>
      have hempty : normFinset (p ^ 1 * K) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        rw [mem_normFinset, pow_one] at hz
        have hprime : Prime (p : EisensteinInt) := prime_natCast_of_not_exists_norm hp hno
        have hp_dvd_zz : (p : EisensteinInt) ∣ z * conj z := by
          rw [mul_conj_natNorm, hz]
          exact ⟨(K : EisensteinInt), by push_cast; rfl⟩
        have hp_dvd_z : (p : EisensteinInt) ∣ z := by
          rcases hprime.dvd_or_dvd hp_dvd_zz with h1 | ⟨w, hw⟩
          · exact h1
          · refine ⟨conj w, ?_⟩
            have := congrArg conj hw
            simpa [map_mul] using this
        rcases hp_dvd_z with ⟨z', rfl⟩
        rw [natNorm_mul, natNorm_natCast, sq] at hz
        have h1 : p * natNorm z' = K := Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)
        exact hK ⟨natNorm z', h1.symm⟩
      rw [hempty]
      simp
    | e' + 2 =>
      have hsub : normFinset (p ^ (e' + 2) * K) ⊆
          (normFinset (p ^ e' * K)).image (fun z' => (p : EisensteinInt) * z') := by
        intro z hz
        rw [mem_normFinset] at hz
        have hprime : Prime (p : EisensteinInt) := prime_natCast_of_not_exists_norm hp hno
        have hp_dvd_zz : (p : EisensteinInt) ∣ z * conj z := by
          rw [mul_conj_natNorm, hz]
          refine ⟨((p ^ (e' + 1) * K : ℕ) : EisensteinInt), ?_⟩
          have : p ^ (e' + 2) * K = p * (p ^ (e' + 1) * K) := by rw [pow_succ']; ring
          rw [this]; push_cast; rfl
        have hp_dvd_z : (p : EisensteinInt) ∣ z := by
          rcases hprime.dvd_or_dvd hp_dvd_zz with h1 | ⟨w, hw⟩
          · exact h1
          · refine ⟨conj w, ?_⟩
            have := congrArg conj hw
            simpa [map_mul] using this
        rcases hp_dvd_z with ⟨z', rfl⟩
        refine Finset.mem_image.2 ⟨z', mem_normFinset.2 ?_, rfl⟩
        rw [natNorm_mul, natNorm_natCast] at hz
        have hpow : p ^ (e' + 2) * K = p ^ 2 * (p ^ e' * K) := by
          rw [pow_add]; ring
        rw [hpow] at hz
        exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) hz
      calc
        (normFinset (p ^ (e' + 2) * K)).card
          ≤ ((normFinset (p ^ e' * K)).image (fun z' => (p : EisensteinInt) * z')).card :=
            Finset.card_le_card hsub
        _ ≤ (normFinset (p ^ e' * K)).card := Finset.card_image_le
        _ ≤ (normFinset K).card := ih e' (by omega)

/-- **Uniform Eisenstein Representation Bound:**
For every `M > 0`, the number of Eisenstein integers (equivalently `A₂` lattice vectors)
of squared norm `M` is at most `6 * M.divisors.card`. -/
theorem card_normFinset_le (M : ℕ) (hM : 0 < M) :
    (normFinset M).card ≤ 6 * M.divisors.card := by
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    by_cases hM1 : M = 1
    · subst hM1
      rw [card_normFinset_one]
      norm_num
    · have hMgt : 1 < M := by omega
      set p := M.minFac
      have hp : p.Prime := Nat.minFac_prime (ne_of_gt hMgt)
      have hp_dvd : p ∣ M := Nat.minFac_dvd M
      set e := M.factorization p
      have he_pos : 0 < e := hp.factorization_pos_of_dvd (ne_of_gt hM) hp_dvd
      have hpe_dvd : p ^ e ∣ M := Nat.ordProj_dvd M p
      set K := M / p ^ e
      have hM_eq : p ^ e * K = M := Nat.mul_div_cancel' hpe_dvd
      have hK_pos : 0 < K := Nat.pos_of_ne_zero fun hK0 => by
        rw [hK0, mul_zero] at hM_eq
        omega
      have hp_ndvd_K : ¬ p ∣ K := Nat.not_dvd_ordCompl hp (ne_of_gt hM)
      have hpe_gt1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt (ne_of_gt he_pos)
      have hK_lt : K < M := by nlinarith
      have hcop : (p ^ e).Coprime K :=
        (hp.coprime_iff_not_dvd.2 hp_ndvd_K).pow_left e
      have hdiv_mul : M.divisors.card = (e + 1) * K.divisors.card := by
        rw [← hM_eq, Nat.Coprime.card_divisors_mul hcop, Nat.divisors_prime_pow hp,
          Finset.card_map, Finset.card_range]
      have hIH : (normFinset K).card ≤ 6 * K.divisors.card := ih K hK_lt hK_pos
      rw [hdiv_mul, ← hM_eq]
      by_cases hex : ∃ π : EisensteinInt, natNorm π = p
      · calc
          (normFinset (p ^ e * K)).card
            ≤ (e + 1) * (normFinset K).card := card_normFinset_split_prime_pow hp hex e K
          _ ≤ (e + 1) * (6 * K.divisors.card) := Nat.mul_le_mul_left (e + 1) hIH
          _ = 6 * ((e + 1) * K.divisors.card) := by ring
      · calc
          (normFinset (p ^ e * K)).card
            ≤ (normFinset K).card := card_normFinset_inert_prime_pow hp hex hp_ndvd_K e
          _ ≤ 6 * K.divisors.card := hIH
          _ ≤ 6 * ((e + 1) * K.divisors.card) := by nlinarith

/-! ### Elementary Divisor Power Bound `τ(M)^9 ≤ C · M` -/

private lemma succ_pow_nine_le_two_mul {k : ℕ} (hk : 14 ≤ k) :
    (k + 1) ^ 9 ≤ 2 * k ^ 9 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h15 : ∀ i ∈ Finset.range 10, 15 ^ i ≤ 2 * 14 ^ i := by decide
  rw [show 14 + m + 1 = 15 + m by omega, add_pow, add_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hle := h15 i hi
  calc
    15 ^ i * m ^ (9 - i) * Nat.choose 9 i
      ≤ (2 * 14 ^ i) * m ^ (9 - i) * Nat.choose 9 i := by gcongr
    _ = 2 * (14 ^ i * m ^ (9 - i) * Nat.choose 9 i) := by ring

private lemma add_one_pow_nine_le_const_mul_two_pow (e : ℕ) :
    (e + 1) ^ 9 ≤ 14 ^ 9 * 2 ^ e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    by_cases he : e + 1 < 14
    · have h1 : (e + 2) ^ 9 ≤ 14 ^ 9 := Nat.pow_le_pow_left (by omega) 9
      have h2 : 1 ≤ 2 ^ (e + 1) := Nat.one_le_two_pow
      calc
        (e + 2) ^ 9 ≤ 14 ^ 9 := h1
        _ = 14 ^ 9 * 1 := (mul_one _).symm
        _ ≤ 14 ^ 9 * 2 ^ (e + 1) := Nat.mul_le_mul_left _ h2
    · have hge : 14 ≤ e + 1 := by omega
      calc
        (e + 1 + 1) ^ 9 ≤ 2 * (e + 1) ^ 9 := succ_pow_nine_le_two_mul hge
        _ ≤ 2 * (14 ^ 9 * 2 ^ e) := Nat.mul_le_mul_left 2 ih
        _ = 14 ^ 9 * 2 ^ (e + 1) := by rw [pow_succ']; ring

private lemma add_one_le_two_pow (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ']
    have : 1 ≤ 2 ^ e := Nat.one_le_two_pow
    omega

/-- Elementary polynomial-vs-divisor bound: for all `M > 0`, `τ(M)^9 ≤ (14^9)^256 · M`. -/
theorem card_divisors_pow_nine_le (M : ℕ) (hM : 0 < M) :
    M.divisors.card ^ 9 ≤ (14 ^ 9) ^ 256 * M := by
  have hM0 : M ≠ 0 := ne_of_gt hM
  rw [Nat.card_divisors hM0, ← Finset.prod_pow]
  set S₁ := M.primeFactors.filter (· < 512)
  set S₂ := M.primeFactors.filter (fun p => ¬ p < 512)
  have hsplit : ∏ p ∈ M.primeFactors, (M.factorization p + 1) ^ 9 =
      (∏ p ∈ S₁, (M.factorization p + 1) ^ 9) * (∏ p ∈ S₂, (M.factorization p + 1) ^ 9) :=
    (Finset.prod_filter_mul_prod_filter_not M.primeFactors (· < 512) _).symm
  have hsplitM : ∏ p ∈ M.primeFactors, p ^ M.factorization p =
      (∏ p ∈ S₁, p ^ M.factorization p) * (∏ p ∈ S₂, p ^ M.factorization p) :=
    (Finset.prod_filter_mul_prod_filter_not M.primeFactors (· < 512) _).symm
  have hprodM : ∏ p ∈ M.primeFactors, p ^ M.factorization p = M := by
    have h := Nat.prod_factorization_pow_eq_self hM0
    simpa [Finsupp.prod, Nat.support_factorization] using h
  have hS₁ : ∏ p ∈ S₁, (M.factorization p + 1) ^ 9 ≤
      ∏ p ∈ S₁, (14 ^ 9 * p ^ M.factorization p) := by
    refine Finset.prod_le_prod fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
    calc
      (M.factorization p + 1) ^ 9
        ≤ 14 ^ 9 * 2 ^ M.factorization p := add_one_pow_nine_le_const_mul_two_pow _
      _ ≤ 14 ^ 9 * p ^ M.factorization p :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp_prime.two_le _)
  have hS₂ : ∏ p ∈ S₂, (M.factorization p + 1) ^ 9 ≤
      ∏ p ∈ S₂, p ^ M.factorization p := by
    refine Finset.prod_le_prod fun p hp => ?_
    have hp_ge : 512 ≤ p := not_lt.1 (Finset.mem_filter.1 hp).2
    calc
      (M.factorization p + 1) ^ 9
        ≤ (2 ^ M.factorization p) ^ 9 := Nat.pow_le_pow_left (add_one_le_two_pow _) 9
      _ = (2 ^ 9) ^ M.factorization p := by rw [← pow_mul, mul_comm, pow_mul]
      _ = 512 ^ M.factorization p := by norm_num
      _ ≤ p ^ M.factorization p := Nat.pow_le_pow_left hp_ge _
  have hS₁_card : S₁.card ≤ 256 := by
    let T : Finset ℕ := insert 2 ((Finset.range 255).image (fun k => 2 * k + 3))
    have hsub : S₁ ⊆ T := by
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
      have hp_lt : p < 512 := (Finset.mem_filter.1 hp).2
      rcases hp_prime.eq_two_or_odd with rfl | hodd
      · exact Finset.mem_insert_self 2 _
      · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(p - 3) / 2, ?_, ?_⟩)
        · exact Finset.mem_range.2 (by omega)
        · have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
          omega
    have hTcard : T.card ≤ 256 :=
      (Finset.card_insert_le _ _).trans (by
        have h1 : ((Finset.range 255).image (fun k => 2 * k + 3)).card ≤ 255 :=
          Finset.card_image_le.trans (by simp)
        omega)
    exact (Finset.card_le_card hsub).trans hTcard
  have hconst : (14 ^ 9) ^ S₁.card ≤ (14 ^ 9) ^ 256 :=
    Nat.pow_le_pow_right (Nat.pow_pos (by decide)) hS₁_card
  rw [hsplit]
  calc
    (∏ p ∈ S₁, (M.factorization p + 1) ^ 9) * (∏ p ∈ S₂, (M.factorization p + 1) ^ 9)
      ≤ (∏ p ∈ S₁, (14 ^ 9 * p ^ M.factorization p)) * (∏ p ∈ S₂, p ^ M.factorization p) :=
        Nat.mul_le_mul hS₁ hS₂
    _ = (14 ^ 9) ^ S₁.card *
          ((∏ p ∈ S₁, p ^ M.factorization p) * (∏ p ∈ S₂, p ^ M.factorization p)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
    _ = (14 ^ 9) ^ S₁.card * M := by rw [← hsplitM, hprodM]
    _ ≤ (14 ^ 9) ^ 256 * M := Nat.mul_le_mul_right M hconst

/-- Combined ninth-power bound on `r_{A₂}(M)`:
`(normFinset M).card ^ 9 ≤ 6 ^ 9 * (14 ^ 9) ^ 256 * M` for all `M > 0`. -/
theorem card_normFinset_pow_nine_le (M : ℕ) (hM : 0 < M) :
    (normFinset M).card ^ 9 ≤ 6 ^ 9 * (14 ^ 9) ^ 256 * M := by
  calc
    (normFinset M).card ^ 9
      ≤ (6 * M.divisors.card) ^ 9 := Nat.pow_le_pow_left (card_normFinset_le M hM) 9
    _ = 6 ^ 9 * M.divisors.card ^ 9 := by rw [mul_pow]
    _ ≤ 6 ^ 9 * ((14 ^ 9) ^ 256 * M) := Nat.mul_le_mul_left _ (card_divisors_pow_nine_le M hM)
    _ = 6 ^ 9 * (14 ^ 9) ^ 256 * M := by rw [mul_assoc]

/-! ### General Arbitrary-Exponent Divisor & Representation Power Bounds (`∀ r : ℕ`) -/

private lemma succ_pow_le_two_mul_pow {r k : ℕ} (hk : 2 ^ r ≤ k) :
    (k + 1) ^ r ≤ 2 * k ^ r := by
  cases r with
  | zero => norm_num
  | succ r' =>
    have hk1 : 1 ≤ k := le_trans (Nat.one_le_two_pow) hk
    rw [add_pow, Finset.sum_range_succ]
    simp only [Nat.cast_id, one_pow, mul_one, Nat.choose_self]
    have hsum_le :
        ∑ i ∈ Finset.range (r' + 1), k ^ i * Nat.choose (r' + 1) i ≤
          k ^ r' * (∑ i ∈ Finset.range (r' + 2), Nat.choose (r' + 1) i) := by
      have h1 : ∑ i ∈ Finset.range (r' + 1), k ^ i * Nat.choose (r' + 1) i ≤
          ∑ i ∈ Finset.range (r' + 1), k ^ r' * Nat.choose (r' + 1) i := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hir : i ≤ r' := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hk1 hir)
      have h2 : ∑ i ∈ Finset.range (r' + 1), k ^ r' * Nat.choose (r' + 1) i =
          k ^ r' * ∑ i ∈ Finset.range (r' + 1), Nat.choose (r' + 1) i := by
        rw [Finset.mul_sum]
      have h3 : ∑ i ∈ Finset.range (r' + 1), Nat.choose (r' + 1) i ≤
          ∑ i ∈ Finset.range (r' + 2), Nat.choose (r' + 1) i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      exact h1.trans (h2.le.trans (Nat.mul_le_mul_left _ h3))
    rw [Nat.sum_range_choose] at hsum_le
    have hkr : k ^ r' * 2 ^ (r' + 1) ≤ k ^ (r' + 1) := by
      calc k ^ r' * 2 ^ (r' + 1) ≤ k ^ r' * k := Nat.mul_le_mul_left _ hk
        _ = k ^ (r' + 1) := (pow_succ k r').symm
    have hle : ∑ i ∈ Finset.range (r' + 1), k ^ i * Nat.choose (r' + 1) i ≤
        k ^ (r' + 1) := hsum_le.trans hkr
    linarith

private lemma add_one_pow_le_const_mul_two_pow (r e : ℕ) :
    (e + 1) ^ r ≤ (2 ^ r) ^ r * 2 ^ e := by
  induction e with
  | zero =>
    have h1 : 1 ≤ (2 ^ r) ^ r := Nat.one_le_pow r (2 ^ r) (Nat.two_pow_pos r)
    simpa using h1
  | succ e ih =>
    by_cases he : e + 1 < 2 ^ r
    · have h1 : (e + 2) ^ r ≤ (2 ^ r) ^ r := Nat.pow_le_pow_left (by omega) r
      have h2 : 1 ≤ 2 ^ (e + 1) := Nat.one_le_two_pow
      calc (e + 2) ^ r ≤ (2 ^ r) ^ r := h1
        _ = (2 ^ r) ^ r * 1 := (mul_one _).symm
        _ ≤ (2 ^ r) ^ r * 2 ^ (e + 1) := Nat.mul_le_mul_left _ h2
    · have hge : 2 ^ r ≤ e + 1 := by omega
      calc (e + 1 + 1) ^ r ≤ 2 * (e + 1) ^ r := succ_pow_le_two_mul_pow hge
        _ ≤ 2 * ((2 ^ r) ^ r * 2 ^ e) := Nat.mul_le_mul_left 2 ih
        _ = (2 ^ r) ^ r * 2 ^ (e + 1) := by rw [pow_succ']; ring

/-- **General Arbitrary-Exponent Divisor Power Bound:**
For every `r : ℕ`, there exists an explicit constant `C : ℕ` (with `1 ≤ C`) such that
`M.divisors.card ^ r ≤ C * M` for all `M > 0`. -/
theorem exists_card_divisors_pow_le (r : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ M : ℕ, 0 < M → M.divisors.card ^ r ≤ C * M := by
  set P : ℕ := 2 ^ r
  set K : ℕ := P ^ r
  refine ⟨K ^ P, Nat.one_le_pow P K (Nat.one_le_pow r P (Nat.two_pow_pos r)), fun M hM => ?_⟩
  have hM0 : M ≠ 0 := ne_of_gt hM
  rw [Nat.card_divisors hM0, ← Finset.prod_pow]
  set S₁ := M.primeFactors.filter (· < P)
  set S₂ := M.primeFactors.filter (fun p => ¬ p < P)
  have hsplit : ∏ p ∈ M.primeFactors, (M.factorization p + 1) ^ r =
      (∏ p ∈ S₁, (M.factorization p + 1) ^ r) * (∏ p ∈ S₂, (M.factorization p + 1) ^ r) :=
    (Finset.prod_filter_mul_prod_filter_not M.primeFactors (· < P) _).symm
  have hsplitM : ∏ p ∈ M.primeFactors, p ^ M.factorization p =
      (∏ p ∈ S₁, p ^ M.factorization p) * (∏ p ∈ S₂, p ^ M.factorization p) :=
    (Finset.prod_filter_mul_prod_filter_not M.primeFactors (· < P) _).symm
  have hprodM : ∏ p ∈ M.primeFactors, p ^ M.factorization p = M := by
    have h := Nat.prod_factorization_pow_eq_self hM0
    simpa [Finsupp.prod, Nat.support_factorization] using h
  have hS₁ : ∏ p ∈ S₁, (M.factorization p + 1) ^ r ≤
      ∏ p ∈ S₁, (K * p ^ M.factorization p) := by
    refine Finset.prod_le_prod fun p hp => ?_
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1
    calc (M.factorization p + 1) ^ r
        ≤ K * 2 ^ M.factorization p := add_one_pow_le_const_mul_two_pow r _
      _ ≤ K * p ^ M.factorization p :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp_prime.two_le _)
  have hS₂ : ∏ p ∈ S₂, (M.factorization p + 1) ^ r ≤
      ∏ p ∈ S₂, p ^ M.factorization p := by
    refine Finset.prod_le_prod fun p hp => ?_
    have hp_ge : P ≤ p := not_lt.1 (Finset.mem_filter.1 hp).2
    calc (M.factorization p + 1) ^ r
        ≤ (2 ^ M.factorization p) ^ r := Nat.pow_le_pow_left (add_one_le_two_pow _) r
      _ = (2 ^ r) ^ M.factorization p := by rw [← pow_mul, mul_comm, pow_mul]
      _ = P ^ M.factorization p := rfl
      _ ≤ p ^ M.factorization p := Nat.pow_le_pow_left hp_ge _
  have hS₁_card : S₁.card ≤ P := by
    have hsub : S₁ ⊆ Finset.range P := fun p hp =>
      Finset.mem_range.2 (Finset.mem_filter.1 hp).2
    exact (Finset.card_le_card hsub).trans (by simp)
  have hK_pos : 0 < K := Nat.pow_pos (Nat.two_pow_pos r)
  have hconst : K ^ S₁.card ≤ K ^ P := Nat.pow_le_pow_right hK_pos hS₁_card
  rw [hsplit]
  calc (∏ p ∈ S₁, (M.factorization p + 1) ^ r) * (∏ p ∈ S₂, (M.factorization p + 1) ^ r)
      ≤ (∏ p ∈ S₁, (K * p ^ M.factorization p)) * (∏ p ∈ S₂, p ^ M.factorization p) :=
        Nat.mul_le_mul hS₁ hS₂
    _ = K ^ S₁.card * ((∏ p ∈ S₁, p ^ M.factorization p) * (∏ p ∈ S₂, p ^ M.factorization p)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, mul_assoc]
    _ = K ^ S₁.card * M := by rw [← hsplitM, hprodM]
    _ ≤ K ^ P * M := Nat.mul_le_mul_right M hconst

/-- **General Arbitrary-Exponent `r_{A₂}(M)` Bound:**
For every `r : ℕ`, there exists `C : ℕ` (`1 ≤ C`) such that
`(normFinset M).card ^ r ≤ C * M` for all `M > 0`. -/
theorem exists_card_normFinset_pow_le (r : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ M : ℕ, 0 < M → (normFinset M).card ^ r ≤ C * M := by
  obtain ⟨C₀, hC₀1, hC₀⟩ := exists_card_divisors_pow_le r
  refine ⟨6 ^ r * C₀, Nat.mul_pos (Nat.pow_pos (by decide)) hC₀1, fun M hM => ?_⟩
  calc (normFinset M).card ^ r
      ≤ (6 * M.divisors.card) ^ r := Nat.pow_le_pow_left (card_normFinset_le M hM) r
    _ = 6 ^ r * M.divisors.card ^ r := by rw [mul_pow]
    _ ≤ 6 ^ r * (C₀ * M) := Nat.mul_le_mul_left _ (hC₀ M hM)
    _ = (6 ^ r * C₀) * M := by rw [mul_assoc]

end EisensteinInt
end Erdos103
