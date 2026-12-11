module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# `n = 10, 12, 13` core (M4a): list polynomials for exact kernel algebra

Univariate polynomials as coefficient lists, lowest degree first (`[a₀, a₁, …]` is
`a₀ + a₁ x + …`). Everything is computable, so identities between explicit polynomials are
checked by kernel evaluation, and every operation has an evaluation lemma, so a checked identity
becomes an equation between real numbers.

* `LPoly.eval₂ f p x` — Horner evaluation of `p : List R` at `x : S` through `f : R →+* S`;
* `LPoly.add`, `smul`, `neg`, `sub`, `mul`, `deriv`, `shift` (`shift c p` is `p (c + t)` as a
  polynomial in `t`), each with its `eval₂_*` lemma;
* `LPoly.isZero`, `LPoly.eqCheck` — coefficientwise tests (trailing zeros allowed) with
  `eval₂_eq_of_eqCheck`;
* `LPoly.eval₂_comp`, `eval₂_map` — change of coefficient ring;
* `LPoly.hasDerivAt_eval₂` — `deriv p` evaluates to the derivative of `x ↦ eval₂ f p x`;
* `LPoly.absEval`, `LPoly.posOnCheck`, `LPoly.pos_of_posOnCheck` — positivity of a rational
  polynomial on `[c - r, c + r]` from the centred Taylor estimate
  `p (c + t) ≥ e₀ - r · ∑_{k ≥ 1} |e_k| r^(k-1)` (`e = shift c p`), a finite rational test;
* `LPoly.eval₂_ratCast`, `LPoly.pos_of_posOnCheck_int` — integer polynomials at rational and
  real points.
-/

@[expose] public section

namespace N101213Core

namespace LPoly

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]

/-- Horner evaluation of the coefficient list `p` at `x`, coefficients mapped through `f`. -/
def eval₂ (f : R →+* S) : List R → S → S
  | [], _ => 0
  | a :: p, x => f a + x * eval₂ f p x

/-- Coefficientwise sum. -/
def add : List R → List R → List R
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: add p q

/-- Scalar multiple. -/
def smul (c : R) (p : List R) : List R := p.map fun a => c * a

/-- Negation. -/
def neg (p : List R) : List R := p.map fun a => -a

/-- Difference. -/
def sub (p q : List R) : List R := add p (neg q)

/-- Product (schoolbook). -/
def mul : List R → List R → List R
  | [], _ => []
  | a :: p, q => add (smul a q) (0 :: mul p q)

/-- Formal derivative: `(a + x p)' = p + x p'`. -/
def deriv : List R → List R
  | [] => []
  | _ :: p => add p (0 :: deriv p)

/-- Taylor shift: `shift c p` is the coefficient list of `t ↦ p (c + t)`. -/
def shift (c : R) : List R → List R
  | [] => []
  | a :: p => add [a] (mul [c, 1] (shift c p))

/-- All coefficients vanish. -/
def isZero [DecidableEq R] (p : List R) : Bool := p.all fun a => decide (a = 0)

/-- Equality of polynomials up to trailing zeros. -/
def eqCheck [DecidableEq R] (p q : List R) : Bool := isZero (sub p q)

@[simp] theorem eval₂_nil (f : R →+* S) (x : S) : eval₂ f [] x = 0 := rfl

@[simp] theorem eval₂_cons (f : R →+* S) (a : R) (p : List R) (x : S) :
    eval₂ f (a :: p) x = f a + x * eval₂ f p x := rfl

theorem eval₂_add (f : R →+* S) (p q : List R) (x : S) :
    eval₂ f (add p q) x = eval₂ f p x + eval₂ f q x := by
  induction p generalizing q with
  | nil => simp [add]
  | cons a p ih =>
    cases q with
    | nil => simp [add]
    | cons b q => simp only [add, eval₂_cons, ih, map_add]; ring

theorem eval₂_smul (f : R →+* S) (c : R) (p : List R) (x : S) :
    eval₂ f (smul c p) x = f c * eval₂ f p x := by
  induction p with
  | nil => simp [smul]
  | cons a p ih =>
    have h : smul c (a :: p) = (c * a) :: smul c p := rfl
    rw [h, eval₂_cons, ih, eval₂_cons, map_mul]; ring

theorem eval₂_neg (f : R →+* S) (p : List R) (x : S) :
    eval₂ f (neg p) x = -eval₂ f p x := by
  induction p with
  | nil => simp [neg]
  | cons a p ih =>
    have h : neg (a :: p) = (-a) :: neg p := rfl
    rw [h, eval₂_cons, ih, eval₂_cons, map_neg]; ring

theorem eval₂_sub (f : R →+* S) (p q : List R) (x : S) :
    eval₂ f (sub p q) x = eval₂ f p x - eval₂ f q x := by
  rw [sub, eval₂_add, eval₂_neg]; ring

theorem eval₂_mul (f : R →+* S) (p q : List R) (x : S) :
    eval₂ f (mul p q) x = eval₂ f p x * eval₂ f q x := by
  induction p with
  | nil => simp [mul]
  | cons a p ih =>
    rw [mul, eval₂_add, eval₂_smul, eval₂_cons, ih, eval₂_cons, map_zero]; ring

theorem eval₂_shift (f : R →+* S) (c : R) (p : List R) (t : S) :
    eval₂ f (shift c p) t = eval₂ f p (f c + t) := by
  induction p with
  | nil => simp [shift]
  | cons a p ih =>
    rw [shift, eval₂_add, eval₂_mul, ih]
    simp only [eval₂_cons, eval₂_nil, map_one]
    ring

theorem eval₂_of_isZero [DecidableEq R] (f : R →+* S) {p : List R} (h : isZero p = true)
    (x : S) : eval₂ f p x = 0 := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [isZero, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [eval₂_cons, h.1, map_zero, ih h.2]; ring

/-- A passed coefficient test gives equal values at every point, in every ring. -/
theorem eval₂_eq_of_eqCheck [DecidableEq R] (f : R →+* S) {p q : List R}
    (h : eqCheck p q = true) (x : S) : eval₂ f p x = eval₂ f q x := by
  have := eval₂_of_isZero f h x
  rw [eval₂_sub] at this
  exact sub_eq_zero.1 this

/-- Evaluation commutes with ring homomorphisms. -/
theorem eval₂_comp (g : S →+* T) (f : R →+* S) (p : List R) (x : S) :
    g (eval₂ f p x) = eval₂ (g.comp f) p (g x) := by
  induction p with
  | nil => simp
  | cons a p ih => simp only [eval₂_cons, map_add, map_mul, ih, RingHom.comp_apply]

theorem eval₂_map (g : S →+* T) (f : R →+* S) (p : List R) (x : T) :
    eval₂ g (p.map f) x = eval₂ (g.comp f) p x := by
  induction p with
  | nil => simp
  | cons a p ih => simp only [List.map_cons, eval₂_cons, ih, RingHom.comp_apply]

/-- `x * p`: prepend a zero coefficient. -/
theorem eval₂_zero_cons (f : R →+* S) (p : List R) (x : S) :
    eval₂ f (0 :: p) x = x * eval₂ f p x := by
  rw [eval₂_cons, map_zero, zero_add]

/-- The formal derivative is the derivative. -/
theorem hasDerivAt_eval₂ (f : R →+* ℝ) (p : List R) (x : ℝ) :
    HasDerivAt (fun y => eval₂ f p y) (eval₂ f (deriv p) x) x := by
  induction p with
  | nil => simpa [deriv] using hasDerivAt_const x (0 : ℝ)
  | cons a p ih =>
    have h1 : HasDerivAt (fun y : ℝ => y * eval₂ f p y)
        (1 * eval₂ f p x + x * eval₂ f (deriv p) x) x := (hasDerivAt_id x).mul ih
    have h2 := h1.const_add (f a)
    have e : eval₂ f (deriv (a :: p)) x = 1 * eval₂ f p x + x * eval₂ f (deriv p) x := by
      rw [deriv, eval₂_add, eval₂_zero_cons]; ring
    rw [e]
    exact h2

/-! ### Positivity on an interval by a centred Taylor estimate -/

/-- `∑ |a_k| r^k` for a rational coefficient list. -/
def absEval : List ℚ → ℚ → ℚ
  | [], _ => 0
  | a :: p, r => (if a < 0 then -a else a) + r * absEval p r

theorem abs_eval₂_le (p : List ℚ) {r : ℚ} {t : ℝ} (ht : |t| ≤ (r : ℝ)) :
    |eval₂ (Rat.castHom ℝ) p t| ≤ ((absEval p r : ℚ) : ℝ) := by
  have hr : (0 : ℝ) ≤ r := (abs_nonneg t).trans ht
  induction p with
  | nil => simp [absEval]
  | cons a p ih =>
    have ha : |((a : ℚ) : ℝ)| = (((if a < 0 then -a else a : ℚ)) : ℝ) := by
      split
      · next h =>
        have : ((a : ℚ) : ℝ) < 0 := by exact_mod_cast h
        rw [abs_of_neg this]; push_cast; ring
      · next h =>
        have : (0 : ℝ) ≤ ((a : ℚ) : ℝ) := by exact_mod_cast not_lt.1 h
        rw [abs_of_nonneg this]
    have h1 : |t * eval₂ (Rat.castHom ℝ) p t| ≤ (r : ℝ) * ((absEval p r : ℚ) : ℝ) := by
      rw [abs_mul]
      exact mul_le_mul ht ih (abs_nonneg _) hr
    calc |eval₂ (Rat.castHom ℝ) (a :: p) t|
        = |((a : ℚ) : ℝ) + t * eval₂ (Rat.castHom ℝ) p t| := rfl
      _ ≤ |((a : ℚ) : ℝ)| + |t * eval₂ (Rat.castHom ℝ) p t| := abs_add_le _ _
      _ ≤ (((if a < 0 then -a else a : ℚ)) : ℝ) + (r : ℝ) * ((absEval p r : ℚ) : ℝ) := by
          rw [ha]; linarith
      _ = ((absEval (a :: p) r : ℚ) : ℝ) := by rw [absEval]; push_cast; ring

/-- Finite rational test for `p > 0` on `[c - r, c + r]`: with `e = shift c p`,
`r · ∑_{k ≥ 1} |e_k| r^(k-1) < e₀`. -/
def posOnCheck (p : List ℚ) (c r : ℚ) : Bool :=
  match shift c p with
  | [] => false
  | e :: E => decide (r * absEval E r < e)

theorem pos_of_posOnCheck {p : List ℚ} {c r : ℚ} (h : posOnCheck p c r = true) {z : ℝ}
    (hz : |z - (c : ℝ)| ≤ (r : ℝ)) : 0 < eval₂ (Rat.castHom ℝ) p z := by
  have hsh := eval₂_shift (Rat.castHom ℝ) c p (z - (c : ℝ))
  have hcz : (Rat.castHom ℝ) c + (z - (c : ℝ)) = z := by simp
  rw [hcz] at hsh
  rw [← hsh]
  unfold posOnCheck at h
  split at h
  · exact absurd h (by simp)
  · next e E heq =>
    rw [heq, eval₂_cons]
    have hlt : (r : ℝ) * ((absEval E r : ℚ) : ℝ) < ((e : ℚ) : ℝ) := by
      have := of_decide_eq_true h
      exact_mod_cast this
    have h1 := abs_eval₂_le E hz
    have hr : (0 : ℝ) ≤ r := (abs_nonneg _).trans hz
    have h2 : |(z - (c : ℝ)) * eval₂ (Rat.castHom ℝ) E (z - (c : ℝ))| ≤
        (r : ℝ) * ((absEval E r : ℚ) : ℝ) := by
      rw [abs_mul]
      exact mul_le_mul hz h1 (abs_nonneg _) hr
    have h3 := neg_abs_le ((z - (c : ℝ)) * eval₂ (Rat.castHom ℝ) E (z - (c : ℝ)))
    have he : (Rat.castHom ℝ) e = ((e : ℚ) : ℝ) := rfl
    rw [he]
    linarith

/-! ### Integer polynomials at rational and real points -/

/-- The value at a rational point, cast to `ℝ`, is the value at the cast point. -/
theorem eval₂_ratCast (p : List ℤ) (q : ℚ) :
    ((eval₂ (Int.castRingHom ℚ) p q : ℚ) : ℝ) = eval₂ (Int.castRingHom ℝ) p (q : ℝ) := by
  have h := eval₂_comp (Rat.castHom ℝ) (Int.castRingHom ℚ) p q
  rw [Subsingleton.elim ((Rat.castHom ℝ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℝ)] at h
  exact h

/-- `posOnCheck` for an integer polynomial (coefficients mapped to `ℚ`). -/
theorem pos_of_posOnCheck_int {p : List ℤ} {c r : ℚ}
    (h : posOnCheck (p.map (Int.castRingHom ℚ)) c r = true) {z : ℝ}
    (hz : |z - (c : ℝ)| ≤ (r : ℝ)) : 0 < eval₂ (Int.castRingHom ℝ) p z := by
  have h1 := pos_of_posOnCheck h hz
  rw [eval₂_map,
    Subsingleton.elim ((Rat.castHom ℝ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℝ)] at h1
  exact h1

end LPoly

end N101213Core
