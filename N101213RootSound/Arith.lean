module

public import N101213Core.DFSRules
public import Mathlib.Algebra.Order.Ring.GeomSum
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Infix
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# `N101213RootSound.Arith`: arithmetic behind the packed rules of the root-layer search

Pure statements about natural numbers, finite sets and increasing lists; no VM, no grid.

* `revCode m A = Σ_{c ∈ A} 2^(m-1-c)` — the reversed binary code of a set of pool indices.
  `revCode_lt_of_lexLt`, `lexLt_of_revCode_lt`: a smaller set (`LexLt`) has the larger code.
  `symPruned_of_le`: the packed symmetry test `code(P) + 2^(m-v) ≤ code(g(P ∪ {v}))` implies
  the irreparable symmetry rule `SymPruned` of `N101213Core.DFSRules`.
* `count_digit`: the digit `32^n` of `(Σ_{u ∈ l} 32^u) · r` is the sum of the digits
  `32^(n-u)` of `r`, if those digits are `0` or `1` and `l` has at most `31` elements.
* `packR`: the packed prefix (most recent cell in the lowest digit) and its digits.
* Increasing lists: suffixes and the filters `(c < ·)`, `(v ≤ ·)`.
-/

@[expose] public section

namespace N101213RootSound

open N101213Core Finset

/-! ### Reversed binary codes and the symmetry rule -/

/-- The reversed binary code of a set `A` of pool indices below `m`: `Σ_{c ∈ A} 2^(m-1-c)`.
A smaller index is a higher bit. -/
def revCode (m : ℕ) (A : Finset ℕ) : ℕ := ∑ c ∈ A, 2 ^ (m - 1 - c)

/-- If every `c ∈ S` is below `m` and has bit position `m - 1 - c < n`, then
`revCode m S < 2^n`. -/
theorem revCode_lt {m n : ℕ} {S : Finset ℕ} (hS : ∀ c ∈ S, c < m ∧ m - 1 - c < n) :
    revCode m S < 2 ^ n := by
  have hinj : Set.InjOn (fun c => m - 1 - c) ↑S := by
    intro a ha b hb hab
    have h1 := (hS a ha).1
    have h2 := (hS b hb).1
    simp only at hab
    omega
  have hsum : revCode m S = ∑ j ∈ S.image (fun c => m - 1 - c), 2 ^ j := by
    unfold revCode
    rw [Finset.sum_image hinj]
  rw [hsum]
  refine Nat.geomSum_lt (le_refl 2) fun j hj => ?_
  obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hj
  exact (hS c hc).2

theorem revCode_split (m : ℕ) (A : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    revCode m A = revCode m (A.filter p) + revCode m (A.filter fun c => ¬ p c) := by
  unfold revCode
  exact (Finset.sum_filter_add_sum_filter_not A p _).symm

/-- A set that comes first in `LexLt` has the larger reversed code. -/
theorem revCode_lt_of_lexLt {m : ℕ} {A B : Finset ℕ} (hB : ∀ c ∈ B, c < m)
    (h : LexLt A B) : revCode m B < revCode m A := by
  obtain ⟨e, heA, heB, hagree⟩ := h
  have hlow : B.filter (· < e) = A.filter (· < e) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxe⟩
      exact ⟨(hagree x hxe).2 hx, hxe⟩
    · rintro ⟨hx, hxe⟩
      exact ⟨(hagree x hxe).1 hx, hxe⟩
  have hBhi : revCode m (B.filter fun c => ¬ c < e) < 2 ^ (m - 1 - e) := by
    refine revCode_lt fun c hc => ?_
    rw [Finset.mem_filter] at hc
    have hcm := hB c hc.1
    have hne : c ≠ e := fun hce => heB (hce ▸ hc.1)
    omega
  have hAhi : 2 ^ (m - 1 - e) ≤ revCode m (A.filter fun c => ¬ c < e) := by
    unfold revCode
    exact Finset.single_le_sum (f := fun c => 2 ^ (m - 1 - c)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_filter.2 ⟨heA, lt_irrefl e⟩)
  rw [revCode_split m A (· < e), revCode_split m B (· < e), hlow]
  omega

/-- Converse: the set with the larger reversed code comes first in `LexLt`. -/
theorem lexLt_of_revCode_lt {m : ℕ} {A B : Finset ℕ} (hB : ∀ c ∈ B, c < m)
    (h : revCode m A < revCode m B) : LexLt B A := by
  rcases lexLt_trichotomy A B with hAB | hAB | hAB
  · rw [hAB] at h
    exact absurd h (lt_irrefl _)
  · exact absurd (revCode_lt_of_lexLt hB hAB) (by omega)
  · exact hAB

/-- **The packed symmetry test implies the irreparable symmetry rule.** Let `P` be a set of
pool indices and `g` a map that is injective on `M = P ∪ {v}` and sends it below `m`. If `code(P) + 2^(m-v) ≤ Σ_{c ∈ M} 2^(m-1-g c)` (the right side is `code(g(M))`), then the
least element of `g(M) \ M` below `v` exists and no element of `M \ g(M)` lies below it, i.e.
`SymPruned gs M v` for every list `gs` containing `g`. -/
theorem symPruned_of_le {m : ℕ} {gs : List (ℕ → ℕ)} {g : ℕ → ℕ} (hg : g ∈ gs) {P : Finset ℕ}
    {v : ℕ} (hmap : ∀ c ∈ insert v P, g c < m)
    (hinj : Set.InjOn g ↑(insert v P))
    (hle : revCode m P + 2 ^ (m - v) ≤ ∑ c ∈ insert v P, 2 ^ (m - 1 - g c)) :
    SymPruned gs (insert v P) v := by
  set M := insert v P with hM
  set G := M.image g with hG
  have hsum : ∑ c ∈ M, 2 ^ (m - 1 - g c) = revCode m G := by
    unfold revCode
    rw [hG, Finset.sum_image hinj]
  have hGm : ∀ c ∈ G, c < m := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
    exact hmap a ha
  have hhi : revCode m (G.filter fun c => ¬ c < v) < 2 ^ (m - v) := by
    refine revCode_lt fun c hc => ?_
    rw [Finset.mem_filter] at hc
    have := hGm c hc.1
    omega
  have hlt : revCode m P < revCode m (G.filter (· < v)) := by
    rw [hsum, revCode_split m G (· < v)] at hle
    omega
  have hBm : ∀ c ∈ G.filter (· < v), c < m := fun c hc => hGm c (Finset.mem_filter.1 hc).1
  obtain ⟨e, heB, heP, hagree⟩ := lexLt_of_revCode_lt hBm hlt
  rw [Finset.mem_filter] at heB
  have heM : e ∉ M := by
    rw [hM, Finset.mem_insert, not_or]
    exact ⟨by omega, heP⟩
  refine ⟨g, hg, e, Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨heB.1, heM⟩, heB.2⟩, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_filter, Finset.mem_sdiff] at hx
    by_contra hxe
    push Not at hxe
    have hxP : x ∈ P := (hagree x hxe).1 (Finset.mem_filter.2 ⟨hx.1.1, hx.2⟩)
    exact hx.1.2 (Finset.mem_insert_of_mem hxP)
  · rw [Finset.filter_eq_empty_iff]
    intro x hx hxe
    rw [Finset.mem_sdiff] at hx
    have hxP : x ∈ P := by
      rcases Finset.mem_insert.1 hx.1 with h | h
      · omega
      · exact h
    exact hx.2 (Finset.mem_filter.1 ((hagree x hxe).2 hxP)).1

/-! ### The count digit -/

/-- A number whose base-`32` digits below position `e` are `0` or `1` has
`31 · (r mod 32^e) < 32^e`. -/
theorem digits_low_bound {r : ℕ} : ∀ e : ℕ, (∀ j, j < e → r / 32 ^ j % 32 ≤ 1) →
    31 * (r % 32 ^ e) < 32 ^ e
  | 0, _ => by simp [Nat.mod_one]
  | e + 1, h => by
    have ih := digits_low_bound e fun j hj => h j (Nat.lt_succ_of_lt hj)
    have hd := h e (Nat.lt_succ_self e)
    have hmul : 32 ^ e * (r / 32 ^ e % 32) ≤ 32 ^ e := by
      calc 32 ^ e * (r / 32 ^ e % 32) ≤ 32 ^ e * 1 := Nat.mul_le_mul_left _ hd
        _ = 32 ^ e := Nat.mul_one _
    rw [Nat.mod_pow_succ, pow_succ]
    omega

/-- Multiplying by `32^u` moves the digit `32^(n-u)` to position `32^n`. -/
theorem shift_div {r u n : ℕ} (hu : u ≤ n) : 32 ^ u * r / 32 ^ n = r / 32 ^ (n - u) := by
  have h : 32 ^ n = 32 ^ u * 32 ^ (n - u) := by rw [← pow_add, Nat.add_sub_cancel' hu]
  rw [h, Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide))]

theorem shift_mod {r u n : ℕ} (hu : u ≤ n) :
    32 ^ u * r % 32 ^ n = 32 ^ u * (r % 32 ^ (n - u)) := by
  have h : 32 ^ n = 32 ^ u * 32 ^ (n - u) := by rw [← pow_add, Nat.add_sub_cancel' hu]
  rw [h, Nat.mul_mod_mul_left]

/-- One summand of the count: `32^u · r = lo + 32^n · q` with `31·lo < 32^n` and `q ≡` the
digit `32^(n-u)` of `r` modulo `32`. -/
theorem count_term {r n u : ℕ} (hdig : ∀ j, j < n → r / 32 ^ j % 32 ≤ 1) (hu : u ≤ n) :
    32 ^ u * r = 32 ^ u * r % 32 ^ n + 32 ^ n * (32 ^ u * r / 32 ^ n) ∧
      31 * (32 ^ u * r % 32 ^ n) + 1 ≤ 32 ^ n ∧
      32 ^ u * r / 32 ^ n % 32 = r / 32 ^ (n - u) % 32 := by
  refine ⟨(Nat.mod_add_div _ _).symm, ?_, by rw [shift_div hu]⟩
  rw [shift_mod hu]
  have hlow := digits_low_bound (r := r) (n - u) fun j hj => hdig j (by omega)
  have hpow : 32 ^ n = 32 ^ u * 32 ^ (n - u) := by rw [← pow_add, Nat.add_sub_cancel' hu]
  have hpos : 0 < 32 ^ u := Nat.pow_pos (by decide)
  have h1 : 32 ^ u * (31 * (r % 32 ^ (n - u)) + 1) ≤ 32 ^ u * 32 ^ (n - u) :=
    Nat.mul_le_mul_left _ hlow
  rw [hpow]
  have h2 : 31 * (32 ^ u * (r % 32 ^ (n - u))) + 1 ≤
      32 ^ u * (31 * (r % 32 ^ (n - u)) + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm]
    omega
  omega

/-- **The count digit.** If the base-`32` digits of `r` below position `n` are `0` or `1`,
`l` is a list of at most `31` exponents `u ≤ n`, and `x = Σ_{u ∈ l} 32^u`, then the digit
`32^n` of `x · r` is the number `Σ_{u ∈ l} (digit 32^(n-u) of r)`. -/
theorem count_digit {r n : ℕ} (hdig : ∀ j, j < n → r / 32 ^ j % 32 ≤ 1) {l : List ℕ}
    (hl : ∀ u ∈ l, u ≤ n) (hlen : l.length ≤ 31)
    (hd : ∀ u ∈ l, r / 32 ^ (n - u) % 32 ≤ 1) :
    (l.map (32 ^ ·)).sum * r / 32 ^ n % 32 = (l.map fun u => r / 32 ^ (n - u) % 32).sum := by
  have key : ∀ l : List ℕ, (∀ u ∈ l, u ≤ n) → ∃ lo q, (l.map (32 ^ ·)).sum * r = lo + 32 ^ n * q ∧
      31 * lo + l.length ≤ l.length * 32 ^ n ∧
      q % 32 = (l.map fun u => r / 32 ^ (n - u) % 32).sum % 32 := by
    intro l
    induction l with
    | nil => exact fun _ => ⟨0, 0, by simp, by simp, by simp⟩
    | cons u l ih =>
      intro hl
      obtain ⟨lo, q, h1, h2, h3⟩ := ih fun w hw => hl w (List.mem_cons_of_mem u hw)
      obtain ⟨t1, t2, t3⟩ := count_term hdig (hl u List.mem_cons_self)
      refine ⟨32 ^ u * r % 32 ^ n + lo, 32 ^ u * r / 32 ^ n + q, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons, Nat.add_mul, h1, Nat.mul_add]
        omega
      · rw [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · rw [List.map_cons, List.sum_cons]
        omega
  obtain ⟨lo, q, h1, h2, h3⟩ := key l hl
  have hpos : 0 < 32 ^ n := Nat.pow_pos (by decide)
  have hlo : lo < 32 ^ n := by
    rcases Nat.eq_zero_or_pos l.length with h0 | h0
    · rw [h0] at h2
      omega
    · have : l.length * 32 ^ n ≤ 31 * 32 ^ n := Nat.mul_le_mul_right _ hlen
      omega
  have hsum : (l.map fun u => r / 32 ^ (n - u) % 32).sum ≤ l.length := by
    clear h1 h2 h3 hl hlen hlo
    induction l with
    | nil => simp
    | cons u l ih =>
      have := hd u List.mem_cons_self
      have := ih fun w hw => hd w (List.mem_cons_of_mem u hw)
      rw [List.map_cons, List.sum_cons, List.length_cons]
      omega
  rw [h1, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlo, Nat.zero_add, h3]
  exact Nat.mod_eq_of_lt (by omega)

/-- The sum of `0/1` indicators over a list is the length of the filtered list. -/
theorem sum_indicator (p : ℕ → Prop) [DecidablePred p] (l : List ℕ) :
    (l.map fun u => if p u then 1 else 0).sum = (l.filter fun u => decide (p u)).length := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
    by_cases hu : p u
    · simp [hu, Nat.add_comm]
    · simp [hu]

/-! ### Packed prefixes -/

/-- The packed prefix of a reversed prefix list (most recent cell first): the cells are the
base-`32` digits, the most recent cell in the lowest digit. -/
def packR : List ℕ → ℕ
  | [] => 0
  | v :: l => packR l * 32 + v

theorem packR_lt : ∀ {l : List ℕ}, (∀ d ∈ l, d < 32) → packR l < 32 ^ l.length
  | [], _ => by simp [packR]
  | v :: l, h => by
    have ih := packR_lt fun d hd => h d (List.mem_cons_of_mem v hd)
    have hv := h v List.mem_cons_self
    rw [packR, List.length_cons, pow_succ]
    omega

theorem packR_append (a b : List ℕ) : packR (a ++ b) = packR b * 32 ^ a.length + packR a := by
  induction a with
  | nil => simp [packR]
  | cons v a ih =>
    rw [List.cons_append, packR, ih, packR, List.length_cons, pow_succ]
    ring

/-- The digit of the packed prefix at position `|a|` is the cell at that depth. -/
theorem packR_digit {a b : List ℕ} {d : ℕ} (ha : ∀ x ∈ a, x < 32) (hd : d < 32) :
    packR (a ++ d :: b) / 32 ^ a.length % 32 = d := by
  have hpos : 0 < 32 ^ a.length := Nat.pow_pos (by decide)
  rw [packR_append, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (packR_lt ha),
    Nat.zero_add, packR, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hd]

/-! ### Increasing lists -/

/-- In an increasing list, the part after an occurrence of `v` is the filter `(v < ·)`. -/
theorem tail_eq_filter_gt {L tl : List ℕ} {v : ℕ} (hs : L.Pairwise (· < ·))
    (h : v :: tl <:+ L) : tl = L.filter fun w => decide (v < w) := by
  obtain ⟨A, rfl⟩ := h
  rw [List.pairwise_append] at hs
  obtain ⟨-, hvt, hA⟩ := hs
  rw [List.pairwise_cons] at hvt
  have h1 : A.filter (fun w => decide (v < w)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    have := hA a ha v List.mem_cons_self
    simp only [decide_eq_true_eq]
    omega
  have h2 : tl.filter (fun w => decide (v < w)) = tl := by
    rw [List.filter_eq_self]
    intro a ha
    simpa using hvt.1 a ha
  rw [List.filter_append, h1, List.filter_cons]
  simp [h2]

/-- In an increasing list the filter `(c < ·)` is a suffix. -/
theorem filter_gt_suffix {L : List ℕ} (hs : L.Pairwise (· < ·)) (c : ℕ) :
    (L.filter fun w => decide (c < w)) <:+ L := by
  induction L with
  | nil => exact List.suffix_refl _
  | cons a L ih =>
    rw [List.pairwise_cons] at hs
    by_cases hca : c < a
    · have : (a :: L).filter (fun w => decide (c < w)) = a :: L := by
        rw [List.filter_eq_self]
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simpa using hca
        · have := hs.1 x hx
          simp only [decide_eq_true_eq]
          omega
      rw [this]
    · rw [List.filter_cons]
      simp only [hca, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (ih hs.2).trans (List.suffix_cons a L)

/-- In an increasing list `L` with a suffix `T` containing `v`, the filter `(v ≤ ·)` of `L` has
at most `|T|` elements. -/
theorem length_filter_ge_le {L T : List ℕ} {v : ℕ} (hs : L.Pairwise (· < ·)) (hT : T <:+ L)
    (hv : v ∈ T) : (L.filter fun w => decide (v ≤ w)).length ≤ T.length := by
  obtain ⟨A, rfl⟩ := hT
  rw [List.pairwise_append] at hs
  have h1 : A.filter (fun w => decide (v ≤ w)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    have := hs.2.2 a ha v hv
    simp only [decide_eq_true_eq]
    omega
  rw [List.filter_append, h1, List.nil_append]
  exact List.length_filter_le _ _

/-- A suffix of an increasing list is increasing. -/
theorem pairwise_of_suffix {L T : List ℕ} (hs : L.Pairwise (· < ·)) (hT : T <:+ L) :
    T.Pairwise (· < ·) := hs.sublist hT.sublist

/-- A proper suffix `a` of `q` extends by one element to a suffix of `q`. -/
theorem suffix_extend {a q : List ℕ} (h : a <:+ q) (hlen : a.length < q.length) :
    ∃ u, u :: a <:+ q := by
  obtain ⟨t, rfl⟩ := h
  rcases List.eq_nil_or_concat t with rfl | ⟨t', u, rfl⟩
  · simp at hlen
  · exact ⟨u, t', by simp⟩

end N101213RootSound
