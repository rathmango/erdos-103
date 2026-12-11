module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Order.Monotone.Basic

/-!
# `n = 10, 12, 13` core (M3b): the `min_lex` order and the root-layer pruning rules

Pure combinatorics on finite sets of natural numbers (cell ids or pool indices); no geometry.
The statements follow `gen_n10_12_13/ISA.md`, Section 6.1.

* `LexLt A B` — the least element of the symmetric difference of `A` and `B` belongs to `A`
  (`lexLt_iff_min_symmDiff`); a strict total order on finite sets (`LexLt.irrefl`,
  `LexLt.trans`, `lexLt_trichotomy`).
* `MinLex gs C` — the full-orbit `min_lex` test: for each map `g` of the list `gs` with
  `g(C) ≠ C`, the least element of `C △ g(C)` belongs to `C`
  (`minLex_iff_min_symmDiff`).
* `exists_minLex_of_closed` — a family of sets closed under the maps contains a `MinLex` member.
* `count_rule`, `count_rule_prune` — the count rule.
* `SymPruned gs M v` — the irreparable symmetry rule; `symmetry_rule`,
  `not_minLex_of_symPruned` — its soundness; `symPruned_full_iff` — at full depth it is exactly
  the negation of the `min_lex` test.
* `scan_guard`, `avail_step` — the two invariants of the scan of `children(P, avail)`.
* `Visit`, `visit_complete` — an abstract search that prunes only by these rules reaches every
  `MinLex` clique of size `k`.
* `lexLt_image_iff`, `minLex_image_iff` — transport along a strictly increasing relabelling
  (cell ids versus pool indices).
-/

@[expose] public section

namespace N101213Core

open scoped symmDiff

/-! ### The lexicographic order on finite sets of naturals -/

/-- `LexLt A B`: some `e ∈ A \ B` has `A` and `B` agreeing below it. Equivalently
(`lexLt_iff_min_symmDiff`) the least element of `A △ B` belongs to `A`; for sets of equal size
this is the lexicographic order of the increasing lists. -/
def LexLt (A B : Finset ℕ) : Prop :=
  ∃ e ∈ A, e ∉ B ∧ ∀ x, x < e → (x ∈ A ↔ x ∈ B)

theorem LexLt.irrefl (A : Finset ℕ) : ¬ LexLt A A :=
  fun ⟨_, he, hne, _⟩ => hne he

theorem LexLt.ne {A B : Finset ℕ} (h : LexLt A B) : A ≠ B := by
  rintro rfl
  exact LexLt.irrefl A h

theorem LexLt.trans {A B C : Finset ℕ} (hAB : LexLt A B) (hBC : LexLt B C) : LexLt A C := by
  obtain ⟨e, heA, heB, he⟩ := hAB
  obtain ⟨f, hfB, hfC, hf⟩ := hBC
  rcases Nat.lt_trichotomy e f with hlt | heq | hgt
  · exact ⟨e, heA, fun hC => heB ((hf e hlt).2 hC), fun x hx =>
      (he x hx).trans (hf x (hx.trans hlt))⟩
  · exact absurd (heq ▸ hfB) heB
  · exact ⟨f, (he f hgt).2 hfB, hfC, fun x hx => (he x (hx.trans hgt)).trans (hf x hx)⟩

theorem LexLt.asymm {A B : Finset ℕ} (h : LexLt A B) : ¬ LexLt B A :=
  fun h' => LexLt.irrefl A (h.trans h')

/-- The least element of a non-empty symmetric difference decides the order. -/
theorem lexLt_of_min_symmDiff {A B : Finset ℕ} (h : (A ∆ B).Nonempty)
    (hm : (A ∆ B).min' h ∈ A) : LexLt A B := by
  have hmem := Finset.min'_mem (A ∆ B) h
  rw [Finset.mem_symmDiff] at hmem
  refine ⟨_, hm, ?_, fun x hx => ?_⟩
  · rcases hmem with h1 | h1
    · exact h1.2
    · exact absurd hm h1.2
  · constructor
    · intro hxA
      by_contra hxB
      exact absurd (Finset.min'_le (A ∆ B) x (Finset.mem_symmDiff.2 (Or.inl ⟨hxA, hxB⟩)))
        (not_le.2 hx)
    · intro hxB
      by_contra hxA
      exact absurd (Finset.min'_le (A ∆ B) x (Finset.mem_symmDiff.2 (Or.inr ⟨hxB, hxA⟩)))
        (not_le.2 hx)

theorem lexLt_trichotomy (A B : Finset ℕ) : A = B ∨ LexLt A B ∨ LexLt B A := by
  by_cases hAB : A = B
  · exact Or.inl hAB
  · have hne : (A ∆ B).Nonempty := Finset.symmDiff_nonempty.2 hAB
    have hmem := Finset.min'_mem (A ∆ B) hne
    rcases Finset.mem_symmDiff.1 hmem with h1 | h1
    · exact Or.inr (Or.inl (lexLt_of_min_symmDiff hne h1.1))
    · have hne' : (B ∆ A).Nonempty := Finset.symmDiff_nonempty.2 (Ne.symm hAB)
      refine Or.inr (Or.inr (lexLt_of_min_symmDiff hne' ?_))
      have hcomm : B ∆ A = A ∆ B := symmDiff_comm B A
      simp only [hcomm]
      exact h1.1

/-- `LexLt A B` says exactly that the least element of `A △ B` belongs to `A`. -/
theorem lexLt_iff_min_symmDiff {A B : Finset ℕ} :
    LexLt A B ↔ ∃ h : (A ∆ B).Nonempty, (A ∆ B).min' h ∈ A := by
  constructor
  · intro hlt
    have hne : (A ∆ B).Nonempty := Finset.symmDiff_nonempty.2 hlt.ne
    refine ⟨hne, ?_⟩
    rcases Finset.mem_symmDiff.1 (Finset.min'_mem (A ∆ B) hne) with h1 | h1
    · exact h1.1
    · exfalso
      have hne' : (B ∆ A).Nonempty := Finset.symmDiff_nonempty.2 hlt.ne.symm
      refine hlt.asymm (lexLt_of_min_symmDiff hne' ?_)
      have hcomm : B ∆ A = A ∆ B := symmDiff_comm B A
      simp only [hcomm]
      exact h1.1
  · rintro ⟨h, hm⟩
    exact lexLt_of_min_symmDiff h hm

/-! ### The full-orbit `min_lex` test -/

/-- `MinLex gs C`: for every map `g` of `gs` with `g(C) ≠ C`, the set `C` precedes `g(C)`
(the reference's full-orbit `min_lex` test, `ISA.md` Section 6.1). -/
def MinLex (gs : List (ℕ → ℕ)) (C : Finset ℕ) : Prop :=
  ∀ g ∈ gs, C.image g ≠ C → LexLt C (C.image g)

/-- The literal form of the test: for each `g` with `g(C) ≠ C` the least element of
`C △ g(C)` belongs to `C`. -/
theorem minLex_iff_min_symmDiff {gs : List (ℕ → ℕ)} {C : Finset ℕ} :
    MinLex gs C ↔ ∀ g ∈ gs, ∀ h : (C ∆ C.image g).Nonempty, (C ∆ C.image g).min' h ∈ C := by
  constructor
  · intro hC g hg h
    obtain ⟨h', hm⟩ := lexLt_iff_min_symmDiff.1 (hC g hg (Finset.symmDiff_nonempty.1 h).symm)
    exact hm
  · intro hC g hg hne
    have h : (C ∆ C.image g).Nonempty := Finset.symmDiff_nonempty.2 hne.symm
    exact lexLt_of_min_symmDiff h (hC g hg h)

theorem minLex_nil (C : Finset ℕ) : MinLex [] C := fun _ hg => absurd hg List.not_mem_nil

theorem minLex_cons {g : ℕ → ℕ} {gs : List (ℕ → ℕ)} {C : Finset ℕ} :
    MinLex (g :: gs) C ↔ (C.image g ≠ C → LexLt C (C.image g)) ∧ MinLex gs C := by
  unfold MinLex
  rw [List.forall_mem_cons]

/-- A non-empty list of finite sets has a least element for `LexLt`. -/
theorem exists_lexLeast : ∀ l : List (Finset ℕ), l ≠ [] →
    ∃ D ∈ l, ∀ E ∈ l, E = D ∨ LexLt D E
  | [], h => absurd rfl h
  | [A], _ => ⟨A, List.mem_singleton_self A, fun E hE => Or.inl (List.mem_singleton.1 hE)⟩
  | A :: B :: l, _ => by
    obtain ⟨D, hD, hmin⟩ := exists_lexLeast (B :: l) (List.cons_ne_nil B l)
    rcases lexLt_trichotomy A D with hAD | hAD | hDA
    · refine ⟨D, List.mem_cons_of_mem A hD, fun E hE => ?_⟩
      rcases List.mem_cons.1 hE with rfl | hE
      · exact Or.inl hAD
      · exact hmin E hE
    · refine ⟨A, List.mem_cons_self, fun E hE => ?_⟩
      rcases List.mem_cons.1 hE with rfl | hE
      · exact Or.inl rfl
      · rcases hmin E hE with rfl | hDE
        · exact Or.inr hAD
        · exact Or.inr (hAD.trans hDE)
    · refine ⟨D, List.mem_cons_of_mem A hD, fun E hE => ?_⟩
      rcases List.mem_cons.1 hE with rfl | hE
      · exact Or.inr hDA
      · exact hmin E hE

/-- A non-empty family of finite sets that is closed under every map of `gs` contains a
`MinLex` member (its `LexLt`-least element). -/
theorem exists_minLex_of_closed (gs : List (ℕ → ℕ)) (O : List (Finset ℕ)) (hO : O ≠ [])
    (hclosed : ∀ D ∈ O, ∀ g ∈ gs, D.image g ∈ O) : ∃ D ∈ O, MinLex gs D := by
  obtain ⟨D, hD, hmin⟩ := exists_lexLeast O hO
  refine ⟨D, hD, fun g hg hne => ?_⟩
  rcases hmin _ (hclosed D hD g hg) with h | h
  · exact absurd h hne
  · exact h

/-! ### The count rule -/

/-- **Count rule.** If `C ⊇ M` and the new elements `C \ M` all lie in the candidate set `nxt`,
then `nxt` has at least `|C| - |M|` elements. -/
theorem count_rule {M C nxt : Finset ℕ} (hMC : M ⊆ C) (hsub : C \ M ⊆ nxt) :
    C.card - M.card ≤ nxt.card := by
  have h1 := Finset.card_sdiff_add_card_eq_card hMC
  have h2 := Finset.card_le_card hsub
  omega

/-- **Count rule**, pruning form: with fewer than `k - |M|` candidates there is no completion of
`M` to a set of `k` elements whose new elements are candidates. (In `ISA.md` Section 6.1:
`M = P ∪ {v}`, `|M| = d + 1`, `need = k - d`, and the rule skips `v` if
`popcount(nxt) < need - 1`.) -/
theorem count_rule_prune {M C nxt : Finset ℕ} {k : ℕ} (hlt : nxt.card < k - M.card)
    (hMC : M ⊆ C) (hC : C.card = k) (hsub : C \ M ⊆ nxt) : False := by
  have h := count_rule hMC hsub
  omega

/-! ### The irreparable symmetry rule -/

/-- **Irreparable symmetry rule** (`ISA.md` Section 6.1, rule 2) for the set `M = P ∪ {v}`:
for some map `g` of `gs` the set `E = (g(M) \ M) ∩ [0, v)` is non-empty and, for `e = min E`,
`(M \ g(M)) ∩ [0, e) = ∅`. -/
def SymPruned (gs : List (ℕ → ℕ)) (M : Finset ℕ) (v : ℕ) : Prop :=
  ∃ g ∈ gs, ∃ e ∈ (M.image g \ M).filter (· < v),
    (∀ x ∈ (M.image g \ M).filter (· < v), e ≤ x) ∧ (M \ M.image g).filter (· < e) = ∅

/-- Soundness of the symmetry rule, one map: if `e ∈ g(M) \ M`, `e < v`, every element of `M`
below `e` lies in `g(M)`, and `C ⊇ M` has all its other elements above `v`, then `g(C)`
strictly precedes `C`. -/
theorem symmetry_rule {g : ℕ → ℕ} {M C : Finset ℕ} {v e : ℕ} (hMC : M ⊆ C)
    (hnew : ∀ c ∈ C, c ∉ M → v < c) (he : e ∈ M.image g) (heM : e ∉ M) (hev : e < v)
    (hbelow : ∀ x ∈ M, x < e → x ∈ M.image g) : LexLt (C.image g) C := by
  have hsub : M.image g ⊆ C.image g := Finset.image_subset_image hMC
  have heC : e ∉ C := fun hC => absurd (hnew e hC heM) (not_lt.2 hev.le)
  have hne : C.image g ≠ C := fun h => heC (h ▸ hsub he)
  rcases lexLt_trichotomy (C.image g) C with h | h | h
  · exact absurd h hne
  · exact h
  · exfalso
    obtain ⟨m, hmC, hmg, hm⟩ := h
    have hme : m < e := by
      rcases Nat.lt_trichotomy m e with h1 | h1 | h1
      · exact h1
      · exact absurd (h1 ▸ hmC) heC
      · exact absurd ((hm e h1).2 (hsub he)) heC
    have hmM : m ∈ M := by
      by_contra hmM
      exact absurd (hnew m hmC hmM) (not_lt.2 (hme.trans hev).le)
    exact hmg (hsub (hbelow m hmM hme))

/-- Soundness of the irreparable symmetry rule: if `SymPruned gs M v`, then no `C ⊇ M` whose
other elements all exceed `v` passes the `min_lex` test. -/
theorem not_minLex_of_symPruned {gs : List (ℕ → ℕ)} {M C : Finset ℕ} {v : ℕ}
    (hp : SymPruned gs M v) (hMC : M ⊆ C) (hnew : ∀ c ∈ C, c ∉ M → v < c) : ¬ MinLex gs C := by
  obtain ⟨g, hg, e, he, -, hempty⟩ := hp
  rw [Finset.mem_filter, Finset.mem_sdiff] at he
  have hbelow : ∀ x ∈ M, x < e → x ∈ M.image g := by
    intro x hxM hxe
    by_contra hx
    have : x ∈ (M \ M.image g).filter (· < e) :=
      Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨hxM, hx⟩, hxe⟩
    rw [hempty] at this
    exact absurd this (Finset.notMem_empty x)
  have hlt := symmetry_rule hMC hnew he.1.1 he.1.2 he.2 hbelow
  intro hC
  exact hlt.asymm (hC g hg hlt.ne)

/-- At full depth (`M` is the whole set, `v` an upper bound of `M`, e.g. its greatest element)
the symmetry rule is exactly the negation of the `min_lex` test, provided each map is injective
on `M`. -/
theorem symPruned_full_iff {gs : List (ℕ → ℕ)} {M : Finset ℕ} {v : ℕ} (hv : ∀ x ∈ M, x ≤ v)
    (hinj : ∀ g ∈ gs, Set.InjOn g ↑M) : SymPruned gs M v ↔ ¬ MinLex gs M := by
  constructor
  · intro hp
    exact not_minLex_of_symPruned hp (Finset.Subset.refl M) fun c hc hc' => absurd hc hc'
  · intro hC
    unfold MinLex at hC
    push Not at hC
    obtain ⟨g, hg, hne, hnlt⟩ := hC
    have hlt : LexLt (M.image g) M := by
      rcases lexLt_trichotomy (M.image g) M with h | h | h
      · exact absurd h hne
      · exact h
      · exact absurd h hnlt
    obtain ⟨e, heg, heM, he⟩ := hlt
    have hcard : (M.image g).card = M.card := Finset.card_image_of_injOn (hinj g hg)
    have hex : ∃ m ∈ M, m ∉ M.image g := by
      by_contra hno
      push Not at hno
      exact hne (Finset.eq_of_subset_of_card_le hno hcard.le).symm
    obtain ⟨m, hmM, hmg⟩ := hex
    have hem : e < m := by
      rcases Nat.lt_trichotomy e m with h1 | h1 | h1
      · exact h1
      · exact absurd (h1 ▸ hmM) heM
      · exact absurd ((he m h1).2 hmM) hmg
    have hev : e < v := lt_of_lt_of_le hem (hv m hmM)
    refine ⟨g, hg, e, Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨heg, heM⟩, hev⟩, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_filter, Finset.mem_sdiff] at hx
      by_contra hlt
      push Not at hlt
      exact hx.1.2 ((he x hlt).1 hx.1.1)
    · rw [Finset.filter_eq_empty_iff]
      intro x hx hxe
      rw [Finset.mem_sdiff] at hx
      exact hx.2 ((he x hxe).2 hx.1)

/-! ### Invariants of the scan `children(P, avail)` -/

/-- Loop guard of the scan: if all new elements of `C` are available and `v` is the least of
them, then when the scan reaches `v` the remaining candidates `tmp = avail ∩ [v, ∞)` still
number at least `|C| - |P|` (`popcount(tmp) ≥ need`). -/
theorem scan_guard {P C avail : Finset ℕ} {v : ℕ} (hPC : P ⊆ C) (havail : C \ P ⊆ avail)
    (hmin : ∀ c ∈ C \ P, v ≤ c) : C.card - P.card ≤ (avail.filter (v ≤ ·)).card :=
  count_rule hPC fun c hc => Finset.mem_filter.2 ⟨havail hc, hmin c hc⟩

/-- Step of the availability invariant: if `C` is a clique of the relation `R` (on increasing
pairs), all new elements of `C` are available and `v` is the least of them, then the new
elements of `C` beyond `P ∪ {v}` lie in `nxt = {w ∈ avail | v < w ∧ R v w}`. -/
theorem avail_step {R : ℕ → ℕ → Prop} [DecidableRel R] {P C avail : Finset ℕ} {v : ℕ}
    (hclique : ∀ a ∈ C, ∀ b ∈ C, a < b → R a b) (havail : C \ P ⊆ avail) (hv : v ∈ C \ P)
    (hmin : ∀ c ∈ C \ P, v ≤ c) :
    C \ insert v P ⊆ avail.filter fun w => v < w ∧ R v w := by
  intro c hc
  rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hc
  have hcP : c ∈ C \ P := Finset.mem_sdiff.2 ⟨hc.1, hc.2.2⟩
  have hvc : v < c := lt_of_le_of_ne (hmin c hcP) (Ne.symm hc.2.1)
  exact Finset.mem_filter.2 ⟨havail hcP, hvc, hclique v (Finset.mem_sdiff.1 hv).1 c hc.1 hvc⟩

/-! ### An abstract search pruned by the two rules -/

/-- The states `(P, avail)` of a depth-first search over `pool` that extends a set `P` by an
available `v` unless the scan has stopped (`popcount(tmp) < need`), the count rule fires, or
the symmetry rule fires. A concrete search (for instance on bit masks) is complete as soon as
it visits every state of `Visit` with `|P| = k`. -/
inductive Visit (R : ℕ → ℕ → Prop) [DecidableRel R] (gs : List (ℕ → ℕ)) (k : ℕ)
    (pool : Finset ℕ) : Finset ℕ → Finset ℕ → Prop
  | root : Visit R gs k pool ∅ pool
  | child {P avail : Finset ℕ} {v : ℕ} : Visit R gs k pool P avail → v ∈ avail →
      k - P.card ≤ (avail.filter (v ≤ ·)).card →
      ¬ (avail.filter fun w => v < w ∧ R v w).card < k - P.card - 1 →
      ¬ SymPruned gs (insert v P) v →
      Visit R gs k pool (insert v P) (avail.filter fun w => v < w ∧ R v w)

/-- **Completeness of the pruned search.** Every `k`-element clique `C ⊆ pool` that passes the
`min_lex` test is visited: each of its initial segments, and in particular `C` itself, is a
state of `Visit`. -/
theorem visit_complete {R : ℕ → ℕ → Prop} [DecidableRel R] {gs : List (ℕ → ℕ)} {k : ℕ}
    {pool C : Finset ℕ} (hpool : C ⊆ pool) (hcard : C.card = k)
    (hclique : ∀ a ∈ C, ∀ b ∈ C, a < b → R a b) (hcanon : MinLex gs C) :
    ∀ d, d ≤ k → ∃ P avail, P ⊆ C ∧ P.card = d ∧ (∀ p ∈ P, ∀ c ∈ C \ P, p < c) ∧
      C \ P ⊆ avail ∧ Visit R gs k pool P avail := by
  intro d
  induction d with
  | zero =>
    intro _
    exact ⟨∅, pool, Finset.empty_subset C, Finset.card_empty,
      fun p hp => absurd hp (Finset.notMem_empty p),
      fun c hc => hpool (Finset.mem_sdiff.1 hc).1, Visit.root⟩
  | succ d ih =>
    intro hd
    obtain ⟨P, avail, hPC, hPd, hseg, havail, hvis⟩ := ih (Nat.le_of_succ_le hd)
    have hne : (C \ P).Nonempty := by
      rw [← Finset.card_pos]
      have := Finset.card_sdiff_add_card_eq_card hPC
      omega
    set v := (C \ P).min' hne with hvdef
    have hv : v ∈ C \ P := Finset.min'_mem (C \ P) hne
    have hmin : ∀ c ∈ C \ P, v ≤ c := fun c hc => Finset.min'_le (C \ P) c hc
    have hvC : v ∈ C := (Finset.mem_sdiff.1 hv).1
    have hvP : v ∉ P := (Finset.mem_sdiff.1 hv).2
    have hMC : insert v P ⊆ C := Finset.insert_subset hvC hPC
    have hMcard : (insert v P).card = d + 1 := by rw [Finset.card_insert_of_notMem hvP, hPd]
    have hstep := avail_step hclique havail hv hmin
    have hnew : ∀ c ∈ C, c ∉ insert v P → v < c := by
      intro c hc hcM
      rw [Finset.mem_insert, not_or] at hcM
      exact lt_of_le_of_ne (hmin c (Finset.mem_sdiff.2 ⟨hc, hcM.2⟩)) (Ne.symm hcM.1)
    refine ⟨insert v P, avail.filter fun w => v < w ∧ R v w, hMC, hMcard, ?_, hstep, ?_⟩
    · intro p hp c hc
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hc
      rcases Finset.mem_insert.1 hp with rfl | hp
      · exact hnew c hc.1 (by rw [Finset.mem_insert, not_or]; exact hc.2)
      · exact hseg p hp c (Finset.mem_sdiff.2 ⟨hc.1, hc.2.2⟩)
    · refine Visit.child hvis (havail hv) ?_ ?_ ?_
      · have := scan_guard hPC havail hmin
        omega
      · intro hlt
        refine count_rule_prune (k := k) ?_ hMC hcard hstep
        omega
      · intro hp
        exact not_minLex_of_symPruned hp hMC hnew hcanon

/-- Completeness at full depth: a `MinLex` clique of size `k` inside `pool` is a visited state. -/
theorem visit_complete_full {R : ℕ → ℕ → Prop} [DecidableRel R] {gs : List (ℕ → ℕ)} {k : ℕ}
    {pool C : Finset ℕ} (hpool : C ⊆ pool) (hcard : C.card = k)
    (hclique : ∀ a ∈ C, ∀ b ∈ C, a < b → R a b) (hcanon : MinLex gs C) :
    ∃ avail, Visit R gs k pool C avail := by
  obtain ⟨P, avail, hPC, hPd, -, -, hvis⟩ :=
    visit_complete hpool hcard hclique hcanon k le_rfl
  have hPeq : P = C := Finset.eq_of_subset_of_card_le hPC (by omega)
  exact ⟨avail, hPeq ▸ hvis⟩

/-! ### Transport along a strictly increasing relabelling -/

/-- A relabelling that is strictly increasing on `A ∪ B` preserves and reflects `LexLt`. -/
theorem lexLt_image_iff {φ : ℕ → ℕ} {S A B : Finset ℕ}
    (hφ : ∀ x ∈ S, ∀ y ∈ S, x < y → φ x < φ y) (hA : A ⊆ S) (hB : B ⊆ S) :
    LexLt (A.image φ) (B.image φ) ↔ LexLt A B := by
  have hinj : ∀ x ∈ S, ∀ y ∈ S, φ x = φ y → x = y := by
    intro x hx y hy hxy
    rcases Nat.lt_trichotomy x y with h | h | h
    · exact absurd hxy (hφ x hx y hy h).ne
    · exact h
    · exact absurd hxy (hφ y hy x hx h).ne'
  have hlt : ∀ x ∈ S, ∀ y ∈ S, φ x < φ y → x < y := by
    intro x hx y hy hxy
    rcases Nat.lt_trichotomy x y with h | h | h
    · exact h
    · exact absurd hxy (by rw [h]; exact lt_irrefl _)
    · exact absurd hxy (not_lt.2 (hφ y hy x hx h).le)
  have key : ∀ A B : Finset ℕ, A ⊆ S → B ⊆ S → LexLt A B → LexLt (A.image φ) (B.image φ) := by
    intro A B hA hB ⟨e, heA, heB, he⟩
    refine ⟨φ e, Finset.mem_image_of_mem φ heA, ?_, fun y hy => ?_⟩
    · intro h
      obtain ⟨b, hb, hbe⟩ := Finset.mem_image.1 h
      exact heB (hinj b (hB hb) e (hA heA) hbe ▸ hb)
    · constructor
      · intro h
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
        exact Finset.mem_image_of_mem φ ((he a (hlt a (hA ha) e (hA heA) hy)).1 ha)
      · intro h
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 h
        exact Finset.mem_image_of_mem φ ((he b (hlt b (hB hb) e (hA heA) hy)).2 hb)
  have himg : ∀ A B : Finset ℕ, A ⊆ S → B ⊆ S → A.image φ = B.image φ → A = B := by
    intro A B hA hB h
    ext x
    constructor
    · intro hx
      obtain ⟨b, hb, hbx⟩ := Finset.mem_image.1 (h ▸ Finset.mem_image_of_mem φ hx)
      exact hinj b (hB hb) x (hA hx) hbx ▸ hb
    · intro hx
      obtain ⟨a, ha, hax⟩ := Finset.mem_image.1 (h.symm ▸ Finset.mem_image_of_mem φ hx)
      exact hinj a (hA ha) x (hB hx) hax ▸ ha
  constructor
  · intro h
    rcases lexLt_trichotomy A B with h1 | h1 | h1
    · exact absurd (h1 ▸ h) (LexLt.irrefl _)
    · exact h1
    · exact absurd (key B A hB hA h1) h.asymm
  · exact key A B hA hB

/-- Transport of the `min_lex` test along a relabelling `φ` that is strictly increasing on `S`
(for instance pool index `↦` cell id): if each `g` of `gs` maps `S` to itself and is
intertwined with the corresponding `ρ` of `ρs` (`ρ (φ x) = φ (g x)` on `S`), then for `C ⊆ S`
the image `φ(C)` passes the test for `ρs` iff `C` passes it for `gs`. -/
theorem minLex_image_iff {φ : ℕ → ℕ} {S : Finset ℕ}
    (hφ : ∀ x ∈ S, ∀ y ∈ S, x < y → φ x < φ y) {gs ρs : List (ℕ → ℕ)}
    (hrel : List.Forall₂ (fun g ρ => (∀ x ∈ S, g x ∈ S) ∧ ∀ x ∈ S, ρ (φ x) = φ (g x)) gs ρs)
    {C : Finset ℕ} (hC : C ⊆ S) : MinLex ρs (C.image φ) ↔ MinLex gs C := by
  induction hrel with
  | nil => exact ⟨fun _ => minLex_nil C, fun _ => minLex_nil _⟩
  | @cons g ρ gs ρs hgρ _ ih =>
    rw [minLex_cons, minLex_cons, ih]
    have hgC : C.image g ⊆ S := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact hgρ.1 x (hC hx)
    have himg : (C.image φ).image ρ = (C.image g).image φ := by
      rw [Finset.image_image, Finset.image_image]
      exact Finset.image_congr fun x hx => hgρ.2 x (hC (Finset.mem_coe.1 hx))
    rw [himg, lexLt_image_iff hφ hC hgC]
    have hne : (C.image g).image φ ≠ C.image φ ↔ C.image g ≠ C := by
      constructor
      · intro h h'
        exact h (by rw [h'])
      · intro h h'
        rcases lexLt_trichotomy (C.image g) C with h1 | h1 | h1
        · exact h h1
        · exact LexLt.irrefl _ (h' ▸ (lexLt_image_iff hφ hgC hC).2 h1)
        · exact LexLt.irrefl _ (h' ▸ (lexLt_image_iff hφ hC hgC).2 h1)
    rw [hne]

end N101213Core
