module

public import N101213RootSound.Tables
public import N101213RootSound.Arith
public import N101213RootSound.Step

/-!
# `N101213RootSound.Search`: the search frames follow the pruned search

Specification-level description of the stacks of the root-layer search of `N101213VM.Root`
and the one-step invariant.

A **reversed prefix** `Pr` is the list of the chosen pool indices, most recent first.
* `availR g Pr` — the candidates of the prefix (`avail` of ISA 6.1), an increasing list.
* `mkFrame env k Pr Tl` — the VM frame of the prefix `Pr` with remaining candidates `Tl`.
* `belowR g Pr` — the frames under a frame of prefix `Pr`: for every proper suffix `Pr'` of
  `Pr`, extended by `c`, the frame of `Pr'` with the candidates after `c`.
* `Inv g k specs` — the stack is empty or is a frame `(Pr, Tl)` on top of `belowR g Pr`, with
  `Tl` a suffix of `availR g Pr`.
* `Valid g k Q` — `Q` is a path of the abstract search `Visit` (list form): every step passes
  the loop guard, the count rule and the symmetry rule.
* `Pending g k specs Q` — the leaf `Q` (valid, of length `k`) still has to be emitted: it
  extends `v :: Pr` for a frame `(Pr, Tl)` of the stack and a remaining candidate `v ∈ Tl`.

`step_inv` (the loop invariant): one step from a stack satisfying `Inv` either is silent, keeps
`Inv` and keeps every pending leaf pending, or emits a leaf `Qr`: its state is `stR env Qr`,
its packed prefix is `packR Qr`, the new stack is `belowR g Qr`, and every pending leaf is `Qr`
or stays pending. The VM prunes by the packed count digit and the packed symmetry test; the
table lemmas `count_eq` and `sym_sound` show that it prunes no more than `Valid` allows.
-/

@[expose] public section

namespace N101213RootSound

open N101213VM N101213Core

/-! ### Specification-level stacks -/

/-- The record of pool cell `v`. -/
abbrev cellAt (env : Env) (v : ℕ) : Cell := env.pool.getD v default

/-- The candidates of the reversed prefix `Pr` (increasing): the whole pool for the empty
prefix; after choosing `c`, the candidates above `c` that are compatible with `c`. -/
def availR (g : Grid) : List ℕ → List ℕ
  | [] => List.range (pool g).length
  | c :: Pr =>
    ((availR g Pr).filter fun w => decide (c < w)).filter fun w => decide (PoolCompat g c w)

/-- The frames below a frame of prefix `Pr`, top first. -/
def belowR (g : Grid) : List ℕ → List (List ℕ × List ℕ)
  | [] => []
  | c :: Pr => (Pr, (availR g Pr).filter fun w => decide (c < w)) :: belowR g Pr

/-- Every cell of the reversed prefix was a candidate of the prefix before it. -/
def PrefOK (g : Grid) : List ℕ → Prop
  | [] => True
  | c :: Pr => c ∈ availR g Pr ∧ PrefOK g Pr

/-- The sum of the field `f` over the cells of a reversed prefix, in the order the VM adds. -/
def accV (f : Cell → ℕ) (env : Env) : List ℕ → ℕ
  | [] => 0
  | c :: Pr => accV f env Pr + f (cellAt env c)

/-- The VM box of a reversed prefix: both anchors, then one `setFast` per chosen cell. -/
noncomputable def stR (env : Env) : List ℕ → State
  | [] => ⟨⟨env.anchor0, env.anchor1, Box2.zero, Box2.zero⟩, Group4.zero, Group4.zero, Group4.zero⟩
  | c :: Pr => setFast (stR env Pr) (2 + Pr.length) (cellAt env c).box

/-- The VM frame of the reversed prefix `Pr` with remaining candidates `Tl`. -/
noncomputable def mkFrame (env : Env) (k : ℕ) (Pr Tl : List ℕ) : Frame :=
  ⟨Tl.map (cellAt env), Tl.length, sumX (Tl.map (cellAt env)),
    ⟨k - Pr.length, accV Cell.rbit env Pr, accV Cell.g1 env Pr, accV Cell.g2 env Pr,
      accV Cell.g3 env Pr, packR Pr, 2 + Pr.length, stR env Pr⟩⟩

/-- The VM stack of a list of `(prefix, candidates)` pairs. -/
noncomputable def toStack (env : Env) (k : ℕ) (specs : List (List ℕ × List ℕ)) : List Frame :=
  specs.map fun e => mkFrame env k e.1 e.2

/-- The stack invariant: empty, or a frame `(Pr, Tl)` with `Tl` a suffix of the candidates of
`Pr`, on top of `belowR g Pr`. -/
def Inv (g : Grid) (k : ℕ) (specs : List (List ℕ × List ℕ)) : Prop :=
  specs = [] ∨ ∃ Pr Tl, specs = (Pr, Tl) :: belowR g Pr ∧ PrefOK g Pr ∧ Pr.length < k ∧
    Tl <:+ availR g Pr

/-- A path of the abstract pruned search, as a reversed list: each step `v` after `Pr` is a
candidate that passes the loop guard, the count rule and the symmetry rule (the premises of
`Visit.child`). -/
def Valid (g : Grid) (k : ℕ) : List ℕ → Prop
  | [] => True
  | v :: Pr => Valid g k Pr ∧ v ∈ availR g Pr ∧
      k - Pr.length ≤ ((availR g Pr).filter fun w => decide (v ≤ w)).length ∧
      ¬ (availR g (v :: Pr)).length < k - Pr.length - 1 ∧
      ¬ SymPruned (poolMaps g) (insert v Pr.toFinset) v

/-- The leaf `Q` is still to be emitted from the stack `specs`. -/
def Pending (g : Grid) (k : ℕ) (specs : List (List ℕ × List ℕ)) (Q : List ℕ) : Prop :=
  Valid g k Q ∧ Q.length = k ∧ ∃ e ∈ specs, ∃ v ∈ e.2, v :: e.1 <:+ Q

/-! ### Candidates and prefixes -/

theorem availR_cons (g : Grid) (c : ℕ) (Pr : List ℕ) : availR g (c :: Pr) =
    ((availR g Pr).filter fun w => decide (c < w)).filter fun w => decide (PoolCompat g c w) :=
  rfl

theorem belowR_cons (g : Grid) (c : ℕ) (Pr : List ℕ) : belowR g (c :: Pr) =
    (Pr, (availR g Pr).filter fun w => decide (c < w)) :: belowR g Pr := rfl

theorem availR_pairwise (g : Grid) : ∀ Pr : List ℕ, (availR g Pr).Pairwise (· < ·)
  | [] => List.pairwise_lt_range
  | _ :: Pr => ((availR_pairwise g Pr).filter _).filter _

theorem availR_sublist (g : Grid) : ∀ Pr : List ℕ,
    (availR g Pr).Sublist (List.range (pool g).length)
  | [] => List.Sublist.refl _
  | _ :: Pr => (List.filter_sublist.trans List.filter_sublist).trans (availR_sublist g Pr)

theorem mem_availR_lt {g : Grid} {Pr : List ℕ} {w : ℕ} (h : w ∈ availR g Pr) :
    w < (pool g).length :=
  List.mem_range.1 ((availR_sublist g Pr).subset h)

theorem mem_availR_cons {g : Grid} {c w : ℕ} {Pr : List ℕ} (h : w ∈ availR g (c :: Pr)) :
    w ∈ availR g Pr ∧ c < w := by
  rw [availR_cons, List.mem_filter, List.mem_filter] at h
  exact ⟨h.1.1, by simpa using h.1.2⟩

/-- Every candidate of a prefix exceeds every cell of the prefix. -/
theorem prefOK_lt {g : Grid} : ∀ {Pr : List ℕ}, PrefOK g Pr → ∀ p ∈ Pr, ∀ w ∈ availR g Pr, p < w
  | [], _, _, hp, _, _ => absurd hp List.not_mem_nil
  | _ :: _, h, p, hp, w, hw => by
    obtain ⟨hw1, hcw⟩ := mem_availR_cons hw
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hcw
    · exact prefOK_lt h.2 p hp w hw1

/-- A reversed prefix is strictly decreasing. -/
theorem prefOK_pairwise {g : Grid} : ∀ {Pr : List ℕ}, PrefOK g Pr → Pr.Pairwise (· > ·)
  | [], _ => List.Pairwise.nil
  | c :: _, h => List.pairwise_cons.2 ⟨fun p hp => prefOK_lt h.2 p hp c h.1, prefOK_pairwise h.2⟩

theorem prefOK_mem_lt {g : Grid} : ∀ {Pr : List ℕ}, PrefOK g Pr → ∀ p ∈ Pr, p < (pool g).length
  | [], _, _, hp => absurd hp List.not_mem_nil
  | _ :: _, h, p, hp => by
    rcases List.mem_cons.1 hp with rfl | hp
    · exact mem_availR_lt h.1
    · exact prefOK_mem_lt h.2 p hp

theorem Valid.prefOK {g : Grid} {k : ℕ} : ∀ {Q : List ℕ}, Valid g k Q → PrefOK g Q
  | [], _ => trivial
  | _ :: _, h => ⟨h.2.1, Valid.prefOK h.1⟩

/-- A suffix of a valid path (an earlier state of the search) is valid. -/
theorem Valid.suffix {g : Grid} {k : ℕ} : ∀ {q a : List ℕ}, a <:+ q → Valid g k q → Valid g k a
  | [], a, h, _ => by
    rw [List.suffix_nil] at h
    subst h
    trivial
  | _ :: _, a, h, hv => by
    rcases List.suffix_cons_iff.1 h with rfl | h'
    · exact hv
    · exact Valid.suffix h' hv.1

/-- The frames below a prefix of length at most `k` satisfy the stack invariant. -/
theorem inv_belowR {g : Grid} {k : ℕ} : ∀ {Pr : List ℕ}, PrefOK g Pr → Pr.length ≤ k →
    Inv g k (belowR g Pr)
  | [], _, _ => Or.inl rfl
  | c :: Pr, h, hlen =>
    Or.inr ⟨Pr, _, rfl, h.2, Nat.lt_of_succ_le hlen, filter_gt_suffix (availR_pairwise g Pr) c⟩

theorem not_pending_nil (g : Grid) (k : ℕ) (Q : List ℕ) : ¬ Pending g k [] Q := by
  rintro ⟨-, -, e, he, -⟩
  exact absurd he List.not_mem_nil

/-! ### Small Boolean facts -/

theorem ble_false_of_not_le {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true hb) h

theorem beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem succ_eq_of_sub_eq_one {a b : ℕ} (h : b - a = 1) : a + 1 = b := by omega

theorem succ_lt_of_sub_ne_one {a b : ℕ} (h1 : a < b) (h : b - a ≠ 1) : a + 1 < b := by omega

theorem bsel_self {α : Type} (c : Bool) (a : α) : bsel c a a = a := by
  cases c <;> rfl

/-- The packed symmetry test of the VM: `lim ≤ c1 ∨ lim ≤ c2 ∨ lim ≤ c3`. -/
noncomputable def symSkip (lim c1 c2 c3 : ℕ) : Bool :=
  bsel (Nat.ble lim c1) true (bsel (Nat.ble lim c2) true (Nat.ble lim c3))

theorem symSkip_or {lim c1 c2 c3 : ℕ} (h : symSkip lim c1 c2 c3 = true) :
    lim ≤ c1 ∨ lim ≤ c2 ∨ lim ≤ c3 := by
  unfold symSkip at h
  by_cases h1 : lim ≤ c1
  · exact Or.inl h1
  · rw [ble_false_of_not_le h1, bsel_false] at h
    by_cases h2 : lim ≤ c2
    · exact Or.inr (Or.inl h2)
    · rw [ble_false_of_not_le h2, bsel_false] at h
      exact Or.inr (Or.inr (Nat.le_of_ble_eq_true h))

/-! ### One step on an explicit frame -/

/-- A frame whose loop guard fails is popped. -/
theorem step1_pop {bm : ℕ} {tmp : List Cell} {cnt x need code i1 i2 i3 pc slot : ℕ} {st : State}
    {rest : List Frame} (h : Nat.ble need cnt = false) :
    step1 bm (⟨tmp, cnt, x, ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩ :: rest) = Burst.more rest := by
  cases tmp <;> simp only [step1, stepK, h, bsel_false]

/-- One step on a frame with a candidate `c`: the loop guard, then for `need = 1` the symmetry
test (skip or leaf), otherwise the count digit and the symmetry test (skip or push). -/
theorem step1_cons (bm : ℕ) (c : Cell) (tl : List Cell) (cnt x need code i1 i2 i3 pc slot : ℕ)
    (st : State) (rest : List Frame) :
    step1 bm (⟨c :: tl, cnt, x, ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩ :: rest) =
      bsel (Nat.ble need cnt)
        (bsel (Nat.beq need 1)
          (bsel (symSkip (code + c.w) (i1 + c.g1) (i2 + c.g2) (i3 + c.g3))
            (Burst.more
              (⟨tl, cnt - 1, x - c.bitB, ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩ :: rest))
            (Burst.leaf
              (⟨tl, cnt - 1, x - c.bitB, ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩ :: rest)
              (setFast st slot c.box) (pc * 32 + c.idx)))
          (bsel (Nat.ble (need - 1) ((x - c.bitB) * c.rowRev / bm % 32))
            (bsel (symSkip (code + c.w) (i1 + c.g1) (i2 + c.g2) (i3 + c.g3))
              (Burst.more
                (⟨tl, cnt - 1, x - c.bitB, ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩ :: rest))
              (Burst.more
                (⟨(filterRow c.row tl).l, (x - c.bitB) * c.rowRev / bm % 32,
                    (filterRow c.row tl).x,
                    ⟨need - 1, code + c.rbit, i1 + c.g1, i2 + c.g2, i3 + c.g3,
                      pc * 32 + c.idx, slot + 1, setFast st slot c.box⟩⟩ ::
                  ⟨tl, cnt - 1, x - c.bitB, ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩ :: rest)))
            (Burst.more
              (⟨tl, cnt - 1, x - c.bitB, ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩ :: rest))))
        (Burst.more rest) := rfl

/-! ### Table lemmas -/

theorem sumX_cons (c : Cell) (l : List Cell) : sumX (c :: l) = c.bitB + sumX l := rfl

theorem lenC_cons (c : Cell) (l : List Cell) : lenC (c :: l) = lenC l + 1 := rfl

theorem lenC_map (env : Env) (l : List ℕ) : lenC (l.map (cellAt env)) = l.length := by
  induction l with
  | nil => rfl
  | cons u l ih => rw [List.map_cons, lenC_cons, ih, List.length_cons]

theorem filterRow_cons (row : ℕ) (u : Cell) (l : List Cell) : filterRow row (u :: l) =
    bsel (Nat.beq (row / u.bitB % 2) 1)
      ⟨u :: (filterRow row l).l, (filterRow row l).x + u.bitB⟩ (filterRow row l) := rfl

section Tables

variable {env : Env} {g : Grid} {k : ℕ}

/-- `x = Σ 32^u` over a list of cells in range. -/
theorem sumX_map (hT : RootTablesOK env g k) {l : List ℕ} (hl : ∀ u ∈ l, u < (pool g).length) :
    sumX (l.map (cellAt env)) = (l.map (32 ^ ·)).sum := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.map_cons, sumX_cons, ih fun w hw => hl w (List.mem_cons_of_mem u hw),
      hT.bitB_eq u (hl u List.mem_cons_self), List.map_cons, List.sum_cons]

/-- `filterRow` with the row of cell `v` keeps exactly the cells compatible with `v`. -/
theorem filterRow_map (hT : RootTablesOK env g k) {v : ℕ} (hv : v < (pool g).length) {l : List ℕ}
    (hl : ∀ u ∈ l, u < (pool g).length) :
    filterRow (cellAt env v).row (l.map (cellAt env)) =
      ⟨(l.filter fun w => decide (PoolCompat g v w)).map (cellAt env),
        sumX ((l.filter fun w => decide (PoolCompat g v w)).map (cellAt env))⟩ := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    have hu := hl u List.mem_cons_self
    rw [List.map_cons, filterRow_cons, ih fun w hw => hl w (List.mem_cons_of_mem u hw),
      hT.bitB_eq u hu]
    by_cases hc : PoolCompat g v u
    · have hb : Nat.beq ((cellAt env v).row / 32 ^ u % 2) 1 = true :=
        Nat.beq_eq_true_eq _ _ ▸ (hT.row_iff v hv u hu).2 hc
      rw [hb, bsel_true, List.filter_cons_of_pos (by simpa using hc), List.map_cons, sumX_cons,
        hT.bitB_eq u hu, Nat.add_comm]
    · have hb : Nat.beq ((cellAt env v).row / 32 ^ u % 2) 1 = false :=
        beq_false_of_ne fun h => hc ((hT.row_iff v hv u hu).1 h)
      rw [hb, bsel_false, List.filter_cons_of_neg (by simpa using hc)]

/-- **Count digit.** The digit `32^(m-1)` of `x · rowRev(v)` is the number of the listed cells
that are compatible with `v` (at most `31` cells, all in range). -/
theorem count_eq (hT : RootTablesOK env g k) {v : ℕ} (hv : v < (pool g).length) {l : List ℕ}
    (hl : ∀ u ∈ l, u < (pool g).length) (hlen : l.length ≤ 31) :
    sumX (l.map (cellAt env)) * (cellAt env v).rowRev / env.bm % 32 =
      (l.filter fun w => decide (PoolCompat g v w)).length := by
  have hdig : ∀ j, j < (pool g).length - 1 → (cellAt env v).rowRev / 32 ^ j % 32 ≤ 1 := by
    intro j hj
    have h := hT.rowRev_digit v hv ((pool g).length - 1 - j) (by omega)
    rw [show (pool g).length - 1 - ((pool g).length - 1 - j) = j by omega] at h
    rw [h]
    split <;> omega
  have hd : ∀ u ∈ l, (cellAt env v).rowRev / 32 ^ ((pool g).length - 1 - u) % 32 ≤ 1 := by
    intro u hu
    rw [hT.rowRev_digit v hv u (hl u hu)]
    split <;> omega
  rw [sumX_map hT hl, hT.bm_eq,
    count_digit hdig (fun u hu => by have := hl u hu; omega) hlen hd, ← sum_indicator]
  exact congrArg List.sum (List.map_congr_left fun u hu => hT.rowRev_digit v hv u (hl u hu))

/-- The sum of a field over a duplicate-free reversed prefix, as a sum over the set. -/
theorem accV_eq_sum (f : Cell → ℕ) (env : Env) : ∀ {Pr : List ℕ}, Pr.Nodup →
    accV f env Pr = ∑ c ∈ Pr.toFinset, f (cellAt env c)
  | [], _ => rfl
  | c :: Pr, h => by
    rw [List.nodup_cons] at h
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using h.1), accV, accV_eq_sum f env h.2,
      Nat.add_comm]

/-- One map of the packed symmetry test. -/
theorem sym_one (hg : g.WF) (hT : RootTablesOK env g k) {Pr : List ℕ} {v : ℕ}
    (hPr : ∀ c ∈ Pr, c < v) (hnd : Pr.Nodup) (hv : v < (pool g).length) {ρ : ℕ → ℕ}
    (hρ : ρ ∈ rhoList g.ny) (gf : Cell → ℕ)
    (hgf : ∀ c, c < (pool g).length →
      gf (cellAt env c) = 2 ^ ((pool g).length - 1 - poolMap g ρ c))
    (hle : accV Cell.rbit env Pr + (cellAt env v).w ≤ accV gf env Pr + gf (cellAt env v)) :
    SymPruned (poolMaps g) (insert v Pr.toFinset) v := by
  have hmem : poolMap g ρ ∈ poolMaps g := List.mem_map_of_mem hρ
  have hlt : ∀ c ∈ insert v Pr.toFinset, c < (pool g).length := by
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hv
    · exact (hPr c (List.mem_toFinset.1 hc)).trans hv
  have hvP : v ∉ Pr.toFinset := fun h => absurd (hPr v (List.mem_toFinset.1 h)) (lt_irrefl v)
  refine symPruned_of_le (m := (pool g).length) hmem (fun c hc => poolMaps_lt hg hmem (hlt c hc))
    ((poolMaps_injOn hg hmem).mono fun c hc =>
      Finset.mem_coe.2 (Finset.mem_range.2 (hlt c (Finset.mem_coe.1 hc)))) ?_
  have h1 : accV Cell.rbit env Pr = revCode (pool g).length Pr.toFinset := by
    rw [accV_eq_sum _ _ hnd]
    exact Finset.sum_congr rfl fun c hc =>
      hT.rbit_eq c ((hPr c (List.mem_toFinset.1 hc)).trans hv)
  have h2 : accV gf env Pr + gf (cellAt env v) =
      ∑ c ∈ insert v Pr.toFinset, 2 ^ ((pool g).length - 1 - poolMap g ρ c) := by
    rw [Finset.sum_insert hvP, accV_eq_sum _ _ hnd, hgf v hv, Nat.add_comm]
    exact congrArg _ (Finset.sum_congr rfl fun c hc =>
      hgf c ((hPr c (List.mem_toFinset.1 hc)).trans hv))
  rw [← h1, ← h2, ← hT.w_eq v hv]
  exact hle

/-- **Symmetry test.** If the VM skips `v` after the prefix `Pr` by its packed symmetry test,
the irreparable symmetry rule `SymPruned` holds for `Pr ∪ {v}`. -/
theorem sym_sound (hg : g.WF) (hT : RootTablesOK env g k) {Pr : List ℕ} {v : ℕ}
    (hPr : ∀ c ∈ Pr, c < v) (hnd : Pr.Nodup) (hv : v < (pool g).length)
    (h : symSkip (accV Cell.rbit env Pr + (cellAt env v).w)
      (accV Cell.g1 env Pr + (cellAt env v).g1) (accV Cell.g2 env Pr + (cellAt env v).g2)
      (accV Cell.g3 env Pr + (cellAt env v).g3) = true) :
    SymPruned (poolMaps g) (insert v Pr.toFinset) v := by
  rcases symSkip_or h with h1 | h2 | h3
  · exact sym_one hg hT hPr hnd hv (ρ := rho1 g.ny) (by simp [rhoList]) Cell.g1 hT.g1_eq h1
  · exact sym_one hg hT hPr hnd hv (ρ := rho2 g.ny) (by simp [rhoList]) Cell.g2 hT.g2_eq h2
  · exact sym_one hg hT hPr hnd hv (ρ := rho3 g.ny) (by simp [rhoList]) Cell.g3 hT.g3_eq h3

end Tables

/-! ### The loop invariant -/

/-- What one step from the stack `specs` must satisfy: a silent step keeps the invariant and
every pending leaf; a leaf step emits `Qr` with state `stR env Qr` and packed prefix `packR Qr`,
leaves the stack `belowR g Qr`, and every pending leaf is `Qr` or stays pending. -/
def StepPost (env : Env) (g : Grid) (k : ℕ) (specs : List (List ℕ × List ℕ)) : Burst → Prop
  | Burst.more S' => ∃ specs', S' = toStack env k specs' ∧ Inv g k specs' ∧
      ∀ Q, Pending g k specs Q → Pending g k specs' Q
  | Burst.leaf S' st pc => ∃ Qr : List ℕ, Qr.length = k ∧ PrefOK g Qr ∧ st = stR env Qr ∧
      pc = packR Qr ∧ S' = toStack env k (belowR g Qr) ∧
      ∀ Q, Pending g k specs Q → Q = Qr ∨ Pending g k (belowR g Qr) Q
  | Burst.exhausted => True
  | Burst.fail => True

section Step

variable {env : Env} {g : Grid} {k : ℕ}

/-- **Loop invariant, one step.** From a frame `(Pr, Tl)` on top of `belowR g Pr` (`Tl` a
suffix of the candidates of `Pr`, `|Pr| < k`) one step of the VM search satisfies `StepPost`:
the VM pops only when the loop guard of `Valid` fails, skips a candidate only when the count
rule or the symmetry rule of `Valid` fires, and otherwise pushes the child frame or emits the
leaf. -/
theorem step_inv (hg : g.WF) (hT : RootTablesOK env g k) {Pr Tl : List ℕ} (hP : PrefOK g Pr)
    (hlen : Pr.length < k) (hTl : Tl <:+ availR g Pr) :
    StepPost env g k ((Pr, Tl) :: belowR g Pr)
      (step1 env.bm (toStack env k ((Pr, Tl) :: belowR g Pr))) := by
  have hsorted := availR_pairwise g Pr
  by_cases hguard : k - Pr.length ≤ Tl.length
  swap
  · -- the loop guard fails: the frame is popped, and no pending leaf goes through it
    have e : step1 env.bm (toStack env k ((Pr, Tl) :: belowR g Pr)) =
        Burst.more (toStack env k (belowR g Pr)) := step1_pop (ble_false_of_not_le hguard)
    rw [e]
    refine ⟨belowR g Pr, rfl, inv_belowR hP hlen.le, ?_⟩
    rintro Q ⟨hQv, hQl, e', he', v, hv, hsuf⟩
    rcases List.mem_cons.1 he' with heq | he'
    · exfalso
      subst heq
      have h1 : k - Pr.length ≤ ((availR g Pr).filter fun w => decide (v ≤ w)).length :=
        (Valid.suffix hsuf hQv).2.2.1
      have h2 : ((availR g Pr).filter fun w => decide (v ≤ w)).length ≤ Tl.length :=
        length_filter_ge_le hsorted hTl hv
      exact hguard (h1.trans h2)
    · exact ⟨hQv, hQl, e', he', v, hv, hsuf⟩
  · cases Tl with
    | nil =>
      rw [List.length_nil] at hguard
      omega
    | cons v tl =>
      have hvA : v ∈ availR g Pr := hTl.subset List.mem_cons_self
      have hvm : v < (pool g).length := mem_availR_lt hvA
      have htl : tl = (availR g Pr).filter fun w => decide (v < w) := tail_eq_filter_gt hsorted hTl
      have htlS : tl <:+ availR g Pr := (List.suffix_cons v tl).trans hTl
      have htlm : ∀ u ∈ tl, u < (pool g).length := fun u hu => mem_availR_lt (htlS.subset hu)
      have htllen : tl.length ≤ 31 := by
        have h1 := (htlS.sublist.trans (availR_sublist g Pr)).length_le
        rw [List.length_range] at h1
        exact h1.trans hT.m_le
      have hchild : (tl.filter fun w => decide (PoolCompat g v w)) = availR g (v :: Pr) := by
        rw [availR_cons, ← htl]
      have hbelow : belowR g (v :: Pr) = (Pr, tl) :: belowR g Pr := by
        rw [belowR_cons, ← htl]
      have hPlt : ∀ p ∈ Pr, p < v := fun p hp => prefOK_lt hP p hp v hvA
      have hPnd : Pr.Nodup := (prefOK_pairwise hP).imp fun h => (ne_of_gt h)
      have hvP : PrefOK g (v :: Pr) := ⟨hvA, hP⟩
      have hx : sumX ((v :: tl).map (cellAt env)) - (cellAt env v).bitB =
          sumX (tl.map (cellAt env)) :=
        Nat.add_sub_cancel_left (cellAt env v).bitB (sumX (tl.map (cellAt env)))
      have hguard' : k - Pr.length ≤ tl.length + 1 := hguard
      -- a pending leaf goes through `v`, or is pending without `v`
      have hpend : ∀ Q, Pending g k ((Pr, v :: tl) :: belowR g Pr) Q →
          (v :: Pr <:+ Q ∧ Valid g k Q ∧ Q.length = k) ∨
            Pending g k ((Pr, tl) :: belowR g Pr) Q := by
        rintro Q ⟨hQv, hQl, e', he', u, hu, hsuf⟩
        rcases List.mem_cons.1 he' with heq | he'
        · subst heq
          rcases List.mem_cons.1 hu with rfl | hu
          · exact Or.inl ⟨hsuf, hQv, hQl⟩
          · exact Or.inr ⟨hQv, hQl, (Pr, tl), List.mem_cons_self, u, hu, hsuf⟩
        · exact Or.inr ⟨hQv, hQl, e', List.mem_cons_of_mem _ he', u, hu, hsuf⟩
      -- a skip of `v` is justified when no valid leaf goes through `v`
      have hskip : (¬ ∃ Q, v :: Pr <:+ Q ∧ Valid g k Q ∧ Q.length = k) →
          StepPost env g k ((Pr, v :: tl) :: belowR g Pr)
            (Burst.more (mkFrame env k Pr tl :: toStack env k (belowR g Pr))) := by
        intro hno
        refine ⟨(Pr, tl) :: belowR g Pr, rfl, Or.inr ⟨Pr, tl, rfl, hP, hlen, htlS⟩, fun Q hQ => ?_⟩
        rcases hpend Q hQ with h | h
        · exact absurd ⟨Q, h⟩ hno
        · exact h
      have e := step1_cons env.bm (cellAt env v) (tl.map (cellAt env)) (tl.length + 1)
        (sumX ((v :: tl).map (cellAt env))) (k - Pr.length) (accV Cell.rbit env Pr)
        (accV Cell.g1 env Pr) (accV Cell.g2 env Pr) (accV Cell.g3 env Pr) (packR Pr)
        (2 + Pr.length) (stR env Pr) (toStack env k (belowR g Pr))
      rw [hx, Nat.ble_eq_true_of_le hguard', bsel_true, hT.idx_eq v hvm,
        filterRow_map hT hvm htlm, count_eq hT hvm htlm htllen, hchild] at e
      by_cases hsym : symSkip (accV Cell.rbit env Pr + (cellAt env v).w)
          (accV Cell.g1 env Pr + (cellAt env v).g1) (accV Cell.g2 env Pr + (cellAt env v).g2)
          (accV Cell.g3 env Pr + (cellAt env v).g3) = true
      · -- skipped by the packed symmetry test
        have hS := sym_sound hg hT hPlt hPnd hvm hsym
        simp only [hsym, bsel_true, bsel_self] at e
        have e' : step1 env.bm (toStack env k ((Pr, v :: tl) :: belowR g Pr)) =
            Burst.more (mkFrame env k Pr tl :: toStack env k (belowR g Pr)) := e
        rw [e']
        refine hskip ?_
        rintro ⟨Q, hsuf, hQv, -⟩
        exact (Valid.suffix hsuf hQv).2.2.2.2 hS
      · have hsym' := Bool.eq_false_iff.2 hsym
        simp only [hsym', bsel_false] at e
        by_cases h1 : k - Pr.length = 1
        · -- the leaf `v :: Pr`
          have hb : Nat.beq (k - Pr.length) 1 = true := by rw [h1]; rfl
          rw [hb, bsel_true] at e
          have e' : step1 env.bm (toStack env k ((Pr, v :: tl) :: belowR g Pr)) =
              Burst.leaf (toStack env k (belowR g (v :: Pr))) (stR env (v :: Pr))
                (packR (v :: Pr)) := by
            rw [hbelow]
            exact e
          rw [e']
          have hk1 : (v :: Pr).length = k := succ_eq_of_sub_eq_one h1
          refine ⟨v :: Pr, hk1, hvP, rfl, rfl, rfl, fun Q hQ => ?_⟩
          rcases hpend Q hQ with ⟨hsuf, -, hQl⟩ | h
          · exact Or.inl (hsuf.eq_of_length (hk1.trans hQl.symm)).symm
          · exact Or.inr (hbelow ▸ h)
        · have hb : Nat.beq (k - Pr.length) 1 = false := beq_false_of_ne h1
          rw [hb, bsel_false] at e
          by_cases hcount : k - Pr.length - 1 ≤ (availR g (v :: Pr)).length
          · -- the child frame of `v :: Pr`
            rw [Nat.ble_eq_true_of_le hcount, bsel_true] at e
            have e' : step1 env.bm (toStack env k ((Pr, v :: tl) :: belowR g Pr)) =
                Burst.more (toStack env k
                  ((v :: Pr, availR g (v :: Pr)) :: (Pr, tl) :: belowR g Pr)) := e
            rw [e']
            have hk1 : (v :: Pr).length < k := succ_lt_of_sub_ne_one hlen h1
            refine ⟨_, rfl, Or.inr ⟨v :: Pr, availR g (v :: Pr), by rw [hbelow], hvP, hk1,
              List.suffix_refl _⟩, fun Q hQ => ?_⟩
            rcases hpend Q hQ with ⟨hsuf, hQv, hQl⟩ | h
            · obtain ⟨u, hu⟩ := suffix_extend hsuf (hQl ▸ hk1)
              exact ⟨hQv, hQl, (v :: Pr, availR g (v :: Pr)), List.mem_cons_self, u,
                (Valid.suffix hu hQv).2.1, hu⟩
            · obtain ⟨hQv, hQl, e'', he'', u, hu, hsuf⟩ := h
              exact ⟨hQv, hQl, e'', List.mem_cons_of_mem _ he'', u, hu, hsuf⟩
          · -- skipped by the count digit
            rw [ble_false_of_not_le hcount, bsel_false] at e
            have e' : step1 env.bm (toStack env k ((Pr, v :: tl) :: belowR g Pr)) =
                Burst.more (mkFrame env k Pr tl :: toStack env k (belowR g Pr)) := e
            rw [e']
            refine hskip ?_
            rintro ⟨Q, hsuf, hQv, -⟩
            exact (Valid.suffix hsuf hQv).2.2.2.1 (Nat.lt_of_not_le hcount)

/-- `step_inv` for any stack satisfying the invariant (the empty stack is exhausted). -/
theorem step_post (hg : g.WF) (hT : RootTablesOK env g k) {specs : List (List ℕ × List ℕ)}
    (hinv : Inv g k specs) : StepPost env g k specs (step1 env.bm (toStack env k specs)) := by
  rcases hinv with rfl | ⟨Pr, Tl, rfl, hP, hlen, hTl⟩
  · exact trivial
  · exact step_inv hg hT hP hlen hTl

/-- **Loop invariant, silent steps.** Silent steps keep the invariant and keep every pending
leaf pending. -/
theorem reaches_inv (hg : g.WF) (hT : RootTablesOK env g k) {S S1 : List Frame}
    (h : Reaches env.bm S S1) : ∀ specs, S = toStack env k specs → Inv g k specs →
      ∃ specs1, S1 = toStack env k specs1 ∧ Inv g k specs1 ∧
        ∀ Q, Pending g k specs Q → Pending g k specs1 Q := by
  induction h with
  | refl S => exact fun specs hS hinv => ⟨specs, hS, hinv, fun _ hQ => hQ⟩
  | step hs _ ih =>
    intro specs hS hinv
    have hpost := step_post hg hT hinv
    rw [← hS, hs] at hpost
    obtain ⟨specs', hS', hinv', hpend'⟩ := hpost
    obtain ⟨specs1, hS1, hinv1, hpend1⟩ := ih specs' hS' hinv'
    exact ⟨specs1, hS1, hinv1, fun Q hQ => hpend1 Q (hpend' Q hQ)⟩

/-- **The next leaf.** If `advance` reports a leaf from a stack satisfying the invariant, the
leaf is a prefix list `Qr` of length `k`; its state is `stR env Qr`, its packed prefix is
`packR Qr`, the stack after it is `belowR g Qr`, and every pending leaf is `Qr` or stays
pending. -/
theorem advance_leaf_inv (hg : g.WF) (hT : RootTablesOK env g k) {specs : List (List ℕ × List ℕ)}
    (hinv : Inv g k specs) {fuel : ℕ} {S' : List Frame} {st : State} {pc : ℕ}
    (h : advance env.bm fuel (toStack env k specs) = Adv.leaf S' st pc) :
    ∃ Qr : List ℕ, Qr.length = k ∧ PrefOK g Qr ∧ st = stR env Qr ∧ pc = packR Qr ∧
      S' = toStack env k (belowR g Qr) ∧
      ∀ Q, Pending g k specs Q → Q = Qr ∨ Pending g k (belowR g Qr) Q := by
  obtain ⟨S1, hr, hs⟩ := advance_leaf env.bm fuel _ S' st pc h
  obtain ⟨specs1, hS1, hinv1, hpend1⟩ := reaches_inv hg hT hr specs rfl hinv
  have hpost := step_post hg hT hinv1
  rw [← hS1, hs] at hpost
  obtain ⟨Qr, h1, h2, h3, h4, h5, h6⟩ := hpost
  exact ⟨Qr, h1, h2, h3, h4, h5, fun Q hQ => h6 Q (hpend1 Q hQ)⟩

/-- **Exhaustion.** If `advance` reports exhaustion from a stack satisfying the invariant, no
leaf is pending. -/
theorem advance_exhausted_inv (hg : g.WF) (hT : RootTablesOK env g k)
    {specs : List (List ℕ × List ℕ)} (hinv : Inv g k specs) {fuel : ℕ}
    (h : advance env.bm fuel (toStack env k specs) = Adv.exhausted) (Q : List ℕ) :
    ¬ Pending g k specs Q := by
  obtain ⟨S1, hr, hs⟩ := advance_exhausted env.bm fuel _ h
  obtain ⟨specs1, hS1, -, hpend1⟩ := reaches_inv hg hT hr specs rfl hinv
  have hnil : specs1 = [] := by
    have := step1_exhausted hs
    rw [hS1] at this
    exact List.map_eq_nil_iff.1 this
  intro hQ
  exact not_pending_nil g k Q (hnil ▸ hpend1 Q hQ)

end Step

end N101213RootSound
