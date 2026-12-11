module

public import N101213CoreVM.Body
public import N101213RootSound.Tables
public import N101213Sound.Leaves

/-!
# `N101213CoreSound.Cells`: the cell list and the box of a core

Milestone M5c-body. The cell-list test `cellsIn env.pool cells` of `N101213CoreVM.Body` and the
core box `coreState env cells`, read against the table predicate `RootTablesOK env g k`.

* `cellEq_eq`, `sublist_of_cellsIn`: an accepted cell list is a sublist of the pool (equal
  records, in pool order).
* `pool_map_idx`: under `RootTablesOK`, the `idx` fields of the pool are `0, 1, …, m - 1`.
* `CellsOK env g cells`: the consequences used later — the `idx` list is strictly increasing,
  every `idx` is `< (pool g).length`, and every cell is the pool record at its `idx`
  (`cellsOK_of_cellsIn`).
* `sort_toFinset_idx`, `card_toFinset_idx`: with `Q := (cells.map Cell.idx).toFinset`, the
  increasing list of `Q` is `cells.map Cell.idx` and `Q.card = cells.length`.
* `getFast_coreState` (**slot agreement**): for at most 14 cells, slot `i < cells.length + 2`
  of `coreState env cells` is `leafSlot env Q i` (the anchors, then the pool boxes of `Q` in
  increasing order). Slots `≥ cells.length + 2` are not compared.
-/

@[expose] public section

namespace N101213CoreSound

open N101213Core N101213VM N101213CoreVM N101213Sound N101213RootSound

/-! ### `cellsIn` -/

/-- `cellEq` compares all ten fields. -/
theorem cellEq_eq {a b : Cell} (h : cellEq a b = true) : a = b := by
  obtain ⟨abox, aidx, abit, arow, arev, aw, arb, a1, a2, a3⟩ := a
  obtain ⟨bbox, bidx, bbit, brow, brev, bw, brb, b1, b2, b3⟩ := b
  simp only [cellEq, band_iff, beq_iff] at h
  obtain ⟨hbox, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rw [box2Eq_eq hbox]

theorem cellsIn_nil_cons (c : Cell) (cs : List Cell) : cellsIn [] (c :: cs) = false := rfl

theorem cellsIn_cons_cons (u : Cell) (pool : List Cell) (c : Cell) (cs : List Cell) :
    cellsIn (u :: pool) (c :: cs) =
      @Bool.rec (fun _ => Bool) (cellsIn pool (c :: cs)) (band (cellEq u c) (cellsIn pool cs))
        (Nat.beq c.idx u.idx) := by
  cases h : Nat.beq c.idx u.idx <;> simp only [cellsIn, h]

/-- An accepted cell list is a sublist of the pool. -/
theorem sublist_of_cellsIn : ∀ (pool cells : List Cell), cellsIn pool cells = true →
    cells.Sublist pool
  | [], [], _ => List.Sublist.slnil
  | [], c :: cs, h => by
    rw [cellsIn_nil_cons] at h
    cases h
  | _ :: pool, [], _ => List.nil_sublist _
  | u :: pool, c :: cs, h => by
    rw [cellsIn_cons_cons] at h
    revert h
    refine brec_ind (P := fun b => b = true → (c :: cs).Sublist (u :: pool)) (fun _ h => ?_)
      fun _ h => ?_
    · exact (sublist_of_cellsIn pool (c :: cs) h).cons u
    · obtain ⟨h1, h2⟩ := band_iff.mp h
      rw [cellEq_eq h1]
      exact (sublist_of_cellsIn pool cs h2).cons_cons c

/-! ### The pool under `RootTablesOK` -/

/-- The `idx` fields of the pool records are `0, 1, …, m - 1`. -/
theorem pool_map_idx {env : Env} {g : Grid} {k : ℕ} (hT : RootTablesOK env g k) :
    env.pool.map Cell.idx = List.range (pool g).length := by
  refine List.ext_getElem ?_ fun i h1 h2 => ?_
  · rw [List.length_map, List.length_range, hT.pool_length]
  · rw [List.length_range] at h2
    have hi : i < env.pool.length := by rw [hT.pool_length]; exact h2
    rw [List.getElem_map, List.getElem_range, ← List.getD_eq_getElem _ default hi]
    exact hT.idx_eq i h2

/-- A record of the pool is the pool record at its `idx`, and its `idx` is in range. -/
theorem pool_getD_idx {env : Env} {g : Grid} {k : ℕ} (hT : RootTablesOK env g k) {c : Cell}
    (hc : c ∈ env.pool) : c.idx < (pool g).length ∧ env.pool.getD c.idx default = c := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  have hi' : i < (pool g).length := by rw [← hT.pool_length]; exact hi
  have hidx : env.pool[i].idx = i := by
    rw [← List.getD_eq_getElem _ default hi]
    exact hT.idx_eq i hi'
  rw [hidx]
  exact ⟨hi', List.getD_eq_getElem _ default hi⟩

/-- **The facts about the cell list of a core** that the soundness proof uses. -/
structure CellsOK (env : Env) (g : Grid) (cells : List Cell) : Prop where
  /-- The pool indices of the cells are strictly increasing. -/
  sorted : (cells.map Cell.idx).Pairwise (· < ·)
  /-- Every pool index is in range. -/
  lt : ∀ c ∈ cells, c.idx < (pool g).length
  /-- Every cell is the pool record at its index. -/
  eq : ∀ c ∈ cells, env.pool.getD c.idx default = c

/-- Step 1: an accepted cell list consists of pool records, strictly increasing. -/
theorem cellsOK_of_cellsIn {env : Env} {g : Grid} {k : ℕ} (hT : RootTablesOK env g k)
    {cells : List Cell} (h : cellsIn env.pool cells = true) : CellsOK env g cells := by
  have hsub := sublist_of_cellsIn _ _ h
  refine ⟨?_, fun c hc => (pool_getD_idx hT (hsub.subset hc)).1,
    fun c hc => (pool_getD_idx hT (hsub.subset hc)).2⟩
  have hs : (cells.map Cell.idx).Sublist (List.range (pool g).length) := by
    rw [← pool_map_idx hT]
    exact hsub.map _
  exact List.pairwise_lt_range.sublist hs

section

variable {env : Env} {g : Grid} {cells : List Cell}

/-- The increasing list of the index set of a core is its index list. -/
theorem sort_toFinset_idx (h : CellsOK env g cells) :
    (cells.map Cell.idx).toFinset.sort (· ≤ ·) = cells.map Cell.idx :=
  (List.toFinset_sort (· ≤ ·) (h.sorted.imp ne_of_lt)).2 (h.sorted.imp le_of_lt)

/-- The index set of a core has as many elements as the core has cells. -/
theorem card_toFinset_idx (h : CellsOK env g cells) :
    (cells.map Cell.idx).toFinset.card = cells.length := by
  rw [List.toFinset_card_of_nodup (h.sorted.imp ne_of_lt), List.length_map]

theorem mem_toFinset_idx_lt (h : CellsOK env g cells) :
    ∀ v ∈ (cells.map Cell.idx).toFinset, v < (pool g).length := by
  intro v hv
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  exact h.lt c hc

end

/-! ### The core box -/

theorem lenC_eq_length : ∀ l : List Cell, lenC l = l.length
  | [] => rfl
  | _ :: l => by
    show lenC l + 1 = l.length + 1
    rw [lenC_eq_length l]

theorem placeCells_cons (c : Cell) (cs : List Cell) (s : ℕ) (st : State) :
    placeCells (c :: cs) s st = placeCells cs (s + 1) (setFast st s c.box) := rfl

/-- `placeCells` does not touch the slots below its start slot. -/
theorem getFast_placeCells_lt : ∀ (cells : List Cell) (s : ℕ) (st : State),
    s + cells.length ≤ 16 → ∀ i, i < s → getFast (placeCells cells s st) i = getFast st i
  | [], _, _, _, _, _ => rfl
  | c :: cs, s, st, h, i, hi => by
    rw [List.length_cons] at h
    rw [placeCells_cons, getFast_placeCells_lt cs (s + 1) _ (by omega) i (by omega),
      getFast_setFast_ne st (by omega) (by omega) (by omega)]

/-- `placeCells` writes the box of the `t`-th cell to slot `s + t`. -/
theorem getFast_placeCells_ge : ∀ (cells : List Cell) (s : ℕ) (st : State),
    s + cells.length ≤ 16 → ∀ (t : ℕ) (ht : t < cells.length),
      getFast (placeCells cells s st) (s + t) = cells[t].box
  | [], _, _, _, _, ht => absurd ht (Nat.not_lt_zero _)
  | c :: cs, s, st, h, 0, _ => by
    rw [List.length_cons] at h
    rw [placeCells_cons]
    show getFast (placeCells cs (s + 1) (setFast st s c.box)) s = c.box
    rw [getFast_placeCells_lt cs (s + 1) _ (by omega) s (by omega),
      getFast_setFast_self st (by omega)]
  | c :: cs, s, st, h, t + 1, ht => by
    rw [List.length_cons] at h ht
    have ht' : t < cs.length := by omega
    have e : s + (t + 1) = s + 1 + t := by omega
    rw [placeCells_cons, e, getFast_placeCells_ge cs (s + 1) _ (by omega) t ht']
    rfl

theorem coreState_eq (env : Env) (cells : List Cell) :
    coreState env cells = placeCells cells 2
      ⟨⟨env.anchor0, env.anchor1, Box2.zero, Box2.zero⟩, Group4.zero, Group4.zero,
        Group4.zero⟩ := rfl

/-- Step 2, **slot agreement**: the first `q + 2` slots of the core box of `cells` are those of
the leaf box of the index set of `cells` (`q = cells.length ≤ 14`). -/
theorem getFast_coreState {env : Env} {g : Grid} {cells : List Cell}
    (h : CellsOK env g cells) (hlen : cells.length ≤ 14) {i : ℕ} (hi : i < cells.length + 2) :
    getFast (coreState env cells) i = leafSlot env (cells.map Cell.idx).toFinset i := by
  rw [coreState_eq]
  rcases Nat.lt_or_ge i 2 with h2 | h2
  · rw [getFast_placeCells_lt cells 2 _ (by omega) i h2]
    interval_cases i <;> rfl
  · obtain ⟨t, rfl⟩ : ∃ t, i = 2 + t := ⟨i - 2, by omega⟩
    have ht : t < cells.length := by omega
    have htc : t < (cells.map Cell.idx).toFinset.card := by rwa [card_toFinset_idx h]
    rw [getFast_placeCells_ge cells 2 _ (by omega) t ht, Nat.add_comm 2 t,
      leafSlot_free env _ htc, sort_toFinset_idx h,
      List.getD_eq_getElem (cells.map Cell.idx) 0 (by rwa [List.length_map]), List.getElem_map,
      h.eq _ (List.getElem_mem ht)]

end N101213CoreSound
