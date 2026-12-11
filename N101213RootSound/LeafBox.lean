module

public import N101213RootSound.Search

/-!
# `N101213RootSound.LeafBox`: the leaf state of the search is `leafState`

The search writes the box of each chosen cell with `setFast`, one slot per level
(`stR env Qr`). For a reversed prefix `Qr` (strictly decreasing, at most 14 cells) this is the
state `leafState env Qr.toFinset` of `N101213RootSound.LeafState`: the anchors in slots `0`,
`1`, the cell boxes in increasing order of the pool index from slot `2` on, `Box2.zero`
elsewhere (`stR_eq_leafState`).
-/

@[expose] public section

namespace N101213RootSound

open N101213VM N101213Core

/-- The 16-slot state with slot `i` equal to `f i`. -/
def stateOf (f : ℕ → Box2) : State :=
  ⟨⟨f 0, f 1, f 2, f 3⟩, ⟨f 4, f 5, f 6, f 7⟩, ⟨f 8, f 9, f 10, f 11⟩,
   ⟨f 12, f 13, f 14, f 15⟩⟩

theorem leafState_eq_stateOf (env : Env) (P : Finset ℕ) :
    leafState env P = stateOf (leafSlot env P) := rfl

/-- Writing slot `i < 16` of `stateOf f` updates `f` at `i`. -/
theorem setFast_stateOf (f : ℕ → Box2) {i : ℕ} (hi : i < 16) (b : Box2) :
    setFast (stateOf f) i b = stateOf (Function.update f i b) := by
  interval_cases i <;> rfl

/-- Slot `i` of the state with the anchors in slots `0`, `1` and the boxes of the cells of the
list `l` from slot `2` on. -/
def slotL (env : Env) (l : List ℕ) (i : ℕ) : Box2 :=
  if i = 0 then env.anchor0
  else if i = 1 then env.anchor1
  else (l[i - 2]?.map fun v => (env.pool.getD v default).box).getD Box2.zero

theorem leafSlot_eq_slotL (env : Env) (P : Finset ℕ) (i : ℕ) :
    leafSlot env P i = slotL env (P.sort (· ≤ ·)) i := by
  unfold leafSlot slotL
  cases (P.sort (· ≤ ·))[i - 2]? <;> rfl

/-- Slot `i` of the state of the reversed prefix `Pr`: the anchors, then the boxes of the cells
in the order they were chosen (the reverse of `Pr`). -/
def slotR (env : Env) (Pr : List ℕ) (i : ℕ) : Box2 := slotL env Pr.reverse i

theorem slotR_cons (env : Env) (c : ℕ) (Pr : List ℕ) :
    slotR env (c :: Pr) = Function.update (slotR env Pr) (2 + Pr.length) (cellAt env c).box := by
  funext i
  by_cases h : i = 2 + Pr.length
  · subst h
    have h0 : 2 + Pr.length ≠ 0 := by omega
    have h1 : 2 + Pr.length ≠ 1 := by omega
    have hle : Pr.reverse.length ≤ 2 + Pr.length - 2 := by rw [List.length_reverse]; omega
    have hsub : 2 + Pr.length - 2 - Pr.reverse.length = 0 := by rw [List.length_reverse]; omega
    have hget : (Pr.reverse ++ [c])[2 + Pr.length - 2]? = some c := by
      rw [List.getElem?_append_right hle, hsub]
      rfl
    rw [Function.update_self]
    simp only [slotR, slotL, h0, h1, ite_false, List.reverse_cons, hget, Option.map_some,
      Option.getD_some]
  · rw [Function.update_of_ne h]
    have hget : (Pr.reverse ++ [c])[i - 2]? = Pr.reverse[i - 2]? ∨ i = 0 ∨ i = 1 := by
      by_cases hlt : i - 2 < Pr.length
      · exact Or.inl (List.getElem?_append_left (by rwa [List.length_reverse]))
      · by_cases h2 : 2 ≤ i
        · have hl1 : (Pr.reverse ++ [c]).length ≤ i - 2 := by
            rw [List.length_append, List.length_reverse, List.length_singleton]
            omega
          have hl2 : Pr.reverse.length ≤ i - 2 := by rw [List.length_reverse]; omega
          exact Or.inl (by rw [List.getElem?_eq_none hl1, List.getElem?_eq_none hl2])
        · exact Or.inr (by omega)
    rcases hget with hget | h0 | h1
    · simp only [slotR, slotL, List.reverse_cons, hget]
    · simp only [slotR, slotL, h0, ite_true]
    · simp only [slotR, slotL, h1, ite_true, ite_false, one_ne_zero]

/-- The state built by the search is the slot table `slotR`. -/
theorem stR_eq_stateOf (env : Env) : ∀ Pr : List ℕ, Pr.length ≤ 14 →
    stR env Pr = stateOf (slotR env Pr)
  | [], _ => rfl
  | c :: Pr, h => by
    rw [List.length_cons] at h
    rw [stR, stR_eq_stateOf env Pr (by omega), setFast_stateOf _ (by omega), slotR_cons]

/-- The increasing list of the set of a strictly decreasing list is its reverse. -/
theorem sort_toFinset_of_decreasing {Qr : List ℕ} (hs : Qr.Pairwise (· > ·)) :
    Qr.toFinset.sort (· ≤ ·) = Qr.reverse := by
  have hnd : Qr.reverse.Nodup := List.nodup_reverse.2 (hs.imp fun h => ne_of_gt h)
  have hpw : Qr.reverse.Pairwise (· ≤ ·) :=
    List.pairwise_reverse.2 (hs.imp fun h => le_of_lt h)
  rw [← List.toFinset_reverse]
  exact (List.toFinset_sort (· ≤ ·) hnd).2 hpw

/-- **The leaf state.** The state the search emits for a reversed prefix `Qr` (strictly
decreasing, at most 14 cells) is `leafState env Qr.toFinset`. -/
theorem stR_eq_leafState (env : Env) {Qr : List ℕ} (hs : Qr.Pairwise (· > ·))
    (hlen : Qr.length ≤ 14) : stR env Qr = leafState env Qr.toFinset := by
  rw [stR_eq_stateOf env Qr hlen, leafState_eq_stateOf]
  congr 1
  funext i
  rw [leafSlot_eq_slotL, sort_toFinset_of_decreasing hs]
  rfl

end N101213RootSound
