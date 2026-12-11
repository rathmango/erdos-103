module

public import N101213Sound.Chunk
public import N101213RootSound.Tables

/-!
# `N101213Sound.Decode`: the leaf boxes of the root layer are the root boxes of the core

The root layer (`N101213RootSound`) runs chunks on the VM states `leafState env P`, where `P`
is a set of pool indices; the covering theorem of the core (`N101213Core.RootCover`) speaks
about the integer boxes `rootBox g C`, where `C` is the increasing list of the cell ids of `P`.

* `cells_eq_map_sort`: a strictly increasing list `C` with `C.toFinset = P.image (poolCell g)`
  is the list of the cells of the increasing list of `P` (`poolCell g` is strictly increasing
  on pool indices).
* `stateBox_leafState` (**decode lemma**): under `RootTablesOK env g env.k` (anchors and the
  pool-box table `box_eq`), `stateBox env (leafState env P) = rootBox g C`.
* `rootBox_closed` (**the chunk side of the composition**, generic in `env`): an accepted
  chunk with covered dependencies on `leafState env P` closes `rootBox g C`.  This is the
  hypothesis `hchunk` of `N101213RootSound.cover12_of_programAccepted` (and of the `n = 10`
  analogue) once `ChunkTablesOK` and `RootTablesOK` are instantiated.
-/

@[expose] public section

namespace N101213Sound

open N101213Core N101213VM N101213RootSound

/-- The increasing list of the cells of a set of pool indices. -/
theorem cells_eq_map_sort {g : Grid} {P : Finset ℕ} (hP : ∀ v ∈ P, v < (pool g).length)
    {C : List ℕ} (hC : C.Pairwise (· < ·)) (hCP : C.toFinset = P.image (poolCell g)) :
    C = (P.sort (· ≤ ·)).map (poolCell g) := by
  have hle : (P.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd : (P.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hlt : (P.sort (· ≤ ·)).Pairwise (· < ·) :=
    (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2
  have hM : ((P.sort (· ≤ ·)).map (poolCell g)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact hlt.imp_of_mem fun _ hb hab =>
      poolCell_lt_poolCell (hP _ ((Finset.mem_sort _).mp hb)) hab
  have h1 : C.toFinset.sort (· ≤ ·) = C :=
    (List.toFinset_sort (· ≤ ·) (hC.imp ne_of_lt)).2 (hC.imp le_of_lt)
  have h2 : ((P.sort (· ≤ ·)).map (poolCell g)).toFinset.sort (· ≤ ·) =
      (P.sort (· ≤ ·)).map (poolCell g) :=
    (List.toFinset_sort (· ≤ ·) (hM.imp ne_of_lt)).2 (hM.imp le_of_lt)
  have h3 : ((P.sort (· ≤ ·)).map (poolCell g)).toFinset = C.toFinset := by
    rw [hCP]
    ext c
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_sort, Finset.mem_image]
  rw [← h1, ← h3, h2]

/-- **Decode lemma.** The box of the leaf state of `P` is the root box of the increasing list
of the cells of `P`. -/
theorem stateBox_leafState {env : Env} {g : Grid} (hT : RootTablesOK env g env.k)
    {P : Finset ℕ} (hP : ∀ v ∈ P, v < (pool g).length) (hcard : P.card = env.k)
    {C : List ℕ} (hC : C.Pairwise (· < ·)) (hCP : C.toFinset = P.image (poolCell g)) :
    stateBox env (leafState env P) = rootBox g C := by
  funext i
  have hi16 : i.val < 16 := by
    have := hT.k_le
    have := i.isLt
    omega
  show toIntBox env.S (getFast (leafState env P) i.val) = rootBox g C i
  rw [getFast_leafState env P hi16]
  unfold rootBox
  by_cases h0 : i.val = 0
  · simp only [h0, ↓reduceIte]
    exact hT.anchor0_eq
  · by_cases h1 : i.val = 1
    · simp only [h1, one_ne_zero, ↓reduceIte]
      exact hT.anchor1_eq
    · simp only [h0, h1, ↓reduceIte]
      obtain ⟨t, hti⟩ : ∃ t, i.val = t + 2 := ⟨i.val - 2, by omega⟩
      have ht : t < P.card := by
        have := i.isLt
        omega
      rw [hti, leafSlot_free env P ht, Nat.add_sub_cancel]
      have hlen : t < (P.sort (· ≤ ·)).length := by
        rw [Finset.length_sort]
        exact ht
      have hmem : (P.sort (· ≤ ·))[t] ∈ P := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlen)
      have hCt : C.getD t 0 = poolCell g (P.sort (· ≤ ·))[t] := by
        rw [cells_eq_map_sort hP hC hCP,
          List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hlen), List.getElem_map]
      rw [hCt, List.getD_eq_getElem _ _ hlen]
      exact hT.box_eq _ (hP _ hmem)

/-- **Chunk side of the composition** (generic in `env`): an accepted chunk with covered
dependencies on the leaf state of `P` closes the root box of the cells of `P`. -/
theorem rootBox_closed {env : Env} {U : ℤ} {z : ℝ} {S : Fin (env.k + 2) → ℝ × ℝ} {g : Grid}
    (T : ChunkTablesOK env U z S) (hT : RootTablesOK env g env.k) {P : Finset ℕ}
    (hP : ∀ v ∈ P, v < (pool g).length) (hcard : P.card = env.k) {deps : List Key}
    {code : Code} (h : verifyFrom env (leafState env P) deps code = true)
    (hd : BoxListCovered (BoxCovered env) deps) {C : List ℕ} (hC : C.Pairwise (· < ·))
    (hCP : C.toFinset = P.image (poolCell g)) : BoxClosed U z S (rootBox g C) := by
  rw [← stateBox_leafState hT hP hcard hC hCP]
  exact boxClosed_of_verifyFrom T h hd

end N101213Sound
