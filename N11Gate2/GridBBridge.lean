module

public import N11Gate2.GridBData
public import N11Gate2.VMSoundness
public import N11Gate2.Lemma31

/-!
# Gate 2A M4 (Part 1): Soundness of the 28-Cell V8 Grid B Partition, Klein-4 Symmetry, and `PrefixCovered`

Proves `sorry`-free over `ℝ`:
- `mirPrunable_sound`: exact prefix mirror-pruning soundness
  (`sort(mirror(pref)) <lex pref → sort(mirror(full)) <lex full`)
- `prefixCovered_sound`: complete soundness of `PrefixCovered` reusing `runCode360S_sound` and `boxCovered_sound`
- `admissible11_refuted_of_prefixCovered`: ANY `Admissible11 sStar P` is refuted by
  `PrefixCovered 0 (List.range 28) 0 [] initPrefixState`!
-/

namespace N11Gate2

public section

/-! ### Exact Prefix Mirror-Pruning Soundness (`mirPrunable_sound`) -/

private theorem insertSortedNat_length (x : Nat) (l : List Nat) :
    (insertSortedNat x l).length = l.length + 1 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    unfold insertSortedNat
    split_ifs <;> simp [ih]

private theorem sortNatList_length (l : List Nat) : (sortNatList l).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [sortNatList, insertSortedNat_length, ih]

private theorem insertSortedNat_mem (x a : Nat) (l : List Nat) :
    a ∈ insertSortedNat x l ↔ a = x ∨ a ∈ l := by
  induction l with
  | nil => simp [insertSortedNat]
  | cons y ys ih =>
    unfold insertSortedNat
    split_ifs
    · simp
    · simp only [List.mem_cons, ih]; tauto

private theorem sortNatList_mem (a : Nat) (l : List Nat) :
    a ∈ sortNatList l ↔ a ∈ l := by
  induction l with
  | nil => simp [sortNatList]
  | cons x xs ih => simp [sortNatList, insertSortedNat_mem, ih]

private theorem insertSortedNat_pairwise {x : Nat} {l : List Nat}
    (h : l.Pairwise (· ≤ ·)) : (insertSortedNat x l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [insertSortedNat]
  | cons y ys ih =>
    rcases List.pairwise_cons.mp h with ⟨hy_le, hys⟩
    unfold insertSortedNat
    split_ifs with hxy
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hy_le, hys⟩⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hxy
      · exact Nat.le_trans hxy (hy_le z hz')
    · refine List.pairwise_cons.mpr ⟨?_, ih hys⟩
      intro z hz
      rcases (insertSortedNat_mem x z ys).mp hz with rfl | hz'
      · omega
      · exact hy_le z hz'

private theorem sortNatList_pairwise (l : List Nat) : (sortNatList l).Pairwise (· ≤ ·) := by
  induction l with
  | nil => simp [sortNatList]
  | cons x xs ih => exact insertSortedNat_pairwise ih

private theorem insertSortedNat_nodup {x : Nat} {l : List Nat}
    (hx : x ∉ l) (hnd : l.Nodup) : (insertSortedNat x l).Nodup := by
  induction l with
  | nil => simp [insertSortedNat]
  | cons y ys ih =>
    rcases List.nodup_cons.mp hnd with ⟨hy_not, hys⟩
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self ..)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    unfold insertSortedNat
    split_ifs
    · exact List.nodup_cons.mpr ⟨hx, List.nodup_cons.mpr ⟨hy_not, hys⟩⟩
    · refine List.nodup_cons.mpr ⟨?_, ih hxs hys⟩
      intro hy_in
      rcases (insertSortedNat_mem x y ys).mp hy_in with rfl | hy'
      · exact hxy rfl
      · exact hy_not hy'

private theorem sortNatList_nodup {l : List Nat} (hnd : l.Nodup) : (sortNatList l).Nodup := by
  induction l with
  | nil => simp [sortNatList]
  | cons x xs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hx, hxs⟩
    exact insertSortedNat_nodup (fun hm => hx ((sortNatList_mem x xs).mp hm)) (ih hxs)

private theorem insertSortedNat_comm (x y : Nat) (l : List Nat) :
    insertSortedNat x (insertSortedNat y l) = insertSortedNat y (insertSortedNat x l) := by
  induction l with
  | nil =>
    by_cases h1 : x ≤ y <;> by_cases h2 : y ≤ x
    · have hxy : x = y := by omega
      subst hxy; rfl
    · simp [insertSortedNat, h1, h2]
    · simp [insertSortedNat, h1, h2]
    · omega
  | cons z zs ih =>
    by_cases hxz : x ≤ z <;> by_cases hyz : y ≤ z
    · by_cases h1 : x ≤ y <;> by_cases h2 : y ≤ x
      · have hxy : x = y := by omega
        subst hxy; rfl
      · simp [insertSortedNat, hxz, hyz, h1, h2]
      · simp [insertSortedNat, hxz, hyz, h1, h2]
      · omega
    · have hyx : ¬ y ≤ x := by omega
      simp [insertSortedNat, hxz, hyz, hyx]
    · have hxy : ¬ x ≤ y := by omega
      simp [insertSortedNat, hxz, hyz, hxy]
    · simp [insertSortedNat, hxz, hyz, ih]

private theorem sortNatList_append_singleton (l : List Nat) (x : Nat) :
    sortNatList (l ++ [x]) = insertSortedNat x (sortNatList l) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.cons_append, sortNatList, ih]
    exact insertSortedNat_comm y x (sortNatList ys)

private theorem pairwise_le_getElem_succ {l : List Nat} (h : l.Pairwise (· ≤ ·))
    {i : Nat} (hi : i + 1 < l.length) : l[i] ≤ l[i + 1] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    rcases List.pairwise_cons.mp h with ⟨hx, hxs⟩
    cases i with
    | zero =>
      cases xs with
      | nil => simp at hi
      | cons y ys => exact hx y (List.mem_cons_self ..)
    | succ j => exact ih hxs (by simpa using hi)

private theorem insertSortedNat_getElem_le {x : Nat} {l : List Nat} (h : l.Pairwise (· ≤ ·))
    {i : Nat} (hi : i < l.length) :
    (insertSortedNat x l)[i]'(by rw [insertSortedNat_length]; omega) ≤ l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    rcases List.pairwise_cons.mp h with ⟨hy, hys⟩
    unfold insertSortedNat
    split_ifs with hxy
    · cases i with
      | zero => exact hxy
      | succ j =>
        have hstep := pairwise_le_getElem_succ (List.pairwise_cons.mpr ⟨hy, hys⟩) hi
        exact hstep
    · cases i with
      | zero => exact Nat.le_refl y
      | succ j => exact ih hys (by simpa using hi)

private theorem sortNatList_append_getElem_le (a b : List Nat) {i : Nat} (hi : i < a.length) :
    (sortNatList (a ++ b))[i]'(by rw [sortNatList_length, List.length_append]; omega) ≤
      (sortNatList a)[i]'(by rw [sortNatList_length]; omega) := by
  induction b using List.reverseRecOn generalizing i with
  | nil => simp
  | append_singleton bs x ih =>
    have heq : a ++ (bs ++ [x]) = (a ++ bs) ++ [x] := (List.append_assoc a bs [x]).symm
    have hi_ab : i < (sortNatList (a ++ bs)).length := by
      rw [sortNatList_length, List.length_append]; omega
    have h1 := insertSortedNat_getElem_le (x := x) (sortNatList_pairwise (a ++ bs)) hi_ab
    have h2 := ih hi
    have h3 : (sortNatList (a ++ (bs ++ [x])))[i]'(by rw [sortNatList_length, List.length_append]; simp; omega) =
        (insertSortedNat x (sortNatList (a ++ bs)))[i]'(by
          rw [insertSortedNat_length]; exact Nat.lt_succ_of_lt hi_ab) := by
      simp only [heq, sortNatList_append_singleton]
    rw [h3]
    exact Nat.le_trans h1 h2

private theorem lexLtNat_mono_left : ∀ (pref suf ms ts : List Nat)
    (hm_len : ms.length = pref.length) (ht_len : pref.length ≤ ts.length),
    (∀ (i : Nat) (hi : i < pref.length),
      ts[i]'(Nat.lt_of_lt_of_le hi ht_len) ≤ ms[i]'(hm_len ▸ hi)) →
    lexLtNat ms pref = true →
    lexLtNat ts (pref ++ suf) = true
  | [], _, ms, _, _, _, _, hlt => by cases ms <;> simp [lexLtNat] at hlt
  | p :: ps, suf, m :: ms', t :: ts', hm_len, ht_len, hle, hlt => by
    have ht0 : t ≤ m := hle 0 (by simp)
    unfold lexLtNat at hlt ⊢
    split_ifs at hlt with hmp hmeq
    · have htp : t < p := Nat.lt_of_le_of_lt ht0 hmp
      simp [htp]
    · have hmeq' : m = p := beq_iff_eq.mp hmeq
      by_cases htp : t < p
      · simp [htp]
      · have hteq : t = p := by omega
        subst hteq
        simp only [List.cons_append, htp, ↓reduceIte, beq_self_eq_true]
        apply lexLtNat_mono_left ps suf ms' ts' (by simpa using hm_len) (by simpa using ht_len)
        · intro i hi; exact hle (i + 1) (by simpa using hi)
        · exact hlt
  | _ :: _, _, [], _, hm_len, _, _, _ => by simp at hm_len
  | _ :: _, _, _, [], _, ht_len, _, _ => by simp at ht_len

public theorem mirPrunable_sound {pref suf : List Nat} (h : mirPrunable pref = true) :
    lexLtNat (sortNatList ((pref ++ suf).map mirrorV8)) (pref ++ suf) = true := by
  unfold mirPrunable at h
  rw [List.map_append]
  have hm_len : (sortNatList (pref.map mirrorV8)).length = pref.length := by
    rw [sortNatList_length, List.length_map]
  have ht_len : pref.length ≤ (sortNatList (pref.map mirrorV8 ++ suf.map mirrorV8)).length := by
    rw [sortNatList_length, List.length_append, List.length_map]; omega
  exact lexLtNat_mono_left pref suf (sortNatList (pref.map mirrorV8))
    (sortNatList (pref.map mirrorV8 ++ suf.map mirrorV8)) hm_len ht_len
    (fun i hi => sortNatList_append_getElem_le (pref.map mirrorV8) (suf.map mirrorV8)
      (by simpa using hi))
    h

/-! ### Exact `PrefixCovered` Soundness Reusing `runCode360S_sound` & `boxCovered_sound` -/

private theorem vmActiveClean_sound {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P) {cur : State11T} (hcur : InState11T P cur) {code : Code360}
    (hrun : vmActiveClean (runCode360S ⟨true, true, cur, [], [], FarkasAccT.zero, 0⟩ code) = true) :
    InState11T P (runCode360S ⟨true, true, cur, [], [], FarkasAccT.zero, 0⟩ code).cur := by
  let vm0 : VMState := ⟨true, true, cur, [], [], FarkasAccT.zero, 0⟩
  have hinv0 : VMInv P vm0 := fun _ =>
    ⟨(fun _ hk => by cases hk), Or.inl ⟨rfl, hcur, farkasValid_zero P⟩⟩
  have hinv1 : VMInv P (runCode360S vm0 code) := runCode360S_sound hAdm code hinv0
  cases hvm1 : runCode360S vm0 code with
  | mk ok active cur1 stack1 deps1 fAcc1 fCnt1 =>
    rw [hvm1] at hrun hinv1
    unfold vmActiveClean at hrun
    cases ok
    · cases hrun
    cases active
    · cases hrun
    cases stack1
    swap
    · cases hrun
    cases deps1
    swap
    · cases hrun
    cases fCnt1
    swap
    · cases hrun
    rcases (hinv1 rfl).2 with ⟨_, h1, _⟩ | ⟨_, hmem, _⟩
    · exact h1
    · cases hmem

private theorem nodup_subset_length_le {l1 l2 : List Nat}
    (hnd : l1.Nodup) (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  have hcard : l1.toFinset.card ≤ l2.toFinset.card :=
    Finset.card_le_card fun x hx => List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  rw [List.toFinset_card_of_nodup hnd] at hcard
  exact Nat.le_trans hcard (List.toFinset_card_le l2)

private theorem pairwise_lt_nodup {l : List Nat} (h : l.Pairwise (· < ·)) : l.Nodup :=
  List.Pairwise.imp (fun hlt => Nat.ne_of_lt hlt) h

private theorem drop_head_eq {l : List Nat} {d : Nat} (hd : d < l.length) :
    l.drop d = l[d] :: l.drop (d + 1) := by
  induction l generalizing d with
  | nil => simp at hd
  | cons x xs ih =>
    cases d with
    | zero => rfl
    | succ k => exact ih (by simpa using hd)

private theorem take_succ_eq {l : List Nat} {d : Nat} (hd : d < l.length) :
    l.take (d + 1) = l.take d ++ [l[d]] := by
  induction l generalizing d with
  | nil => simp at hd
  | cons x xs ih =>
    cases d with
    | zero => rfl
    | succ k =>
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      rw [ih (by simpa using hd)]

private theorem inState11T_set_slot {P : Fin 11 → ℝ × ℝ} {cur : State11T}
    (hcur : InState11T P cur) {slot : Nat} (hsl : slot < 11) {b : Box2}
    (hb : InBox2 (P ⟨slot, hsl⟩) b) :
    InState11T P (State11T.set cur slot b) := by
  intro i
  by_cases hi : i.1 = slot
  · have hfi : i = ⟨slot, hsl⟩ := Fin.ext hi
    subst hfi
    rw [state11T_get_set_same _ _ hsl]
    exact hb
  · rw [state11T_get_set_ne _ _ _ hsl i.2 hi]
    exact hcur i

mutual
public theorem prefixCovered_sound_aux {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P)
    (full : List Nat) (hflen : full.length = 9)
    (hfsort : full.Pairwise (· < ·))
    (hfcomp : ∀ i j : Nat, i < j → (hi : i < full.length) → (hj : j < full.length) →
      isCompatV8 full[i] full[j] = true)
    (hfup : 5 ≤ (full.filter isUpperV8).length)
    (hfmir : lexLtNat (sortNatList (full.map mirrorV8)) full = false)
    (hfbox : ∀ t : Nat, (ht : t < 9) →
      InBox2 (P ⟨t + 2, by omega⟩) (gridBCellV8 (full[t]'(by omega))))
    {d : Nat} {av : List Nat} {uc : Nat} {pref : List Nat} {cur : State11T}
    (hcov : PrefixCovered d av uc pref cur)
    (hd : d ≤ 9)
    (hpref : pref = full.take d)
    (huc : uc = (pref.filter isUpperV8).length)
    (hav_sort : av.Pairwise (· < ·))
    (hrem_sub : ∀ x ∈ full.drop d, x ∈ av)
    (hcur : InState11T P cur) : False := by
  cases hcov with
  | prunedCount hlt =>
    have hnd : (full.drop d).Nodup := pairwise_lt_nodup (List.Pairwise.drop hfsort)
    have hle := nodup_subset_length_le hnd hrem_sub
    simp only [List.length_drop, hflen] at hle
    omega
  | prunedUpper hlt =>
    have hsplit : full = pref ++ full.drop d := by rw [hpref]; exact (List.take_append_drop d full).symm
    have hfilt : (full.filter isUpperV8).length =
        uc + ((full.drop d).filter isUpperV8).length := by
      conv_lhs => rw [hsplit, List.filter_append, List.length_append]
      rw [huc]
    have hnd : ((full.drop d).filter isUpperV8).Nodup :=
      List.Nodup.filter _ (pairwise_lt_nodup (List.Pairwise.drop hfsort))
    have hsub : ∀ x ∈ (full.drop d).filter isUpperV8, x ∈ av.filter isUpperV8 := by
      intro x hx
      rcases List.mem_filter.mp hx with ⟨hxm, hxu⟩
      exact List.mem_filter.mpr ⟨hrem_sub x hxm, hxu⟩
    have hle := nodup_subset_length_le hnd hsub
    omega
  | prunedMirror hmir =>
    have hsplit : full = pref ++ full.drop d := by rw [hpref]; exact (List.take_append_drop d full).symm
    have htrue := mirPrunable_sound (suf := full.drop d) hmir
    rw [← hsplit, hfmir] at htrue
    cases htrue
  | prunedProp hacc =>
    rename_i code
    let vm0 : VMState := ⟨true, true, cur, [], [], FarkasAccT.zero, 0⟩
    have hinv0 : VMInv P vm0 := fun _ =>
      ⟨(fun _ hk => by cases hk), Or.inl ⟨rfl, hcur, farkasValid_zero P⟩⟩
    have hinv1 := runCode360S_sound hAdm code hinv0
    unfold vmAccepted at hacc
    cases hres : runCode360S vm0 code with
    | mk ok active cur1 stack1 deps1 fAcc1 fCnt1 =>
      rw [hres] at hacc hinv1
      cases ok <;> cases active <;> cases stack1 <;> try cases hacc
      rcases (hinv1 rfl).2 with ⟨hact, _, _⟩ | ⟨_, hm, _⟩
      · exact Bool.noConfusion hact
      · cases hm
  | leaf heq hbox =>
    have heq' : cur = unpackKey _ := stateEq_eq heq
    rw [heq'] at hcur
    exact boxCovered_sound hAdm hbox hcur
  | branch hd9 hrun hchs =>
    have hcur1 := vmActiveClean_sound hAdm hcur hrun
    exact prefixChildrenCovered_sound_aux hAdm full hflen hfsort hfcomp hfup hfmir hfbox
      hchs hd9 hpref huc hav_sort hrem_sub hcur1

public theorem prefixChildrenCovered_sound_aux {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P)
    (full : List Nat) (hflen : full.length = 9)
    (hfsort : full.Pairwise (· < ·))
    (hfcomp : ∀ i j : Nat, i < j → (hi : i < full.length) → (hj : j < full.length) →
      isCompatV8 full[i] full[j] = true)
    (hfup : 5 ≤ (full.filter isUpperV8).length)
    (hfmir : lexLtNat (sortNatList (full.map mirrorV8)) full = false)
    (hfbox : ∀ t : Nat, (ht : t < 9) →
      InBox2 (P ⟨t + 2, by omega⟩) (gridBCellV8 (full[t]'(by omega))))
    {d : Nat} {av : List Nat} {uc : Nat} {pref : List Nat} {cur : State11T}
    (hchs : PrefixChildrenCovered d av uc pref cur)
    (hd : d < 9)
    (hpref : pref = full.take d)
    (huc : uc = (pref.filter isUpperV8).length)
    (hav_sort : av.Pairwise (· < ·))
    (hrem_sub : ∀ x ∈ full.drop d, x ∈ av)
    (hcur : InState11T P cur) : False := by
  cases hchs with
  | nil =>
    have hmem : full[d]'(by omega) ∈ full.drop d := by
      rw [drop_head_eq (by omega)]; exact List.mem_cons_self ..
    exact List.not_mem_nil (hrem_sub _ hmem)
  | cons hhead htail =>
    rename_i v rest
    rcases List.pairwise_cons.mp hav_sort with ⟨hv_lt, hrest_sort⟩
    have hd_mem : full[d]'(by omega) ∈ v :: rest := by
      apply hrem_sub; rw [drop_head_eq (by omega)]; exact List.mem_cons_self ..
    rcases List.mem_cons.mp hd_mem with hveq | hvmem
    · -- Head branch: full[d] = v
      have hpref' : pref ++ [v] = full.take (d + 1) := by
        rw [hpref, ← hveq, take_succ_eq (by omega)]
      have huc' : uc + (if isUpperV8 v then 1 else 0) = ((pref ++ [v]).filter isUpperV8).length := by
        rw [huc, List.filter_append, List.length_append]
        cases hup : isUpperV8 v <;> simp [hup]
      have hav' : (rest.filter (isCompatV8 v)).Pairwise (· < ·) := List.Pairwise.filter _ hrest_sort
      have hsub' : ∀ x ∈ full.drop (d + 1), x ∈ rest.filter (isCompatV8 v) := by
        intro x hx
        rcases List.getElem_of_mem hx with ⟨k, hk, hxk⟩
        have hidx : d + 1 + k < full.length := by simp only [List.length_drop] at hk; omega
        have hx_eq : full[d + 1 + k] = x := by
          simpa [List.getElem_drop] using hxk
        have hmem_av : x ∈ v :: rest := by
          apply hrem_sub; rw [drop_head_eq (by omega)]; exact List.mem_cons_of_mem _ hx
        have hlt_vx : v < x := by
          rw [← hveq, ← hx_eq]
          exact List.pairwise_iff_getElem.mp hfsort d (d + 1 + k) (by omega) hidx (by omega)
        have hx_rest : x ∈ rest := by
          rcases List.mem_cons.mp hmem_av with rfl | hr
          · omega
          · exact hr
        have hcomp : isCompatV8 v x = true := by
          rw [← hveq, ← hx_eq]
          exact hfcomp d (d + 1 + k) (by omega) (by omega) hidx
        exact List.mem_filter.mpr ⟨hx_rest, hcomp⟩
      have hcur' : InState11T P (State11T.set cur (d + 2) (gridBCellV8 v)) := by
        apply inState11T_set_slot hcur (by omega)
        rw [← hveq]; exact hfbox d hd
      exact prefixCovered_sound_aux hAdm full hflen hfsort hfcomp hfup hfmir hfbox
        hhead (by omega) hpref' huc' hav' hsub' hcur'
    · -- Tail branch: full[d] ∈ rest (so v < full[d], hence v ∉ full.drop d)
      have hv_lt_d : v < full[d]'(by omega) := hv_lt _ hvmem
      have hsub_rest : ∀ x ∈ full.drop d, x ∈ rest := by
        intro x hx
        rcases List.mem_cons.mp (hrem_sub x hx) with rfl | hr
        · exfalso
          rw [drop_head_eq (by omega)] at hx
          rcases List.mem_cons.mp hx with hxv | hx'
          · omega
          · rcases List.getElem_of_mem hx' with ⟨k, hk, hxk⟩
            have hidx : d + 1 + k < full.length := by simp only [List.length_drop] at hk; omega
            have hlt_dx : full[d]'(by omega) < x := by
              have hx_eq : full[d + 1 + k] = x := by simpa [List.getElem_drop] using hxk
              rw [← hx_eq]
              exact List.pairwise_iff_getElem.mp hfsort d (d + 1 + k) (by omega) hidx (by omega)
            omega
        · exact hr
      exact prefixChildrenCovered_sound_aux hAdm full hflen hfsort hfcomp hfup hfmir hfbox
        htail hd hpref huc hrest_sort hsub_rest hcur
end

/-! ### Klein-4 (`D₂`) Symmetry & 28-Cell Grid B Covering for `Admissible11` -/

private theorem boxPairPossible_of_inBox2 {p q : ℝ × ℝ} {b1 b2 : Box2}
    (hp : InBox2 p b1) (hq : InBox2 q b2)
    (hsep : (L11 : ℝ) ≤ distSq p q) (hdiam : distSq p q ≤ (U2 : ℝ)) :
    boxPairPossible b1 b2 = true := by
  have hgx := natGap_sq_le hp.1 hp.2.1 hq.1 hq.2.1
  have hgy := natGap_sq_le hp.2.2.1 hp.2.2.2 hq.2.2.1 hq.2.2.2
  have hrx := sq_le_natReach_sq hp.1 hp.2.1 hq.1 hq.2.1
  have hry := sq_le_natReach_sq hp.2.2.1 hp.2.2.2 hq.2.2.1 hq.2.2.2
  unfold distSq at hsep hdiam
  have h1 : (natGap b1.x0 b1.x1 b2.x0 b2.x1) * (natGap b1.x0 b1.x1 b2.x0 b2.x1) +
      (natGap b1.y0 b1.y1 b2.y0 b2.y1) * (natGap b1.y0 b1.y1 b2.y0 b2.y1) ≤ U2 := by
    have hR : ((natGap b1.x0 b1.x1 b2.x0 b2.x1 * natGap b1.x0 b1.x1 b2.x0 b2.x1 +
        natGap b1.y0 b1.y1 b2.y0 b2.y1 * natGap b1.y0 b1.y1 b2.y0 b2.y1 : Nat) : ℝ) ≤ (U2 : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast hR
  have h2 : L11 ≤ (natReach b1.x0 b1.x1 b2.x0 b2.x1) * (natReach b1.x0 b1.x1 b2.x0 b2.x1) +
      (natReach b1.y0 b1.y1 b2.y0 b2.y1) * (natReach b1.y0 b1.y1 b2.y0 b2.y1) := by
    have hR : (L11 : ℝ) ≤ ((natReach b1.x0 b1.x1 b2.x0 b2.x1 * natReach b1.x0 b1.x1 b2.x0 b2.x1 +
        natReach b1.y0 b1.y1 b2.y0 b2.y1 * natReach b1.y0 b1.y1 b2.y0 b2.y1 : Nat) : ℝ) := by
      push_cast; nlinarith
    exact_mod_cast hR
  unfold boxPairPossible
  simp only [nat_add_eq, nat_mul_eq, band]
  rw [Nat.ble_eq.mpr h1, Nat.ble_eq.mpr h2]

private def swap01 : Fin 11 → Fin 11 := fun i =>
  if i.1 = 0 then ⟨1, by decide⟩ else if i.1 = 1 then ⟨0, by decide⟩ else i

private theorem swap01_invol (i : Fin 11) : swap01 (swap01 i) = i := by
  rcases i with ⟨iv, hiv⟩; interval_cases iv <;> rfl

private theorem swap01_inj : Function.Injective swap01 :=
  Function.LeftInverse.injective swap01_invol

private theorem frame_center_bounds_aux {fIdx : Nat} {fr : Frame10}
    (hfr : getFrame fIdx = some fr) (k : Fin 10) :
    (frameCenterAt fr k.1).x ≤ FIVE_U ∧ (frameCenterAt fr k.1).y ≤ FOUR_U := by
  have hf6 : fIdx < 6 := by
    by_contra hge
    have hnone : getFrame fIdx = none := by
      unfold getFrame
      have h1 : Nat.ble fIdx 2 = false := by
        cases h : Nat.ble fIdx 2
        · rfl
        · exfalso; have := ble_eq_true h; omega
      have h3 : Nat.beq fIdx 3 = false := by
        cases h : Nat.beq fIdx 3
        · rfl
        · exfalso; have := beq_eq_true h; omega
      have h4 : Nat.beq fIdx 4 = false := by
        cases h : Nat.beq fIdx 4
        · rfl
        · exfalso; have := beq_eq_true h; omega
      have h5 : Nat.beq fIdx 5 = false := by
        cases h : Nat.beq fIdx 5
        · rfl
        · exfalso; have := beq_eq_true h; omega
      simp [h1, h3, h4, h5]
    rw [hnone] at hfr; cases hfr
  have hchk := List.all_eq_true.mp all_frame_centers_bounds_ok fIdx (List.mem_range.mpr hf6)
  unfold checkFrameCentersBounds at hchk; rw [hfr] at hchk; dsimp only at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at hchk
  have hk := List.all_eq_true.mp hchk.2 k.1 (List.mem_range.mpr k.2)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hk
  exact hk

private theorem admissible11_yflip {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P) :
    Admissible11 sStar (fun i => ((P i).1, (FOUR_U : ℝ) - (P i).2)) := by
  refine ⟨hAdm.hsStar_ge, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hAdm.h0]; ext <;> [rfl; (unfold FOUR_U OFFSET; norm_num)]
  · rw [hAdm.h1]; ext <;> [rfl; (unfold FOUR_U OFFSET; norm_num)]
  · intro i j hij
    have heq : distSq ((P i).1, (FOUR_U : ℝ) - (P i).2) ((P j).1, (FOUR_U : ℝ) - (P j).2) =
        distSq (P i) (P j) := by unfold distSq; ring
    rw [heq]; exact hAdm.hsep i j hij
  · intro i j hij
    have heq : distSq ((P i).1, (FOUR_U : ℝ) - (P i).2) ((P j).1, (FOUR_U : ℝ) - (P j).2) =
        distSq (P i) (P j) := by unfold distSq; ring
    rw [heq]; exact hAdm.hdiam i j hij
  · intro a ha hx hy hne hu hd
    apply hAdm.hcone a ha hx (-hy) (by rcases hne with h | h; exact Or.inl h; exact Or.inr (neg_ne_zero.mpr h))
    · intro j hja hds
      have hds' : distSq ((P a).1, (FOUR_U : ℝ) - (P a).2) ((P j).1, (FOUR_U : ℝ) - (P j).2) = sStar := by
        unfold distSq at hds ⊢; linarith
      have := hu j hja hds'; dsimp only at this; linarith
    · intro j hja hds
      have hds' : distSq ((P a).1, (FOUR_U : ℝ) - (P a).2) ((P j).1, (FOUR_U : ℝ) - (P j).2) = (U2 : ℝ) := by
        unfold distSq at hds ⊢; linarith
      have := hd j hja hds'; dsimp only at this; linarith
  · intro fIdx sx sy fr hfr hsx hsy lbl hinj hfa hfb hbox
    let sy' : Nat := 1 - sy
    have hsy' : sy' ≤ 1 := by omega
    apply hAdm.hlocal fIdx sx sy' fr hfr hsx hsy' lbl hinj hfa hfb
    intro k
    have hk := hbox k
    have hbd : (frameCenterAt fr k.1).y ≤ FOUR_U := (frame_center_bounds_aux hfr k).2
    change InFrameCorePt ((P (lbl k)).1, (FOUR_U : ℝ) - (P (lbl k)).2) (frameCenterAt fr k.1) sx sy fr.rad at hk
    change InFrameCorePt (P (lbl k)) (frameCenterAt fr k.1) sx sy' fr.rad
    unfold InFrameCorePt at hk ⊢
    refine ⟨hk.1, ?_⟩
    have hsubR : ((Nat.sub FOUR_U (frameCenterAt fr k.1).y : Nat) : ℝ) =
        (FOUR_U : ℝ) - ((frameCenterAt fr k.1).y : ℝ) := by
      rw [nat_sub_eq, Nat.cast_sub hbd]
    have hsy01 : sy = 0 ∨ sy = 1 := by omega
    rcases hsy01 with rfl | rfl
    · simp only [sy', ↓reduceIte, Nat.sub_zero, Nat.one_ne_zero] at hk ⊢
      rw [hsubR]
      have : (P (lbl k)).2 - ((FOUR_U : ℝ) - ((frameCenterAt fr k.1).y : ℝ)) =
          -(((FOUR_U : ℝ) - (P (lbl k)).2) - ((frameCenterAt fr k.1).y : ℝ)) := by ring
      rw [this, abs_neg]; exact hk.2
    · simp only [sy', Nat.one_ne_zero, ↓reduceIte, Nat.sub_self] at hk ⊢
      rw [hsubR] at hk
      have : (P (lbl k)).2 - ((frameCenterAt fr k.1).y : ℝ) =
          -(((FOUR_U : ℝ) - (P (lbl k)).2) - ((FOUR_U : ℝ) - ((frameCenterAt fr k.1).y : ℝ))) := by ring
      rw [this, abs_neg]; exact hk.2

private theorem admissible11_xflip {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P) :
    Admissible11 sStar (fun i => ((FIVE_U : ℝ) - (P (swap01 i)).1, (P (swap01 i)).2)) := by
  refine ⟨hAdm.hsStar_ge, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hsw : swap01 ⟨0, by decide⟩ = ⟨1, by decide⟩ := rfl
    rw [hsw, hAdm.h1]; ext <;> [ (unfold FIVE_U OFFSET_PLUS_U OFFSET; norm_num); rfl ]
  · have hsw : swap01 ⟨1, by decide⟩ = ⟨0, by decide⟩ := rfl
    rw [hsw, hAdm.h0]; ext <;> [ (unfold FIVE_U OFFSET_PLUS_U OFFSET; norm_num); rfl ]
  · intro i j hij
    have heq : distSq ((FIVE_U : ℝ) - (P (swap01 i)).1, (P (swap01 i)).2)
        ((FIVE_U : ℝ) - (P (swap01 j)).1, (P (swap01 j)).2) =
        distSq (P (swap01 i)) (P (swap01 j)) := by unfold distSq; ring
    rw [heq]; exact hAdm.hsep _ _ (fun h => hij (swap01_inj h))
  · intro i j hij
    have heq : distSq ((FIVE_U : ℝ) - (P (swap01 i)).1, (P (swap01 i)).2)
        ((FIVE_U : ℝ) - (P (swap01 j)).1, (P (swap01 j)).2) =
        distSq (P (swap01 i)) (P (swap01 j)) := by unfold distSq; ring
    rw [heq]; exact hAdm.hdiam _ _ (fun h => hij (swap01_inj h))
  · intro a ha hx hy hne hu hd
    have hswa : (swap01 a).1 = 0 ∨ (swap01 a).1 = 1 := by
      rcases ha with ha0 | ha1
      · right; have : a = ⟨0, by decide⟩ := Fin.ext ha0; subst this; rfl
      · left; have : a = ⟨1, by decide⟩ := Fin.ext ha1; subst this; rfl
    apply hAdm.hcone (swap01 a) hswa (-hx) hy
      (by rcases hne with h | h; exact Or.inl (neg_ne_zero.mpr h); exact Or.inr h)
    · intro j hja hds
      have hne' : swap01 j ≠ a := fun h => hja (by rw [← swap01_invol j, h])
      have hds' : distSq ((FIVE_U : ℝ) - (P (swap01 a)).1, (P (swap01 a)).2)
          ((FIVE_U : ℝ) - (P (swap01 (swap01 j))).1, (P (swap01 (swap01 j))).2) = sStar := by
        rw [swap01_invol]; unfold distSq at hds ⊢; linarith
      have hdot := hu (swap01 j) hne' hds'
      dsimp only at hdot
      rw [swap01_invol] at hdot
      linarith
    · intro j hja hds
      have hne' : swap01 j ≠ a := fun h => hja (by rw [← swap01_invol j, h])
      have hds' : distSq ((FIVE_U : ℝ) - (P (swap01 a)).1, (P (swap01 a)).2)
          ((FIVE_U : ℝ) - (P (swap01 (swap01 j))).1, (P (swap01 (swap01 j))).2) = (U2 : ℝ) := by
        rw [swap01_invol]; unfold distSq at hds ⊢; linarith
      have hdot := hd (swap01 j) hne' hds'
      dsimp only at hdot
      rw [swap01_invol] at hdot
      linarith
  · intro fIdx sx sy fr hfr hsx hsy lbl hinj hfa hfb hbox
    let sx' : Nat := 1 - sx
    have hsx' : sx' ≤ 1 := by omega
    let lbl' : Fin 10 → Fin 11 := fun k => swap01 (lbl k)
    have hinj' : Function.Injective lbl' := swap01_inj.comp hinj
    have hfa' : ∀ (h : fr.fa < 10), (lbl' ⟨fr.fa, h⟩).1 = if sx' = 0 then 0 else 1 := by
      intro h; have := hfa h; dsimp only [lbl', swap01, sx']
      have hsx01 : sx = 0 ∨ sx = 1 := by omega
      rcases hsx01 with rfl | rfl <;> simp [this]
    have hfb' : ∀ (h : fr.fb < 10), (lbl' ⟨fr.fb, h⟩).1 = if sx' = 0 then 1 else 0 := by
      intro h; have := hfb h; dsimp only [lbl', swap01, sx']
      have hsx01 : sx = 0 ∨ sx = 1 := by omega
      rcases hsx01 with rfl | rfl <;> simp [this]
    apply hAdm.hlocal fIdx sx' sy fr hfr hsx' hsy lbl' hinj' hfa' hfb'
    intro k
    have hk := hbox k
    have hbd : (frameCenterAt fr k.1).x ≤ FIVE_U := (frame_center_bounds_aux hfr k).1
    change InFrameCorePt ((FIVE_U : ℝ) - (P (lbl' k)).1, (P (lbl' k)).2) (frameCenterAt fr k.1) sx sy fr.rad at hk
    change InFrameCorePt (P (lbl' k)) (frameCenterAt fr k.1) sx' sy fr.rad
    unfold InFrameCorePt at hk ⊢
    refine ⟨?_, hk.2⟩
    have hsubR : ((Nat.sub FIVE_U (frameCenterAt fr k.1).x : Nat) : ℝ) =
        (FIVE_U : ℝ) - ((frameCenterAt fr k.1).x : ℝ) := by
      rw [nat_sub_eq, Nat.cast_sub hbd]
    have hsx01 : sx = 0 ∨ sx = 1 := by omega
    rcases hsx01 with rfl | rfl
    · simp only [sx', ↓reduceIte, Nat.sub_zero, Nat.one_ne_zero] at hk ⊢
      rw [hsubR]
      have : (P (lbl' k)).1 - ((FIVE_U : ℝ) - ((frameCenterAt fr k.1).x : ℝ)) =
          -(((FIVE_U : ℝ) - (P (lbl' k)).1) - ((frameCenterAt fr k.1).x : ℝ)) := by ring
      rw [this, abs_neg]; exact hk.1
    · simp only [sx', Nat.one_ne_zero, ↓reduceIte, Nat.sub_self] at hk ⊢
      rw [hsubR] at hk
      have : (P (lbl' k)).1 - ((frameCenterAt fr k.1).x : ℝ) =
          -(((FIVE_U : ℝ) - (P (lbl' k)).1) - ((FIVE_U : ℝ) - ((frameCenterAt fr k.1).x : ℝ))) := by ring
      rw [this, abs_neg]; exact hk.1

private theorem admissible11_perm {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P) (σ : Equiv.Perm (Fin 11))
    (hσ0 : σ ⟨0, by decide⟩ = ⟨0, by decide⟩) (hσ1 : σ ⟨1, by decide⟩ = ⟨1, by decide⟩) :
    Admissible11 sStar (fun i => P (σ i)) := by
  refine ⟨hAdm.hsStar_ge, by rw [hσ0, hAdm.h0], by rw [hσ1, hAdm.h1],
    fun i j hij => hAdm.hsep _ _ (fun h => hij (σ.injective h)),
    fun i j hij => hAdm.hdiam _ _ (fun h => hij (σ.injective h)), ?_, ?_⟩
  · intro a ha hx hy hne hu hd
    have hσa : σ a = a := by
      rcases ha with ha0 | ha1
      · have : a = ⟨0, by decide⟩ := Fin.ext ha0; subst this; exact hσ0
      · have : a = ⟨1, by decide⟩ := Fin.ext ha1; subst this; exact hσ1
    apply hAdm.hcone a ha hx hy hne
    · intro j hja hds
      have hne' : σ.symm j ≠ a := fun h => hja (by rw [← σ.apply_symm_apply j, h, hσa])
      have := hu (σ.symm j) hne' (by simpa [hσa] using hds)
      simpa [hσa] using this
    · intro j hja hds
      have hne' : σ.symm j ≠ a := fun h => hja (by rw [← σ.apply_symm_apply j, h, hσa])
      have := hd (σ.symm j) hne' (by simpa [hσa] using hds)
      simpa [hσa] using this
  · intro fIdx sx sy fr hfr hsx hsy lbl hinj hfa hfb hbox
    let lbl' : Fin 10 → Fin 11 := fun k => σ (lbl k)
    have hfa' : ∀ (h : fr.fa < 10), (lbl' ⟨fr.fa, h⟩).1 = if sx = 0 then 0 else 1 := by
      intro h; have hv := hfa h; dsimp only [lbl']
      split_ifs at hv ⊢
      · have : lbl ⟨fr.fa, h⟩ = ⟨0, by decide⟩ := Fin.ext hv; rw [this, hσ0]
      · have : lbl ⟨fr.fa, h⟩ = ⟨1, by decide⟩ := Fin.ext hv; rw [this, hσ1]
    have hfb' : ∀ (h : fr.fb < 10), (lbl' ⟨fr.fb, h⟩).1 = if sx = 0 then 1 else 0 := by
      intro h; have hv := hfb h; dsimp only [lbl']
      split_ifs at hv ⊢
      · have : lbl ⟨fr.fb, h⟩ = ⟨1, by decide⟩ := Fin.ext hv; rw [this, hσ1]
      · have : lbl ⟨fr.fb, h⟩ = ⟨0, by decide⟩ := Fin.ext hv; rw [this, hσ0]
    exact hAdm.hlocal fIdx sx sy fr hfr hsx hsy lbl' (σ.injective.comp hinj) hfa' hfb' hbox

private theorem lens_gridB_assign {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P) (k : Fin 11) (hk : 2 ≤ k.1) :
    ∃ v : Nat, v < 28 ∧ InBox2 (P k) (gridBCellV8 v) := by
  have hk0 : k ≠ ⟨0, by decide⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
  have hk1 : k ≠ ⟨1, by decide⟩ := fun h => by have := congrArg Fin.val h; dsimp only at this; omega
  have hd0 := hAdm.hdiam k ⟨0, by decide⟩ hk0
  have hd1 := hAdm.hdiam k ⟨1, by decide⟩ hk1
  have hs0 := le_trans hAdm.hsStar_ge (hAdm.hsep k ⟨0, by decide⟩ hk0)
  have hs1 := le_trans hAdm.hsStar_ge (hAdm.hsep k ⟨1, by decide⟩ hk1)
  rw [hAdm.h0] at hd0 hs0
  rw [hAdm.h1] at hd1 hs1
  set x := (P k).1 - (OFFSET : ℝ)
  set y := (P k).2 - (OFFSET : ℝ)
  have hx0 : x ^ 2 + y ^ 2 ≤ (U : ℝ) ^ 2 := by
    unfold distSq at hd0; rw [← U_sq_eq_U2] at hd0; linarith
  have hx1 : (x - (U : ℝ)) ^ 2 + y ^ 2 ≤ (U : ℝ) ^ 2 := by
    unfold distSq at hd1; rw [← U_sq_eq_U2] at hd1
    have hOU : (OFFSET_PLUS_U : ℝ) = (OFFSET : ℝ) + (U : ℝ) := by
      unfold OFFSET_PLUS_U OFFSET U; norm_num
    have heq : (P k).1 - (OFFSET_PLUS_U : ℝ) = x - (U : ℝ) := by dsimp only [x]; linarith
    rw [heq] at hd1; linarith
  have hU_pos : (0 : ℝ) < (U : ℝ) := by unfold U; norm_num
  have hx_range : 0 ≤ x ∧ x ≤ (U : ℝ) := ⟨by nlinarith, by nlinarith⟩
  have hy_sq : 4 * y ^ 2 ≤ 3 * (U : ℝ) ^ 2 := by nlinarith [sq_nonneg (2 * x - (U : ℝ))]
  have hym_sq : 3 * (U : ℝ) ^ 2 < 4 * (GRID_YMAX : ℝ) ^ 2 := by
    have h := gridB_ymax_covers
    have hR : ((3 * U2 : Nat) : ℝ) < ((4 * GRID_YMAX * GRID_YMAX : Nat) : ℝ) := by exact_mod_cast h
    push_cast at hR; rw [← U_sq_eq_U2] at hR; linarith
  have hYmax0 : (0 : ℝ) < (GRID_YMAX : ℝ) := by unfold GRID_YMAX; norm_num
  have hy_range : -(GRID_YMAX : ℝ) ≤ y ∧ y ≤ (GRID_YMAX : ℝ) := by
    have hsq : y ^ 2 ≤ (GRID_YMAX : ℝ) ^ 2 := by linarith
    constructor <;> nlinarith
  have h4dx : 4 * (GRID_DX : ℝ) = (U : ℝ) := by unfold GRID_DX U; norm_num
  have h4dy : 4 * (GRID_DY : ℝ) = (GRID_YMAX : ℝ) := by unfold GRID_DY GRID_YMAX; norm_num
  have hix : ∃ ix : Nat, ix < 4 ∧ (ix : ℝ) * (GRID_DX : ℝ) ≤ x ∧ x ≤ ((ix + 1 : Nat) : ℝ) * (GRID_DX : ℝ) := by
    by_cases h1 : x ≤ (GRID_DX : ℝ)
    · exact ⟨0, by decide, by simpa using hx_range.1, by simpa using h1⟩
    · by_cases h2 : x ≤ 2 * (GRID_DX : ℝ)
      · exact ⟨1, by decide, by push_cast; linarith, by push_cast; linarith⟩
      · by_cases h3 : x ≤ 3 * (GRID_DX : ℝ)
        · exact ⟨2, by decide, by push_cast; linarith, by push_cast; linarith⟩
        · exact ⟨3, by decide, by push_cast; linarith, by push_cast; linarith⟩
  have hiy : ∃ iy : Nat, iy < 8 ∧
      -(GRID_YMAX : ℝ) + (iy : ℝ) * (GRID_DY : ℝ) ≤ y ∧
      y ≤ -(GRID_YMAX : ℝ) + ((iy + 1 : Nat) : ℝ) * (GRID_DY : ℝ) := by
    by_cases h1 : y ≤ -(GRID_YMAX : ℝ) + (GRID_DY : ℝ)
    · exact ⟨0, by decide, by simpa using hy_range.1, by simpa using h1⟩
    · by_cases h2 : y ≤ -(GRID_YMAX : ℝ) + 2 * (GRID_DY : ℝ)
      · exact ⟨1, by decide, by push_cast; linarith, by push_cast; linarith⟩
      · by_cases h3 : y ≤ -(GRID_YMAX : ℝ) + 3 * (GRID_DY : ℝ)
        · exact ⟨2, by decide, by push_cast; linarith, by push_cast; linarith⟩
        · by_cases h4 : y ≤ -(GRID_YMAX : ℝ) + 4 * (GRID_DY : ℝ)
          · exact ⟨3, by decide, by push_cast; linarith, by push_cast; linarith⟩
          · by_cases h5 : y ≤ -(GRID_YMAX : ℝ) + 5 * (GRID_DY : ℝ)
            · exact ⟨4, by decide, by push_cast; linarith, by push_cast; linarith⟩
            · by_cases h6 : y ≤ -(GRID_YMAX : ℝ) + 6 * (GRID_DY : ℝ)
              · exact ⟨5, by decide, by push_cast; linarith, by push_cast; linarith⟩
              · by_cases h7 : y ≤ -(GRID_YMAX : ℝ) + 7 * (GRID_DY : ℝ)
                · exact ⟨6, by decide, by push_cast; linarith, by push_cast; linarith⟩
                · exact ⟨7, by decide, by push_cast; linarith, by push_cast; linarith⟩
  rcases hix with ⟨ix, hix4, hxlo, hxhi⟩
  rcases hiy with ⟨iy, hiy8, hylo, hyhi⟩
  have hin_raw : InBox2 (P k) (rawGridBCell ix iy) := by
    unfold InBox2 rawGridBCell; dsimp only
    have hy0_eq : (GRID_Y0 : ℝ) = (OFFSET : ℝ) - (GRID_YMAX : ℝ) := by
      unfold GRID_Y0 OFFSET GRID_YMAX; norm_num
    push_cast at hxhi hyhi ⊢
    exact ⟨by dsimp only [x] at hxlo; linarith, by dsimp only [x] at hxhi; linarith,
           by dsimp only [y] at hylo; linarith, by dsimp only [y] at hyhi; linarith⟩
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp gridB_raw32_ok ix (List.mem_range.mpr hix4))
    iy (List.mem_range.mpr hiy8)
  dsimp only at hchk
  set v := raw32ToV8 (ix * 8 + iy)
  by_cases hv : v < 28
  · simp only [hv, ↓reduceIte, Bool.and_eq_true] at hchk
    have heq := box2Eq_eq hchk.1
    exact ⟨v, hv, by rw [heq]; exact hin_raw⟩
  · exfalso
    simp only [hv, ↓reduceIte, Bool.not_eq_true', Bool.and_eq_false_iff] at hchk
    have ha0 : InBox2 ((OFFSET : ℝ), (OFFSET : ℝ)) anchor0Box := by
      unfold InBox2 anchor0Box; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    have ha1 : InBox2 ((OFFSET_PLUS_U : ℝ), (OFFSET : ℝ)) anchor1Box := by
      unfold InBox2 anchor1Box; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    have hp0 := boxPairPossible_of_inBox2 hin_raw ha0 hs0 hd0
    have hp1 := boxPairPossible_of_inBox2 hin_raw ha1 hs1 hd1
    rcases hchk with h | h <;> simp_all

private theorem cell_assign_inj {sStar : ℝ} {P : Fin 11 → ℝ × ℝ}
    (hAdm : Admissible11 sStar P) {i j : Fin 11} (hij : i ≠ j) {v : Nat} (hv : v < 28)
    (hi : InBox2 (P i) (gridBCellV8 v)) (hj : InBox2 (P j) (gridBCellV8 v)) : False := by
  have hwidth : (gridBCellV8 v).x1 - (gridBCellV8 v).x0 = GRID_DX ∧
      (gridBCellV8 v).y1 - (gridBCellV8 v).y0 = GRID_DY ∧
      (gridBCellV8 v).x0 ≤ (gridBCellV8 v).x1 ∧ (gridBCellV8 v).y0 ≤ (gridBCellV8 v).y1 := by
    have : ∀ a : Fin 28,
        (gridBCellV8 a.1).x1 - (gridBCellV8 a.1).x0 = GRID_DX ∧
        (gridBCellV8 a.1).y1 - (gridBCellV8 a.1).y0 = GRID_DY ∧
        (gridBCellV8 a.1).x0 ≤ (gridBCellV8 a.1).x1 ∧
        (gridBCellV8 a.1).y0 ≤ (gridBCellV8 a.1).y1 := by decide
    exact this ⟨v, hv⟩
  have hdx : |(P i).1 - (P j).1| ≤ (GRID_DX : ℝ) := by
    have hle : ((gridBCellV8 v).x1 : ℝ) - ((gridBCellV8 v).x0 : ℝ) = (GRID_DX : ℝ) := by
      have := hwidth.1; rw [← Nat.cast_sub hwidth.2.2.1]; exact_mod_cast this
    rw [abs_le]; constructor <;> linarith [hi.1, hi.2.1, hj.1, hj.2.1]
  have hdy : |(P i).2 - (P j).2| ≤ (GRID_DY : ℝ) := by
    have hle : ((gridBCellV8 v).y1 : ℝ) - ((gridBCellV8 v).y0 : ℝ) = (GRID_DY : ℝ) := by
      have := hwidth.2.1; rw [← Nat.cast_sub hwidth.2.2.2]; exact_mod_cast this
    rw [abs_le]; constructor <;> linarith [hi.2.2.1, hi.2.2.2, hj.2.2.1, hj.2.2.2]
  have hds : distSq (P i) (P j) ≤ (GRID_DX : ℝ) ^ 2 + (GRID_DY : ℝ) ^ 2 := by
    unfold distSq
    have h1 : ((P i).1 - (P j).1) ^ 2 ≤ (GRID_DX : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((P i).1 - (P j).1)]
    have h2 : ((P i).2 - (P j).2) ^ 2 ≤ (GRID_DY : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg ((P i).2 - (P j).2)]
    linarith
  have hlt : (GRID_DX : ℝ) ^ 2 + (GRID_DY : ℝ) ^ 2 < (L11 : ℝ) := by
    have hR : ((GRID_DX * GRID_DX + GRID_DY * GRID_DY : Nat) : ℝ) < (L11 : ℝ) :=
      Nat.cast_lt.mpr gridB_diag_lt_L11
    push_cast at hR; linarith
  have hsep := le_trans hAdm.hsStar_ge (hAdm.hsep i j hij)
  linarith

private theorem lexLtNat_asymm : ∀ (a b : List Nat),
    lexLtNat a b = true → lexLtNat b a = false
  | [], _ => by simp [lexLtNat]
  | _, [] => by simp [lexLtNat]
  | x :: xs, y :: ys => by
    intro h
    unfold lexLtNat at h ⊢
    split_ifs at h with h1 h2
    · have h3 : ¬ y < x := by omega
      have h4 : (y == x) = false := beq_eq_false_iff_ne.mpr (by omega)
      simp [h3, h4]
    · have heq : x = y := beq_iff_eq.mp h2
      subst heq
      simp only [lt_self_iff_false, ↓reduceIte, beq_self_eq_true]
      exact lexLtNat_asymm xs ys h

private theorem sortNatList_eq_of_nodup_mem {a b : List Nat}
    (ha : a.Nodup) (hb : b.Nodup) (hmem : ∀ x, x ∈ a ↔ x ∈ b) :
    sortNatList a = sortNatList b := by
  have hpa := sortNatList_pairwise a
  have hpb := sortNatList_pairwise b
  have hna : (sortNatList a).Nodup := sortNatList_nodup ha
  have hnb : (sortNatList b).Nodup := sortNatList_nodup hb
  have hsta : (sortNatList a).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hpa ⊢
    intro i j hi hj hij
    have hle := hpa i j hi hj hij
    have hne : (sortNatList a)[i] ≠ (sortNatList a)[j] :=
      fun h => Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hna).mp h)
    omega
  have hstb : (sortNatList b).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hpb ⊢
    intro i j hi hj hij
    have hle := hpb i j hi hj hij
    have hne : (sortNatList b)[i] ≠ (sortNatList b)[j] :=
      fun h => Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hnb).mp h)
    omega
  have hsmem : ∀ x, x ∈ sortNatList a ↔ x ∈ sortNatList b := by
    intro x; rw [sortNatList_mem, sortNatList_mem]; exact hmem x
  have haux : ∀ (l1 l2 : List Nat), l1.Pairwise (· < ·) → l2.Pairwise (· < ·) →
      (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2 := by
    intro l1; induction l1 with
    | nil =>
      intro l2 _ _ hm
      cases l2 with
      | nil => rfl
      | cons y ys => exact False.elim ((hm y).mpr (List.mem_cons_self ..) |> List.not_mem_nil)
    | cons x xs ih =>
      intro l2 hp1 hp2 hm
      cases l2 with
      | nil => exact False.elim ((hm x).mp (List.mem_cons_self ..) |> List.not_mem_nil)
      | cons y ys =>
        rcases List.pairwise_cons.mp hp1 with ⟨hx, hxs⟩
        rcases List.pairwise_cons.mp hp2 with ⟨hy, hys⟩
        have hxy : x = y := by
          have hx_in : x ∈ y :: ys := (hm x).mp (List.mem_cons_self ..)
          have hy_in : y ∈ x :: xs := (hm y).mpr (List.mem_cons_self ..)
          rcases List.mem_cons.mp hx_in with h | h
          · exact h
          · rcases List.mem_cons.mp hy_in with h' | h'
            · exact h'.symm
            · have := hx y h'; have := hy x h; omega
        subst hxy
        congr 1
        apply ih ys hxs hys
        intro z
        constructor
        · intro hz
          rcases List.mem_cons.mp ((hm z).mp (List.mem_cons_of_mem _ hz)) with rfl | h
          · have := hx z hz; omega
          · exact h
        · intro hz
          rcases List.mem_cons.mp ((hm z).mpr (List.mem_cons_of_mem _ hz)) with rfl | h
          · have := hy z hz; omega
          · exact h
  exact haux _ _ hsta hstb hsmem

private theorem v8_table_props {a : Nat} (ha : a < 28) :
    let ba := gridBCellV8 a
    mirrorV8 a < 28 ∧ yflipV8 a < 28 ∧
    mirrorV8 (mirrorV8 a) = a ∧ yflipV8 (yflipV8 a) = a ∧
    isUpperV8 (mirrorV8 a) = isUpperV8 a ∧ isUpperV8 (yflipV8 a) = !(isUpperV8 a) ∧
    ba.x1 ≤ FIVE_U ∧ ba.y1 ≤ FOUR_U ∧
    (gridBCellV8 (mirrorV8 a)).x0 = FIVE_U - ba.x1 ∧
    (gridBCellV8 (mirrorV8 a)).x1 = FIVE_U - ba.x0 ∧
    (gridBCellV8 (mirrorV8 a)).y0 = ba.y0 ∧
    (gridBCellV8 (mirrorV8 a)).y1 = ba.y1 ∧
    (gridBCellV8 (yflipV8 a)).x0 = ba.x0 ∧
    (gridBCellV8 (yflipV8 a)).x1 = ba.x1 ∧
    (gridBCellV8 (yflipV8 a)).y0 = FOUR_U - ba.y1 ∧
    (gridBCellV8 (yflipV8 a)).y1 = FOUR_U - ba.y0 ∧
    (∀ b < 28, a ≠ b → isCompatV8 a b = false → boxPairPossible ba (gridBCellV8 b) = false) := by
  have h := List.all_eq_true.mp gridB_v8_tables_ok a (List.mem_range.mpr ha)
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩,
    h13⟩, h14⟩, h15⟩, h16⟩, h17⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, ?_⟩
  intro b hb hne hnc
  have hb_ok := List.all_eq_true.mp h17 b (List.mem_range.mpr hb)
  simp [hne, hnc] at hb_ok
  exact hb_ok

private theorem inBox2_yflip {p : ℝ × ℝ} {a : Nat} (ha : a < 28) (hp : InBox2 p (gridBCellV8 a)) :
    InBox2 (p.1, (FOUR_U : ℝ) - p.2) (gridBCellV8 (yflipV8 a)) := by
  have h := v8_table_props ha
  have hle : (gridBCellV8 a).y0 ≤ (gridBCellV8 a).y1 := by
    have : ∀ x : Fin 28, (gridBCellV8 x.1).y0 ≤ (gridBCellV8 x.1).y1 := by decide
    exact this ⟨a, ha⟩
  unfold InBox2 at hp ⊢
  rw [h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  rw [Nat.cast_sub h.2.2.2.2.2.2.2.1, Nat.cast_sub (Nat.le_trans hle h.2.2.2.2.2.2.2.1)]
  exact ⟨hp.1, hp.2.1, by linarith, by linarith⟩

private theorem inBox2_xflip {p : ℝ × ℝ} {a : Nat} (ha : a < 28) (hp : InBox2 p (gridBCellV8 a)) :
    InBox2 ((FIVE_U : ℝ) - p.1, p.2) (gridBCellV8 (mirrorV8 a)) := by
  have h := v8_table_props ha
  have hle : (gridBCellV8 a).x0 ≤ (gridBCellV8 a).x1 := by
    have : ∀ x : Fin 28, (gridBCellV8 x.1).x0 ≤ (gridBCellV8 x.1).x1 := by decide
    exact this ⟨a, ha⟩
  unfold InBox2 at hp ⊢
  rw [h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1]
  rw [Nat.cast_sub h.2.2.2.2.2.2.1, Nat.cast_sub (Nat.le_trans hle h.2.2.2.2.2.2.1)]
  exact ⟨by linarith, by linarith, hp.2.2.1, hp.2.2.2⟩

private theorem initPrefixState_get_ge2 (kv : Nat) (hkv : kv < 11) (h0 : kv ≠ 0) (h1 : kv ≠ 1) :
    State11T.get initPrefixState kv = UNIV_BOX := by
  interval_cases kv <;> first | contradiction | rfl

/-- Master Grid B + Klein-4 + `PrefixCovered` refutation theorem:
If the 28-cell V8 prefix tree is covered (`PrefixCovered 0 (List.range 28) 0 [] initPrefixState`),
then NO admissible 11-point configuration `Admissible11 sStar P` can exist! -/
public theorem admissible11_refuted_of_prefixCovered
    (hpref : PrefixCovered 0 (List.range 28) 0 [] initPrefixState)
    {sStar : ℝ} {P : Fin 11 → ℝ × ℝ} (hAdm : Admissible11 sStar P) : False := by
  -- Step 1: Assign each point k in 2..10 to its unique cell v0(t) < 28
  have hex : ∀ t : Fin 9, ∃ v : Nat, v < 28 ∧ InBox2 (P ⟨t.1 + 2, by omega⟩) (gridBCellV8 v) :=
    fun t => lens_gridB_assign hAdm ⟨t.1 + 2, by omega⟩ (by dsimp; omega)
  choose v0 hv0_lt hv0_box using hex
  have hv0_inj : Function.Injective v0 := by
    intro t1 t2 heq
    by_contra hne
    have hne11 : (⟨t1.1 + 2, by omega⟩ : Fin 11) ≠ ⟨t2.1 + 2, by omega⟩ :=
      fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
    exact cell_assign_inj hAdm hne11 (hv0_lt t1) (hv0_box t1) (heq ▸ hv0_box t2)
  -- Step 2: Apply y-reflection if fewer than 5 cells are in the upper half
  let list0 : List Nat := (List.finRange 9).map v0
  have h1_exists : ∃ (P1 : Fin 11 → ℝ × ℝ) (v1 : Fin 9 → Nat),
      Admissible11 sStar P1 ∧
      (∀ t, v1 t < 28 ∧ InBox2 (P1 ⟨t.1 + 2, by omega⟩) (gridBCellV8 (v1 t))) ∧
      Function.Injective v1 ∧
      5 ≤ (((List.finRange 9).map v1).filter isUpperV8).length := by
    by_cases hup : 5 ≤ (list0.filter isUpperV8).length
    · exact ⟨P, v0, hAdm, fun t => ⟨hv0_lt t, hv0_box t⟩, hv0_inj, hup⟩
    · refine ⟨fun i => ((P i).1, (FOUR_U : ℝ) - (P i).2), fun t => yflipV8 (v0 t),
        admissible11_yflip hAdm, ?_, ?_, ?_⟩
      · intro t
        exact ⟨(v8_table_props (hv0_lt t)).2.1, inBox2_yflip (hv0_lt t) (hv0_box t)⟩
      · intro t1 t2 heq
        dsimp only at heq
        have h1 := (v8_table_props (hv0_lt t1)).2.2.2.1
        have h2 := (v8_table_props (hv0_lt t2)).2.2.2.1
        exact hv0_inj (by rw [← h1, heq, h2])
      · have htot : ∀ (l : List Nat), (∀ x ∈ l, x < 28) →
            ((l.map yflipV8).filter isUpperV8).length + (l.filter isUpperV8).length = l.length := by
          intro l hl
          induction l with
          | nil => simp
          | cons x xs ih =>
            have hx := hl x (List.mem_cons_self ..)
            have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
            have hflip := (v8_table_props hx).2.2.2.2.2.1
            simp only [List.map_cons, List.filter_cons, hflip]
            cases isUpperV8 x <;> simp <;> omega
        have hlen9 : list0.length = 9 := by simp [list0]
        have hsum := htot list0 (by
          intro x hx; rcases List.mem_map.mp hx with ⟨t, _, rfl⟩; exact hv0_lt t)
        have hmap_eq : (List.finRange 9).map (fun t => yflipV8 (v0 t)) = list0.map yflipV8 := by
          simp [list0, List.map_map, Function.comp_def]
        rw [hmap_eq]; omega
  rcases h1_exists with ⟨P1, v1, hAdm1, hv1, hv1_inj, hv1_up⟩
  -- Step 3: Apply x-reflection (with swap01) if sort(mirror(list1)) <lex sort(list1)
  let list1 : List Nat := (List.finRange 9).map v1
  let s1 : List Nat := sortNatList list1
  have h1_nodup : list1.Nodup := List.Nodup.map hv1_inj (List.nodup_finRange 9)
  have h2_exists : ∃ (P2 : Fin 11 → ℝ × ℝ) (v2 : Fin 9 → Nat),
      Admissible11 sStar P2 ∧
      (∀ t, v2 t < 28 ∧ InBox2 (P2 ⟨t.1 + 2, by omega⟩) (gridBCellV8 (v2 t))) ∧
      Function.Injective v2 ∧
      5 ≤ ((sortNatList ((List.finRange 9).map v2)).filter isUpperV8).length ∧
      lexLtNat (sortNatList ((sortNatList ((List.finRange 9).map v2)).map mirrorV8))
               (sortNatList ((List.finRange 9).map v2)) = false := by
    have hfilt_sort : ∀ l : List Nat, ((sortNatList l).filter isUpperV8).length = (l.filter isUpperV8).length := by
      intro l
      have hins : ∀ x xs, ((insertSortedNat x xs).filter isUpperV8).length =
          (if isUpperV8 x then 1 else 0) + (xs.filter isUpperV8).length := by
        intro x xs
        induction xs with
        | nil =>
          simp only [insertSortedNat, List.filter_cons, List.filter_nil]
          cases isUpperV8 x <;> rfl
        | cons y ys ih =>
          unfold insertSortedNat
          by_cases hxy : x ≤ y
          · simp only [hxy, ↓reduceIte, List.filter_cons]
            cases isUpperV8 x <;> simp [Nat.add_comm]
          · simp only [hxy, ↓reduceIte, List.filter_cons]
            cases isUpperV8 y <;> simp [ih, Nat.add_assoc]
      induction l with
      | nil => rfl
      | cons x xs ih =>
        simp only [sortNatList, hins, ih, List.filter_cons]
        cases isUpperV8 x <;> simp [Nat.add_comm]
    by_cases hmir : lexLtNat (sortNatList (s1.map mirrorV8)) s1 = false
    · exact ⟨P1, v1, hAdm1, hv1, hv1_inj, by rw [hfilt_sort]; exact hv1_up, hmir⟩
    · have hmir_t : lexLtNat (sortNatList (s1.map mirrorV8)) s1 = true := by
        cases h : lexLtNat (sortNatList (s1.map mirrorV8)) s1
        · exact absurd h hmir
        · rfl
      let P2 : Fin 11 → ℝ × ℝ := fun i => ((FIVE_U : ℝ) - (P1 (swap01 i)).1, (P1 (swap01 i)).2)
      let v2 : Fin 9 → Nat := fun t => mirrorV8 (v1 t)
      have hv2 : ∀ t, v2 t < 28 ∧ InBox2 (P2 ⟨t.1 + 2, by omega⟩) (gridBCellV8 (v2 t)) := by
        intro t
        have hsw : swap01 ⟨t.1 + 2, by omega⟩ = ⟨t.1 + 2, by omega⟩ := by
          unfold swap01; simp [show t.1 + 2 ≠ 1 by omega]
        refine ⟨(v8_table_props (hv1 t).1).1, ?_⟩
        dsimp only [P2, v2]; rw [hsw]
        exact inBox2_xflip (hv1 t).1 (hv1 t).2
      have hv2_inj : Function.Injective v2 := by
        intro t1 t2 heq
        dsimp only [v2] at heq
        have h1 := (v8_table_props (hv1 t1).1).2.2.1
        have h2 := (v8_table_props (hv1 t2).1).2.2.1
        exact hv1_inj (by rw [← h1, heq, h2])
      have hlist2_eq : sortNatList ((List.finRange 9).map v2) = sortNatList (s1.map mirrorV8) := by
        apply sortNatList_eq_of_nodup_mem (List.Nodup.map hv2_inj (List.nodup_finRange 9))
        · apply List.Nodup.map_on
          · intro a ha b hb hab
            have ha' : a < 28 := by
              have hm := (sortNatList_mem a list1).mp ha
              rcases List.mem_map.mp hm with ⟨t, _, rfl⟩; exact (hv1 t).1
            have hb' : b < 28 := by
              have hm := (sortNatList_mem b list1).mp hb
              rcases List.mem_map.mp hm with ⟨t, _, rfl⟩; exact (hv1 t).1
            have h1 := (v8_table_props ha').2.2.1
            have h2 := (v8_table_props hb').2.2.1
            rw [← h1, hab, h2]
          · exact sortNatList_nodup h1_nodup
        · intro x
          simp only [List.mem_map, List.mem_finRange, true_and, s1, sortNatList_mem, list1]
          constructor
          · rintro ⟨t, rfl⟩; exact ⟨v1 t, ⟨t, rfl⟩, rfl⟩
          · rintro ⟨y, ⟨t, rfl⟩, rfl⟩; exact ⟨t, rfl⟩
      have hmir2_eq : sortNatList ((sortNatList (s1.map mirrorV8)).map mirrorV8) = s1 := by
        have h1_s : s1 = sortNatList list1 := rfl
        rw [h1_s]
        apply sortNatList_eq_of_nodup_mem
        · apply List.Nodup.map_on
          · intro a ha b hb hab
            have ha' : a < 28 := by
              have hm := (sortNatList_mem a _).mp ha
              rcases List.mem_map.mp hm with ⟨y, hy, rfl⟩
              have hy' := (sortNatList_mem y list1).mp hy
              rcases List.mem_map.mp hy' with ⟨t, _, rfl⟩
              exact (v8_table_props (hv1 t).1).1
            have hb' : b < 28 := by
              have hm := (sortNatList_mem b _).mp hb
              rcases List.mem_map.mp hm with ⟨y, hy, rfl⟩
              have hy' := (sortNatList_mem y list1).mp hy
              rcases List.mem_map.mp hy' with ⟨t, _, rfl⟩
              exact (v8_table_props (hv1 t).1).1
            rw [← (v8_table_props ha').2.2.1, hab, (v8_table_props hb').2.2.1]
          · rw [← hlist2_eq]
            exact sortNatList_nodup (List.Nodup.map hv2_inj (List.nodup_finRange 9))
        · exact h1_nodup
        · intro x
          simp only [List.mem_map, sortNatList_mem, list1, List.mem_finRange, true_and]
          constructor
          · rintro ⟨_, ⟨y, ⟨t, rfl⟩, rfl⟩, rfl⟩
            exact ⟨t, (v8_table_props (hv1 t).1).2.2.1.symm⟩
          · rintro ⟨t, rfl⟩
            exact ⟨mirrorV8 (v1 t), ⟨v1 t, ⟨t, rfl⟩, rfl⟩, (v8_table_props (hv1 t).1).2.2.1⟩
      have hup2 : 5 ≤ ((sortNatList ((List.finRange 9).map v2)).filter isUpperV8).length := by
        rw [hfilt_sort]
        have heq_f : (((List.finRange 9).map v2).filter isUpperV8).length = (list1.filter isUpperV8).length := by
          have : ∀ l : List Nat, (∀ x ∈ l, x < 28) →
              ((l.map mirrorV8).filter isUpperV8).length = (l.filter isUpperV8).length := by
            intro l hl; induction l with
            | nil => rfl
            | cons x xs ih =>
              have hx := hl x (List.mem_cons_self ..)
              have hxs := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
              simp only [List.map_cons, List.filter_cons, (v8_table_props hx).2.2.2.2.1]
              cases isUpperV8 x <;> simp [hxs]
          have hm : (List.finRange 9).map v2 = list1.map mirrorV8 := by
            simp [list1, v2, List.map_map, Function.comp_def]
          rw [hm]; exact this list1 (by intro x hx; rcases List.mem_map.mp hx with ⟨t, _, rfl⟩; exact (hv1 t).1)
        dsimp only [list1] at heq_f
        omega
      refine ⟨P2, v2, admissible11_xflip hAdm1, hv2, hv2_inj, hup2, ?_⟩
      rw [hlist2_eq, hmir2_eq]
      exact lexLtNat_asymm _ _ hmir_t
  rcases h2_exists with ⟨P2, v2, hAdm2, hv2, hv2_inj, hv2_up, hv2_mir⟩
  -- Step 4: Permute slots 2..10 so P3(t + 2) lies in full[t] (strictly increasing!)
  let full : List Nat := sortNatList ((List.finRange 9).map v2)
  have hflen : full.length = 9 := by simp [full, sortNatList_length]
  have hfnodup : full.Nodup :=
    sortNatList_nodup (List.Nodup.map hv2_inj (List.nodup_finRange 9))
  have hfsort : full.Pairwise (· < ·) := by
    have hle := sortNatList_pairwise ((List.finRange 9).map v2)
    rw [List.pairwise_iff_getElem] at hle ⊢
    intro i j hi hj hij
    have h1 := hle i j hi hj hij
    have h2 : full[i] ≠ full[j] := fun h => Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff hfnodup).mp h)
    dsimp only [full] at h2 ⊢
    omega
  have hmem_full : ∀ t : Fin 9, ∃ u : Fin 9, v2 u = full[t.1]'(by omega) := by
    intro t
    have hm : full[t.1]'(by omega) ∈ (List.finRange 9).map v2 :=
      (sortNatList_mem _ _).mp (List.getElem_mem _)
    rcases List.mem_map.mp hm with ⟨u, _, hu⟩
    exact ⟨u, hu⟩
  choose τ hτ using hmem_full
  have hτ_inj : Function.Injective τ := by
    intro t1 t2 heq
    have h1 := hτ t1; have h2 := hτ t2; rw [heq] at h1
    exact Fin.ext ((List.Nodup.getElem_inj_iff hfnodup).mp (h1.symm.trans h2))
  let e9 : Equiv.Perm (Fin 9) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
  let σ : Equiv.Perm (Fin 11) :=
    { toFun := fun i => if h : i.1 < 2 then i else ⟨(e9 ⟨i.1 - 2, by omega⟩).1 + 2, by omega⟩
      invFun := fun i => if h : i.1 < 2 then i else ⟨(e9.symm ⟨i.1 - 2, by omega⟩).1 + 2, by omega⟩
      left_inv := fun i => by
        by_cases h : i.1 < 2
        · simp [h]
        · have h1 : ¬ ((e9 ⟨i.1 - 2, by omega⟩).1 + 2 < 2) := by omega
          simp [h, h1]
          apply Fin.ext; dsimp only; omega
      right_inv := fun i => by
        by_cases h : i.1 < 2
        · simp [h]
        · have h1 : ¬ ((e9.symm ⟨i.1 - 2, by omega⟩).1 + 2 < 2) := by omega
          simp [h, h1]
          apply Fin.ext; dsimp only; omega }
  have hσ0 : σ ⟨0, by decide⟩ = ⟨0, by decide⟩ := rfl
  have hσ1 : σ ⟨1, by decide⟩ = ⟨1, by decide⟩ := rfl
  let P3 : Fin 11 → ℝ × ℝ := fun i => P2 (σ i)
  have hAdm3 : Admissible11 sStar P3 := admissible11_perm hAdm2 σ hσ0 hσ1
  have hfbox : ∀ t : Nat, (ht : t < 9) → InBox2 (P3 ⟨t + 2, by omega⟩) (gridBCellV8 (full[t]'(by omega))) := by
    intro t ht
    have hσt : σ ⟨t + 2, by omega⟩ = ⟨(τ ⟨t, ht⟩).1 + 2, by omega⟩ := by
      apply Fin.ext; dsimp only [σ, e9]; simp
    dsimp only [P3]; rw [hσt, ← hτ ⟨t, ht⟩]
    exact (hv2 (τ ⟨t, ht⟩)).2
  have hf_lt28 : ∀ x ∈ full, x < 28 := by
    intro x hx
    rcases List.mem_map.mp ((sortNatList_mem _ _).mp hx) with ⟨t, _, rfl⟩
    exact (hv2 t).1
  have hfcomp : ∀ i j : Nat, i < j → (hi : i < full.length) → (hj : j < full.length) →
      isCompatV8 full[i] full[j] = true := by
    intro i j hij hi hj
    have hi9 : i < 9 := by omega
    have hj9 : j < 9 := by omega
    have hbi := hfbox i hi9
    have hbj := hfbox j hj9
    have hne11 : (⟨i + 2, by omega⟩ : Fin 11) ≠ ⟨j + 2, by omega⟩ :=
      fun h => by have := congrArg Fin.val h; dsimp only at this; omega
    have hposs := boxPairPossible_of_inBox2 hbi hbj
      (le_trans hAdm3.hsStar_ge (hAdm3.hsep _ _ hne11)) (hAdm3.hdiam _ _ hne11)
    have hfi28 := hf_lt28 _ (List.getElem_mem hi)
    have hfj28 := hf_lt28 _ (List.getElem_mem hj)
    have hfne : full[i] ≠ full[j] :=
      Nat.ne_of_lt (List.pairwise_iff_getElem.mp hfsort i j hi hj hij)
    cases hc : isCompatV8 full[i] full[j]
    · exfalso
      have hff := (v8_table_props hfi28).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ hfj28 hfne hc
      rw [hff] at hposs; cases hposs
    · rfl
  have hinit_st : InState11T P3 initPrefixState := by
    intro k
    rcases k with ⟨kv, hkv⟩
    by_cases h0 : kv = 0
    · subst h0
      have hst : State11T.get initPrefixState 0 = anchor0Box := rfl
      rw [hst, hAdm3.h0]; unfold InBox2 anchor0Box; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
    · by_cases h1 : kv = 1
      · subst h1
        have hst : State11T.get initPrefixState 1 = anchor1Box := rfl
        rw [hst, hAdm3.h1]; unfold InBox2 anchor1Box; exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
      · have hk2 : kv - 2 < 9 := by omega
        have hk_eq : (⟨kv, hkv⟩ : Fin 11) = ⟨(kv - 2) + 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hst : State11T.get initPrefixState kv = UNIV_BOX :=
          initPrefixState_get_ge2 kv hkv h0 h1
        rw [hst, hk_eq]
        have hb := hfbox (kv - 2) hk2
        have hbd := v8_table_props (hf_lt28 _ (List.getElem_mem (by omega : kv - 2 < full.length)))
        unfold InBox2 at hb ⊢
        unfold UNIV_BOX
        refine ⟨le_trans (Nat.cast_le.mpr (Nat.zero_le _)) hb.1,
                le_trans hb.2.1 (Nat.cast_le.mpr hbd.2.2.2.2.2.2.1),
                le_trans (Nat.cast_le.mpr (Nat.zero_le _)) hb.2.2.1,
                le_trans hb.2.2.2 (Nat.cast_le.mpr hbd.2.2.2.2.2.2.2.1)⟩
  exact prefixCovered_sound_aux hAdm3 full hflen hfsort hfcomp hv2_up hv2_mir hfbox
    hpref (by omega) rfl rfl (by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_range]; exact hij)
    (fun x hx => List.mem_range.mpr (hf_lt28 x hx)) hinit_st

end

end N11Gate2
