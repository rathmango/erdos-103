module

public import N101213RootSound.Search

/-!
# `N101213RootSound.Resume`: positions and `resume`

A position is the packed prefix `packR Qr` of an emitted leaf. `resume env (packR Qr)` rebuilds
the stack from the digits of the position; `resume_spec` shows that the result is
`belowR g Qr`, the stack the live search has right after it emitted the leaf `Qr`
(`advance_leaf_inv`). So a segment that starts at the stop position of the previous segment
continues the same search. `resume_root` is the start position `0`.
-/

@[expose] public section

namespace N101213RootSound

open N101213VM N101213Core

/-! ### Unfolding `findCell`, `resumeGo`, `resume` -/

theorem findCell_cons_eq {c : ℕ} {u : Cell} {tl : List Cell} (h : Nat.beq u.idx c = true) :
    findCell c (u :: tl) = some ⟨u, tl⟩ := by
  simp only [findCell, h]

theorem findCell_cons_ne {c : ℕ} {u : Cell} {tl : List Cell} (h : Nat.beq u.idx c = false) :
    findCell c (u :: tl) = findCell c tl := by
  simp only [findCell, h]

theorem resumeGo_last {n div p : ℕ} {tmp : List Cell} {cnt x : ℕ} {s : FS} {below : List Frame}
    {c : Cell} {tl : List Cell} (h : findCell (p / div % 32) tmp = some ⟨c, tl⟩)
    (hn : Nat.beq s.need 1 = true) :
    resumeGo (n + 1) div p ⟨tmp, cnt, x, s⟩ below =
      RS.pos (⟨tl, lenC tl, sumX tl, s⟩ :: below) p := by
  have h' : findCell (Nat.mod (Nat.div p div) 32) tmp = some ⟨c, tl⟩ := h
  simp only [resumeGo, h', hn]

theorem resumeGo_more {n div p : ℕ} {tmp : List Cell} {cnt x : ℕ} {s : FS} {below : List Frame}
    {c : Cell} {tl : List Cell} (h : findCell (p / div % 32) tmp = some ⟨c, tl⟩)
    (hn : Nat.beq s.need 1 = false) :
    resumeGo (n + 1) div p ⟨tmp, cnt, x, s⟩ below =
      resumeGo n (div / 32) p
        ⟨(filterRow c.row tl).l, lenC (filterRow c.row tl).l, (filterRow c.row tl).x,
          ⟨s.need - 1, s.code + c.rbit, s.i1 + c.g1, s.i2 + c.g2, s.i3 + c.g3,
            s.pc * 32 + c.idx, s.slot + 1, setFast s.st s.slot c.box⟩⟩
        (⟨tl, lenC tl, sumX tl, s⟩ :: below) := by
  have h' : findCell (Nat.mod (Nat.div p div) 32) tmp = some ⟨c, tl⟩ := h
  simp only [resumeGo, h', hn]
  rfl

theorem resume_zero (env : Env) : resume env 0 = RS.pos [rootFrame env] 0 := rfl

theorem resume_ne {env : Env} {p : ℕ} (h : Nat.beq p 0 = false) :
    resume env p = resumeGo env.k (pow32 (env.k - 1)) p (rootFrame env) [] := by
  simp only [resume, h]
  rfl

theorem pow32_eq : ∀ e : ℕ, pow32 e = 32 ^ e
  | 0 => rfl
  | e + 1 => by
    have h : pow32 (e + 1) = pow32 e * 32 := rfl
    rw [h, pow32_eq e, pow_succ]

/-! ### Table facts -/

section Tables

variable {env : Env} {g : Grid} {k : ℕ}

/-- The pool of `env` is the list of its cell records. -/
theorem pool_eq_map (hT : RootTablesOK env g k) :
    env.pool = (List.range (pool g).length).map (cellAt env) := by
  refine List.ext_getElem (by rw [hT.pool_length, List.length_map, List.length_range]) ?_
  intro i h1 h2
  rw [List.getElem_map, List.getElem_range]
  exact (List.getD_eq_getElem _ _ h1).symm

/-- The frame of the empty prefix is the specification frame of `([], whole pool)`. -/
theorem rootFrame_eq (hT : RootTablesOK env g k) :
    rootFrame env = mkFrame env k [] (availR g []) := by
  have key : ∀ pl : List Cell, pl = (List.range (pool g).length).map (cellAt env) →
      (⟨pl, lenC pl, sumX pl,
        ⟨k, 0, 0, 0, 0, 0, 2,
          ⟨⟨env.anchor0, env.anchor1, Box2.zero, Box2.zero⟩, Group4.zero, Group4.zero,
            Group4.zero⟩⟩⟩ : Frame) = mkFrame env k [] (availR g []) := by
    rintro _ rfl
    rw [lenC_map]
    rfl
  have h := key env.pool (pool_eq_map hT)
  rw [← h, ← hT.k_eq]
  rfl

/-- The start position: `resume env 0` is the stack with the single frame of the empty
prefix and the whole pool. -/
theorem resume_root (hT : RootTablesOK env g k) :
    resume env 0 = RS.pos (toStack env k [([], availR g [])]) 0 := by
  rw [resume_zero, rootFrame_eq hT]
  rfl

/-- `findCell` in the record list of an increasing list of pool indices finds the record of
`d` and returns the records of the indices after `d`. -/
theorem findCell_map (hT : RootTablesOK env g k) : ∀ {L : List ℕ}, L.Pairwise (· < ·) →
    (∀ u ∈ L, u < (pool g).length) → ∀ {d : ℕ}, d ∈ L →
      findCell d (L.map (cellAt env)) =
        some ⟨cellAt env d, (L.filter fun w => decide (d < w)).map (cellAt env)⟩
  | [], _, _, d, hd => absurd hd List.not_mem_nil
  | u :: L, hs, hm, d, hd => by
    have hu := hm u List.mem_cons_self
    have hidx : (cellAt env u).idx = u := hT.idx_eq u hu
    rw [List.map_cons]
    by_cases hud : u = d
    · subst hud
      have hb : Nat.beq (cellAt env u).idx u = true := by
        rw [hidx]
        exact Nat.beq_refl u
      rw [findCell_cons_eq hb, ← tail_eq_filter_gt hs (List.suffix_refl _)]
    · have hb : Nat.beq (cellAt env u).idx d = false := by
        rw [hidx]
        exact beq_false_of_ne hud
      have hdL : d ∈ L := by
        rcases List.mem_cons.1 hd with h | h
        · exact absurd h.symm hud
        · exact h
      have hlt : u < d := (List.pairwise_cons.1 hs).1 d hdL
      rw [findCell_cons_ne hb,
        findCell_map hT (List.pairwise_cons.1 hs).2 (fun w hw => hm w (List.mem_cons_of_mem u hw))
          hdL,
        List.filter_cons_of_neg (by simp only [decide_eq_true_eq]; omega)]

end Tables

/-! ### `resume` rebuilds the stack after a leaf -/

theorem PrefOK.suffix {g : Grid} : ∀ {q a : List ℕ}, a <:+ q → PrefOK g q → PrefOK g a
  | [], a, h, _ => by
    rw [List.suffix_nil] at h
    subst h
    trivial
  | _ :: _, a, h, hv => by
    rcases List.suffix_cons_iff.1 h with rfl | h'
    · exact hv
    · exact PrefOK.suffix h' hv.2

section Resume

variable {env : Env} {g : Grid} {k : ℕ}

/-- **`resumeGo` invariant.** With `Pr` the cells already selected (reversed) and `ds` the
remaining cells in the order of the digits, `resumeGo` started on the frame of `Pr` with all
its candidates, on top of `belowR g Pr`, returns the stack `belowR g (ds.reverse ++ Pr)`. -/
theorem resumeGo_spec (hT : RootTablesOK env g k) : ∀ (ds Pr : List ℕ), ds ≠ [] →
    Pr.length + ds.length = k → PrefOK g (ds.reverse ++ Pr) →
    resumeGo ds.length (32 ^ (ds.length - 1)) (packR (ds.reverse ++ Pr))
        (mkFrame env k Pr (availR g Pr)) (toStack env k (belowR g Pr)) =
      RS.pos (toStack env k (belowR g (ds.reverse ++ Pr))) (packR (ds.reverse ++ Pr))
  | [], _, h, _, _ => absurd rfl h
  | d :: ds, Pr, _, hlen, hP => by
    have hQ : (d :: ds).reverse ++ Pr = ds.reverse ++ d :: Pr := by
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
    rw [hQ] at hP ⊢
    have hPd : PrefOK g (d :: Pr) := PrefOK.suffix (List.suffix_append _ _) hP
    have hdA : d ∈ availR g Pr := hPd.1
    have hdm : d < (pool g).length := mem_availR_lt hdA
    have h32 : ∀ x ∈ ds.reverse ++ d :: Pr, x < 32 := fun x hx =>
      Nat.lt_of_lt_of_le (prefOK_mem_lt hP x hx) (hT.m_le.trans (by decide))
    have hdigit : packR (ds.reverse ++ d :: Pr) / 32 ^ ds.length % 32 = d := by
      have h := packR_digit (a := ds.reverse) (b := Pr) (d := d)
        (fun x hx => h32 x (List.mem_append_left _ hx))
        (h32 d (List.mem_append_right _ List.mem_cons_self))
      rwa [List.length_reverse] at h
    have hfind : findCell (packR (ds.reverse ++ d :: Pr) / 32 ^ ds.length % 32)
        ((availR g Pr).map (cellAt env)) =
          some ⟨cellAt env d,
            ((availR g Pr).filter fun w => decide (d < w)).map (cellAt env)⟩ := by
      rw [hdigit]
      exact findCell_map hT (availR_pairwise g Pr) (fun u hu => mem_availR_lt hu) hdA
    have hlm : ∀ u ∈ (availR g Pr).filter fun w => decide (d < w), u < (pool g).length :=
      fun u hu => mem_availR_lt (List.mem_filter.1 hu).1
    rw [List.length_cons] at hlen
    cases ds with
    | nil =>
      have hn : Nat.beq (k - Pr.length) 1 = true := by
        rw [show k - Pr.length = 1 by rw [List.length_nil] at hlen; omega]
        rfl
      have e := resumeGo_last (n := 0) (cnt := (availR g Pr).length)
        (x := sumX ((availR g Pr).map (cellAt env)))
        (s := ⟨k - Pr.length, accV Cell.rbit env Pr, accV Cell.g1 env Pr, accV Cell.g2 env Pr,
          accV Cell.g3 env Pr, packR Pr, 2 + Pr.length, stR env Pr⟩)
        (below := toStack env k (belowR g Pr)) hfind hn
      rw [lenC_map] at e
      exact e
    | cons d2 ds2 =>
      have hn : Nat.beq (k - Pr.length) 1 = false :=
        beq_false_of_ne (by rw [List.length_cons] at hlen; omega)
      have e := resumeGo_more (n := (d2 :: ds2).length) (cnt := (availR g Pr).length)
        (x := sumX ((availR g Pr).map (cellAt env)))
        (s := ⟨k - Pr.length, accV Cell.rbit env Pr, accV Cell.g1 env Pr, accV Cell.g2 env Pr,
          accV Cell.g3 env Pr, packR Pr, 2 + Pr.length, stR env Pr⟩)
        (below := toStack env k (belowR g Pr)) hfind hn
      have hpow : 32 ^ (d2 :: ds2).length / 32 = 32 ^ ((d2 :: ds2).length - 1) := by
        rw [List.length_cons, pow_succ, Nat.mul_div_cancel _ (by decide), Nat.add_sub_cancel]
      simp only [filterRow_map hT hdm hlm, lenC_map, hT.idx_eq d hdm, hpow] at e
      have ih := resumeGo_spec hT (d2 :: ds2) (d :: Pr) (List.cons_ne_nil _ _)
        (by rw [List.length_cons]; omega) hP
      exact e.trans ih

/-- **Positions.** For a leaf `Qr` of the search (length `k`, every cell a candidate of the
prefix before it) with non-zero packed prefix, `resume env (packR Qr)` is the stack
`belowR g Qr` that the live search has right after emitting `Qr`. -/
theorem resume_spec (hT : RootTablesOK env g k) {Qr : List ℕ} (hlen : Qr.length = k)
    (hP : PrefOK g Qr) (hne : packR Qr ≠ 0) :
    resume env (packR Qr) = RS.pos (toStack env k (belowR g Qr)) (packR Qr) := by
  have hk := hT.k_pos
  have hds : Qr.reverse ≠ [] := by
    intro h
    rw [List.reverse_eq_nil_iff] at h
    rw [h, List.length_nil] at hlen
    omega
  have h := resumeGo_spec hT Qr.reverse [] hds
    (by rw [List.length_nil, List.length_reverse, hlen, Nat.zero_add])
    (by rwa [List.reverse_reverse, List.append_nil])
  rw [List.reverse_reverse, List.append_nil, List.length_reverse, hlen] at h
  rw [resume_ne (beq_false_of_ne hne), pow32_eq, hT.k_eq, rootFrame_eq hT]
  exact h

end Resume

end N101213RootSound
