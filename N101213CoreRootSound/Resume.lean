module

public import N101213CoreRootSound.Search
public import N101213RootSound.Resume

/-!
# `N101213CoreRootSound.Resume`: positions of the core-table layout (ISA 6.6)

`cresume env tm p` rebuilds the search stack after the event at position
`p = 16 · packR Qr + |Qr|`. Unlike `N101213VM.resume`, the event may be a close event at any
depth `1 ≤ |Qr| ≤ k`, so the depth is part of the position.

* `cresume_root`: position `0` is the stack with the frame of the empty prefix.
* `cresume_spec`: for a prefix `Qr` with `1 ≤ |Qr| ≤ k` whose cells are candidates of the
  prefixes before them (`PrefOK`), `cresume env tm (packR Qr * 16 + |Qr|)` returns a stack
  whose frames are `belowR g Qr`, the frames the live search has right after the event at `Qr`
  (`CStepPost`). `|Qr| ≤ k ≤ 14 < 16` makes the depth digit exact.

The masks of the rebuilt frames are not specified (`Frames`).
-/

@[expose] public section

namespace N101213CoreRootSound

open N101213VM N101213CoreVM N101213RootSound N101213Core

/-! ### Unfolding `cresumeGo`, `cresume` -/

/-- One level of `cresumeGo`. -/
theorem cresumeGo_succ (tm n div p mask : ℕ) (tmp : List Cell) (cnt x : ℕ) (s : FS)
    (below : List CFrame) :
    cresumeGo tm (n + 1) div p ⟨mask, ⟨tmp, cnt, x, s⟩⟩ below =
      match findCell (p / div % 32) tmp with
      | none => none
      | some ⟨c, tl⟩ =>
        match Nat.beq n 0 with
        | true => some (⟨mask, ⟨tl, lenC tl, sumX tl, s⟩⟩ :: below)
        | false =>
          match Nat.beq s.need 1 with
          | true => none
          | false =>
            match filterRow c.row tl with
            | ⟨nl, nx⟩ =>
              cresumeGo tm n (div / 32) p
                ⟨mask + tm / c.w, ⟨nl, lenC nl, nx,
                  ⟨s.need - 1, s.code + c.rbit, s.i1 + c.g1, s.i2 + c.g2,
                    s.i3 + c.g3, s.pc * 32 + c.idx, s.slot + 1,
                    setFast s.st s.slot c.box⟩⟩⟩
                (⟨mask, ⟨tl, lenC tl, sumX tl, s⟩⟩ :: below) := rfl

/-- The last level: the frame keeps the candidates after the selected cell. -/
theorem cresumeGo_last {tm div p mask : ℕ} {tmp : List Cell} {cnt x : ℕ} {s : FS}
    {below : List CFrame} {c : Cell} {tl : List Cell}
    (h : findCell (p / div % 32) tmp = some ⟨c, tl⟩) :
    cresumeGo tm 1 div p ⟨mask, ⟨tmp, cnt, x, s⟩⟩ below =
      some (⟨mask, ⟨tl, lenC tl, sumX tl, s⟩⟩ :: below) := by
  have e := cresumeGo_succ tm 0 div p mask tmp cnt x s below
  rw [h] at e
  exact e

/-- A level above the last: the child frame of the selected cell, on top of the frame that
keeps the candidates after it. -/
theorem cresumeGo_more {tm n div p mask : ℕ} {tmp : List Cell} {cnt x : ℕ} {s : FS}
    {below : List CFrame} {c : Cell} {tl : List Cell}
    (h : findCell (p / div % 32) tmp = some ⟨c, tl⟩) (hn : Nat.beq s.need 1 = false) :
    cresumeGo tm (n + 2) div p ⟨mask, ⟨tmp, cnt, x, s⟩⟩ below =
      cresumeGo tm (n + 1) (div / 32) p
        ⟨mask + tm / c.w, ⟨(filterRow c.row tl).l, lenC (filterRow c.row tl).l,
          (filterRow c.row tl).x,
          ⟨s.need - 1, s.code + c.rbit, s.i1 + c.g1, s.i2 + c.g2, s.i3 + c.g3,
            s.pc * 32 + c.idx, s.slot + 1, setFast s.st s.slot c.box⟩⟩⟩
        (⟨mask, ⟨tl, lenC tl, sumX tl, s⟩⟩ :: below) := by
  have e := cresumeGo_succ tm (n + 1) div p mask tmp cnt x s below
  rw [h, hn] at e
  exact e

theorem cresume_zero (env : Env) (tm : ℕ) : cresume env tm 0 = some [⟨0, rootFrame env⟩] := rfl

theorem cresume_ne {env : Env} {tm p : ℕ} (h : Nat.beq p 0 = false) :
    cresume env tm p =
      cresumeGo tm (p % 16) (pow32 (p % 16 - 1)) (p / 16) ⟨0, rootFrame env⟩ [] := by
  show (match Nat.beq p 0 with
    | true => some [(⟨0, rootFrame env⟩ : CFrame)]
    | false => cresumeGo tm (p % 16) (pow32 (p % 16 - 1)) (p / 16) ⟨0, rootFrame env⟩ []) = _
  rw [h]

section Resume

variable {env : Env} {g : Grid} {k : ℕ}

/-- The start position: `cresume env tm 0` is a stack with the single frame of the empty
prefix and the whole pool. -/
theorem cresume_root (hT : RootTablesOK env g k) (tm : ℕ) :
    ∃ S, cresume env tm 0 = some S ∧ Frames env k S [([], availR g [])] := by
  refine ⟨_, cresume_zero env tm, ?_⟩
  rw [rootFrame_eq hT]
  exact frames_cons (frames_nil env k)

/-- **`cresumeGo` invariant.** With `Pr` the cells already selected (reversed) and `ds` the
remaining cells in the order of the digits (`|Pr| + |ds| ≤ k`), `cresumeGo` started on the
frame of `Pr` with all its candidates, on top of frames of `belowR g Pr`, returns a stack
whose frames are `belowR g (ds.reverse ++ Pr)`. -/
theorem cresumeGo_spec (hT : RootTablesOK env g k) (tm : ℕ) : ∀ (ds Pr : List ℕ) (mask : ℕ)
    (below : List CFrame), ds ≠ [] → Pr.length + ds.length ≤ k →
    PrefOK g (ds.reverse ++ Pr) → Frames env k below (belowR g Pr) →
    ∃ S, cresumeGo tm ds.length (32 ^ (ds.length - 1)) (packR (ds.reverse ++ Pr))
        ⟨mask, mkFrame env k Pr (availR g Pr)⟩ below = some S ∧
      Frames env k S (belowR g (ds.reverse ++ Pr))
  | [], _, _, _, h, _, _, _ => absurd rfl h
  | d :: ds, Pr, mask, below, _, hlen, hP, hbelow => by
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
    have hfr : Frames env k
        (⟨mask, mkFrame env k Pr ((availR g Pr).filter fun w => decide (d < w))⟩ :: below)
        (belowR g (d :: Pr)) := frames_cons hbelow
    rw [List.length_cons] at hlen
    cases ds with
    | nil =>
      have e := cresumeGo_last (tm := tm) (mask := mask) (cnt := (availR g Pr).length)
        (x := sumX ((availR g Pr).map (cellAt env)))
        (s := ⟨k - Pr.length, accV Cell.rbit env Pr, accV Cell.g1 env Pr, accV Cell.g2 env Pr,
          accV Cell.g3 env Pr, packR Pr, 2 + Pr.length, stR env Pr⟩)
        (below := below) hfind
      rw [lenC_map] at e
      exact ⟨_, e, hfr⟩
    | cons d2 ds2 =>
      have hn : Nat.beq (k - Pr.length) 1 = false :=
        N101213RootSound.beq_false_of_ne (by rw [List.length_cons] at hlen; omega)
      have e := cresumeGo_more (tm := tm) (n := ds2.length) (mask := mask)
        (cnt := (availR g Pr).length) (x := sumX ((availR g Pr).map (cellAt env)))
        (s := ⟨k - Pr.length, accV Cell.rbit env Pr, accV Cell.g1 env Pr, accV Cell.g2 env Pr,
          accV Cell.g3 env Pr, packR Pr, 2 + Pr.length, stR env Pr⟩)
        (below := below) hfind hn
      have hpow : 32 ^ (d2 :: ds2).length / 32 = 32 ^ ((d2 :: ds2).length - 1) := by
        rw [List.length_cons, pow_succ, Nat.mul_div_cancel _ (by decide), Nat.add_sub_cancel]
      simp only [filterRow_map hT hdm hlm, lenC_map, hT.idx_eq d hdm, hpow] at e
      obtain ⟨S, hS1, hS2⟩ := cresumeGo_spec hT tm (d2 :: ds2) (d :: Pr)
        (mask + tm / (cellAt env d).w)
        (⟨mask, mkFrame env k Pr ((availR g Pr).filter fun w => decide (d < w))⟩ :: below)
        (List.cons_ne_nil _ _) (by rw [List.length_cons]; omega) hP hfr
      exact ⟨S, e.trans hS1, hS2⟩

/-- **Positions.** For a prefix `Qr` of the search with `1 ≤ |Qr| ≤ k` (every cell a candidate
of the prefix before it), `cresume env tm (packR Qr * 16 + |Qr|)` is a stack whose frames are
`belowR g Qr`: the stack the live search has right after a leaf event or a close event at
`Qr`. -/
theorem cresume_spec (hT : RootTablesOK env g k) (tm : ℕ) {Qr : List ℕ} (hpos : 0 < Qr.length)
    (hlen : Qr.length ≤ k) (hP : PrefOK g Qr) :
    ∃ S, cresume env tm (packR Qr * 16 + Qr.length) = some S ∧
      Frames env k S (belowR g Qr) := by
  have hk := hT.k_le
  have hds : Qr.reverse ≠ [] := by
    intro h
    rw [List.reverse_eq_nil_iff] at h
    rw [h, List.length_nil] at hpos
    omega
  have hmod : (packR Qr * 16 + Qr.length) % 16 = Qr.length := by omega
  have hdiv : (packR Qr * 16 + Qr.length) / 16 = packR Qr := by omega
  have hne : Nat.beq (packR Qr * 16 + Qr.length) 0 = false :=
    N101213RootSound.beq_false_of_ne (by omega)
  have h := cresumeGo_spec hT tm Qr.reverse [] 0 [] hds
    (by rw [List.length_nil, List.length_reverse, Nat.zero_add]; exact hlen)
    (by rwa [List.reverse_reverse, List.append_nil]) (frames_nil env k)
  rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h
  rw [cresume_ne hne, hmod, hdiv, pow32_eq, rootFrame_eq hT]
  exact h

end Resume

end N101213CoreRootSound
