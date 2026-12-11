module

public import N101213CoreVM.Root
public import N101213RootSound.Search

/-!
# `N101213CoreRootSound.Step`: bursts and fuel of the core-table search

`cadvanceBurst` and `cadvance` of `N101213CoreVM.Root` iterate one search step. This file names
that step (`cstep1`), states the iteration as equations (`cadvanceBurst_step`, `cadvance_succ`)
and proves the only facts about bursts and fuel that soundness needs:

* `cadvanceBurst_sound`: the result of a burst is reached by finitely many silent steps
  (`CReaches`) followed, for an event (leaf, close) or for exhaustion, by one reporting step
  (`CEvent`);
* `cadvance_sound`: the same for `cadvance` with any fuel. Running out of fuel returns
  `CAdv.fail`, so a reported event or a reported exhaustion is never an artefact of the fuel
  bound or of the burst length.

This is `N101213RootSound.Step` for the step of ISA 6.5, with the third outcome `closed`.
-/

@[expose] public section

namespace N101213CoreRootSound

open N101213VM N101213CoreVM N101213RootSound

/-- Selection on a `Hit` as a bare recursor (the form used by the VM). -/
noncomputable def hsel {α : Type} (h : Hit) (miss bad closed : α) : α :=
  @Hit.rec (fun _ => α) miss bad closed h

theorem hsel_miss {α : Type} (a b c : α) : hsel Hit.miss a b c = a := rfl

theorem hsel_bad {α : Type} (a b c : α) : hsel Hit.bad a b c = b := rfl

theorem hsel_closed {α : Type} (a b c : α) : hsel Hit.closed a b c = c := rfl

/-- One step of the search of ISA 6.1 / 6.5 in continuation form: `ih` receives the stack of a
silent step. `cadvanceBurst_succ` identifies it with the body of `cadvanceBurst`. -/
noncomputable def cstepK (bm tm : ℕ) (tree : CoreTree) (pk : ℕ) (ih : List CFrame → CBurst) :
    List CFrame → CBurst
  | [] => CBurst.exhausted
  | ⟨mask, ⟨tmp, cnt, x, ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩⟩ :: rest =>
    bsel (Nat.ble need cnt)
      (match tmp with
        | [] => CBurst.fail
        | c :: tl =>
          bsel (Nat.beq need 1)
            (bsel (symSkip (code + c.w) (i1 + c.g1) (i2 + c.g2) (i3 + c.g3))
              (ih (⟨mask, ⟨tl, cnt - 1, x - c.bitB,
                ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩⟩ :: rest))
              (hsel (coreHit tree pk (mask + tm / c.w) (code + c.rbit))
                (CBurst.leaf
                  (⟨mask, ⟨tl, cnt - 1, x - c.bitB,
                    ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩⟩ :: rest)
                  (setFast st slot c.box) ((pc * 32 + c.idx) * 16 + (slot - 1)))
                CBurst.fail
                (CBurst.closed
                  (⟨mask, ⟨tl, cnt - 1, x - c.bitB,
                    ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩⟩ :: rest)
                  ((pc * 32 + c.idx) * 16 + (slot - 1)))))
            (bsel (Nat.ble (need - 1) ((x - c.bitB) * c.rowRev / bm % 32))
              (bsel (symSkip (code + c.w) (i1 + c.g1) (i2 + c.g2) (i3 + c.g3))
                (ih (⟨mask, ⟨tl, cnt - 1, x - c.bitB,
                  ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩⟩ :: rest))
                (hsel (coreHit tree pk (mask + tm / c.w) (code + c.rbit))
                  (ih (⟨mask + tm / c.w, ⟨(filterRow c.row tl).l,
                      (x - c.bitB) * c.rowRev / bm % 32, (filterRow c.row tl).x,
                      ⟨need - 1, code + c.rbit, i1 + c.g1, i2 + c.g2, i3 + c.g3,
                        pc * 32 + c.idx, slot + 1, setFast st slot c.box⟩⟩⟩ ::
                    ⟨mask, ⟨tl, cnt - 1, x - c.bitB,
                      ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩⟩ :: rest))
                  CBurst.fail
                  (CBurst.closed
                    (⟨mask, ⟨tl, cnt - 1, x - c.bitB,
                      ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩⟩ :: rest)
                    ((pc * 32 + c.idx) * 16 + (slot - 1)))))
              (ih (⟨mask, ⟨tl, cnt - 1, x - c.bitB,
                ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩⟩ :: rest))))
      (ih rest)

/-- The body of `cadvanceBurst` is `cstepK`. -/
theorem cadvanceBurst_succ (bm tm : ℕ) (tree : CoreTree) (pk n : ℕ) (S : List CFrame) :
    cadvanceBurst bm tm tree pk (n + 1) S =
      cstepK bm tm tree pk (cadvanceBurst bm tm tree pk n) S := by
  cases S with
  | nil => rfl
  | cons cf rest =>
    obtain ⟨mask, ⟨tmp, cnt, x, ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩⟩ := cf
    cases tmp with
    | nil => rfl
    | cons c tl =>
      obtain ⟨box, idx, bitB, row, rowRev, w, rbit, g1, g2, g3⟩ := c
      rfl

theorem cadvanceBurst_zero (bm tm : ℕ) (tree : CoreTree) (pk : ℕ) (S : List CFrame) :
    cadvanceBurst bm tm tree pk 0 S = CBurst.more S := rfl

/-- One search step: `CBurst.more S'` is a silent step to the stack `S'`. -/
noncomputable def cstep1 (bm tm : ℕ) (tree : CoreTree) (pk : ℕ) (S : List CFrame) : CBurst :=
  cstepK bm tm tree pk CBurst.more S

/-- Continue with `f` after a silent step; an event, exhaustion or failure is final. -/
def cburstBind (b : CBurst) (f : List CFrame → CBurst) : CBurst :=
  match b with
  | CBurst.more S => f S
  | CBurst.fail => CBurst.fail
  | CBurst.exhausted => CBurst.exhausted
  | CBurst.leaf S st pos => CBurst.leaf S st pos
  | CBurst.closed S pos => CBurst.closed S pos

theorem cstepK_eq_bind (bm tm : ℕ) (tree : CoreTree) (pk : ℕ) (ih : List CFrame → CBurst)
    (S : List CFrame) : cstepK bm tm tree pk ih S = cburstBind (cstep1 bm tm tree pk S) ih := by
  cases S with
  | nil => rfl
  | cons cf rest =>
    obtain ⟨mask, ⟨tmp, cnt, x, ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩⟩ := cf
    cases tmp with
    | nil =>
      simp only [cstep1, cstepK]
      cases Nat.ble need cnt <;> rfl
    | cons c tl =>
      simp only [cstep1, cstepK]
      cases Nat.ble need cnt <;> cases Nat.beq need 1 <;>
        cases symSkip (code + c.w) (i1 + c.g1) (i2 + c.g2) (i3 + c.g3) <;>
        cases Nat.ble (need - 1) ((x - c.bitB) * c.rowRev / bm % 32) <;>
        cases coreHit tree pk (mask + tm / c.w) (code + c.rbit) <;> rfl

/-- A burst of `n + 1` steps is one step followed by a burst of `n` steps. -/
theorem cadvanceBurst_step (bm tm : ℕ) (tree : CoreTree) (pk n : ℕ) (S : List CFrame) :
    cadvanceBurst bm tm tree pk (n + 1) S =
      cburstBind (cstep1 bm tm tree pk S) (cadvanceBurst bm tm tree pk n) := by
  rw [cadvanceBurst_succ, cstepK_eq_bind]

/-- The event reported by a burst, as a result of `cadvance`; a burst that ran out continues
with `f`. -/
def cburstAdv (b : CBurst) (f : List CFrame → CAdv) : CAdv :=
  match b with
  | CBurst.more S => f S
  | CBurst.fail => CAdv.fail
  | CBurst.exhausted => CAdv.exhausted
  | CBurst.leaf S st pos => CAdv.leaf S st pos
  | CBurst.closed S pos => CAdv.closed S pos

/-- `cadvance` with fuel `f + 1` runs one burst and continues with fuel `f` if it was silent. -/
theorem cadvance_succ (bm tm : ℕ) (tree : CoreTree) (pk f : ℕ) (S : List CFrame) :
    cadvance bm tm tree pk (f + 1) S =
      cburstAdv (cadvanceBurst bm tm tree pk WALK_BURST S) (cadvance bm tm tree pk f) := by
  show CBurst.rec (motive := fun _ => CAdv) _ _ _ _ _ (cadvanceBurst bm tm tree pk WALK_BURST S) = _
  cases cadvanceBurst bm tm tree pk WALK_BURST S <;> rfl

theorem cadvance_zero (bm tm : ℕ) (tree : CoreTree) (pk : ℕ) (S : List CFrame) :
    cadvance bm tm tree pk 0 S = CAdv.fail := rfl

/-- `CReaches … S S'`: finitely many silent steps lead from the stack `S` to the stack `S'`. -/
inductive CReaches (bm tm : ℕ) (tree : CoreTree) (pk : ℕ) : List CFrame → List CFrame → Prop
  | refl (S : List CFrame) : CReaches bm tm tree pk S S
  | step {S S1 S' : List CFrame} : cstep1 bm tm tree pk S = CBurst.more S1 →
      CReaches bm tm tree pk S1 S' → CReaches bm tm tree pk S S'

theorem CReaches.trans {bm tm : ℕ} {tree : CoreTree} {pk : ℕ} {S S1 S2 : List CFrame}
    (h1 : CReaches bm tm tree pk S S1) (h2 : CReaches bm tm tree pk S1 S2) :
    CReaches bm tm tree pk S S2 := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact CReaches.step hs (ih h2)

/-- `CEvent … S b`: after finitely many silent steps from `S`, one step returns `b`. -/
def CEvent (bm tm : ℕ) (tree : CoreTree) (pk : ℕ) (S : List CFrame) (b : CBurst) : Prop :=
  ∃ S1, CReaches bm tm tree pk S S1 ∧ cstep1 bm tm tree pk S1 = b

/-- The result of `cadvance` as the result of the reporting step. -/
def advBurst : CAdv → CBurst
  | CAdv.fail => CBurst.fail
  | CAdv.exhausted => CBurst.exhausted
  | CAdv.leaf S st pos => CBurst.leaf S st pos
  | CAdv.closed S pos => CBurst.closed S pos

/-- **Bursts.** A burst of `n` steps either ran out after silent steps (`more S'` with
`CReaches S S'`), or failed, or returns what one step returns after silent steps. -/
theorem cadvanceBurst_sound (bm tm : ℕ) (tree : CoreTree) (pk : ℕ) : ∀ (n : ℕ) (S : List CFrame),
    (∃ S', cadvanceBurst bm tm tree pk n S = CBurst.more S' ∧ CReaches bm tm tree pk S S') ∨
      cadvanceBurst bm tm tree pk n S = CBurst.fail ∨
      CEvent bm tm tree pk S (cadvanceBurst bm tm tree pk n S)
  | 0, S => Or.inl ⟨S, rfl, CReaches.refl S⟩
  | n + 1, S => by
    rw [cadvanceBurst_step]
    cases hs : cstep1 bm tm tree pk S with
    | fail => exact Or.inr (Or.inl rfl)
    | exhausted => exact Or.inr (Or.inr ⟨S, CReaches.refl S, hs⟩)
    | leaf S' st pos => exact Or.inr (Or.inr ⟨S, CReaches.refl S, hs⟩)
    | closed S' pos => exact Or.inr (Or.inr ⟨S, CReaches.refl S, hs⟩)
    | more S1 =>
      show _ ∨ cadvanceBurst bm tm tree pk n S1 = CBurst.fail ∨
        CEvent bm tm tree pk S (cadvanceBurst bm tm tree pk n S1)
      rcases cadvanceBurst_sound bm tm tree pk n S1 with ⟨S', h1, h2⟩ | h | ⟨S2, h2, h3⟩
      · exact Or.inl ⟨S', h1, CReaches.step hs h2⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨S2, CReaches.step hs h2, h3⟩)

/-- **Fuel.** Whatever `cadvance` reports other than a failure (a leaf event, a close event,
exhaustion) is returned by one step of the search after finitely many silent steps; fuel
exhaustion returns `CAdv.fail`. -/
theorem cadvance_sound (bm tm : ℕ) (tree : CoreTree) (pk : ℕ) : ∀ (fuel : ℕ) (S : List CFrame),
    cadvance bm tm tree pk fuel S = CAdv.fail ∨
      CEvent bm tm tree pk S (advBurst (cadvance bm tm tree pk fuel S))
  | 0, _ => Or.inl rfl
  | fuel + 1, S => by
    rw [cadvance_succ]
    have key : ∀ S', CReaches bm tm tree pk S S' →
        cadvance bm tm tree pk fuel S' = CAdv.fail ∨
          CEvent bm tm tree pk S (advBurst (cadvance bm tm tree pk fuel S')) := by
      intro S' hr
      rcases cadvance_sound bm tm tree pk fuel S' with h | ⟨S2, h3, h4⟩
      · exact Or.inl h
      · exact Or.inr ⟨S2, hr.trans h3, h4⟩
    rcases cadvanceBurst_sound bm tm tree pk WALK_BURST S with ⟨S', h1, h2⟩ | h | h
    · rw [h1]
      exact key S' h2
    · rw [h]
      exact Or.inl rfl
    · cases hc : cadvanceBurst bm tm tree pk WALK_BURST S with
      | fail => exact Or.inl rfl
      | exhausted =>
        rw [hc] at h
        exact Or.inr h
      | leaf S' st pos =>
        rw [hc] at h
        exact Or.inr h
      | closed S' pos =>
        rw [hc] at h
        exact Or.inr h
      | more S' =>
        rw [hc] at h
        obtain ⟨S1, hr, hs⟩ := h
        exact key S' (hr.trans (CReaches.step hs (CReaches.refl S')))

/-- A reported leaf event is the result of one step after silent steps. -/
theorem cadvance_leaf {bm tm : ℕ} {tree : CoreTree} {pk fuel : ℕ} {S S' : List CFrame}
    {st : State} {pos : ℕ} (h : cadvance bm tm tree pk fuel S = CAdv.leaf S' st pos) :
    CEvent bm tm tree pk S (CBurst.leaf S' st pos) := by
  rcases cadvance_sound bm tm tree pk fuel S with h' | h'
  · rw [h] at h'
    exact CAdv.noConfusion h'
  · rw [h] at h'
    exact h'

/-- A reported close event is the result of one step after silent steps. -/
theorem cadvance_closed {bm tm : ℕ} {tree : CoreTree} {pk fuel : ℕ} {S S' : List CFrame}
    {pos : ℕ} (h : cadvance bm tm tree pk fuel S = CAdv.closed S' pos) :
    CEvent bm tm tree pk S (CBurst.closed S' pos) := by
  rcases cadvance_sound bm tm tree pk fuel S with h' | h'
  · rw [h] at h'
    exact CAdv.noConfusion h'
  · rw [h] at h'
    exact h'

/-- A reported exhaustion is the result of one step after silent steps. -/
theorem cadvance_exhausted {bm tm : ℕ} {tree : CoreTree} {pk fuel : ℕ} {S : List CFrame}
    (h : cadvance bm tm tree pk fuel S = CAdv.exhausted) :
    CEvent bm tm tree pk S CBurst.exhausted := by
  rcases cadvance_sound bm tm tree pk fuel S with h' | h'
  · rw [h] at h'
    exact CAdv.noConfusion h'
  · rw [h] at h'
    exact h'

/-- Only the empty stack is exhausted. -/
theorem cstep1_exhausted {bm tm : ℕ} {tree : CoreTree} {pk : ℕ} {S : List CFrame}
    (h : cstep1 bm tm tree pk S = CBurst.exhausted) : S = [] := by
  cases S with
  | nil => rfl
  | cons cf rest =>
    exfalso
    obtain ⟨mask, ⟨tmp, cnt, x, ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩⟩ := cf
    cases tmp with
    | nil =>
      simp only [cstep1, cstepK] at h
      cases hb : Nat.ble need cnt <;> rw [hb] at h <;> exact CBurst.noConfusion h
    | cons c tl =>
      simp only [cstep1, cstepK] at h
      revert h
      cases Nat.ble need cnt <;> cases Nat.beq need 1 <;>
        cases symSkip (code + c.w) (i1 + c.g1) (i2 + c.g2) (i3 + c.g3) <;>
        cases Nat.ble (need - 1) ((x - c.bitB) * c.rowRev / bm % 32) <;>
        cases coreHit tree pk (mask + tm / c.w) (code + c.rbit) <;>
        exact fun h => CBurst.noConfusion h

/-- A frame whose loop guard fails is popped. -/
theorem cstep1_pop {bm tm : ℕ} {tree : CoreTree} {pk mask : ℕ} {tmp : List Cell}
    {cnt x need code i1 i2 i3 pc slot : ℕ} {st : State} {rest : List CFrame}
    (h : Nat.ble need cnt = false) :
    cstep1 bm tm tree pk (⟨mask, ⟨tmp, cnt, x, ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩⟩ :: rest) =
      CBurst.more rest := by
  cases tmp <;> simp only [cstep1, cstepK, h, bsel_false]

/-- One step on a frame with a candidate `c`: the loop guard, then for `need = 1` the symmetry
test and the word test (skip, leaf event, close event or reject), otherwise the count digit,
the symmetry test and the word test (skip, push, close event or reject). -/
theorem cstep1_cons (bm tm : ℕ) (tree : CoreTree) (pk mask : ℕ) (c : Cell) (tl : List Cell)
    (cnt x need code i1 i2 i3 pc slot : ℕ) (st : State) (rest : List CFrame) :
    cstep1 bm tm tree pk
        (⟨mask, ⟨c :: tl, cnt, x, ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩⟩ :: rest) =
      bsel (Nat.ble need cnt)
        (bsel (Nat.beq need 1)
          (bsel (symSkip (code + c.w) (i1 + c.g1) (i2 + c.g2) (i3 + c.g3))
            (CBurst.more (⟨mask, ⟨tl, cnt - 1, x - c.bitB,
              ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩⟩ :: rest))
            (hsel (coreHit tree pk (mask + tm / c.w) (code + c.rbit))
              (CBurst.leaf
                (⟨mask, ⟨tl, cnt - 1, x - c.bitB,
                  ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩⟩ :: rest)
                (setFast st slot c.box) ((pc * 32 + c.idx) * 16 + (slot - 1)))
              CBurst.fail
              (CBurst.closed
                (⟨mask, ⟨tl, cnt - 1, x - c.bitB,
                  ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩⟩ :: rest)
                ((pc * 32 + c.idx) * 16 + (slot - 1)))))
          (bsel (Nat.ble (need - 1) ((x - c.bitB) * c.rowRev / bm % 32))
            (bsel (symSkip (code + c.w) (i1 + c.g1) (i2 + c.g2) (i3 + c.g3))
              (CBurst.more (⟨mask, ⟨tl, cnt - 1, x - c.bitB,
                ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩⟩ :: rest))
              (hsel (coreHit tree pk (mask + tm / c.w) (code + c.rbit))
                (CBurst.more (⟨mask + tm / c.w, ⟨(filterRow c.row tl).l,
                    (x - c.bitB) * c.rowRev / bm % 32, (filterRow c.row tl).x,
                    ⟨need - 1, code + c.rbit, i1 + c.g1, i2 + c.g2, i3 + c.g3,
                      pc * 32 + c.idx, slot + 1, setFast st slot c.box⟩⟩⟩ ::
                  ⟨mask, ⟨tl, cnt - 1, x - c.bitB,
                    ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩⟩ :: rest))
                CBurst.fail
                (CBurst.closed
                  (⟨mask, ⟨tl, cnt - 1, x - c.bitB,
                    ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩⟩ :: rest)
                  ((pc * 32 + c.idx) * 16 + (slot - 1)))))
            (CBurst.more (⟨mask, ⟨tl, cnt - 1, x - c.bitB,
              ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩⟩ :: rest))))
        (CBurst.more rest) := rfl

end N101213CoreRootSound
