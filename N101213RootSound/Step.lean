module

public import N101213VM.Root
public import Mathlib.Data.Nat.Notation

/-!
# `N101213RootSound.Step`: bursts and fuel of the root-layer search

`advanceBurst` and `advance` of `N101213VM.Root` iterate one search step. This file names that
step (`step1`), states the iteration as equations (`advanceBurst_succ`, `advance_succ`) and
proves the only facts about bursts and fuel that soundness needs:

* `advanceBurst_sound`: the result of a burst is reached by finitely many silent steps
  (`Reaches`) followed, for a leaf or for exhaustion, by one reporting step;
* `advance_leaf`, `advance_exhausted`: the same for `advance` with any fuel. Running out of
  fuel returns `Adv.fail`, so a reported leaf or a reported exhaustion is never an artefact of
  the fuel bound or of the burst length.
-/

@[expose] public section

namespace N101213RootSound

open N101213VM

/-- Boolean selection as a bare recursor (the form used by the VM): `bsel c a b` is `a` if
`c = true` and `b` otherwise. -/
noncomputable def bsel {α : Type} (c : Bool) (a b : α) : α := @Bool.rec (fun _ => α) b a c

theorem bsel_true {α : Type} (a b : α) : bsel true a b = a := rfl

theorem bsel_false {α : Type} (a b : α) : bsel false a b = b := rfl

/-- One step of the search of ISA 6.1 in continuation form: `ih` receives the stack of a
silent step. `advanceBurst_succ` identifies it with the body of `advanceBurst`. -/
noncomputable def stepK (bm : ℕ) (ih : List Frame → Burst) : List Frame → Burst
  | [] => Burst.exhausted
  | ⟨tmp, cnt, x, ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩ :: rest =>
    bsel (Nat.ble need cnt)
      (match tmp with
        | [] => Burst.fail
        | c :: tl =>
          bsel (Nat.beq need 1)
            (bsel (bsel (Nat.ble (code + c.w) (i1 + c.g1)) true
                (bsel (Nat.ble (code + c.w) (i2 + c.g2)) true
                  (Nat.ble (code + c.w) (i3 + c.g3))))
              (ih (⟨tl, cnt - 1, x - c.bitB, ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩ :: rest))
              (Burst.leaf (⟨tl, cnt - 1, x - c.bitB, ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩ :: rest)
                (setFast st slot c.box) (pc * 32 + c.idx)))
            (bsel (Nat.ble (need - 1) ((x - c.bitB) * c.rowRev / bm % 32))
              (bsel (bsel (Nat.ble (code + c.w) (i1 + c.g1)) true
                  (bsel (Nat.ble (code + c.w) (i2 + c.g2)) true
                    (Nat.ble (code + c.w) (i3 + c.g3))))
                (ih (⟨tl, cnt - 1, x - c.bitB, ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩ :: rest))
                (ih (⟨(filterRow c.row tl).l, (x - c.bitB) * c.rowRev / bm % 32,
                    (filterRow c.row tl).x,
                    ⟨need - 1, code + c.rbit, i1 + c.g1, i2 + c.g2, i3 + c.g3,
                      pc * 32 + c.idx, slot + 1, setFast st slot c.box⟩⟩ ::
                  ⟨tl, cnt - 1, x - c.bitB, ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩ :: rest)))
              (ih (⟨tl, cnt - 1, x - c.bitB, ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩ :: rest))))
      (ih rest)

/-- The body of `advanceBurst` is `stepK`. -/
theorem advanceBurst_succ (bm n : ℕ) (S : List Frame) :
    advanceBurst bm (n + 1) S = stepK bm (advanceBurst bm n) S := by
  cases S with
  | nil => rfl
  | cons f rest =>
    obtain ⟨tmp, cnt, x, ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩ := f
    cases tmp with
    | nil => rfl
    | cons c tl =>
      obtain ⟨box, idx, bitB, row, rowRev, w, rbit, g1, g2, g3⟩ := c
      rfl

theorem advanceBurst_zero (bm : ℕ) (S : List Frame) : advanceBurst bm 0 S = Burst.more S := rfl

/-- One search step: `Burst.more S'` is a silent step to the stack `S'`. -/
noncomputable def step1 (bm : ℕ) (S : List Frame) : Burst := stepK bm Burst.more S

/-- Continue with `f` after a silent step; a leaf, exhaustion or failure is final. -/
def burstBind (b : Burst) (f : List Frame → Burst) : Burst :=
  match b with
  | Burst.more S => f S
  | Burst.fail => Burst.fail
  | Burst.exhausted => Burst.exhausted
  | Burst.leaf S st pc => Burst.leaf S st pc

theorem stepK_eq_bind (bm : ℕ) (ih : List Frame → Burst) (S : List Frame) :
    stepK bm ih S = burstBind (step1 bm S) ih := by
  cases S with
  | nil => rfl
  | cons f rest =>
    obtain ⟨tmp, cnt, x, ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩ := f
    cases tmp with
    | nil =>
      simp only [step1, stepK]
      cases Nat.ble need cnt <;> rfl
    | cons c tl =>
      simp only [step1, stepK]
      cases Nat.ble need cnt <;> cases Nat.beq need 1 <;>
        cases Nat.ble (code + c.w) (i1 + c.g1) <;> cases Nat.ble (code + c.w) (i2 + c.g2) <;>
        cases Nat.ble (code + c.w) (i3 + c.g3) <;>
        cases Nat.ble (need - 1) ((x - c.bitB) * c.rowRev / bm % 32) <;> rfl

/-- A burst of `n + 1` steps is one step followed by a burst of `n` steps. -/
theorem advanceBurst_step (bm n : ℕ) (S : List Frame) :
    advanceBurst bm (n + 1) S = burstBind (step1 bm S) (advanceBurst bm n) := by
  rw [advanceBurst_succ, stepK_eq_bind]

/-- `advance` with fuel `f + 1` runs one burst and continues with fuel `f` if it was silent. -/
theorem advance_succ (bm f : ℕ) (S : List Frame) :
    advance bm (f + 1) S =
      match advanceBurst bm WALK_BURST S with
      | Burst.fail => Adv.fail
      | Burst.exhausted => Adv.exhausted
      | Burst.leaf S' st pc => Adv.leaf S' st pc
      | Burst.more S' => advance bm f S' := by
  show Burst.rec (motive := fun _ => Adv) _ _ _ _ (advanceBurst bm WALK_BURST S) = _
  cases advanceBurst bm WALK_BURST S <;> rfl

theorem advance_zero (bm : ℕ) (S : List Frame) : advance bm 0 S = Adv.fail := rfl

/-- `Reaches bm S S'`: finitely many silent steps lead from the stack `S` to the stack `S'`. -/
inductive Reaches (bm : ℕ) : List Frame → List Frame → Prop
  | refl (S : List Frame) : Reaches bm S S
  | step {S S1 S' : List Frame} : step1 bm S = Burst.more S1 → Reaches bm S1 S' → Reaches bm S S'

theorem Reaches.trans {bm : ℕ} {S S1 S2 : List Frame} (h1 : Reaches bm S S1)
    (h2 : Reaches bm S1 S2) : Reaches bm S S2 := by
  induction h1 with
  | refl => exact h2
  | step hs _ ih => exact Reaches.step hs (ih h2)

/-- **Bursts.** Whatever a burst of `n` steps returns is reached by silent steps: `more S'`
means `Reaches S S'`; a leaf or an exhaustion is reported by one step after silent steps. A
burst that runs out returns `more`, never a leaf. -/
theorem advanceBurst_sound (bm : ℕ) : ∀ (n : ℕ) (S : List Frame),
    match advanceBurst bm n S with
    | Burst.more S' => Reaches bm S S'
    | Burst.leaf S' st pc => ∃ S1, Reaches bm S S1 ∧ step1 bm S1 = Burst.leaf S' st pc
    | Burst.exhausted => ∃ S1, Reaches bm S S1 ∧ step1 bm S1 = Burst.exhausted
    | Burst.fail => True
  | 0, S => Reaches.refl S
  | n + 1, S => by
    rw [advanceBurst_step]
    cases hs : step1 bm S with
    | fail => trivial
    | exhausted => exact ⟨S, Reaches.refl S, hs⟩
    | leaf S' st pc => exact ⟨S, Reaches.refl S, hs⟩
    | more S1 =>
      have ih := advanceBurst_sound bm n S1
      simp only [burstBind]
      cases hb : advanceBurst bm n S1 with
      | fail => trivial
      | exhausted =>
        rw [hb] at ih
        obtain ⟨S2, h2, h3⟩ := ih
        exact ⟨S2, Reaches.step hs h2, h3⟩
      | leaf S' st pc =>
        rw [hb] at ih
        obtain ⟨S2, h2, h3⟩ := ih
        exact ⟨S2, Reaches.step hs h2, h3⟩
      | more S2 =>
        rw [hb] at ih
        exact Reaches.step hs ih

/-- **Fuel, leaf.** If `advance` reports a leaf (with any fuel), the leaf is reported by one
step of the search after finitely many silent steps; fuel exhaustion returns `Adv.fail`. -/
theorem advance_leaf (bm : ℕ) : ∀ (fuel : ℕ) (S S' : List Frame) (st : State) (pc : ℕ),
    advance bm fuel S = Adv.leaf S' st pc →
      ∃ S1, Reaches bm S S1 ∧ step1 bm S1 = Burst.leaf S' st pc
  | 0, S, S', st, pc, h => by
    rw [advance_zero] at h
    exact Adv.noConfusion h
  | fuel + 1, S, S', st, pc, h => by
    rw [advance_succ] at h
    have hb := advanceBurst_sound bm WALK_BURST S
    cases hc : advanceBurst bm WALK_BURST S with
    | fail => rw [hc] at h; exact Adv.noConfusion h
    | exhausted => rw [hc] at h; exact Adv.noConfusion h
    | leaf S2 st2 pc2 =>
      rw [hc] at h hb
      injection h with h1 h2 h3
      subst h1 h2 h3
      exact hb
    | more S2 =>
      rw [hc] at h hb
      obtain ⟨S3, h3, h4⟩ := advance_leaf bm fuel S2 S' st pc h
      exact ⟨S3, hb.trans h3, h4⟩

/-- **Fuel, exhaustion.** If `advance` reports exhaustion, the empty stack is reached by
finitely many silent steps. -/
theorem advance_exhausted (bm : ℕ) : ∀ (fuel : ℕ) (S : List Frame),
    advance bm fuel S = Adv.exhausted → ∃ S1, Reaches bm S S1 ∧ step1 bm S1 = Burst.exhausted
  | 0, S, h => by
    rw [advance_zero] at h
    exact Adv.noConfusion h
  | fuel + 1, S, h => by
    rw [advance_succ] at h
    have hb := advanceBurst_sound bm WALK_BURST S
    cases hc : advanceBurst bm WALK_BURST S with
    | fail => rw [hc] at h; exact Adv.noConfusion h
    | exhausted =>
      rw [hc] at hb
      exact hb
    | leaf S2 st2 pc2 => rw [hc] at h; exact Adv.noConfusion h
    | more S2 =>
      rw [hc] at h hb
      obtain ⟨S3, h3, h4⟩ := advance_exhausted bm fuel S2 h
      exact ⟨S3, hb.trans h3, h4⟩

/-- Only the empty stack is exhausted. -/
theorem step1_exhausted {bm : ℕ} {S : List Frame} (h : step1 bm S = Burst.exhausted) :
    S = [] := by
  cases S with
  | nil => rfl
  | cons f rest =>
    exfalso
    obtain ⟨tmp, cnt, x, ⟨need, code, i1, i2, i3, pc, slot, st⟩⟩ := f
    cases tmp with
    | nil =>
      simp only [step1, stepK] at h
      cases hb : Nat.ble need cnt <;> rw [hb] at h <;> exact Burst.noConfusion h
    | cons c tl =>
      simp only [step1, stepK] at h
      revert h
      cases Nat.ble need cnt <;> cases Nat.beq need 1 <;>
        cases Nat.ble (code + c.w) (i1 + c.g1) <;> cases Nat.ble (code + c.w) (i2 + c.g2) <;>
        cases Nat.ble (code + c.w) (i3 + c.g3) <;>
        cases Nat.ble (need - 1) ((x - c.bitB) * c.rowRev / bm % 32) <;>
        exact fun h => Burst.noConfusion h

end N101213RootSound
