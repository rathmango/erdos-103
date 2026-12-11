module

public import N101213VM.Root
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.GetD
public import Mathlib.Tactic.IntervalCases

/-!
# `N101213RootSound.LeafState`: the VM box of a root-layer leaf

`leafState env P` is the 16-slot VM state that the root layer of `N101213VM.Root` hands to the
chunk of the leaf with prefix `P` (a set of pool indices): the two anchors in slots `0`, `1`,
then the VM boxes of the pool cells of `P` in increasing order of the pool index.

This file is the interface between the two halves of Milestone M3c: the root-layer soundness
(`N101213RootSound.Main`) proves that the search runs each accepted chunk on `leafState env P`;
the chunk soundness identifies `leafState env P` with a root box of `N101213Core.rootBox`.
-/

@[expose] public section

namespace N101213VM

instance : Inhabited Box2 := ⟨Box2.zero⟩

/-- The default cell (all fields `0`); only read for pool indices out of range. -/
instance : Inhabited Cell :=
  ⟨⟨Box2.zero, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

end N101213VM

namespace N101213RootSound

open N101213VM

/-- Slot `i` of the leaf box of the prefix `P`: slot `0` is `env.anchor0`, slot `1` is
`env.anchor1`, slot `2 + t` is the VM box `(env.pool.getD v default).box` of the `t`-th
smallest element `v` of `P`, and every other slot is `Box2.zero`. -/
def leafSlot (env : Env) (P : Finset ℕ) (i : ℕ) : Box2 :=
  if i = 0 then env.anchor0
  else if i = 1 then env.anchor1
  else
    match (P.sort (· ≤ ·))[i - 2]? with
    | some v => (env.pool.getD v default).box
    | none => Box2.zero

/-- **The VM box of the root-layer leaf with prefix `P`** (a set of pool indices): the anchors
`env.anchor0`, `env.anchor1` in slots `0`, `1`; the VM boxes `(env.pool.getD v default).box` of
the elements `v` of `P`, in increasing order, in slots `2, 3, …`; all other slots `Box2.zero`.
Slot `i` is `leafSlot env P i` (`getFast_leafState`). Only `|P| ≤ 14` is meaningful (16 slots). -/
def leafState (env : Env) (P : Finset ℕ) : State :=
  ⟨⟨leafSlot env P 0, leafSlot env P 1, leafSlot env P 2, leafSlot env P 3⟩,
   ⟨leafSlot env P 4, leafSlot env P 5, leafSlot env P 6, leafSlot env P 7⟩,
   ⟨leafSlot env P 8, leafSlot env P 9, leafSlot env P 10, leafSlot env P 11⟩,
   ⟨leafSlot env P 12, leafSlot env P 13, leafSlot env P 14, leafSlot env P 15⟩⟩

/-- Reading slot `i < 16` of the leaf box. -/
theorem getFast_leafState (env : Env) (P : Finset ℕ) {i : ℕ} (hi : i < 16) :
    getFast (leafState env P) i = leafSlot env P i := by
  interval_cases i <;> rfl

theorem leafSlot_zero (env : Env) (P : Finset ℕ) : leafSlot env P 0 = env.anchor0 := rfl

theorem leafSlot_one (env : Env) (P : Finset ℕ) : leafSlot env P 1 = env.anchor1 := rfl

/-- Slot `2 + t` holds the VM box of the `t`-th smallest element of `P`. -/
theorem leafSlot_free (env : Env) (P : Finset ℕ) {t : ℕ} (ht : t < P.card) :
    leafSlot env P (t + 2) =
      (env.pool.getD ((P.sort (· ≤ ·)).getD t 0) default).box := by
  have hlen : t < (P.sort (· ≤ ·)).length := by rwa [Finset.length_sort]
  have h0 : t + 2 ≠ 0 := by omega
  have h1 : t + 2 ≠ 1 := by omega
  simp only [leafSlot, h0, h1, ite_false, Nat.add_sub_cancel, List.getElem?_eq_getElem hlen,
    List.getD_eq_getElem _ _ hlen]

/-- Slots beyond the prefix are `Box2.zero`. -/
theorem leafSlot_none (env : Env) (P : Finset ℕ) {i : ℕ} (hi : P.card + 2 ≤ i) :
    leafSlot env P i = Box2.zero := by
  have hlen : (P.sort (· ≤ ·)).length ≤ i - 2 := by rw [Finset.length_sort]; omega
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  simp only [leafSlot, h0, h1, ite_false, List.getElem?_eq_none hlen]

end N101213RootSound
