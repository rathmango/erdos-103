module

public import N101213Sound.Chunk

/-!
# `N101213Sound.Refute`: the refutation invariant of the tree VM on any number of points

Milestone M5c-pre. Not imported by the root module `N101213Sound`; import this file directly.

A **refutation body** (a core body, ISA 4.10) uses only `NARROW`, `EMPTY`, `SPLIT`, `FTERM`,
`FFIN`. These words use nothing but the pair bounds `L ≤ ‖Y_i - Y_j‖² ≤ U2` between the first
`n` points of the box, for the `n` of the `Geo` record they are run with; so an accepted
refutation body proves that the start box contains **no** configuration with those pair
bounds. This file states that invariant for an arbitrary `geo : Geo` (any point count
`geo.n ≤ 16`), in the VM's own shifted coordinates, with no environment and no table.

## The invariant (`GoodR geo`), read backwards from acceptance

* `VM.fail` : `False`;
* `VM.done deps` : `True`;
* `VM.run cur snap stack deps` : `PairEmpty geo cur snap` (no configuration `Y` with the pair
  bounds `VAdm geo.n geo.U2 geo.L Y` lies in the first `geo.n` slots of both `cur` and `snap`)
  and `StackEmpty geo stack` (every pending box `b` is `StEmpty geo b`);
* `VM.far cur stack deps acc` : if the accumulator is sound (`AccSound`: coefficients of the
  slots `≥ geo.n` are zero, and every configuration of `cur` with the pair bounds satisfies
  the accumulated inequality), then `StEmpty geo cur` and `StackEmpty geo stack`.

The dependency list plays no role.

## What is proved

* One lemma per word *outcome predicate* of `N101213Sound` (`NarrowWord`, `EmptyWord`,
  `SplitWord`, `FTermWord`, `FFinWord`): if the outcome is `GoodR`, so is the state before the
  word (`goodR_narrow`, `goodR_empty`, `goodR_split`, `goodR_fterm_cold`, `goodR_fterm_far`,
  `goodR_ffin`). These lemmas do not mention any step function; a runner whose words have
  these outcomes inherits the invariant (`goodR_run_of_outcome`, `goodR_far_of_outcome`).
* For the existing step function: `goodR_vmStep` — a word of `vmStep env geo` whose opcode is
  not `DELEGATE` (2), `CONE` (6) or `LOCAL` (7) preserves the invariant, for every `env` and
  every `geo` with `geo.n ≤ 16`; `goodR_foldl_vmStep` for a list of such words.
* `goodR_of_accepted`, `stEmpty_of_goodR`: an accepted run from `VM.run st st [] deps` whose
  steps preserve the invariant shows `StEmpty geo st`.
-/

@[expose] public section

namespace N101213Sound

open N101213Core N101213VM

/-! ### The invariant -/

/-- No configuration with the pair bounds lies in the first `geo.n` slots of `st`. -/
def StEmpty (geo : Geo) (st : State) : Prop :=
  ∀ Y : ℕ → ℝ × ℝ, VAdm geo.n geo.U2 geo.L Y → InSt geo.n st Y → False

/-- No configuration with the pair bounds lies in both `cur` and `sn`. -/
def PairEmpty (geo : Geo) (cur sn : State) : Prop :=
  ∀ Y : ℕ → ℝ × ℝ, VAdm geo.n geo.U2 geo.L Y → InSt geo.n cur Y → InSt geo.n sn Y → False

/-- Every box on the stack is empty. -/
def StackEmpty (geo : Geo) (stack : List State) : Prop := ∀ b ∈ stack, StEmpty geo b

/-- The Farkas accumulator is a consequence of the pair bounds on the box of `cur`. -/
def AccSound (geo : Geo) (cur : State) (acc : FAcc) : Prop :=
  CoefZero geo.n acc.coef ∧
    ∀ Y : ℕ → ℝ × ℝ, VAdm geo.n geo.U2 geo.L Y → InSt geo.n cur Y → AccLe acc Y

/-- **The refutation invariant** (see the file header). -/
def GoodR (geo : Geo) : VM → Prop
  | VM.fail => False
  | VM.done _ => True
  | VM.run cur sn stack _ => PairEmpty geo cur sn ∧ StackEmpty geo stack
  | VM.far cur stack _ acc => AccSound geo cur acc → StEmpty geo cur ∧ StackEmpty geo stack

section

variable {geo : Geo}

theorem goodR_fail_elim {P : Prop} (h : GoodR geo VM.fail) : P := False.elim h

theorem pairEmpty_self {st : State} : PairEmpty geo st st ↔ StEmpty geo st :=
  ⟨fun h Y hY hin => h Y hY hin hin, fun h Y hY hin _ => h Y hY hin⟩

/-- `close()`: the pending boxes of the stack are empty. -/
theorem goodR_close {stack : List State} {deps : List Key}
    (h : GoodR geo (closeLeaf stack deps)) : StackEmpty geo stack := by
  cases stack with
  | nil =>
    intro b hb
    cases hb
  | cons b rest =>
    have h' : GoodR geo (VM.run b b rest deps) := h
    obtain ⟨hp, hst⟩ := h'
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact pairEmpty_self.mp hp
    · exact hst c hc

/-! ### One lemma per outcome predicate -/

/-- A narrowing step of point `i` against a box `sn` containing every configuration of
`cur ∩ snap`. -/
theorem goodR_narrowStep (hn : geo.n ≤ 16) {cur snap sn : State} {stack : List State}
    {deps : List Key} {i : ℕ} {v : VM} (hi : i < geo.n)
    (hsn : ∀ Y : ℕ → ℝ × ℝ, InSt geo.n cur Y → InSt geo.n snap Y → InSt geo.n sn Y)
    (hw : NarrowStep geo.n geo.U2 geo.L cur sn stack deps i v) (hg : GoodR geo v) :
    GoodR geo (VM.run cur snap stack deps) := by
  rcases hw with rfl | ⟨b', hb', rfl | ⟨hemp, rfl⟩⟩
  · exact goodR_fail_elim hg
  · obtain ⟨hp, hst⟩ := hg
    refine ⟨fun Y hY hin hins => ?_, hst⟩
    have hsnY := hsn Y hin hins
    exact hp Y hY (inSt_setFast hn hi hin (hb' Y hY hin hsnY)) hsnY
  · refine ⟨fun Y hY hin hins => ?_, goodR_close hg⟩
    obtain ⟨h1, h2, h3, h4⟩ := hb' Y hY hin (hsn Y hin hins)
    rcases hemp with he | he
    · have : (b'.x1 : ℝ) < (b'.x0 : ℝ) := by exact_mod_cast he
      linarith
    · have : (b'.y1 : ℝ) < (b'.y0 : ℝ) := by exact_mod_cast he
      linarith

/-- `NARROW`. -/
theorem goodR_narrow (hn : geo.n ≤ 16) {cur snap : State} {stack : List State}
    {deps : List Key} {v : VM} (hw : NarrowWord geo cur snap stack deps v)
    (hg : GoodR geo v) : GoodR geo (VM.run cur snap stack deps) := by
  rcases hw with rfl | ⟨i, hi, h | h⟩
  · exact goodR_fail_elim hg
  · exact goodR_narrowStep hn hi (fun _ _ hins => hins) h hg
  · exact goodR_narrowStep hn hi (fun _ hin _ => hin) h hg

/-- `EMPTY`. -/
theorem goodR_empty {cur snap : State} {stack : List State} {deps : List Key} {v : VM}
    (hw : EmptyWord geo cur stack deps v) (hg : GoodR geo v) :
    GoodR geo (VM.run cur snap stack deps) := by
  rcases hw with rfl | ⟨rfl, sub, i, j, hi, hj, hij, he⟩
  · exact goodR_fail_elim hg
  · exact ⟨fun Y hY hin _ => emptyOk_false hY hi hj hij (hin i hi) (hin j hj) he,
      goodR_close hg⟩

/-- `SPLIT`. -/
theorem goodR_split (hn : geo.n ≤ 16) {cur snap : State} {stack : List State}
    {deps : List Key} {v : VM} (hw : SplitWord geo cur stack deps v) (hg : GoodR geo v) :
    GoodR geo (VM.run cur snap stack deps) := by
  rcases hw with rfl | ⟨idx, bL, bR, hidx, hsp, rfl⟩
  · exact goodR_fail_elim hg
  · obtain ⟨hp, hst⟩ := hg
    refine ⟨fun Y hY hin _ => ?_, fun b hb => hst b (List.mem_cons_of_mem _ hb)⟩
    rcases hsp _ (hin idx hidx) with hL | hR
    · have hin' := inSt_setFast hn hidx hin hL
      exact hp Y hY hin' hin'
    · exact hst _ List.mem_cons_self Y hY (inSt_setFast hn hidx hin hR)

/-- `FTERM` opening a Farkas sum. -/
theorem goodR_fterm_cold {cur snap : State} {stack : List State} {deps : List Key} {v : VM}
    (hw : FTermWord geo cur stack deps FAcc.zero v) (hg : GoodR geo v) :
    GoodR geo (VM.run cur snap stack deps) := by
  rcases hw with rfl | ⟨acc', rfl, hz, hle⟩
  · exact goodR_fail_elim hg
  · obtain ⟨hc, hst⟩ := hg ⟨hz (coefZero_zero _), fun Y hY hin => hle Y hY hin (accLe_zero Y)⟩
    exact ⟨fun Y hY hin _ => hc Y hY hin, hst⟩

/-- `FTERM` continuing a Farkas sum. -/
theorem goodR_fterm_far {cur : State} {stack : List State} {deps : List Key} {acc : FAcc}
    {v : VM} (hw : FTermWord geo cur stack deps acc v) (hg : GoodR geo v) :
    GoodR geo (VM.far cur stack deps acc) := by
  intro hv
  rcases hw with rfl | ⟨acc', rfl, hz, hle⟩
  · exact goodR_fail_elim hg
  · exact hg ⟨hz hv.1, fun Y hY hin => hle Y hY hin (hv.2 Y hY hin)⟩

/-- `FFIN`. -/
theorem goodR_ffin {cur : State} {stack : List State} {deps : List Key} {acc : FAcc} {v : VM}
    (hw : FFinWord cur stack deps acc v) (hg : GoodR geo v) :
    GoodR geo (VM.far cur stack deps acc) := by
  intro hv
  rcases hw with rfl | ⟨rfl, hok⟩
  · exact goodR_fail_elim hg
  · exact ⟨fun Y hY hin => farkasOk_false hok hv.1 hin (hv.2 Y hY hin), goodR_close hg⟩

/-- The possible outcomes of a refutation word in a `run` state. -/
def RunOutcome (geo : Geo) (cur snap : State) (stack : List State) (deps : List Key)
    (v : VM) : Prop :=
  NarrowWord geo cur snap stack deps v ∨ EmptyWord geo cur stack deps v ∨
    SplitWord geo cur stack deps v ∨ FTermWord geo cur stack deps FAcc.zero v

/-- The possible outcomes of a refutation word while a Farkas sum is open. -/
def FarOutcome (geo : Geo) (cur : State) (stack : List State) (deps : List Key) (acc : FAcc)
    (v : VM) : Prop :=
  FTermWord geo cur stack deps acc v ∨ FFinWord cur stack deps acc v

theorem goodR_run_of_outcome (hn : geo.n ≤ 16) {cur snap : State} {stack : List State}
    {deps : List Key} {v : VM} (hw : RunOutcome geo cur snap stack deps v)
    (hg : GoodR geo v) : GoodR geo (VM.run cur snap stack deps) := by
  rcases hw with h | h | h | h
  · exact goodR_narrow hn h hg
  · exact goodR_empty h hg
  · exact goodR_split hn h hg
  · exact goodR_fterm_cold h hg

theorem goodR_far_of_outcome {cur : State} {stack : List State} {deps : List Key}
    {acc : FAcc} {v : VM} (hw : FarOutcome geo cur stack deps acc v) (hg : GoodR geo v) :
    GoodR geo (VM.far cur stack deps acc) := by
  rcases hw with h | h
  · exact goodR_fterm_far h hg
  · exact goodR_ffin h hg

/-! ### The existing step function, restricted to refutation opcodes -/

/-- The opcode is none of `DELEGATE` (2), `CONE` (6), `LOCAL` (7). -/
def RefOp (op : ℕ) : Prop := op ≠ 2 ∧ op ≠ 6 ∧ op ≠ 7

theorem goodR_stepCold (hn : geo.n ≤ 16) {env : Env} {cur snap : State} {stack : List State}
    {deps : List Key} {op r : ℕ} (hop : RefOp op)
    (hg : GoodR geo (stepCold env geo cur stack deps op r)) :
    GoodR geo (VM.run cur snap stack deps) := by
  unfold stepCold at hg
  split at hg
  · exact goodR_empty (execEmpty_word _ _ _ _ _) hg
  · split at hg
    · exact goodR_fterm_cold (execFTerm_word _ hn _ _ _ _ _) hg
    · split at hg
      · exact goodR_split hn (execSplit_word _ _ _ _ _) hg
      · split at hg
        · rename_i h6
          exact absurd (beq_iff.mp h6) hop.2.1
        · split at hg
          · rename_i h2
            exact absurd (beq_iff.mp h2) hop.1
          · split at hg
            · rename_i h7
              exact absurd (beq_iff.mp h7) hop.2.2
            · exact goodR_fail_elim hg

theorem goodR_stepFar (hn : geo.n ≤ 16) {cur : State} {stack : List State} {deps : List Key}
    {acc : FAcc} {w : ℕ} (hg : GoodR geo (stepFar geo cur stack deps acc w)) :
    GoodR geo (VM.far cur stack deps acc) := by
  unfold stepFar at hg
  dsimp only at hg
  split at hg
  · exact goodR_fterm_far (execFTerm_word _ hn _ _ _ _ _) hg
  · split at hg
    · exact goodR_ffin (execFFin_word _ _ _ _ _) hg
    · exact goodR_fail_elim hg

/-- **One refutation word of the existing step function preserves the invariant
(backwards)**, for every environment and every point count `geo.n ≤ 16`. -/
theorem goodR_vmStep (hn : geo.n ≤ 16) (env : Env) (vm : VM) (w : ℕ)
    (hop : RefOp (Nat.mod w 8)) (hg : GoodR geo (vmStep env geo vm w)) : GoodR geo vm := by
  cases vm with
  | fail =>
    rw [vmStep_fail] at hg
    revert hg
    exact brec_ind (P := fun v => GoodR geo v → GoodR geo VM.fail) (fun _ h => h) fun _ h => h
  | done deps => trivial
  | run cur snap stack deps =>
    rw [vmStep_run] at hg
    revert hg
    refine brec_ind (P := fun v => GoodR geo v → GoodR geo (VM.run cur snap stack deps))
      (fun _ => ?_) fun _ h => h
    exact brec_ind (P := fun v => GoodR geo v → GoodR geo (VM.run cur snap stack deps))
      (fun _ h => goodR_stepCold hn hop h)
      fun _ h => goodR_narrow hn (execNarrow_step _ _ _ _ _ _) h
  | far cur stack deps acc =>
    rw [vmStep_far] at hg
    revert hg
    exact brec_ind (P := fun v => GoodR geo v → GoodR geo (VM.far cur stack deps acc))
      (fun _ h => goodR_stepFar hn h) fun _ h => h

/-- A list of refutation words of the existing step function. -/
theorem goodR_foldl_vmStep (hn : geo.n ≤ 16) (env : Env) : ∀ (ws : List ℕ) (vm : VM),
    (∀ w ∈ ws, RefOp (Nat.mod w 8)) → GoodR geo (ws.foldl (vmStep env geo) vm) → GoodR geo vm
  | [], _, _, h => h
  | w :: ws, vm, hops, h =>
    goodR_vmStep hn env vm w (hops w List.mem_cons_self)
      (goodR_foldl_vmStep hn env ws _ (fun w' hw' => hops w' (List.mem_cons_of_mem _ hw')) h)

/-! ### Acceptance -/

theorem goodR_vmSeq {v : VM} {f : VM → VM} (h : GoodR geo (vmSeq v f)) : GoodR geo (f v) := by
  cases v with
  | fail => exact goodR_fail_elim h
  | done _ => exact h
  | run _ _ _ _ => exact h
  | far _ _ _ _ => exact h

theorem goodR_of_accepted {v : VM} (h : vmAccepted v = true) : GoodR geo v := by
  cases v with
  | fail =>
    have h' : false = true := h
    cases h'
  | done _ => trivial
  | run _ _ _ _ =>
    have h' : false = true := h
    cases h'
  | far _ _ _ _ =>
    have h' : false = true := h
    cases h'

/-- The start state of a run: `cur = snap = st`. -/
theorem stEmpty_of_goodR {st : State} {stack : List State} {deps : List Key}
    (h : GoodR geo (VM.run st st stack deps)) : StEmpty geo st :=
  pairEmpty_self.mp h.1

/-- **Refutation by a word list of the existing step function.** If the words of `ws` avoid
`DELEGATE`, `CONE`, `LOCAL` and the run from `st` is accepted, no configuration with the pair
bounds lies in the first `geo.n` slots of `st`. -/
theorem stEmpty_of_accepted (hn : geo.n ≤ 16) (env : Env) {st : State} {deps : List Key}
    {ws : List ℕ} (hops : ∀ w ∈ ws, RefOp (Nat.mod w 8))
    (h : vmAccepted (ws.foldl (vmStep env geo) (VM.run st st [] deps)) = true) :
    StEmpty geo st :=
  stEmpty_of_goodR (goodR_foldl_vmStep hn env ws _ hops (goodR_of_accepted h))

end

end N101213Sound
