module

public import N101213Sound.Refute
public import N101213CoreVM.Body

/-!
# `N101213CoreSound.Runner`: the core-body runner preserves the refutation invariant

Milestone M5c-body. The runner of `N101213CoreVM.Body` (ISA 4.10) executes a core body with the
pair-bound record `geo = ⟨q + 2, U2, L⟩` and the size's `n` (used only to decode the edge code
of `FTERM`). This file proves, for every `n` and every `geo` with `geo.n ≤ 16`, that the
refutation invariant `N101213Sound.GoodR geo` of M5c-pre is preserved backwards by

* one word: `goodR_coreStep` (cases of `coreStep`: `NARROW`, `EMPTY`, `SPLIT`, `FFIN` are the
  M1 definitions, with the landed outcome lemmas; `FTERM` is `execFTermQ`, with the new outcome
  lemma `execFTermQ_word`; `CONE`, `LOCAL`, `CTRL` are `VM.fail`);
* the packed layers `coreWord180 … coreWord2880`;
* a code tree: `goodR_runCoreCode`.

`stEmpty_of_runCoreCode`: an accepted core body started at `VM.run st st [] deps` shows
`StEmpty geo st` (no configuration with the pair bounds lies in the first `geo.n` slots).

No environment and no table occurs in this file.
-/

@[expose] public section

namespace N101213CoreSound

open N101213Core N101213VM N101213CoreVM N101213Sound

/-! ### `FTERM` of a core body -/

/-- Outcome of the `FTERM` word of a core body. The edge code is decoded with the size's `n`;
only the test `i < j < geo.n` is used, so the outcome is the one of the M1 `FTERM`. -/
theorem execFTermQ_word (n : ℕ) (geo : Geo) (hn : geo.n ≤ 16) (cur : State)
    (stack : List State) (deps : List Key) (acc : FAcc) (r : ℕ) :
    FTermWord geo cur stack deps acc (execFTermQ n geo cur stack deps acc r) := by
  obtain ⟨nq, U2, L⟩ := geo
  unfold execFTermQ
  dsimp only
  split
  · exact Or.inl rfl
  · rename_i hb
    have h3 := (band_iff.mp (band_iff.mp (band_iff.mp hb).2).2)
    have hij := nlt_iff.mp h3.1
    have hj := nlt_iff.mp h3.2
    split
    · exact Or.inr ⟨_, rfl, farkasUpper_spec hn (Nat.lt_trans hij hj) hj _ acc⟩
    · exact Or.inr ⟨_, rfl, farkasLower_spec hn (Nat.lt_trans hij hj) hj (Nat.ne_of_lt hij) _ acc⟩

section

variable {geo : Geo}

/-! ### One word -/

/-- A word of a core body in a `run` state with a non-zero opcode: `EMPTY`, `FTERM`, `SPLIT`;
every other opcode fails. -/
theorem goodR_coreStepCold (hn : geo.n ≤ 16) {n : ℕ} {cur snap : State} {stack : List State}
    {deps : List Key} {op r : ℕ} (hg : GoodR geo (coreStepCold n geo cur stack deps op r)) :
    GoodR geo (VM.run cur snap stack deps) := by
  unfold coreStepCold at hg
  split at hg
  · exact goodR_empty (execEmpty_word _ _ _ _ _) hg
  · split at hg
    · exact goodR_fterm_cold (execFTermQ_word _ _ hn _ _ _ _ _) hg
    · split at hg
      · exact goodR_split hn (execSplit_word _ _ _ _ _) hg
      · exact goodR_fail_elim hg

/-- A word of a core body while a Farkas sum is open: `FTERM` or `FFIN`. -/
theorem goodR_coreStepFar (hn : geo.n ≤ 16) {n : ℕ} {cur : State} {stack : List State}
    {deps : List Key} {acc : FAcc} {w : ℕ}
    (hg : GoodR geo (coreStepFar n geo cur stack deps acc w)) :
    GoodR geo (VM.far cur stack deps acc) := by
  unfold coreStepFar at hg
  dsimp only at hg
  split at hg
  · exact goodR_fterm_far (execFTermQ_word _ _ hn _ _ _ _ _) hg
  · split at hg
    · exact goodR_ffin (execFFin_word _ _ _ _ _) hg
    · exact goodR_fail_elim hg

theorem coreStep_fail (n : ℕ) (geo : Geo) (w : ℕ) :
    coreStep n geo VM.fail w = @Bool.rec (fun _ => VM) VM.fail VM.fail (Nat.beq w 0) := rfl

theorem coreStep_done (n : ℕ) (geo : Geo) (deps : List Key) (w : ℕ) :
    coreStep n geo (VM.done deps) w =
      @Bool.rec (fun _ => VM) VM.fail (VM.done deps) (Nat.beq w 0) := rfl

theorem coreStep_run (n : ℕ) (geo : Geo) (cur snap : State) (stack : List State)
    (deps : List Key) (w : ℕ) : coreStep n geo (VM.run cur snap stack deps) w =
      @Bool.rec (fun _ => VM)
        (@Bool.rec (fun _ => VM) (coreStepCold n geo cur stack deps (Nat.mod w 8) (Nat.div w 8))
          (execNarrow geo cur snap stack deps (Nat.div w 8)) (Nat.beq (Nat.mod w 8) 0))
        (VM.run cur snap stack deps) (Nat.beq w 0) := rfl

theorem coreStep_far (n : ℕ) (geo : Geo) (cur : State) (stack : List State)
    (deps : List Key) (acc : FAcc) (w : ℕ) : coreStep n geo (VM.far cur stack deps acc) w =
      @Bool.rec (fun _ => VM) (coreStepFar n geo cur stack deps acc w)
        (VM.far cur stack deps acc) (Nat.beq w 0) := rfl

/-- **One word of a core body preserves the refutation invariant (backwards)**, for every
size `n` and every point count `geo.n ≤ 16`. -/
theorem goodR_coreStep (hn : geo.n ≤ 16) (n : ℕ) (vm : VM) (w : ℕ)
    (hg : GoodR geo (coreStep n geo vm w)) : GoodR geo vm := by
  cases vm with
  | fail =>
    rw [coreStep_fail] at hg
    revert hg
    exact brec_ind (P := fun v => GoodR geo v → GoodR geo VM.fail) (fun _ h => h) fun _ h => h
  | done deps => trivial
  | run cur snap stack deps =>
    rw [coreStep_run] at hg
    revert hg
    refine brec_ind (P := fun v => GoodR geo v → GoodR geo (VM.run cur snap stack deps))
      (fun _ => ?_) fun _ h => h
    exact brec_ind (P := fun v => GoodR geo v → GoodR geo (VM.run cur snap stack deps))
      (fun _ h => goodR_coreStepCold hn h)
      fun _ h => goodR_narrow hn (execNarrow_step _ _ _ _ _ _) h
  | far cur stack deps acc =>
    rw [coreStep_far] at hg
    revert hg
    exact brec_ind (P := fun v => GoodR geo v → GoodR geo (VM.far cur stack deps acc))
      (fun _ h => goodR_coreStepFar hn h) fun _ h => h

/-! ### Packed words and code trees -/

theorem goodR_coreWord180 (hn : geo.n ≤ 16) (n : ℕ) (vm : VM) (w : ℕ)
    (hg : GoodR geo (coreWord180 n geo vm w)) : GoodR geo vm := by
  unfold coreWord180 at hg
  revert hg
  exact brec_ind (P := fun v => GoodR geo v → GoodR geo vm)
    (fun _ h => goodR_coreStep hn n _ _ (goodR_coreStep hn n _ _ (goodR_coreStep hn n _ _ h)))
    fun _ h => h

theorem goodR_coreWord360 (hn : geo.n ≤ 16) (n : ℕ) (vm : VM) (w : ℕ)
    (hg : GoodR geo (coreWord360 n geo vm w)) : GoodR geo vm := by
  unfold coreWord360 at hg
  revert hg
  exact brec_ind (P := fun v => GoodR geo v → GoodR geo vm)
    (fun _ h => goodR_coreWord180 hn n _ _ (goodR_coreWord180 hn n _ _ h)) fun _ h => h

theorem goodR_coreWord720 (hn : geo.n ≤ 16) (n : ℕ) (vm : VM) (w : ℕ)
    (hg : GoodR geo (coreWord720 n geo vm w)) : GoodR geo vm := by
  unfold coreWord720 at hg
  revert hg
  exact brec_ind (P := fun v => GoodR geo v → GoodR geo vm)
    (fun _ h => goodR_coreWord360 hn n _ _ (goodR_coreWord360 hn n _ _ h)) fun _ h => h

theorem goodR_coreWord1440 (hn : geo.n ≤ 16) (n : ℕ) (vm : VM) (w : ℕ)
    (hg : GoodR geo (coreWord1440 n geo vm w)) : GoodR geo vm := by
  unfold coreWord1440 at hg
  revert hg
  exact brec_ind (P := fun v => GoodR geo v → GoodR geo vm)
    (fun _ h => goodR_coreWord720 hn n _ _ (goodR_coreWord720 hn n _ _ h)) fun _ h => h

theorem goodR_coreWord2880 (hn : geo.n ≤ 16) (n : ℕ) (vm : VM) (w : ℕ)
    (hg : GoodR geo (coreWord2880 n geo vm w)) : GoodR geo vm := by
  unfold coreWord2880 at hg
  revert hg
  exact brec_ind (P := fun v => GoodR geo v → GoodR geo vm)
    (fun _ h => goodR_coreWord1440 hn n _ _ (goodR_coreWord1440 hn n _ _ h)) fun _ h => h

theorem runCoreCode_lit1 (n : ℕ) (geo : Geo) (w0 : ℕ) (v : VM) :
    runCoreCode n geo (Code.lit1 w0) v = coreWord2880 n geo v w0 := rfl

theorem runCoreCode_lit4 (n : ℕ) (geo : Geo) (w0 w1 w2 w3 : ℕ) (v : VM) :
    runCoreCode n geo (Code.lit4 w0 w1 w2 w3) v =
      vmSeq (coreWord2880 n geo v w0) fun v1 =>
      vmSeq (coreWord2880 n geo v1 w1) fun v2 =>
      vmSeq (coreWord2880 n geo v2 w2) fun v3 => coreWord2880 n geo v3 w3 := rfl

theorem runCoreCode_lit8 (n : ℕ) (geo : Geo) (w0 w1 w2 w3 w4 w5 w6 w7 : ℕ) (v : VM) :
    runCoreCode n geo (Code.lit8 w0 w1 w2 w3 w4 w5 w6 w7) v =
      vmSeq (coreWord2880 n geo v w0) fun v1 =>
      vmSeq (coreWord2880 n geo v1 w1) fun v2 =>
      vmSeq (coreWord2880 n geo v2 w2) fun v3 =>
      vmSeq (coreWord2880 n geo v3 w3) fun v4 =>
      vmSeq (coreWord2880 n geo v4 w4) fun v5 =>
      vmSeq (coreWord2880 n geo v5 w5) fun v6 =>
      vmSeq (coreWord2880 n geo v6 w6) fun v7 => coreWord2880 n geo v7 w7 := rfl

theorem runCoreCode_node2 (n : ℕ) (geo : Geo) (a b : Code) (v : VM) :
    runCoreCode n geo (Code.node2 a b) v =
      vmSeq (runCoreCode n geo a v) (runCoreCode n geo b) := rfl

theorem runCoreCode_node4 (n : ℕ) (geo : Geo) (a b c d : Code) (v : VM) :
    runCoreCode n geo (Code.node4 a b c d) v =
      vmSeq (runCoreCode n geo a v) fun v1 =>
      vmSeq (runCoreCode n geo b v1) fun v2 =>
      vmSeq (runCoreCode n geo c v2) (runCoreCode n geo d) := rfl

/-- **A core body preserves the refutation invariant (backwards).** -/
theorem goodR_runCoreCode (hn : geo.n ≤ 16) (n : ℕ) (code : Code) :
    ∀ vm : VM, GoodR geo (runCoreCode n geo code vm) → GoodR geo vm := by
  induction code with
  | empty => exact fun _ h => h
  | lit1 w0 =>
    intro vm h
    rw [runCoreCode_lit1] at h
    exact goodR_coreWord2880 hn n _ _ h
  | lit4 w0 w1 w2 w3 =>
    intro vm h
    rw [runCoreCode_lit4] at h
    have h1 := goodR_vmSeq h
    have h2 := goodR_vmSeq h1
    have h3 := goodR_vmSeq h2
    exact goodR_coreWord2880 hn n _ _ (goodR_coreWord2880 hn n _ _ (goodR_coreWord2880 hn n _ _
      (goodR_coreWord2880 hn n _ _ h3)))
  | lit8 w0 w1 w2 w3 w4 w5 w6 w7 =>
    intro vm h
    rw [runCoreCode_lit8] at h
    have h1 := goodR_vmSeq h
    have h2 := goodR_vmSeq h1
    have h3 := goodR_vmSeq h2
    have h4 := goodR_vmSeq h3
    have h5 := goodR_vmSeq h4
    have h6 := goodR_vmSeq h5
    have h7 := goodR_vmSeq h6
    exact goodR_coreWord2880 hn n _ _ (goodR_coreWord2880 hn n _ _ (goodR_coreWord2880 hn n _ _
      (goodR_coreWord2880 hn n _ _ (goodR_coreWord2880 hn n _ _ (goodR_coreWord2880 hn n _ _
        (goodR_coreWord2880 hn n _ _ (goodR_coreWord2880 hn n _ _ h7)))))))
  | node2 a b iha ihb =>
    intro vm h
    rw [runCoreCode_node2] at h
    exact iha _ (ihb _ (goodR_vmSeq h))
  | node4 a b c d iha ihb ihc ihd =>
    intro vm h
    rw [runCoreCode_node4] at h
    have h1 := goodR_vmSeq h
    have h2 := goodR_vmSeq h1
    have h3 := goodR_vmSeq h2
    exact iha _ (ihb _ (ihc _ (ihd _ h3)))

/-- **Refutation by a core body.** If the body `code` is accepted from the start state
`VM.run st st [] deps`, no configuration with the pair bounds of `geo` lies in the first
`geo.n` slots of `st`. -/
theorem stEmpty_of_runCoreCode (hn : geo.n ≤ 16) (n : ℕ) {code : Code} {st : State}
    {deps : List Key}
    (h : vmAccepted (runCoreCode n geo code (VM.run st st [] deps)) = true) : StEmpty geo st :=
  stEmpty_of_goodR (goodR_runCoreCode hn n code _ (goodR_of_accepted h))

end

end N101213CoreSound
