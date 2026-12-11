module

public import N101213Sound.Narrow
public import N101213Sound.Leaves
public import N101213Sound.Farkas
public import N101213Sound.Cone
public import N101213Sound.Local

/-!
# `N101213Sound.Chunk`: soundness of the replay VM's chunks

Throughout, `env : Env` is the VM environment, `U z S` are the parameters of
`N101213Core.BoxClosed`, and `T : ChunkTablesOK env U z S` collects the table facts.

## The invariant

The VM state is read *backwards* (from acceptance to the start).  `Good vm` says: "if every
key still on the dependency list is closed, then everything the machine still has to justify
is closed".  Precisely (`Good`):

* `VM.fail` : `False` (a failed run proves nothing and is never accepted);
* `VM.done deps` : `True` (nothing is pending);
* `VM.run cur snap stack deps` : if every key of `deps` has a closed root box (`KeysClosed`),
  then
  - **current box with snapshot** (`PairClosed cur snap`): every admissible configuration
    (`U² / z ≤ s`, `Admissible U s X`) that lies in the box of `cur` *and* in the box of
    `snap` is `ConeImprovable` or `FrameIdentified`; the snapshot is always a box containing
    the same configurations as were in `cur` when it was taken, so `cur = snap` gives
    `BoxClosed` of `cur`;
  - **stack** (`StackClosed stack`): every pending box on the stack is `BoxClosed`;
* `VM.far cur stack deps acc` (a Farkas sum is open): if `KeysClosed deps` and the
  accumulator is valid (`AccValid`: coefficients of the slots `≥ n` are zero, and every
  admissible configuration in the box of `cur` satisfies the accumulated linear inequality
  `Σ coef·Y + rn ≤ rp`), then the box of `cur` is `BoxClosed` and `StackClosed stack`.

One word never destroys this reading: `Good (vmStep env env.geo vm w) → Good vm`
(`good_vmStep`).  Since an accepted run ends in `VM.done []`, which is `Good`, the start
state `VM.run st st [] deps` is `Good`, which is the main theorem.

## Per-op map

| op | word lemma | invariant lemma | core rule |
|----|------------|-----------------|-----------|
| `NARROW` | `execNarrow_step` | `good_narrow` | outward contraction (monotonicity) |
| `SPLIT` | `execSplit_word` | `good_split` | both halves closed |
| `DELEGATE` | `execDelegate_word` | `good_delegate` | the box is the root box of a closed key |
| `EMPTY` | `execEmpty_word` | `good_empty` | interval leaf: no admissible configuration |
| `FTERM` | `execFTerm_word` | `good_fterm_cold`, `good_fterm_far` | secant / tangent term |
| `FFIN` | `execFFin_word` | `good_ffin` | Farkas leaf: the sum is infeasible on the box |
| `CONE` | `execCone_word` | `good_cone` | cone leaf (`ConeImprovable`) |
| `LOCAL` | `execLocal_word` | `good_local` | local leaf (`boxClosed_local`) |

## Main statements

* `boxClosed_of_verifyFrom` : `verifyFrom env st deps code = true →
  BoxListCovered (BoxCovered env) deps → BoxClosed U z S (stateBox env st)`.
* `boxClosed_of_boxCovered` : `BoxCovered env key →
  BoxClosed U z S (stateBox env (env.rootState key))`.
-/

@[expose] public section

namespace N101213Sound

open N101213Core N101213VM

/-! ### The invariant -/

/-- Every admissible configuration in the boxes of both `cur` and `sn` is closed. -/
def PairClosed (env : Env) (U : ℤ) (z : ℝ) (S : Fin (env.k + 2) → ℝ × ℝ) (cur sn : State) :
    Prop :=
  ∀ (s : ℝ) (X : Fin (env.k + 2) → ℝ × ℝ), (U : ℝ) ^ 2 / z ≤ s → Admissible U s X →
    InBoxes (stateBox env cur) X → InBoxes (stateBox env sn) X →
    ConeImprovable U s X ∨ FrameIdentified U z S s X

/-- Every box on the stack is closed. -/
def StackClosed (env : Env) (U : ℤ) (z : ℝ) (S : Fin (env.k + 2) → ℝ × ℝ)
    (stack : List State) : Prop :=
  ∀ b ∈ stack, BoxClosed U z S (stateBox env b)

/-- Every key of the dependency list has a closed root box. -/
def KeysClosed (env : Env) (U : ℤ) (z : ℝ) (S : Fin (env.k + 2) → ℝ × ℝ) (deps : List Key) :
    Prop :=
  BoxListCovered (fun key => BoxClosed U z S (stateBox env (env.rootState key))) deps

/-- The Farkas accumulator is a valid consequence of admissibility on the box of `cur`. -/
def AccValid (env : Env) (U : ℤ) (z : ℝ) (cur : State) (acc : FAcc) : Prop :=
  CoefZero (env.k + 2) acc.coef ∧
    ∀ (s : ℝ) (X : Fin (env.k + 2) → ℝ × ℝ), (U : ℝ) ^ 2 / z ≤ s → Admissible U s X →
      InBoxes (stateBox env cur) X → AccLe acc (cfg env X)

/-- **The VM invariant** (see the file header). -/
def Good (env : Env) (U : ℤ) (z : ℝ) (S : Fin (env.k + 2) → ℝ × ℝ) : VM → Prop
  | VM.fail => False
  | VM.done _ => True
  | VM.run cur sn stack deps =>
    KeysClosed env U z S deps → PairClosed env U z S cur sn ∧ StackClosed env U z S stack
  | VM.far cur stack deps acc =>
    KeysClosed env U z S deps → AccValid env U z cur acc →
      BoxClosed U z S (stateBox env cur) ∧ StackClosed env U z S stack

section

variable {env : Env} {U : ℤ} {z : ℝ} {S : Fin (env.k + 2) → ℝ × ℝ}

theorem good_fail_elim {P : Prop} (h : Good env U z S VM.fail) : P := False.elim h

theorem keysClosed_cons {key : Key} {rest : List Key} (h : KeysClosed env U z S (key :: rest)) :
    BoxClosed U z S (stateBox env (env.rootState key)) ∧ KeysClosed env U z S rest := by
  unfold KeysClosed at h ⊢
  cases h with
  | cons h1 h2 => exact ⟨h1, h2⟩

/-- `close()`: the pending boxes of the stack are closed. -/
theorem good_close {stack : List State} {deps : List Key}
    (h : Good env U z S (closeLeaf stack deps)) (hk : KeysClosed env U z S deps) :
    StackClosed env U z S stack := by
  cases stack with
  | nil =>
    intro b hb
    cases hb
  | cons b rest =>
    have h' : Good env U z S (VM.run b b rest deps) := h
    obtain ⟨hp, hst⟩ := h' hk
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact fun s X hs hX hB => hp s X hs hX hB hB
    · exact hst c hc

/-! ### One lemma per op -/

/-- A narrowing step of point `i` against a box `sn` that contains every configuration of
`cur ∩ snap`. -/
theorem good_narrowStep (T : ChunkTablesOK env U z S) {cur snap sn : State}
    {stack : List State} {deps : List Key} {i : ℕ} {v : VM} (hi : i < env.k + 2)
    (hsn : ∀ X : Fin (env.k + 2) → ℝ × ℝ, InBoxes (stateBox env cur) X →
      InBoxes (stateBox env snap) X → InBoxes (stateBox env sn) X)
    (hw : NarrowStep (env.k + 2) env.geo.U2 env.geo.L cur sn stack deps i v)
    (hg : Good env U z S v) : Good env U z S (VM.run cur snap stack deps) := by
  intro hk
  rcases hw with rfl | ⟨b', hb', rfl | ⟨hemp, rfl⟩⟩
  · exact good_fail_elim hg
  · obtain ⟨hp, hst⟩ := hg hk
    refine ⟨fun s X hs hX hB hBs => ?_, hst⟩
    have hsnX := hsn X hB hBs
    have hin := hb' _ (T.vadm hs hX) (inBoxes_stateBox.mp hB) (inBoxes_stateBox.mp hsnX)
    exact hp s X hs hX
      (inBoxes_stateBox.mpr (inSt_setFast T.scalars.n_le hi (inBoxes_stateBox.mp hB) hin)) hsnX
  · refine ⟨fun s X hs hX hB hBs => ?_, good_close hg hk⟩
    have hin := hb' _ (T.vadm hs hX) (inBoxes_stateBox.mp hB)
      (inBoxes_stateBox.mp (hsn X hB hBs))
    obtain ⟨h1, h2, h3, h4⟩ := hin
    exfalso
    rcases hemp with he | he
    · have : (b'.x1 : ℝ) < (b'.x0 : ℝ) := by exact_mod_cast he
      linarith
    · have : (b'.y1 : ℝ) < (b'.y0 : ℝ) := by exact_mod_cast he
      linarith

/-- `NARROW`: outward contraction. -/
theorem good_narrow (T : ChunkTablesOK env U z S) {cur snap : State} {stack : List State}
    {deps : List Key} {v : VM} (hw : NarrowWord env.geo cur snap stack deps v)
    (hg : Good env U z S v) : Good env U z S (VM.run cur snap stack deps) := by
  rcases hw with rfl | ⟨i, hi, hstep⟩
  · exact good_fail_elim hg
  · rw [T.scalars.n_eq] at hi hstep
    rcases hstep with h | h
    · exact good_narrowStep T hi (fun _ _ hBs => hBs) h hg
    · exact good_narrowStep T hi (fun _ hB _ => hB) h hg

/-- `EMPTY`: interval leaf. -/
theorem good_empty (T : ChunkTablesOK env U z S) {cur snap : State} {stack : List State}
    {deps : List Key} {v : VM} (hw : EmptyWord env.geo cur stack deps v)
    (hg : Good env U z S v) : Good env U z S (VM.run cur snap stack deps) := by
  intro hk
  rcases hw with rfl | ⟨rfl, sub, i, j, hi, hj, hij, he⟩
  · exact good_fail_elim hg
  · rw [T.scalars.n_eq] at hi hj
    refine ⟨fun s X hs hX hB _ => ?_, good_close hg hk⟩
    have hin := inBoxes_stateBox.mp hB
    exact (emptyOk_false (T.vadm hs hX) hi hj hij (hin i hi) (hin j hj) he).elim

/-- `SPLIT`: both halves are closed. -/
theorem good_split (T : ChunkTablesOK env U z S) {cur snap : State} {stack : List State}
    {deps : List Key} {v : VM} (hw : SplitWord env.geo cur stack deps v)
    (hg : Good env U z S v) : Good env U z S (VM.run cur snap stack deps) := by
  intro hk
  rcases hw with rfl | ⟨idx, bL, bR, hidx, hsp, rfl⟩
  · exact good_fail_elim hg
  · rw [T.scalars.n_eq] at hidx
    obtain ⟨hp, hst⟩ := hg hk
    refine ⟨fun s X hs hX hB _ => ?_, fun b hb => hst b (List.mem_cons_of_mem _ hb)⟩
    have hin := inBoxes_stateBox.mp hB
    rcases hsp _ (hin idx hidx) with hL | hR
    · have hB' := inBoxes_stateBox.mpr (inSt_setFast T.scalars.n_le hidx hin hL)
      exact hp s X hs hX hB' hB'
    · exact hst _ List.mem_cons_self s X hs hX
        (inBoxes_stateBox.mpr (inSt_setFast T.scalars.n_le hidx hin hR))

/-- `DELEGATE`: the current box is the root box of the next dependency. -/
theorem good_delegate {cur snap : State} {stack : List State} {deps : List Key} {v : VM}
    (hw : DelegateWord env cur stack deps v) (hg : Good env U z S v) :
    Good env U z S (VM.run cur snap stack deps) := by
  intro hk
  rcases hw with rfl | ⟨key, rest, rfl, rfl, rfl⟩
  · exact good_fail_elim hg
  · obtain ⟨h1, h2⟩ := keysClosed_cons hk
    exact ⟨fun s X hs hX hB _ => h1 s X hs hX hB, good_close hg h2⟩

theorem accLe_zero (Y : ℕ → ℝ × ℝ) : AccLe FAcc.zero Y := by
  show lin State.zero Y + ((0 : ℕ) : ℝ) ≤ ((0 : ℕ) : ℝ)
  rw [lin_zero]
  simp

/-- `FTERM` opening a Farkas sum. -/
theorem good_fterm_cold (T : ChunkTablesOK env U z S) {cur snap : State} {stack : List State}
    {deps : List Key} {v : VM} (hw : FTermWord env.geo cur stack deps FAcc.zero v)
    (hg : Good env U z S v) : Good env U z S (VM.run cur snap stack deps) := by
  intro hk
  rcases hw with rfl | ⟨acc', rfl, hz, hle⟩
  · exact good_fail_elim hg
  · rw [T.scalars.n_eq] at hz hle
    have hv : AccValid env U z cur acc' := ⟨hz (coefZero_zero _), fun s X hs hX hB =>
      hle _ (T.vadm hs hX) (inBoxes_stateBox.mp hB) (accLe_zero _)⟩
    obtain ⟨hc, hst⟩ := hg hk hv
    exact ⟨fun s X hs hX hB _ => hc s X hs hX hB, hst⟩

/-- `FTERM` continuing a Farkas sum. -/
theorem good_fterm_far (T : ChunkTablesOK env U z S) {cur : State} {stack : List State}
    {deps : List Key} {acc : FAcc} {v : VM} (hw : FTermWord env.geo cur stack deps acc v)
    (hg : Good env U z S v) : Good env U z S (VM.far cur stack deps acc) := by
  intro hk hv
  rcases hw with rfl | ⟨acc', rfl, hz, hle⟩
  · exact good_fail_elim hg
  · rw [T.scalars.n_eq] at hz hle
    exact hg hk ⟨hz hv.1, fun s X hs hX hB =>
      hle _ (T.vadm hs hX) (inBoxes_stateBox.mp hB) (hv.2 s X hs hX hB)⟩

/-- `FFIN`: Farkas leaf. -/
theorem good_ffin {cur : State} {stack : List State} {deps : List Key} {acc : FAcc} {v : VM}
    (hw : FFinWord cur stack deps acc v) (hg : Good env U z S v) :
    Good env U z S (VM.far cur stack deps acc) := by
  intro hk hv
  rcases hw with rfl | ⟨rfl, hok⟩
  · exact good_fail_elim hg
  · exact ⟨boxClosed_of_empty fun s X hs hX hB =>
      farkasOk_false hok hv.1 (inBoxes_stateBox.mp hB) (hv.2 s X hs hX hB), good_close hg hk⟩

/-- `CONE`: cone leaf. -/
theorem good_cone (T : ChunkTablesOK env U z S) {cur snap : State} {stack : List State}
    {deps : List Key} {v : VM} (hw : ConeWord env cur stack deps v) (hg : Good env U z S v) :
    Good env U z S (VM.run cur snap stack deps) := by
  intro hk
  rcases hw with rfl | ⟨rfl, a, wi, wj, hxf, hyf, ha, hok⟩
  · exact good_fail_elim hg
  · exact ⟨fun s X _ hX hB _ => Or.inl (coneOk_sound T.scalars ha hok hX hB), good_close hg hk⟩

/-- `LOCAL`: local leaf. -/
theorem good_local (T : ChunkTablesOK env U z S) {cur snap : State} {stack : List State}
    {deps : List Key} {v : VM} (hw : LocalWord env cur stack deps v) (hg : Good env U z S v) :
    Good env U z S (VM.run cur snap stack deps) := by
  intro hk
  rcases hw with rfl | ⟨rfl, f, sx, sy, pis, hok⟩
  · exact good_fail_elim hg
  · have hc : BoxClosed U z S (stateBox env cur) :=
      localOk_sound T.U_pos T.z_pos hok fun _ hf => T.frame hf
    exact ⟨fun s X hs hX hB _ => hc s X hs hX hB, good_close hg hk⟩

/-! ### One word -/

theorem geo_n_le (T : ChunkTablesOK env U z S) : env.geo.n ≤ 16 := by
  rw [T.scalars.n_eq]
  exact T.scalars.n_le

theorem good_stepCold (T : ChunkTablesOK env U z S) {cur snap : State} {stack : List State}
    {deps : List Key} {op r : ℕ} (hg : Good env U z S (stepCold env env.geo cur stack deps op r)) :
    Good env U z S (VM.run cur snap stack deps) := by
  unfold stepCold at hg
  split at hg
  · exact good_empty T (execEmpty_word _ _ _ _ _) hg
  · split at hg
    · exact good_fterm_cold T (execFTerm_word _ (geo_n_le T) _ _ _ _ _) hg
    · split at hg
      · exact good_split T (execSplit_word _ _ _ _ _) hg
      · split at hg
        · exact good_cone T (execCone_word _ _ _ _ _) hg
        · split at hg
          · exact good_delegate (execDelegate_word _ _ _ _ _) hg
          · split at hg
            · exact good_local T (execLocal_word _ _ _ _ _) hg
            · exact good_fail_elim hg

theorem good_stepFar (T : ChunkTablesOK env U z S) {cur : State} {stack : List State}
    {deps : List Key} {acc : FAcc} {w : ℕ}
    (hg : Good env U z S (stepFar env.geo cur stack deps acc w)) :
    Good env U z S (VM.far cur stack deps acc) := by
  unfold stepFar at hg
  dsimp only at hg
  split at hg
  · exact good_fterm_far T (execFTerm_word _ (geo_n_le T) _ _ _ _ _) hg
  · split at hg
    · exact good_ffin (execFFin_word _ _ _ _ _) hg
    · exact good_fail_elim hg

theorem vmStep_fail (env : Env) (geo : Geo) (w : ℕ) :
    vmStep env geo VM.fail w = @Bool.rec (fun _ => VM) VM.fail VM.fail (Nat.beq w 0) := rfl

theorem vmStep_done (env : Env) (geo : Geo) (deps : List Key) (w : ℕ) :
    vmStep env geo (VM.done deps) w =
      @Bool.rec (fun _ => VM) VM.fail (VM.done deps) (Nat.beq w 0) := rfl

theorem vmStep_run (env : Env) (geo : Geo) (cur snap : State) (stack : List State)
    (deps : List Key) (w : ℕ) : vmStep env geo (VM.run cur snap stack deps) w =
      @Bool.rec (fun _ => VM)
        (@Bool.rec (fun _ => VM) (stepCold env geo cur stack deps (Nat.mod w 8) (Nat.div w 8))
          (execNarrow geo cur snap stack deps (Nat.div w 8)) (Nat.beq (Nat.mod w 8) 0))
        (VM.run cur snap stack deps) (Nat.beq w 0) := rfl

theorem vmStep_far (env : Env) (geo : Geo) (cur : State) (stack : List State)
    (deps : List Key) (acc : FAcc) (w : ℕ) : vmStep env geo (VM.far cur stack deps acc) w =
      @Bool.rec (fun _ => VM) (stepFar geo cur stack deps acc w) (VM.far cur stack deps acc)
        (Nat.beq w 0) := rfl

/-- **One word preserves the invariant (backwards).** -/
theorem good_vmStep (T : ChunkTablesOK env U z S) (vm : VM) (w : ℕ)
    (hg : Good env U z S (vmStep env env.geo vm w)) : Good env U z S vm := by
  cases vm with
  | fail =>
    rw [vmStep_fail] at hg
    revert hg
    exact brec_ind (P := fun v => Good env U z S v → Good env U z S VM.fail) (fun _ h => h)
      fun _ h => h
  | done deps => trivial
  | run cur snap stack deps =>
    rw [vmStep_run] at hg
    revert hg
    refine brec_ind (P := fun v => Good env U z S v → Good env U z S (VM.run cur snap stack deps))
      (fun _ => ?_) fun _ h => h
    exact brec_ind
      (P := fun v => Good env U z S v → Good env U z S (VM.run cur snap stack deps))
      (fun _ h => good_stepCold T h) fun _ h => good_narrow T (execNarrow_step _ _ _ _ _ _) h
  | far cur stack deps acc =>
    rw [vmStep_far] at hg
    revert hg
    exact brec_ind
      (P := fun v => Good env U z S v → Good env U z S (VM.far cur stack deps acc))
      (fun _ h => good_stepFar T h) fun _ h => h

/-! ### Packed words and code trees -/

theorem good_runWord180 (T : ChunkTablesOK env U z S) (vm : VM) (w : ℕ)
    (hg : Good env U z S (runWord180 env env.geo vm w)) : Good env U z S vm := by
  unfold runWord180 at hg
  revert hg
  exact brec_ind (P := fun v => Good env U z S v → Good env U z S vm)
    (fun _ h => good_vmStep T _ _ (good_vmStep T _ _ (good_vmStep T _ _ h))) fun _ h => h

theorem good_runWord360 (T : ChunkTablesOK env U z S) (vm : VM) (w : ℕ)
    (hg : Good env U z S (runWord360 env env.geo vm w)) : Good env U z S vm := by
  unfold runWord360 at hg
  revert hg
  exact brec_ind (P := fun v => Good env U z S v → Good env U z S vm)
    (fun _ h => good_runWord180 T _ _ (good_runWord180 T _ _ h)) fun _ h => h

theorem good_runWord720 (T : ChunkTablesOK env U z S) (vm : VM) (w : ℕ)
    (hg : Good env U z S (runWord720 env env.geo vm w)) : Good env U z S vm := by
  unfold runWord720 at hg
  revert hg
  exact brec_ind (P := fun v => Good env U z S v → Good env U z S vm)
    (fun _ h => good_runWord360 T _ _ (good_runWord360 T _ _ h)) fun _ h => h

theorem good_runWord1440 (T : ChunkTablesOK env U z S) (vm : VM) (w : ℕ)
    (hg : Good env U z S (runWord1440 env env.geo vm w)) : Good env U z S vm := by
  unfold runWord1440 at hg
  revert hg
  exact brec_ind (P := fun v => Good env U z S v → Good env U z S vm)
    (fun _ h => good_runWord720 T _ _ (good_runWord720 T _ _ h)) fun _ h => h

theorem good_runWord2880 (T : ChunkTablesOK env U z S) (vm : VM) (w : ℕ)
    (hg : Good env U z S (runWord2880 env env.geo vm w)) : Good env U z S vm := by
  unfold runWord2880 at hg
  revert hg
  exact brec_ind (P := fun v => Good env U z S v → Good env U z S vm)
    (fun _ h => good_runWord1440 T _ _ (good_runWord1440 T _ _ h)) fun _ h => h

theorem good_vmSeq {v : VM} {f : VM → VM} (h : Good env U z S (vmSeq v f)) :
    Good env U z S (f v) := by
  cases v with
  | fail => exact good_fail_elim h
  | done _ => exact h
  | run _ _ _ _ => exact h
  | far _ _ _ _ => exact h

theorem runCode_lit1 (env : Env) (geo : Geo) (w0 : ℕ) (v : VM) :
    runCode env geo (Code.lit1 w0) v = runWord2880 env geo v w0 := rfl

theorem runCode_lit4 (env : Env) (geo : Geo) (w0 w1 w2 w3 : ℕ) (v : VM) :
    runCode env geo (Code.lit4 w0 w1 w2 w3) v =
      vmSeq (runWord2880 env geo v w0) fun v1 =>
      vmSeq (runWord2880 env geo v1 w1) fun v2 =>
      vmSeq (runWord2880 env geo v2 w2) fun v3 => runWord2880 env geo v3 w3 := rfl

theorem runCode_lit8 (env : Env) (geo : Geo) (w0 w1 w2 w3 w4 w5 w6 w7 : ℕ) (v : VM) :
    runCode env geo (Code.lit8 w0 w1 w2 w3 w4 w5 w6 w7) v =
      vmSeq (runWord2880 env geo v w0) fun v1 =>
      vmSeq (runWord2880 env geo v1 w1) fun v2 =>
      vmSeq (runWord2880 env geo v2 w2) fun v3 =>
      vmSeq (runWord2880 env geo v3 w3) fun v4 =>
      vmSeq (runWord2880 env geo v4 w4) fun v5 =>
      vmSeq (runWord2880 env geo v5 w5) fun v6 =>
      vmSeq (runWord2880 env geo v6 w6) fun v7 => runWord2880 env geo v7 w7 := rfl

theorem runCode_node2 (env : Env) (geo : Geo) (a b : Code) (v : VM) :
    runCode env geo (Code.node2 a b) v = vmSeq (runCode env geo a v) (runCode env geo b) := rfl

theorem runCode_node4 (env : Env) (geo : Geo) (a b c d : Code) (v : VM) :
    runCode env geo (Code.node4 a b c d) v =
      vmSeq (runCode env geo a v) fun v1 =>
      vmSeq (runCode env geo b v1) fun v2 =>
      vmSeq (runCode env geo c v2) (runCode env geo d) := rfl

/-- **A code tree preserves the invariant (backwards).** -/
theorem good_runCode (T : ChunkTablesOK env U z S) (code : Code) :
    ∀ vm : VM, Good env U z S (runCode env env.geo code vm) → Good env U z S vm := by
  induction code with
  | empty => exact fun _ h => h
  | lit1 w0 =>
    intro vm h
    rw [runCode_lit1] at h
    exact good_runWord2880 T _ _ h
  | lit4 w0 w1 w2 w3 =>
    intro vm h
    rw [runCode_lit4] at h
    have h1 := good_vmSeq h
    have h2 := good_vmSeq h1
    have h3 := good_vmSeq h2
    exact good_runWord2880 T _ _ (good_runWord2880 T _ _ (good_runWord2880 T _ _
      (good_runWord2880 T _ _ h3)))
  | lit8 w0 w1 w2 w3 w4 w5 w6 w7 =>
    intro vm h
    rw [runCode_lit8] at h
    have h1 := good_vmSeq h
    have h2 := good_vmSeq h1
    have h3 := good_vmSeq h2
    have h4 := good_vmSeq h3
    have h5 := good_vmSeq h4
    have h6 := good_vmSeq h5
    have h7 := good_vmSeq h6
    exact good_runWord2880 T _ _ (good_runWord2880 T _ _ (good_runWord2880 T _ _
      (good_runWord2880 T _ _ (good_runWord2880 T _ _ (good_runWord2880 T _ _
        (good_runWord2880 T _ _ (good_runWord2880 T _ _ h7)))))))
  | node2 a b iha ihb =>
    intro vm h
    rw [runCode_node2] at h
    exact iha _ (ihb _ (good_vmSeq h))
  | node4 a b c d iha ihb ihc ihd =>
    intro vm h
    rw [runCode_node4] at h
    have h1 := good_vmSeq h
    have h2 := good_vmSeq h1
    have h3 := good_vmSeq h2
    exact iha _ (ihb _ (ihc _ (ihd _ h3)))

/-! ### Chunks -/

theorem verifyFrom_eq (env : Env) (st : State) (deps : List Key) (code : Code) :
    verifyFrom env st deps code =
      vmAccepted (runCode env env.geo code (VM.run st st [] deps)) := by
  cases env
  rfl

theorem good_of_accepted {v : VM} (h : vmAccepted v = true) : Good env U z S v := by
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

/-- An accepted chunk whose dependencies have closed root boxes closes its start box. -/
theorem boxClosed_of_verifyFrom_keys (T : ChunkTablesOK env U z S) {st : State}
    {deps : List Key} {code : Code} (h : verifyFrom env st deps code = true)
    (hd : KeysClosed env U z S deps) : BoxClosed U z S (stateBox env st) := by
  rw [verifyFrom_eq] at h
  have hg := good_runCode T code _ (good_of_accepted (env := env) (U := U) (z := z) (S := S) h)
  obtain ⟨hp, -⟩ := hg hd
  exact fun s X hs hX hB => hp s X hs hX hB hB

/-- **Corollary: covered keys have closed root boxes.** -/
theorem boxClosed_of_boxCovered (T : ChunkTablesOK env U z S) {key : Key}
    (hc : BoxCovered env key) : BoxClosed U z S (stateBox env (env.rootState key)) :=
  @BoxCovered.rec env (fun k _ => BoxClosed U z S (stateBox env (env.rootState k)))
    (fun ds _ => KeysClosed env U z S ds)
    (fun _ _ _ hok _ ih => boxClosed_of_verifyFrom_keys T hok ih)
    BoxListCovered.nil
    (fun _ _ ihk ihks => BoxListCovered.cons ihk ihks) key hc

theorem keysClosed_of_covered (T : ChunkTablesOK env U z S) {deps : List Key}
    (hd : BoxListCovered (BoxCovered env) deps) : KeysClosed env U z S deps := by
  induction hd with
  | nil => exact BoxListCovered.nil
  | cons hk _ ih => exact BoxListCovered.cons (boxClosed_of_boxCovered T hk) ih

/-- **Main theorem: chunk soundness.**  If the chunk program `code` is accepted from the
state `st` and all its dependencies are covered, the box of `st` is closed. -/
theorem boxClosed_of_verifyFrom (T : ChunkTablesOK env U z S) {st : State} {deps : List Key}
    {code : Code} (h : verifyFrom env st deps code = true)
    (hd : BoxListCovered (BoxCovered env) deps) : BoxClosed U z S (stateBox env st) :=
  boxClosed_of_verifyFrom_keys T h (keysClosed_of_covered T hd)

end

end N101213Sound
