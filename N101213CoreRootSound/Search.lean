module

public import N101213CoreRootSound.Table

/-!
# `N101213CoreRootSound.Search`: the loop invariant of the core-table search

The search of `N101213CoreVM.Root` is the search of `N101213VM.Root` on the same frames, with
a mask next to each frame and the word test `coreHit` at every reached child. The
specification objects are those of `N101213RootSound.Search` (`availR`, `belowR`, `PrefOK`,
`mkFrame`, `toStack`, `Inv`, `Valid`, `Pending`), unchanged.

* `Frames env k S specs`: the frames of the stack `S` are the specification frames of `specs`.
  The masks are not constrained: they are used for `coreMatch` only, which decides *when* a
  word is consumed, never whether a consumed word is justified.
* `CStepPost`: what one step must satisfy. Silent steps and leaf events are as in
  `N101213RootSound.StepPost`. The third outcome, a **close event** at the child `v` of `Pr`,
  leaves the stack `belowR g (v :: Pr)` (the frame of `Pr` without `v`), reports the position
  `16 · packR (v :: Pr) + |v :: Pr|`, and comes with `ClosedBy env g (v :: Pr).toFinset`;
  every pending leaf has `v :: Pr` as a suffix (a prefix of the search path) or stays pending.
* `cstep_inv`: the step lemma. The reversed code handed to `coreHit` is `FS.code` of the
  frame plus `rbit` of the child, that is `revCode m (v :: Pr).toFinset` (`accV_rbit`).
* `cevent_inv`: the same for the result of `cadvance`.
-/

@[expose] public section

namespace N101213CoreRootSound

open N101213VM N101213CoreVM N101213RootSound N101213Core

/-- The frames of the stack `S` are the specification frames of `specs`; the masks are free. -/
def Frames (env : Env) (k : ℕ) (S : List CFrame) (specs : List (List ℕ × List ℕ)) : Prop :=
  S.map CFrame.f = toStack env k specs

theorem frames_nil (env : Env) (k : ℕ) : Frames env k [] [] := rfl

theorem frames_cons {env : Env} {k mask : ℕ} {Pr Tl : List ℕ} {rest : List CFrame}
    {specs : List (List ℕ × List ℕ)} (h : Frames env k rest specs) :
    Frames env k (⟨mask, mkFrame env k Pr Tl⟩ :: rest) ((Pr, Tl) :: specs) :=
  congrArg (mkFrame env k Pr Tl :: ·) h

theorem frames_eq_nil {env : Env} {k : ℕ} {S : List CFrame} (h : Frames env k S []) : S = [] :=
  List.map_eq_nil_iff.1 h

theorem frames_spec_nil {env : Env} {k : ℕ} {specs : List (List ℕ × List ℕ)}
    (h : Frames env k [] specs) : specs = [] := by
  have h' : toStack env k specs = [] := h.symm
  exact List.map_eq_nil_iff.1 h'

theorem frames_cons_inv {env : Env} {k : ℕ} {S : List CFrame} {Pr Tl : List ℕ}
    {specs : List (List ℕ × List ℕ)} (h : Frames env k S ((Pr, Tl) :: specs)) :
    ∃ mask rest, S = ⟨mask, mkFrame env k Pr Tl⟩ :: rest ∧ Frames env k rest specs := by
  cases S with
  | nil =>
    have h' : ([] : List Frame) = mkFrame env k Pr Tl :: toStack env k specs := h
    exact absurd h'.symm (List.cons_ne_nil _ _)
  | cons cf rest =>
    obtain ⟨mask, f⟩ := cf
    have h' : f :: rest.map CFrame.f = mkFrame env k Pr Tl :: toStack env k specs := h
    injection h' with h1 h2
    subst h1
    exact ⟨mask, rest, rfl, h2⟩

/-- What one step from the stack `specs` must satisfy. A silent step keeps the invariant and
every pending leaf. A leaf event emits `Qr` with state `stR env Qr` at position
`16 · packR Qr + |Qr|`, leaves the stack `belowR g Qr`, and every pending leaf is `Qr` or stays
pending. A close event closes a prefix `Qr` with `ClosedBy env g Qr.toFinset`, at the same
position and with the same stack, and every pending leaf runs through `Qr` or stays pending. -/
def CStepPost (env : Env) (g : Grid) (k : ℕ) (specs : List (List ℕ × List ℕ)) : CBurst → Prop
  | CBurst.more S' => ∃ specs', Frames env k S' specs' ∧ Inv g k specs' ∧
      ∀ Q, Pending g k specs Q → Pending g k specs' Q
  | CBurst.leaf S' st pos => ∃ Qr : List ℕ, Qr.length = k ∧ PrefOK g Qr ∧ st = stR env Qr ∧
      pos = packR Qr * 16 + Qr.length ∧ Frames env k S' (belowR g Qr) ∧
      ∀ Q, Pending g k specs Q → Q = Qr ∨ Pending g k (belowR g Qr) Q
  | CBurst.closed S' pos => ∃ Qr : List ℕ, 0 < Qr.length ∧ Qr.length ≤ k ∧ PrefOK g Qr ∧
      pos = packR Qr * 16 + Qr.length ∧ Frames env k S' (belowR g Qr) ∧
      ClosedBy env g Qr.toFinset ∧
      ∀ Q, Pending g k specs Q → Qr <:+ Q ∨ Pending g k (belowR g Qr) Q
  | CBurst.exhausted => True
  | CBurst.fail => True

section Step

variable {env : Env} {g : Grid} {k : ℕ}

/-- The reversed code of a search prefix: `FS.code` is `Σ_{c ∈ Qr} 2^(m-1-c)`. -/
theorem accV_rbit (hT : RootTablesOK env g k) {Qr : List ℕ} (hP : PrefOK g Qr) :
    accV Cell.rbit env Qr = revCode (pool g).length Qr.toFinset := by
  rw [accV_eq_sum _ _ ((prefOK_pairwise hP).imp fun h => ne_of_gt h)]
  exact Finset.sum_congr rfl fun c hc =>
    hT.rbit_eq c (prefOK_mem_lt hP c (List.mem_toFinset.1 hc))

/-- **Loop invariant, one step.** From a frame `(Pr, Tl)` on top of `belowR g Pr` (`Tl` a
suffix of the candidates of `Pr`, `|Pr| < k`), with any masks, one step of the core-table
search satisfies `CStepPost`: the VM pops only when the loop guard of `Valid` fails, skips a
candidate only when the count rule or the symmetry rule of `Valid` fires, and at a reached
child `v` it pushes the child frame or emits the leaf (no word consumed), or consumes a word
whose core, by `coreHit_closed`, has its image inside `Pr ∪ {v}`. -/
theorem cstep_inv (hg : g.WF) (hT : RootTablesOK env g k) {tm : ℕ} {tree : CoreTree}
    (hR : TreeRefuted env tree) (pk : ℕ) {Pr Tl : List ℕ} (hP : PrefOK g Pr)
    (hlen : Pr.length < k) (hTl : Tl <:+ availR g Pr) (mask : ℕ) {rest : List CFrame}
    (hrest : Frames env k rest (belowR g Pr)) :
    CStepPost env g k ((Pr, Tl) :: belowR g Pr)
      (cstep1 env.bm tm tree pk (⟨mask, mkFrame env k Pr Tl⟩ :: rest)) := by
  have hsorted := availR_pairwise g Pr
  by_cases hguard : k - Pr.length ≤ Tl.length
  swap
  · -- the loop guard fails: the frame is popped, and no pending leaf goes through it
    have e : cstep1 env.bm tm tree pk (⟨mask, mkFrame env k Pr Tl⟩ :: rest) =
        CBurst.more rest := cstep1_pop (ble_false_of_not_le hguard)
    rw [e]
    refine ⟨belowR g Pr, hrest, inv_belowR hP hlen.le, ?_⟩
    rintro Q ⟨hQv, hQl, e', he', v, hv, hsuf⟩
    rcases List.mem_cons.1 he' with heq | he'
    · exfalso
      subst heq
      have h1 : k - Pr.length ≤ ((availR g Pr).filter fun w => decide (v ≤ w)).length :=
        (Valid.suffix hsuf hQv).2.2.1
      have h2 : ((availR g Pr).filter fun w => decide (v ≤ w)).length ≤ Tl.length :=
        length_filter_ge_le hsorted hTl hv
      exact hguard (h1.trans h2)
    · exact ⟨hQv, hQl, e', he', v, hv, hsuf⟩
  · cases Tl with
    | nil =>
      rw [List.length_nil] at hguard
      omega
    | cons v tl =>
      have hvA : v ∈ availR g Pr := hTl.subset List.mem_cons_self
      have hvm : v < (pool g).length := mem_availR_lt hvA
      have htl : tl = (availR g Pr).filter fun w => decide (v < w) := tail_eq_filter_gt hsorted hTl
      have htlS : tl <:+ availR g Pr := (List.suffix_cons v tl).trans hTl
      have htlm : ∀ u ∈ tl, u < (pool g).length := fun u hu => mem_availR_lt (htlS.subset hu)
      have htllen : tl.length ≤ 31 := by
        have h1 := (htlS.sublist.trans (availR_sublist g Pr)).length_le
        rw [List.length_range] at h1
        exact h1.trans hT.m_le
      have hchild : (tl.filter fun w => decide (PoolCompat g v w)) = availR g (v :: Pr) := by
        rw [availR_cons, ← htl]
      have hbelow : belowR g (v :: Pr) = (Pr, tl) :: belowR g Pr := by
        rw [belowR_cons, ← htl]
      have hPlt : ∀ p ∈ Pr, p < v := fun p hp => prefOK_lt hP p hp v hvA
      have hPnd : Pr.Nodup := (prefOK_pairwise hP).imp fun h => (ne_of_gt h)
      have hvP : PrefOK g (v :: Pr) := ⟨hvA, hP⟩
      have hx : sumX ((v :: tl).map (cellAt env)) - (cellAt env v).bitB =
          sumX (tl.map (cellAt env)) :=
        Nat.add_sub_cancel_left (cellAt env v).bitB (sumX (tl.map (cellAt env)))
      have hguard' : k - Pr.length ≤ tl.length + 1 := hguard
      have hfr : Frames env k (⟨mask, mkFrame env k Pr tl⟩ :: rest) (belowR g (v :: Pr)) := by
        rw [hbelow]
        exact frames_cons hrest
      have hpos : (packR Pr * 32 + v) * 16 + (2 + Pr.length - 1) =
          packR (v :: Pr) * 16 + (v :: Pr).length := by
        rw [List.length_cons, show packR (v :: Pr) = packR Pr * 32 + v from rfl]
        omega
      -- a pending leaf goes through `v`, or is pending without `v`
      have hpend : ∀ Q, Pending g k ((Pr, v :: tl) :: belowR g Pr) Q →
          (v :: Pr <:+ Q ∧ Valid g k Q ∧ Q.length = k) ∨
            Pending g k ((Pr, tl) :: belowR g Pr) Q := by
        rintro Q ⟨hQv, hQl, e', he', u, hu, hsuf⟩
        rcases List.mem_cons.1 he' with heq | he'
        · subst heq
          rcases List.mem_cons.1 hu with rfl | hu
          · exact Or.inl ⟨hsuf, hQv, hQl⟩
          · exact Or.inr ⟨hQv, hQl, (Pr, tl), List.mem_cons_self, u, hu, hsuf⟩
        · exact Or.inr ⟨hQv, hQl, e', List.mem_cons_of_mem _ he', u, hu, hsuf⟩
      -- a skip of `v` is justified when no valid leaf goes through `v`
      have hskip : (¬ ∃ Q, v :: Pr <:+ Q ∧ Valid g k Q ∧ Q.length = k) →
          CStepPost env g k ((Pr, v :: tl) :: belowR g Pr)
            (CBurst.more (⟨mask, mkFrame env k Pr tl⟩ :: rest)) := by
        intro hno
        refine ⟨(Pr, tl) :: belowR g Pr, frames_cons hrest,
          Or.inr ⟨Pr, tl, rfl, hP, hlen, htlS⟩, fun Q hQ => ?_⟩
        rcases hpend Q hQ with h | h
        · exact absurd ⟨Q, h⟩ hno
        · exact h
      -- a consumed word closes the prefix `v :: Pr`
      have hclosed : coreHit tree pk (mask + tm / (cellAt env v).w)
            (accV Cell.rbit env Pr + (cellAt env v).rbit) = Hit.closed →
          CStepPost env g k ((Pr, v :: tl) :: belowR g Pr)
            (CBurst.closed (⟨mask, mkFrame env k Pr tl⟩ :: rest)
              ((packR Pr * 32 + v) * 16 + (2 + Pr.length - 1))) := by
        intro hhit
        have hcode : accV Cell.rbit env Pr + (cellAt env v).rbit =
            revCode (pool g).length (v :: Pr).toFinset := accV_rbit hT hvP
        rw [hcode] at hhit
        have hcl : ClosedBy env g (v :: Pr).toFinset :=
          coreHit_closed hg hT hR
            (fun c hc => prefOK_mem_lt hvP c (List.mem_toFinset.1 hc)) hhit
        refine ⟨v :: Pr, Nat.succ_pos _, hlen, hvP, hpos, hfr, hcl, fun Q hQ => ?_⟩
        rcases hpend Q hQ with ⟨hsuf, -, -⟩ | h
        · exact Or.inl hsuf
        · exact Or.inr (hbelow ▸ h)
      have e := cstep1_cons env.bm tm tree pk mask (cellAt env v) (tl.map (cellAt env))
        (tl.length + 1) (sumX ((v :: tl).map (cellAt env))) (k - Pr.length)
        (accV Cell.rbit env Pr) (accV Cell.g1 env Pr) (accV Cell.g2 env Pr)
        (accV Cell.g3 env Pr) (packR Pr) (2 + Pr.length) (stR env Pr) rest
      rw [hx, Nat.ble_eq_true_of_le hguard', bsel_true, hT.idx_eq v hvm,
        filterRow_map hT hvm htlm, count_eq hT hvm htlm htllen, hchild] at e
      by_cases hsym : symSkip (accV Cell.rbit env Pr + (cellAt env v).w)
          (accV Cell.g1 env Pr + (cellAt env v).g1) (accV Cell.g2 env Pr + (cellAt env v).g2)
          (accV Cell.g3 env Pr + (cellAt env v).g3) = true
      · -- skipped by the packed symmetry test
        have hS := sym_sound hg hT hPlt hPnd hvm hsym
        simp only [hsym, bsel_true, bsel_self] at e
        have e' : cstep1 env.bm tm tree pk (⟨mask, mkFrame env k Pr (v :: tl)⟩ :: rest) =
            CBurst.more (⟨mask, mkFrame env k Pr tl⟩ :: rest) := e
        rw [e']
        refine hskip ?_
        rintro ⟨Q, hsuf, hQv, -⟩
        exact (Valid.suffix hsuf hQv).2.2.2.2 hS
      · have hsym' := Bool.eq_false_iff.2 hsym
        simp only [hsym', bsel_false] at e
        by_cases h1 : k - Pr.length = 1
        · -- depth `k`: the leaf `v :: Pr`, or a consumed word
          have hb : Nat.beq (k - Pr.length) 1 = true := by rw [h1]; rfl
          rw [hb, bsel_true] at e
          cases hhit : coreHit tree pk (mask + tm / (cellAt env v).w)
              (accV Cell.rbit env Pr + (cellAt env v).rbit) with
          | miss =>
            rw [hhit, hsel_miss] at e
            have e' : cstep1 env.bm tm tree pk (⟨mask, mkFrame env k Pr (v :: tl)⟩ :: rest) =
                CBurst.leaf (⟨mask, mkFrame env k Pr tl⟩ :: rest) (stR env (v :: Pr))
                  ((packR Pr * 32 + v) * 16 + (2 + Pr.length - 1)) := e
            rw [e']
            have hk1 : (v :: Pr).length = k := succ_eq_of_sub_eq_one h1
            refine ⟨v :: Pr, hk1, hvP, rfl, hpos, hfr, fun Q hQ => ?_⟩
            rcases hpend Q hQ with ⟨hsuf, -, hQl⟩ | h
            · exact Or.inl (hsuf.eq_of_length (hk1.trans hQl.symm)).symm
            · exact Or.inr (hbelow ▸ h)
          | bad =>
            rw [hhit, hsel_bad] at e
            have e' : cstep1 env.bm tm tree pk (⟨mask, mkFrame env k Pr (v :: tl)⟩ :: rest) =
                CBurst.fail := e
            rw [e']
            exact trivial
          | closed =>
            rw [hhit, hsel_closed] at e
            have e' : cstep1 env.bm tm tree pk (⟨mask, mkFrame env k Pr (v :: tl)⟩ :: rest) =
                CBurst.closed (⟨mask, mkFrame env k Pr tl⟩ :: rest)
                  ((packR Pr * 32 + v) * 16 + (2 + Pr.length - 1)) := e
            rw [e']
            exact hclosed hhit
        · have hb : Nat.beq (k - Pr.length) 1 = false :=
            N101213RootSound.beq_false_of_ne h1
          rw [hb, bsel_false] at e
          by_cases hcount : k - Pr.length - 1 ≤ (availR g (v :: Pr)).length
          · -- a reached child below depth `k`: the child frame, or a consumed word
            rw [Nat.ble_eq_true_of_le hcount, bsel_true] at e
            cases hhit : coreHit tree pk (mask + tm / (cellAt env v).w)
                (accV Cell.rbit env Pr + (cellAt env v).rbit) with
            | miss =>
              rw [hhit, hsel_miss] at e
              have e' : cstep1 env.bm tm tree pk (⟨mask, mkFrame env k Pr (v :: tl)⟩ :: rest) =
                  CBurst.more (⟨mask + tm / (cellAt env v).w,
                      mkFrame env k (v :: Pr) (availR g (v :: Pr))⟩ ::
                    ⟨mask, mkFrame env k Pr tl⟩ :: rest) := e
              rw [e']
              have hk1 : (v :: Pr).length < k := succ_lt_of_sub_ne_one hlen h1
              refine ⟨(v :: Pr, availR g (v :: Pr)) :: (Pr, tl) :: belowR g Pr,
                frames_cons (frames_cons hrest),
                Or.inr ⟨v :: Pr, availR g (v :: Pr), by rw [hbelow], hvP, hk1,
                  List.suffix_refl _⟩, fun Q hQ => ?_⟩
              rcases hpend Q hQ with ⟨hsuf, hQv, hQl⟩ | h
              · obtain ⟨u, hu⟩ := suffix_extend hsuf (hQl ▸ hk1)
                exact ⟨hQv, hQl, (v :: Pr, availR g (v :: Pr)), List.mem_cons_self, u,
                  (Valid.suffix hu hQv).2.1, hu⟩
              · obtain ⟨hQv, hQl, e'', he'', u, hu, hsuf⟩ := h
                exact ⟨hQv, hQl, e'', List.mem_cons_of_mem _ he'', u, hu, hsuf⟩
            | bad =>
              rw [hhit, hsel_bad] at e
              have e' : cstep1 env.bm tm tree pk (⟨mask, mkFrame env k Pr (v :: tl)⟩ :: rest) =
                  CBurst.fail := e
              rw [e']
              exact trivial
            | closed =>
              rw [hhit, hsel_closed] at e
              have e' : cstep1 env.bm tm tree pk (⟨mask, mkFrame env k Pr (v :: tl)⟩ :: rest) =
                  CBurst.closed (⟨mask, mkFrame env k Pr tl⟩ :: rest)
                    ((packR Pr * 32 + v) * 16 + (2 + Pr.length - 1)) := e
              rw [e']
              exact hclosed hhit
          · -- skipped by the count digit
            rw [ble_false_of_not_le hcount, bsel_false] at e
            have e' : cstep1 env.bm tm tree pk (⟨mask, mkFrame env k Pr (v :: tl)⟩ :: rest) =
                CBurst.more (⟨mask, mkFrame env k Pr tl⟩ :: rest) := e
            rw [e']
            refine hskip ?_
            rintro ⟨Q, hsuf, hQv, -⟩
            exact (Valid.suffix hsuf hQv).2.2.2.1 (Nat.lt_of_not_le hcount)

/-- `cstep_inv` for any stack satisfying the invariant (the empty stack is exhausted). -/
theorem cstep_post (hg : g.WF) (hT : RootTablesOK env g k) {tm : ℕ} {tree : CoreTree}
    (hR : TreeRefuted env tree) (pk : ℕ) {specs : List (List ℕ × List ℕ)} (hinv : Inv g k specs)
    {S : List CFrame} (hS : Frames env k S specs) :
    CStepPost env g k specs (cstep1 env.bm tm tree pk S) := by
  rcases hinv with rfl | ⟨Pr, Tl, rfl, hP, hlen, hTl⟩
  · rw [frames_eq_nil hS]
    exact trivial
  · obtain ⟨mask, rest, rfl, hrest⟩ := frames_cons_inv hS
    exact cstep_inv hg hT hR pk hP hlen hTl mask hrest

/-- **Loop invariant, silent steps.** Silent steps keep the invariant and keep every pending
leaf pending. -/
theorem creaches_inv (hg : g.WF) (hT : RootTablesOK env g k) {tm : ℕ} {tree : CoreTree}
    (hR : TreeRefuted env tree) {pk : ℕ} {S S1 : List CFrame}
    (h : CReaches env.bm tm tree pk S S1) : ∀ specs, Frames env k S specs → Inv g k specs →
      ∃ specs1, Frames env k S1 specs1 ∧ Inv g k specs1 ∧
        ∀ Q, Pending g k specs Q → Pending g k specs1 Q := by
  induction h with
  | refl S => exact fun specs hS hinv => ⟨specs, hS, hinv, fun _ hQ => hQ⟩
  | step hs _ ih =>
    intro specs hS hinv
    have hpost := cstep_post (tm := tm) hg hT hR pk hinv hS
    rw [hs] at hpost
    obtain ⟨specs', hS', hinv', hpend'⟩ := hpost
    obtain ⟨specs1, hS1, hinv1, hpend1⟩ := ih specs' hS' hinv'
    exact ⟨specs1, hS1, hinv1, fun Q hQ => hpend1 Q (hpend' Q hQ)⟩

/-- **The next event.** What `cadvance` reports from a stack satisfying the invariant is
returned by one step from a stack `specs1` that satisfies the invariant and keeps every
pending leaf; that step satisfies `CStepPost`. -/
theorem cevent_inv (hg : g.WF) (hT : RootTablesOK env g k) {tm : ℕ} {tree : CoreTree}
    (hR : TreeRefuted env tree) {pk : ℕ} {specs : List (List ℕ × List ℕ)} (hinv : Inv g k specs)
    {S : List CFrame} (hS : Frames env k S specs) {b : CBurst}
    (h : CEvent env.bm tm tree pk S b) :
    ∃ specs1, (∀ Q, Pending g k specs Q → Pending g k specs1 Q) ∧
      (b = CBurst.exhausted → specs1 = []) ∧ CStepPost env g k specs1 b := by
  obtain ⟨S1, hr, hs⟩ := h
  obtain ⟨specs1, hS1, hinv1, hpend1⟩ := creaches_inv hg hT hR hr specs hS hinv
  refine ⟨specs1, hpend1, fun hb => ?_, ?_⟩
  · rw [hb] at hs
    have hnil := cstep1_exhausted hs
    rw [hnil] at hS1
    exact frames_spec_nil hS1
  · rw [← hs]
    exact cstep_post hg hT hR pk hinv1 hS1

end Step

end N101213CoreRootSound
