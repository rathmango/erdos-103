module

public import N101213RootSound.LeafBox
public import N101213RootSound.Resume

/-!
# `N101213RootSound.Main`: soundness of the root layer (`root_sweep = 0`)

`programAccepted_leaves`: if the program of `env` is accepted (`ProgramAccepted env`, the chain
of accepted segments of `N101213VM.Root`) and the tables of `env` encode the grid `g`
(`RootTablesOK env g k`), then for every state `(P, avail)` of the abstract pruned search
`Visit` of `N101213Core.DFSRules` with `|P| = k` some chunk `(deps, code)` is accepted on the
box `leafState env P`, and its dependency keys are covered.

Structure of the proof:
* `visit_valid` — every `Visit` state is a valid path (`Valid`, list form);
* `runSeg_sound` — an accepted segment run from a stack satisfying the invariant ends in the
  stack `belowR g Qr` of its last leaf `Qr`; every leaf pending before is accepted by a chunk
  of the segment or is still pending;
* `rootCovered_sound` — segment chaining: the stop position of a segment is the packed prefix
  of its last leaf, `resume` at that position is the stack after that leaf (`resume_spec`), and
  the last segment ends in exhaustion, where nothing is pending (`advance_exhausted_inv`).
-/

@[expose] public section

namespace N101213RootSound

open N101213VM N101213Core

/-! ### Unfolding `verifyFrom`, `segOK`, `runSeg`, `segDone` -/

theorem verifyFrom_eq (env : Env) (st : State) (deps : List Key) (code : Code) :
    verifyFrom env st deps code =
      vmAccepted (runCode env env.geo code (VM.run st st [] deps)) := by
  cases env
  rfl

theorem segOK_eq (env : Env) (p q : ℕ) (seg : Seg) :
    segOK env p q seg = segDone env.bm q (runSeg env env.geo env.bm seg (resume env p)) := by
  cases env
  rfl

theorem runSeg_node (env : Env) (geo : Geo) (bm : ℕ) (a b : Seg) (rs : RS) :
    runSeg env geo bm (Seg.node a b) rs = runSeg env geo bm b (runSeg env geo bm a rs) := rfl

theorem runSeg_fail (env : Env) (geo : Geo) (bm : ℕ) : ∀ seg : Seg,
    runSeg env geo bm seg RS.fail = RS.fail
  | Seg.leaf _ _ => rfl
  | Seg.node a b => by rw [runSeg_node, runSeg_fail env geo bm a, runSeg_fail env geo bm b]

theorem runSeg_leaf (env : Env) (geo : Geo) (bm : ℕ) (deps : List Key) (code : Code)
    (stack : List Frame) (last : ℕ) :
    runSeg env geo bm (Seg.leaf deps code) (RS.pos stack last) =
      @Adv.rec (fun _ => RS) RS.fail RS.fail
        (fun stack' st pc =>
          @Bool.rec (fun _ => RS) RS.fail (RS.pos stack' pc)
            (vmAccepted (runCode env geo code (VM.run st st [] deps))))
        (advance bm WALK_FUEL stack) := rfl

/-- A leaf of a segment that returns a position advanced the search to a leaf and accepted its
chunk on the state of that leaf. -/
theorem runSeg_leaf_pos {env : Env} {geo : Geo} {bm : ℕ} {deps : List Key} {code : Code}
    {stack S' : List Frame} {last last' : ℕ}
    (h : runSeg env geo bm (Seg.leaf deps code) (RS.pos stack last) = RS.pos S' last') :
    ∃ st, advance bm WALK_FUEL stack = Adv.leaf S' st last' ∧
      vmAccepted (runCode env geo code (VM.run st st [] deps)) = true := by
  rw [runSeg_leaf] at h
  cases hadv : advance bm WALK_FUEL stack with
  | fail =>
    rw [hadv] at h
    exact RS.noConfusion h
  | exhausted =>
    rw [hadv] at h
    exact RS.noConfusion h
  | leaf stack' st pc =>
    rw [hadv] at h
    cases hv : vmAccepted (runCode env geo code (VM.run st st [] deps)) with
    | false =>
      have h' : @Bool.rec (fun _ => RS) RS.fail (RS.pos stack' pc)
          (vmAccepted (runCode env geo code (VM.run st st [] deps))) = RS.pos S' last' := h
      rw [hv] at h'
      exact RS.noConfusion h'
    | true =>
      have h' : @Bool.rec (fun _ => RS) RS.fail (RS.pos stack' pc)
          (vmAccepted (runCode env geo code (VM.run st st [] deps))) = RS.pos S' last' := h
      rw [hv] at h'
      have h'' : RS.pos stack' pc = RS.pos S' last' := h'
      injection h'' with h1 h2
      subst h1 h2
      exact ⟨st, rfl, hv⟩

theorem segDone_fail (bm q : ℕ) : segDone bm q RS.fail = false := rfl

/-- Stop position `0`: the search is exhausted. -/
theorem segDone_zero {bm : ℕ} {stack : List Frame} {last : ℕ}
    (h : segDone bm 0 (RS.pos stack last) = true) :
    advance bm WALK_FUEL stack = Adv.exhausted := by
  have h' : @Adv.rec (fun _ => Bool) false true (fun _ _ _ => false)
      (advance bm WALK_FUEL stack) = true := h
  cases hadv : advance bm WALK_FUEL stack with
  | fail =>
    rw [hadv] at h'
    exact Bool.noConfusion h'
  | exhausted => rfl
  | leaf _ _ _ =>
    rw [hadv] at h'
    exact Bool.noConfusion h'

/-- Stop position `q ≠ 0`: the last emitted leaf has packed prefix `q`. -/
theorem segDone_ne {bm q : ℕ} {stack : List Frame} {last : ℕ} (hq : Nat.beq q 0 = false)
    (h : segDone bm q (RS.pos stack last) = true) : last = q := by
  simp only [segDone, hq] at h
  exact Nat.eq_of_beq_eq_true h

theorem segDeps_leaf (deps : List Key) (code : Code) : segDeps (Seg.leaf deps code) = deps := rfl

theorem segDeps_node (a b : Seg) :
    segDeps (Seg.node a b) = appendKeys (segDeps a) (segDeps b) := rfl

theorem covered_append {P : Key → Prop} : ∀ {a b : List Key},
    BoxListCovered P (appendKeys a b) → BoxListCovered P a ∧ BoxListCovered P b
  | [], _, h => ⟨BoxListCovered.nil, h⟩
  | x :: a, b, h => by
    have h' : BoxListCovered P (x :: appendKeys a b) := h
    cases h' with
    | cons hx hrest =>
      obtain ⟨ha, hb⟩ := covered_append hrest
      exact ⟨BoxListCovered.cons hx ha, hb⟩

/-! ### Segments -/

/-- The leaf `Qr` (reversed prefix) has an accepted chunk on its search state, with covered
dependencies. -/
def LeafOK (env : Env) (Qr : List ℕ) : Prop :=
  ∃ deps code, verifyFrom env (stR env Qr) deps code = true ∧
    BoxListCovered (BoxCovered env) deps

section Main

variable {env : Env} {g : Grid} {k : ℕ}

/-- **Segments.** If `runSeg` on a segment, started from a stack satisfying the invariant,
returns a position, then that position is the packed prefix of a leaf `Qr`, the stack is
`belowR g Qr`, and every leaf that was pending is accepted by a chunk of the segment (on its
search state) or is still pending. -/
theorem runSeg_sound (hg : g.WF) (hT : RootTablesOK env g k) : ∀ (seg : Seg)
    (specs : List (List ℕ × List ℕ)) (last : ℕ) (S' : List Frame) (last' : ℕ),
    Inv g k specs → BoxListCovered (BoxCovered env) (segDeps seg) →
    runSeg env env.geo env.bm seg (RS.pos (toStack env k specs) last) = RS.pos S' last' →
    ∃ Qr : List ℕ, Qr.length = k ∧ PrefOK g Qr ∧ S' = toStack env k (belowR g Qr) ∧
      last' = packR Qr ∧ ∀ Q, Pending g k specs Q → LeafOK env Q ∨ Pending g k (belowR g Qr) Q
  | Seg.leaf deps code, specs, last, S', last', hinv, hdeps, h => by
    obtain ⟨st, hadv, hacc⟩ := runSeg_leaf_pos h
    obtain ⟨Qr, h1, h2, h3, h4, h5, h6⟩ := advance_leaf_inv hg hT hinv hadv
    refine ⟨Qr, h1, h2, h5, h4, fun Q hQ => ?_⟩
    rcases h6 Q hQ with rfl | hp
    · refine Or.inl ⟨deps, code, ?_, hdeps⟩
      rw [verifyFrom_eq, ← h3]
      exact hacc
    · exact Or.inr hp
  | Seg.node a b, specs, last, S', last', hinv, hdeps, h => by
    rw [segDeps_node] at hdeps
    obtain ⟨hda, hdb⟩ := covered_append hdeps
    rw [runSeg_node] at h
    cases hra : runSeg env env.geo env.bm a (RS.pos (toStack env k specs) last) with
    | fail =>
      rw [hra, runSeg_fail] at h
      exact RS.noConfusion h
    | pos S1 l1 =>
      rw [hra] at h
      obtain ⟨Q1, a1, a2, a3, -, a5⟩ := runSeg_sound hg hT a specs last S1 l1 hinv hda hra
      subst a3
      obtain ⟨Q2, b1, b2, b3, b4, b5⟩ :=
        runSeg_sound hg hT b (belowR g Q1) l1 S' last' (inv_belowR a2 (le_of_eq a1)) hdb h
      refine ⟨Q2, b1, b2, b3, b4, fun Q hQ => ?_⟩
      rcases a5 Q hQ with hok | hp
      · exact Or.inl hok
      · exact b5 Q hp

/-- **Segment chaining.** If accepted segments chain from position `p` to exhaustion and
`resume env p` is a stack satisfying the invariant, then every leaf pending in that stack has
an accepted chunk on its search state. -/
theorem rootCovered_sound (hg : g.WF) (hT : RootTablesOK env g k) {p : ℕ}
    (h : RootCovered env p) : ∀ (specs : List (List ℕ × List ℕ)) (last : ℕ), Inv g k specs →
      resume env p = RS.pos (toStack env k specs) last →
      ∀ Q, Pending g k specs Q → LeafOK env Q := by
  induction h with
  | last p seg h_ok h_deps =>
    intro specs last hinv hres Q hQ
    rw [segOK_eq, hres] at h_ok
    cases hr : runSeg env env.geo env.bm seg (RS.pos (toStack env k specs) last) with
    | fail =>
      rw [hr, segDone_fail] at h_ok
      exact Bool.noConfusion h_ok
    | pos S' last' =>
      rw [hr] at h_ok
      obtain ⟨Qr, h1, h2, h3, -, h5⟩ := runSeg_sound hg hT seg specs last S' last' hinv h_deps hr
      subst h3
      rcases h5 Q hQ with hok | hp
      · exact hok
      · exact absurd hp
          (advance_exhausted_inv hg hT (inv_belowR h2 (le_of_eq h1)) (segDone_zero h_ok) Q)
  | seg p q seg h_ok h_deps _ ih =>
    intro specs last hinv hres Q hQ
    rw [segOK_eq, hres] at h_ok
    cases hr : runSeg env env.geo env.bm seg (RS.pos (toStack env k specs) last) with
    | fail =>
      rw [hr, segDone_fail] at h_ok
      exact Bool.noConfusion h_ok
    | pos S' last' =>
      rw [hr] at h_ok
      obtain ⟨Qr, h1, h2, h3, h4, h5⟩ := runSeg_sound hg hT seg specs last S' last' hinv h_deps hr
      subst h3
      have hinv' : Inv g k (belowR g Qr) := inv_belowR h2 (le_of_eq h1)
      rcases h5 Q hQ with hok | hp
      · exact hok
      · cases hq : Nat.beq q 0 with
        | true =>
          have hq0 : q = 0 := Nat.eq_of_beq_eq_true hq
          subst hq0
          exact absurd hp (advance_exhausted_inv hg hT hinv' (segDone_zero h_ok) Q)
        | false =>
          have hl : last' = q := segDone_ne hq h_ok
          have hqne : packR Qr ≠ 0 := by
            rw [← h4, hl]
            intro h0
            rw [h0] at hq
            exact Bool.noConfusion hq
          have hres' : resume env q = RS.pos (toStack env k (belowR g Qr)) q := by
            rw [← hl, h4]
            exact resume_spec hT h1 h2 hqne
          exact ih (belowR g Qr) q hinv' hres' Q hp

/-! ### From `Visit` to valid paths -/

theorem card_filter_toFinset {L : List ℕ} (hL : L.Nodup) (p : ℕ → Prop) [DecidablePred p] :
    (L.toFinset.filter p).card = (L.filter fun w => decide (p w)).length := by
  rw [← List.toFinset_card_of_nodup (hL.filter _), List.toFinset_filter]
  exact congrArg Finset.card (Finset.filter_congr fun x _ => by simp)

theorem availR_nodup (g : Grid) (Pr : List ℕ) : (availR g Pr).Nodup :=
  (availR_pairwise g Pr).imp fun h => ne_of_lt h

theorem availR_toFinset_cons (g : Grid) (v : ℕ) (Pr : List ℕ) :
    (availR g (v :: Pr)).toFinset =
      (availR g Pr).toFinset.filter fun w => v < w ∧ PoolCompat g v w := by
  ext w
  rw [List.mem_toFinset, availR_cons, List.mem_filter, List.mem_filter, Finset.mem_filter,
    List.mem_toFinset]
  simp only [decide_eq_true_eq]
  exact and_assoc

/-- **Every state of the abstract search is a valid path.** A state `(P, avail)` of `Visit` on
the pool indices `Finset.range m` is the set of a reversed list `Qr` with `Valid g k Qr`, and
`avail` is the set of the candidates `availR g Qr`. -/
theorem visit_valid {P avail : Finset ℕ}
    (h : Visit (PoolCompat g) (poolMaps g) k (Finset.range (pool g).length) P avail) :
    ∃ Qr : List ℕ, Valid g k Qr ∧ Qr.toFinset = P ∧ (availR g Qr).toFinset = avail := by
  induction h with
  | root => exact ⟨[], trivial, rfl, List.toFinset_range _⟩
  | @child P avail v _ hv hguard hcount hsym ih =>
    obtain ⟨Qr, hval, rfl, rfl⟩ := ih
    have hnd : Qr.Nodup := (prefOK_pairwise hval.prefOK).imp fun h => ne_of_gt h
    have hcard : Qr.toFinset.card = Qr.length := List.toFinset_card_of_nodup hnd
    refine ⟨v :: Qr, ⟨hval, List.mem_toFinset.1 hv, ?_, ?_, hsym⟩, List.toFinset_cons, ?_⟩
    · rw [hcard, card_filter_toFinset (availR_nodup g Qr)] at hguard
      exact hguard
    · rw [hcard, ← availR_toFinset_cons,
        List.toFinset_card_of_nodup (availR_nodup g (v :: Qr))] at hcount
      exact hcount
    · exact availR_toFinset_cons g v Qr

/-- Every state `(P, avail)` of the abstract search with `|P| = k` is the set of a valid path
`Qr` of length `k` (strictly decreasing as a reversed list). All suffixes of `Qr` (the earlier
states of the search) are valid paths as well (`Valid.suffix`). -/
theorem visit_leaf_path {P avail : Finset ℕ}
    (h : Visit (PoolCompat g) (poolMaps g) k (Finset.range (pool g).length) P avail)
    (hcard : P.card = k) :
    ∃ Qr : List ℕ, Valid g k Qr ∧ Qr.length = k ∧ Qr.toFinset = P ∧ Qr.Pairwise (· > ·) := by
  obtain ⟨Qr, hval, hQP, -⟩ := visit_valid h
  have hpw := prefOK_pairwise hval.prefOK
  refine ⟨Qr, hval, ?_, hQP, hpw⟩
  rw [← hcard, ← hQP]
  exact (List.toFinset_card_of_nodup (hpw.imp fun h => ne_of_gt h)).symm

/-- The set `P` of a state of the abstract search consists of pool indices in range. -/
theorem visit_subset_range {P avail : Finset ℕ}
    (h : Visit (PoolCompat g) (poolMaps g) k (Finset.range (pool g).length) P avail) :
    P ⊆ Finset.range (pool g).length := by
  obtain ⟨Qr, hval, rfl, -⟩ := visit_valid h
  intro v hv
  exact Finset.mem_range.2 (prefOK_mem_lt hval.prefOK v (List.mem_toFinset.1 hv))

/-! ### The main statement -/

/-- **Soundness of the root layer, path form.** If the program of `env` is accepted and the
tables of `env` encode the grid `g` with `k` free points, every valid path `Qr` of length `k`
has an accepted chunk on its search state `stR env Qr`, with covered dependencies. -/
theorem programAccepted_paths (hg : g.WF) (hT : RootTablesOK env g k)
    (h : ProgramAccepted env) {Qr : List ℕ} (hval : Valid g k Qr) (hlen : Qr.length = k) :
    LeafOK env Qr := by
  have hk := hT.k_pos
  obtain ⟨u, hu⟩ := suffix_extend (a := []) (q := Qr) List.nil_suffix
    (by rw [List.length_nil, hlen]; exact hk)
  have hpend : Pending g k [([], availR g [])] Qr :=
    ⟨hval, hlen, ([], availR g []), List.mem_cons_self, u, (Valid.suffix hu hval).2.1, hu⟩
  have hinv : Inv g k [([], availR g [])] :=
    Or.inr ⟨[], availR g [], rfl, trivial, hk, List.suffix_refl _⟩
  exact rootCovered_sound hg hT h [([], availR g [])] 0 hinv (resume_root hT) Qr hpend

/-- **Soundness of the root layer.** If the program of `env` is accepted and the tables of
`env` encode the grid `g` with `k` free points, then for every state `(P, avail)` of the
abstract pruned search with `|P| = k` there is a chunk `(deps, code)` that is accepted on the
leaf box `leafState env P` and whose dependency keys are covered. -/
theorem programAccepted_leaves (hg : g.WF) (hT : RootTablesOK env g k)
    (h : ProgramAccepted env) : ∀ P avail : Finset ℕ,
    Visit (PoolCompat g) (poolMaps g) k (Finset.range (pool g).length) P avail → P.card = k →
      ∃ deps code, verifyFrom env (leafState env P) deps code = true ∧
        BoxListCovered (BoxCovered env) deps := by
  intro P avail hvis hcard
  obtain ⟨Qr, hval, hlen, rfl, hpw⟩ := visit_leaf_path hvis hcard
  obtain ⟨deps, code, hok, hdeps⟩ := programAccepted_paths hg hT h hval hlen
  rw [stR_eq_leafState env hpw (hlen ▸ hT.k_le)] at hok
  exact ⟨deps, code, hok, hdeps⟩

end Main

end N101213RootSound
