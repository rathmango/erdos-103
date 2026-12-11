module

public import N101213CoreRootSound.Resume
public import N101213RootSound.Main

/-!
# `N101213CoreRootSound.Main`: soundness of the core-table root layer

`coreProgramAccepted_leaves`: if the tables of `env` encode the grid `g` with `k` free points
(`RootTablesOK`, the predicate of the leaf-chunk root layer) and the core-table program is
accepted (`N101213CoreVM.CoreProgramAccepted env tab`), then every state `(P, avail)` of the
abstract pruned search `Visit` with `|P| = k` is

* **a leaf**: some chunk `(deps, code)` is accepted on the raw leaf box `leafState env P`, with
  covered dependencies; or
* **inside a closed prefix**: some core of the table with `coreOK env core = true` has the
  image of its cell indices, under the identity or one of `poolMaps g`, inside `P`.

Proof: a valid path `Qr` of length `k` (`visit_leaf_path`) is pending in the start stack.
Each item of a segment continues the search to the next event (`cevent_inv`): a `leaf` item
discharges the emitted leaf by its chunk, a `close` item discharges every pending leaf that
runs through the closed prefix (`ClosedBy` is monotone, and the prefix is a suffix of the
reversed path); every other pending leaf stays pending. Segments chain through `cresume`
(`cresume_spec`), and at exhaustion nothing is pending.

Not used: the hold of ISA 6.6 (`holdOk`, the `hold` component of `CRS`, `h` and `h'` of a
segment), the `mask` field of a word and the masks of the frames, the word `w` of an item
other than as the argument of `cadvance`, the fuel bound, and the stored sizes of the tree.
-/

@[expose] public section

namespace N101213CoreRootSound

open N101213VM N101213CoreVM N101213RootSound N101213Core

/-! ### Unfolding `csegOK`, `runCSeg`, `csegDone` -/

theorem csegOK_eq (env : Env) (tab : CoreTab) (p h q h' : ℕ) (seg : CSeg) :
    csegOK env tab p h q h' seg =
      @Option.rec (List CFrame) (fun _ => Bool) false
        (fun stack => csegDone env.bm tab.tm tab.tree q h'
          (runCSeg env env.geo env.bm tab.tm tab.tree seg (CRS.pos stack p h)))
        (cresume env tab.tm p) := by
  cases env
  cases tab
  rfl

theorem runCSeg_node (env : Env) (geo : Geo) (bm tm : ℕ) (tree : CoreTree) (a b : CSeg)
    (rs : CRS) : runCSeg env geo bm tm tree (CSeg.node a b) rs =
      runCSeg env geo bm tm tree b (runCSeg env geo bm tm tree a rs) := rfl

theorem runCSeg_close (env : Env) (geo : Geo) (bm tm : ℕ) (tree : CoreTree) (w : ℕ) (rs : CRS) :
    runCSeg env geo bm tm tree (CSeg.close w) rs = runClose bm tm tree w rs := rfl

theorem runCSeg_leaf (env : Env) (geo : Geo) (bm tm : ℕ) (tree : CoreTree) (w : ℕ)
    (deps : List Key) (code : Code) (rs : CRS) :
    runCSeg env geo bm tm tree (CSeg.leaf w deps code) rs =
      runLeaf env geo bm tm tree w deps code rs := rfl

theorem runCSeg_fail (env : Env) (geo : Geo) (bm tm : ℕ) (tree : CoreTree) : ∀ seg : CSeg,
    runCSeg env geo bm tm tree seg CRS.fail = CRS.fail
  | CSeg.close _ => rfl
  | CSeg.leaf _ _ _ => rfl
  | CSeg.node a b => by
    rw [runCSeg_node, runCSeg_fail env geo bm tm tree a, runCSeg_fail env geo bm tm tree b]

/-- A `close` item that returns a position advanced the search to a close event. -/
theorem runClose_pos {bm tm : ℕ} {tree : CoreTree} {w : ℕ} {stack S' : List CFrame}
    {last hold last' hold' : ℕ}
    (h : runClose bm tm tree w (CRS.pos stack last hold) = CRS.pos S' last' hold') :
    cadvance bm tm tree w WALK_FUEL stack = CAdv.closed S' last' := by
  have h' : bsel (holdOk hold w)
      (@CAdv.rec (fun _ => CRS) CRS.fail CRS.fail (fun _ _ _ => CRS.fail)
        (fun stack' pos => CRS.pos stack' pos 0) (cadvance bm tm tree w WALK_FUEL stack))
      CRS.fail = CRS.pos S' last' hold' := h
  cases hh : holdOk hold w
  · rw [hh, bsel_false] at h'
    exact CRS.noConfusion h'
  · rw [hh, bsel_true] at h'
    cases hadv : cadvance bm tm tree w WALK_FUEL stack with
    | fail =>
      rw [hadv] at h'
      exact CRS.noConfusion h'
    | exhausted =>
      rw [hadv] at h'
      exact CRS.noConfusion h'
    | leaf _ _ _ =>
      rw [hadv] at h'
      exact CRS.noConfusion h'
    | closed stack' pos =>
      rw [hadv] at h'
      have h'' : CRS.pos stack' pos 0 = CRS.pos S' last' hold' := h'
      injection h'' with h1 h2 h3
      subst h1 h2
      rfl

/-- A `leaf` item that returns a position advanced the search to a leaf event and accepted
its chunk on the state of that leaf. -/
theorem runLeaf_pos {env : Env} {geo : Geo} {bm tm : ℕ} {tree : CoreTree} {w : ℕ}
    {deps : List Key} {code : Code} {stack S' : List CFrame} {last hold last' hold' : ℕ}
    (h : runLeaf env geo bm tm tree w deps code (CRS.pos stack last hold) =
      CRS.pos S' last' hold') :
    ∃ st, cadvance bm tm tree w WALK_FUEL stack = CAdv.leaf S' st last' ∧
      vmAccepted (runCode env geo code (VM.run st st [] deps)) = true := by
  have h' : bsel (holdOk hold w)
      (@CAdv.rec (fun _ => CRS) CRS.fail CRS.fail
        (fun stack' st pos =>
          bsel (vmAccepted (runCode env geo code (VM.run st st [] deps)))
            (CRS.pos stack' pos (w + 1)) CRS.fail)
        (fun _ _ => CRS.fail) (cadvance bm tm tree w WALK_FUEL stack))
      CRS.fail = CRS.pos S' last' hold' := h
  cases hh : holdOk hold w
  · rw [hh, bsel_false] at h'
    exact CRS.noConfusion h'
  · rw [hh, bsel_true] at h'
    cases hadv : cadvance bm tm tree w WALK_FUEL stack with
    | fail =>
      rw [hadv] at h'
      exact CRS.noConfusion h'
    | exhausted =>
      rw [hadv] at h'
      exact CRS.noConfusion h'
    | closed _ _ =>
      rw [hadv] at h'
      exact CRS.noConfusion h'
    | leaf stack' st pos =>
      rw [hadv] at h'
      have h2 : bsel (vmAccepted (runCode env geo code (VM.run st st [] deps)))
          (CRS.pos stack' pos (w + 1)) CRS.fail = CRS.pos S' last' hold' := h'
      cases hv : vmAccepted (runCode env geo code (VM.run st st [] deps))
      · rw [hv, bsel_false] at h2
        exact CRS.noConfusion h2
      · rw [hv, bsel_true] at h2
        injection h2 with h3 h4 h5
        subst h3 h4
        exact ⟨st, rfl, hv⟩

theorem csegDone_fail (bm tm : ℕ) (tree : CoreTree) (q h' : ℕ) :
    csegDone bm tm tree q h' CRS.fail = false := rfl

/-- Stop position `0`: the search is exhausted without a further event. -/
theorem csegDone_zero {bm tm : ℕ} {tree : CoreTree} {h' : ℕ} {stack : List CFrame}
    {last hold : ℕ} (h : csegDone bm tm tree 0 h' (CRS.pos stack last hold) = true) :
    cadvance bm tm tree 0 WALK_FUEL stack = CAdv.exhausted := by
  have h1 : band (Nat.ble hold 1) (band (Nat.beq h' 0)
      (@CAdv.rec (fun _ => Bool) false true (fun _ _ _ => false) (fun _ _ => false)
        (cadvance bm tm tree 0 WALK_FUEL stack))) = true := h
  have h2 := (band_true (band_true h1).2).2
  cases hadv : cadvance bm tm tree 0 WALK_FUEL stack with
  | fail =>
    rw [hadv] at h2
    exact Bool.noConfusion h2
  | exhausted => rfl
  | leaf _ _ _ =>
    rw [hadv] at h2
    exact Bool.noConfusion h2
  | closed _ _ =>
    rw [hadv] at h2
    exact Bool.noConfusion h2

/-- Stop position `q ≠ 0`: the last event has position `q`. -/
theorem csegDone_ne {bm tm : ℕ} {tree : CoreTree} {q h' : ℕ} {stack : List CFrame}
    {last hold : ℕ} (hq : Nat.beq q 0 = false)
    (h : csegDone bm tm tree q h' (CRS.pos stack last hold) = true) : last = q := by
  have h1 : (match Nat.beq q 0 with
      | true => band (Nat.ble hold 1) (band (Nat.beq h' 0)
          (@CAdv.rec (fun _ => Bool) false true (fun _ _ _ => false) (fun _ _ => false)
            (cadvance bm tm tree 0 WALK_FUEL stack)))
      | false => band (Nat.beq last q) (Nat.beq hold h')) = true := h
  rw [hq] at h1
  have h2 : band (Nat.beq last q) (Nat.beq hold h') = true := h1
  exact Nat.eq_of_beq_eq_true (band_true h2).1

theorem csegDeps_close (w : ℕ) : csegDeps (CSeg.close w) = [] := rfl

theorem csegDeps_leaf (w : ℕ) (deps : List Key) (code : Code) :
    csegDeps (CSeg.leaf w deps code) = deps := rfl

theorem csegDeps_node (a b : CSeg) :
    csegDeps (CSeg.node a b) = appendKeys (csegDeps a) (csegDeps b) := rfl

/-! ### Segments -/

/-- The leaf `Q` (reversed path) is discharged: it has an accepted chunk on its search state,
with covered dependencies, or its cells contain the image of a refuted core. -/
def Done (env : Env) (g : Grid) (Q : List ℕ) : Prop :=
  LeafOK env Q ∨ ClosedBy env g Q.toFinset

theorem toFinset_subset_of_suffix {a q : List ℕ} (h : a <:+ q) : a.toFinset ⊆ q.toFinset :=
  fun _ hx => List.mem_toFinset.2 (h.subset (List.mem_toFinset.1 hx))

section Main

variable {env : Env} {g : Grid} {k : ℕ}

/-- **Segments.** If `runCSeg` on a segment, started from a stack satisfying the invariant,
returns a position, then that position is the position of an event at a prefix `Qr` with
`1 ≤ |Qr| ≤ k`, the frames of the stack are `belowR g Qr`, and every leaf that was pending is
discharged by an item of the segment or is still pending. -/
theorem runCSeg_sound (hg : g.WF) (hT : RootTablesOK env g k) {tm : ℕ} {tree : CoreTree}
    (hR : TreeRefuted env tree) : ∀ (seg : CSeg) (specs : List (List ℕ × List ℕ))
    (S : List CFrame) (last hold : ℕ) (S' : List CFrame) (last' hold' : ℕ),
    Inv g k specs → Frames env k S specs → BoxListCovered (BoxCovered env) (csegDeps seg) →
    runCSeg env env.geo env.bm tm tree seg (CRS.pos S last hold) = CRS.pos S' last' hold' →
    ∃ Qr : List ℕ, 0 < Qr.length ∧ Qr.length ≤ k ∧ PrefOK g Qr ∧
      Frames env k S' (belowR g Qr) ∧ last' = packR Qr * 16 + Qr.length ∧
      ∀ Q, Pending g k specs Q → Done env g Q ∨ Pending g k (belowR g Qr) Q
  | CSeg.close w, specs, S, last, hold, S', last', hold', hinv, hS, _, h => by
    rw [runCSeg_close] at h
    obtain ⟨specs1, hpend1, -, hpost⟩ :=
      cevent_inv hg hT hR hinv hS (cadvance_closed (runClose_pos h))
    obtain ⟨Qr, h1, h2, h3, h4, h5, h6, h7⟩ := hpost
    refine ⟨Qr, h1, h2, h3, h5, h4, fun Q hQ => ?_⟩
    rcases h7 Q (hpend1 Q hQ) with hsuf | hp
    · exact Or.inl (Or.inr (h6.mono (toFinset_subset_of_suffix hsuf)))
    · exact Or.inr hp
  | CSeg.leaf w deps code, specs, S, last, hold, S', last', hold', hinv, hS, hdeps, h => by
    rw [runCSeg_leaf] at h
    obtain ⟨st, hadv, hacc⟩ := runLeaf_pos h
    obtain ⟨specs1, hpend1, -, hpost⟩ := cevent_inv hg hT hR hinv hS (cadvance_leaf hadv)
    obtain ⟨Qr, h1, h2, h3, h4, h5, h6⟩ := hpost
    refine ⟨Qr, by rw [h1]; exact hT.k_pos, le_of_eq h1, h2, h5, h4, fun Q hQ => ?_⟩
    rcases h6 Q (hpend1 Q hQ) with rfl | hp
    · refine Or.inl (Or.inl ⟨deps, code, ?_, hdeps⟩)
      rw [verifyFrom_eq, ← h3]
      exact hacc
    · exact Or.inr hp
  | CSeg.node a b, specs, S, last, hold, S', last', hold', hinv, hS, hdeps, h => by
    rw [csegDeps_node] at hdeps
    obtain ⟨hda, hdb⟩ := covered_append hdeps
    rw [runCSeg_node] at h
    cases hra : runCSeg env env.geo env.bm tm tree a (CRS.pos S last hold) with
    | fail =>
      rw [hra, runCSeg_fail] at h
      exact CRS.noConfusion h
    | pos S1 l1 hold1 =>
      rw [hra] at h
      obtain ⟨Q1, a1, a2, a3, a4, -, a6⟩ :=
        runCSeg_sound hg hT hR a specs S last hold S1 l1 hold1 hinv hS hda hra
      obtain ⟨Q2, b1, b2, b3, b4, b5, b6⟩ :=
        runCSeg_sound hg hT hR b (belowR g Q1) S1 l1 hold1 S' last' hold' (inv_belowR a3 a2) a4
          hdb h
      refine ⟨Q2, b1, b2, b3, b4, b5, fun Q hQ => ?_⟩
      rcases a6 Q hQ with hok | hp
      · exact Or.inl hok
      · exact b6 Q hp

/-- **Segment chaining.** If accepted segments chain from position `p` to exhaustion, every
core of the table is refuted, and `cresume env tab.tm p` is a stack satisfying the invariant,
then every leaf pending in that stack is discharged. -/
theorem cRootCovered_sound (hg : g.WF) (hT : RootTablesOK env g k) {tab : CoreTab}
    (hR : TreeRefuted env tab.tree) {p h0 : ℕ} (hc : CRootCovered env tab p h0) :
    ∀ (specs : List (List ℕ × List ℕ)) (S : List CFrame), Inv g k specs →
      cresume env tab.tm p = some S → Frames env k S specs →
      ∀ Q, Pending g k specs Q → Done env g Q := by
  have hexh : ∀ {Qr : List ℕ} {S' : List CFrame}, Qr.length ≤ k → PrefOK g Qr →
      Frames env k S' (belowR g Qr) →
      cadvance env.bm tab.tm tab.tree 0 WALK_FUEL S' = CAdv.exhausted →
      ∀ Q, ¬ Pending g k (belowR g Qr) Q := by
    intro Qr S' h2 h3 h4 hadv Q hp
    obtain ⟨specs1, hpend1, hnil, -⟩ :=
      cevent_inv hg hT hR (inv_belowR h3 h2) h4 (cadvance_exhausted hadv)
    have hp1 := hpend1 Q hp
    rw [hnil rfl] at hp1
    exact not_pending_nil g k Q hp1
  induction hc with
  | last p h seg h_ok h_deps =>
    intro specs S hinv hres hS Q hQ
    rw [csegOK_eq, hres] at h_ok
    have h_ok' : csegDone env.bm tab.tm tab.tree 0 0
        (runCSeg env env.geo env.bm tab.tm tab.tree seg (CRS.pos S p h)) = true := h_ok
    cases hr : runCSeg env env.geo env.bm tab.tm tab.tree seg (CRS.pos S p h) with
    | fail =>
      rw [hr, csegDone_fail] at h_ok'
      exact Bool.noConfusion h_ok'
    | pos S' last' hold' =>
      rw [hr] at h_ok'
      obtain ⟨Qr, -, h2, h3, h4, -, h6⟩ :=
        runCSeg_sound hg hT hR seg specs S p h S' last' hold' hinv hS h_deps hr
      rcases h6 Q hQ with hok | hp
      · exact hok
      · exact absurd hp (hexh h2 h3 h4 (csegDone_zero h_ok') Q)
  | seg p h q h' seg h_ok h_deps _ ih =>
    intro specs S hinv hres hS Q hQ
    rw [csegOK_eq, hres] at h_ok
    have h_ok' : csegDone env.bm tab.tm tab.tree q h'
        (runCSeg env env.geo env.bm tab.tm tab.tree seg (CRS.pos S p h)) = true := h_ok
    cases hr : runCSeg env env.geo env.bm tab.tm tab.tree seg (CRS.pos S p h) with
    | fail =>
      rw [hr, csegDone_fail] at h_ok'
      exact Bool.noConfusion h_ok'
    | pos S' last' hold' =>
      rw [hr] at h_ok'
      obtain ⟨Qr, h1, h2, h3, h4, h5, h6⟩ :=
        runCSeg_sound hg hT hR seg specs S p h S' last' hold' hinv hS h_deps hr
      rcases h6 Q hQ with hok | hp
      · exact hok
      · cases hq : Nat.beq q 0 with
        | true =>
          have hq0 : q = 0 := Nat.eq_of_beq_eq_true hq
          subst hq0
          exact absurd hp (hexh h2 h3 h4 (csegDone_zero h_ok') Q)
        | false =>
          have hl : last' = q := csegDone_ne hq h_ok'
          obtain ⟨S2, hS2, hF2⟩ := cresume_spec hT tab.tm h1 h2 h3
          rw [← h5, hl] at hS2
          exact ih (belowR g Qr) S2 (inv_belowR h3 h2) hS2 hF2 Q hp

/-! ### The main statement -/

/-- **Soundness of the core-table root layer, path form.** If the core-table program of `env`
is accepted and the tables of `env` encode the grid `g` with `k` free points, every valid path
`Qr` of length `k` has an accepted chunk on its search state `stR env Qr` with covered
dependencies, or its cells contain the image of a refuted core. -/
theorem coreProgramAccepted_paths (hg : g.WF) (hT : RootTablesOK env g k) {tab : CoreTab}
    (hacc : CoreProgramAccepted env tab) {Qr : List ℕ} (hval : Valid g k Qr)
    (hlen : Qr.length = k) : Done env g Qr := by
  have hR : TreeRefuted env tab.tree := hacc.1
  have hc : CRootCovered env tab 0 0 := hacc.2
  have hk := hT.k_pos
  obtain ⟨u, hu⟩ := suffix_extend (a := []) (q := Qr) List.nil_suffix
    (by rw [List.length_nil, hlen]; exact hk)
  have hpend : Pending g k [([], availR g [])] Qr :=
    ⟨hval, hlen, ([], availR g []), List.mem_cons_self, u, (Valid.suffix hu hval).2.1, hu⟩
  have hinv : Inv g k [([], availR g [])] :=
    Or.inr ⟨[], availR g [], rfl, trivial, hk, List.suffix_refl _⟩
  obtain ⟨S, hS1, hS2⟩ := cresume_root (g := g) hT tab.tm
  exact cRootCovered_sound hg hT hR hc [([], availR g [])] S hinv hS1 hS2 Qr hpend

/-- **Soundness of the core-table root layer.** If the core-table program of `env` is accepted
and the tables of `env` encode the grid `g` with `k` free points, then every state
`(P, avail)` of the abstract pruned search with `|P| = k` has a chunk `(deps, code)` that is
accepted on the leaf box `leafState env P` and whose dependency keys are covered, or `P`
contains the image, under the identity or one of the maps `poolMaps g`, of the cell indices
of a core with `coreOK env core = true`. -/
theorem coreProgramAccepted_leaves {env : Env} {g : Grid} {k : ℕ} {tab : CoreTab} (hg : g.WF)
    (hT : RootTablesOK env g k) (hacc : CoreProgramAccepted env tab) :
    ∀ P avail : Finset ℕ,
      Visit (PoolCompat g) (poolMaps g) k (Finset.range (pool g).length) P avail → P.card = k →
        (∃ deps code, verifyFrom env (leafState env P) deps code = true ∧
          BoxListCovered (BoxCovered env) deps) ∨
        ∃ (core : Core) (gt : ℕ → ℕ), coreOK env core = true ∧
          (gt = id ∨ gt ∈ poolMaps g) ∧ (core.cells.map Cell.idx).toFinset.image gt ⊆ P := by
  intro P avail hvis hcard
  obtain ⟨Qr, hval, hlen, rfl, hpw⟩ := visit_leaf_path hvis hcard
  rcases coreProgramAccepted_paths hg hT hacc hval hlen with ⟨deps, code, hok, hdeps⟩ | hcl
  · rw [stR_eq_leafState env hpw (hlen ▸ hT.k_le)] at hok
    exact Or.inl ⟨deps, code, hok, hdeps⟩
  · exact Or.inr hcl

end Main

end N101213CoreRootSound
