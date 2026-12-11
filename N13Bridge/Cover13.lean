module

public import N13Bridge.Tables13
public import N101213Sound.CoreBody
public import N101213RootSound.Inst13
public import N13Cert.Main

/-!
# `N13Bridge.Cover13`: the `n = 13` covering from leaves and closed prefixes

Milestone M5c-pre: the part of the `n = 13` bridge that does not depend on the Lean root layer
of the core-table mode (ISA 6.5).

The root layer of `n = 13` visits the states of the pruned search `Visit` on the 30 pool
indices. A state `P` with `|P| = 11` is either

* **a leaf** (`LeafAccepted13 P`): a chunk is accepted on the raw leaf box `leafState env13 P`,
  with covered dependencies; or
* **inside a closed prefix** (`CoreClosed13 P`): `P` contains the image `g_t(Q)` of a core `Q`
  (a set of pool indices) under the identity or one of the three maps `poolMaps grid13`, and
  the cell list of `Q` is a refuted core (`N101213Core.CoreRefuted`).

`cover13_of_rootLayer` turns the statement "every size-11 `Visit` state is one or the other"
into the covering hypothesis `Cover13` of `N13Cert.n13_conditional`; `n13_of_rootLayer` is the
resulting conditional theorem. The two disjuncts are closed by

* `leafChunk_closed13` — chunk soundness (`N101213Sound.rootBox_closed` with `chunkTables13`
  and `rootTablesOK13`), and
* `coreClosed13_closed` — `N101213Core.boxClosed_of_core_finset` (restriction and transport).

`coreRefuted13_of_stEmpty`, `coreRefuted13_of_goodR`, `coreRefuted13_of_accepted` produce the
`CoreRefuted` hypothesis from the VM side: an empty core state, the refutation invariant at
the start of a core body, or an accepted word list of the existing step function.
-/

@[expose] public section

namespace N13Bridge

open N101213Core N101213VM N101213Sound N101213RootSound N13Cert Erdos103

/-- `((env13.geo.L : ℕ) : ℤ) ≤ grid13.L` (they are equal). -/
theorem env13_L_le : ((env13.geo.L : ℕ) : ℤ) ≤ grid13.L := le_of_eq env13_L

/-- The scalars of `env13` against the grid unit `grid13.U = U13`. -/
theorem scalars13 : Scalars env13 grid13.U := chunkTables13.scalars

/-- **Chunk side for `n = 13`**: an accepted chunk with covered dependencies on the raw leaf box
of an 11-set `P` of pool indices closes the root box of the cells of `P`. -/
theorem leafChunk_closed13 : ∀ P : Finset ℕ, P ⊆ Finset.range 30 → P.card = 11 →
    ∀ deps code, verifyFrom env13 (leafState env13 P) deps code = true →
    BoxListCovered (BoxCovered env13) deps →
    ∀ C : List ℕ, C.Pairwise (· < ·) → C.toFinset = P.image (poolCell grid13) →
      BoxClosed (k := 11) U13 z13 S13 (rootBox grid13 C) :=
  fun _ hsub hcard _ _ h hd _ hC hCP =>
    rootBox_closed chunkTables13 rootTablesOK13
      (fun v hv => by rw [pool13_length]; exact Finset.mem_range.mp (hsub hv)) hcard h hd hC hCP

/-- The leaf `P` of the root layer has an accepted chunk with covered dependencies. -/
def LeafAccepted13 (P : Finset ℕ) : Prop :=
  ∃ deps code, verifyFrom env13 (leafState env13 P) deps code = true ∧
    BoxListCovered (BoxCovered env13) deps

/-- `P` contains the image `g_t(Q)` of a refuted core `Q` of pool indices (`g_t` the identity
or one of `poolMaps grid13`). -/
def CoreClosed13 (P : Finset ℕ) : Prop :=
  ∃ (Q : Finset ℕ) (gt : ℕ → ℕ), (∀ v ∈ Q, v < 30) ∧ (gt = id ∨ gt ∈ poolMaps grid13) ∧
    Q.image gt ⊆ P ∧ CoreRefuted grid13 ((Q.sort (· ≤ ·)).map (poolCell grid13))

/-- **Closed prefixes for `n = 13`**: a set of at most 11 pool indices that contains the image
of a refuted core has a `BoxClosed` root box. -/
theorem coreClosed13_closed {P : Finset ℕ} (hcard : P.card ≤ 11) (h : CoreClosed13 P)
    {C : List ℕ} (hC : C.Pairwise (· < ·)) (hCP : C.toFinset = P.image (poolCell grid13)) :
    BoxClosed (k := 11) U13 z13 S13 (rootBox grid13 C) := by
  obtain ⟨Q, gt, hQ, hgt, hsub, href⟩ := h
  exact boxClosed_of_core_finset (k := 11) grid13_wf S13 cutoff13
    (fun v hv => by rw [pool13_length]; exact hQ v hv) href hgt hcard hsub hC hCP

/-- **Covering for `n = 13`** from a root layer in which every size-11 state of the pruned
search is an accepted leaf or lies in a closed prefix. -/
theorem cover13_of_rootLayer
    (h : ∀ P avail : Finset ℕ,
      Visit (PoolCompat grid13) (poolMaps grid13) 11 (Finset.range 30) P avail → P.card = 11 →
        LeafAccepted13 P ∨ CoreClosed13 P) : Cover13 :=
  cover13_of_visit fun P avail hvis hcard C hC hCP => by
    rcases h P avail hvis hcard with ⟨deps, code, hok, hd⟩ | hcore
    · have hsub : P ⊆ Finset.range 30 := by
        have h' := visit_subset_range (g := grid13) (k := 11) (pool13_length ▸ hvis)
        rwa [pool13_length] at h'
      exact leafChunk_closed13 P hsub hcard deps code hok hd C hC hCP
    · exact coreClosed13_closed hcard.le hcore hC hCP

/-- **Conditional theorem for `n = 13`**: the conclusion of `N13Cert.n13_conditional` from the
root-layer statement of `cover13_of_rootLayer`. -/
theorem n13_of_rootLayer
    (h : ∀ P avail : Finset ℕ,
      Visit (PoolCompat grid13) (poolMaps grid13) 11 (Finset.range 30) P avail → P.card = 11 →
        LeafAccepted13 P ∨ CoreClosed13 P) :
    (∃ z : ℝ, P13 z = 0 ∧ 993 / 100 ≤ z ∧ z ≤ 994 / 100 ∧
      (∀ w : ℝ, 993 / 100 ≤ w → w ≤ 994 / 100 → P13 w = 0 → w = z) ∧
      minDiam 13 = Real.sqrt z) ∧ Erdos103.h 13 = 1 :=
  n13_conditional (cover13_of_rootLayer h)

/-! ### From the VM side to `CoreRefuted` -/

/-- An empty core state gives a refuted core: `st` agrees with the core box of `Q` on its first
`Q.card + 2` slots and no configuration with the pair bounds of `n = 13` lies in them. -/
theorem coreRefuted13_of_stEmpty {Q : Finset ℕ} (hQ : ∀ v ∈ Q, v < 30) (hq0 : 0 < Q.card)
    (hq : Q.card ≤ 14) {st : State}
    (hst : ∀ i, i < Q.card + 2 → getFast st i = leafSlot env13 Q i)
    (hempty : StEmpty (coreGeo env13 Q.card) st) :
    CoreRefuted grid13 ((Q.sort (· ≤ ·)).map (poolCell grid13)) :=
  coreRefuted_of_stEmpty scalars13 rootTablesOK13 env13_L_le
    (fun v hv => by rw [pool13_length]; exact hQ v hv) hq0 hq hst hempty

/-- The refutation invariant at the start of the body of core `Q` gives a refuted core. -/
theorem coreRefuted13_of_goodR {Q : Finset ℕ} (hQ : ∀ v ∈ Q, v < 30) (hq0 : 0 < Q.card)
    (hq : Q.card ≤ 14) {st : State}
    (hst : ∀ i, i < Q.card + 2 → getFast st i = leafSlot env13 Q i) {stack : List State}
    {deps : List Key} (hg : GoodR (coreGeo env13 Q.card) (VM.run st st stack deps)) :
    CoreRefuted grid13 ((Q.sort (· ≤ ·)).map (poolCell grid13)) :=
  coreRefuted13_of_stEmpty hQ hq0 hq hst (stEmpty_of_goodR hg)

/-- An accepted list of refutation words of the existing step function, run on the core box
`leafState env13 Q` with `Q.card + 2` points, gives a refuted core. -/
theorem coreRefuted13_of_accepted {Q : Finset ℕ} (hQ : ∀ v ∈ Q, v < 30) (hq0 : 0 < Q.card)
    (hq : Q.card ≤ 14) {deps : List Key} {ws : List ℕ}
    (hops : ∀ w ∈ ws, RefOp (Nat.mod w 8))
    (h : vmAccepted (ws.foldl (vmStep env13 (coreGeo env13 Q.card))
      (VM.run (leafState env13 Q) (leafState env13 Q) [] deps)) = true) :
    CoreRefuted grid13 ((Q.sort (· ≤ ·)).map (poolCell grid13)) :=
  coreRefuted_of_accepted scalars13 rootTablesOK13 env13_L_le
    (fun v hv => by rw [pool13_length]; exact hQ v hv) hq0 hq hops h

end N13Bridge
