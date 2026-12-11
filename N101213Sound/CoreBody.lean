module

public import N101213Sound.Refute
public import N101213Sound.Decode
public import N101213Core.CoreClosure

/-!
# `N101213Sound.CoreBody`: from an empty VM core state to a refuted core

Milestone M5c-pre. Not imported by the root module `N101213Sound`; import this file directly.

A core of the core table (ISA 4.10) is a set `Q` of `q` pool indices; its core box has the two
anchors in slots `0`, `1` and the VM boxes of the pool cells of `Q`, increasing, in slots
`2 … q + 1`. These are the first `q + 2` slots of `N101213RootSound.leafState env Q`. The core
body runs with the pair bounds of the size (`U2`, `L` of `env.geo`) on `q + 2` points:
`coreGeo env q = ⟨q + 2, env.geo.U2, env.geo.L⟩`.

* `coreEnv env q` — the environment `env` with `k := q` and `geo.n := q + 2` (everything else
  unchanged); `Scalars.core`, `RootTablesOK.core`: the scalar and root-table facts carry over
  for `0 < q ≤ 14`.
* `coreRefuted_of_stEmpty` — **decode**: if a state `st` agrees with the core box of `Q` on its
  first `q + 2` slots and `StEmpty (coreGeo env q) st` holds (no configuration with the pair
  bounds lies in those slots), then the cell list of `Q` is `CoreRefuted`.
* `coreRefuted_of_goodR` — the same from the refutation invariant at the start state
  `VM.run st st [] deps`; `coreRefuted_of_accepted` — from an accepted word list of the
  existing step function `vmStep env (coreGeo env q)` without `DELEGATE`, `CONE`, `LOCAL`.
* `rootBox_closed_of_core` — the composition with `N101213Core.boxClosed_of_core_finset`: a set
  `P` of pool indices that contains `g_t(Q)` has a `BoxClosed` root box.
-/

@[expose] public section

namespace N101213Sound

open N101213Core N101213VM N101213RootSound

/-- The pair-bound record of a core body on `q + 2` points. -/
def coreGeo (env : Env) (q : ℕ) : Geo := ⟨q + 2, env.geo.U2, env.geo.L⟩

/-- `env` with `q` free points instead of `env.k` (the tables are unchanged). -/
def coreEnv (env : Env) (q : ℕ) : Env := { env with geo := coreGeo env q, k := q }

theorem Scalars.core {env : Env} {U : ℤ} (hS : Scalars env U) {q : ℕ} (hq : q ≤ 14) :
    Scalars (coreEnv env q) U where
  n_eq := rfl
  n_le := by
    show q + 2 ≤ 16
    omega
  U2_eq := hS.U2_eq
  S_eq := hS.S_eq
  SU_eq := hS.SU_eq
  U_eq := hS.U_eq

theorem _root_.N101213RootSound.RootTablesOK.core {env : Env} {g : Grid} {k : ℕ}
    (hT : RootTablesOK env g k) {q : ℕ} (hq0 : 0 < q) (hq : q ≤ 14) :
    RootTablesOK (coreEnv env q) g q where
  k_eq := rfl
  k_pos := hq0
  k_le := hq
  m_eq := hT.m_eq
  m_le := hT.m_le
  pool_length := hT.pool_length
  bm_eq := hT.bm_eq
  U_eq := hT.U_eq
  SU_eq := hT.SU_eq
  idx_eq := hT.idx_eq
  bitB_eq := hT.bitB_eq
  w_eq := hT.w_eq
  rbit_eq := hT.rbit_eq
  row_iff := hT.row_iff
  rowRev_digit := hT.rowRev_digit
  g1_eq := hT.g1_eq
  g2_eq := hT.g2_eq
  g3_eq := hT.g3_eq
  box_eq := hT.box_eq

/-- The cells of the increasing list of a set of pool indices in range are increasing. -/
theorem pairwise_map_sort_poolCell {g : Grid} {Q : Finset ℕ}
    (hQ : ∀ v ∈ Q, v < (pool g).length) :
    ((Q.sort (· ≤ ·)).map (poolCell g)).Pairwise (· < ·) := by
  have hle : (Q.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd : (Q.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hlt : (Q.sort (· ≤ ·)).Pairwise (· < ·) :=
    (hle.and hnd).imp fun h => lt_of_le_of_ne h.1 h.2
  rw [List.pairwise_map]
  exact hlt.imp_of_mem fun _ hb hab =>
    poolCell_lt_poolCell (hQ _ ((Finset.mem_sort _).mp hb)) hab

theorem toFinset_map_sort_poolCell (g : Grid) (Q : Finset ℕ) :
    ((Q.sort (· ≤ ·)).map (poolCell g)).toFinset = Q.image (poolCell g) := by
  ext c
  simp only [List.mem_toFinset, List.mem_map, Finset.mem_sort, Finset.mem_image]

/-- **Decode of a core state.** If `st` agrees with the core box of `Q` on its first
`Q.card + 2` slots and no configuration with the pair bounds lies in those slots, the cell
list of `Q` is a refuted core. -/
theorem coreRefuted_of_stEmpty {env : Env} {g : Grid} {k : ℕ} (hS : Scalars env g.U)
    (hT : RootTablesOK env g k) (hLe : ((env.geo.L : ℕ) : ℤ) ≤ g.L) {Q : Finset ℕ}
    (hQ : ∀ v ∈ Q, v < (pool g).length) (hq0 : 0 < Q.card) (hq : Q.card ≤ 14) {st : State}
    (hst : ∀ i, i < Q.card + 2 → getFast st i = leafSlot env Q i)
    (hempty : StEmpty (coreGeo env Q.card) st) :
    CoreRefuted g ((Q.sort (· ≤ ·)).map (poolCell g)) := by
  have hlen : ((Q.sort (· ≤ ·)).map (poolCell g)).length = Q.card := by
    rw [List.length_map, Finset.length_sort]
  rw [coreRefuted_iff hlen]
  intro s Y hs hY hB
  have hS' := hS.core hq
  have hT' := hT.core hq0 hq
  have hLs : ((env.geo.L : ℕ) : ℝ) ≤ s := by
    have h := (Int.cast_le (R := ℝ)).mpr hLe
    rw [Int.cast_natCast] at h
    exact h.trans hs
  have hV : VAdm (Q.card + 2) env.geo.U2 env.geo.L (cfg (coreEnv env Q.card) Y) :=
    vadm_cfg hS' hY hLs
  have hdec : stateBox (coreEnv env Q.card) (leafState (coreEnv env Q.card) Q) =
      rootBox g ((Q.sort (· ≤ ·)).map (poolCell g)) :=
    stateBox_leafState hT' hQ rfl (pairwise_map_sort_poolCell hQ)
      (toFinset_map_sort_poolCell g Q)
  have hB' : InBoxes (stateBox (coreEnv env Q.card) (leafState (coreEnv env Q.card) Q)) Y := by
    rw [hdec]
    exact hB
  have hin : InSt (Q.card + 2) (leafState env Q) (cfg (coreEnv env Q.card) Y) :=
    inBoxes_stateBox.mp hB'
  refine hempty _ hV fun m (hm : m < Q.card + 2) => ?_
  have hm16 : m < 16 := by omega
  rw [hst m hm, ← getFast_leafState env Q hm16]
  exact hin m hm

/-- **Semantic target of the core-body runner.** If the refutation invariant holds at the
start state of the body of core `Q`, the cell list of `Q` is a refuted core. -/
theorem coreRefuted_of_goodR {env : Env} {g : Grid} {k : ℕ} (hS : Scalars env g.U)
    (hT : RootTablesOK env g k) (hLe : ((env.geo.L : ℕ) : ℤ) ≤ g.L) {Q : Finset ℕ}
    (hQ : ∀ v ∈ Q, v < (pool g).length) (hq0 : 0 < Q.card) (hq : Q.card ≤ 14) {st : State}
    (hst : ∀ i, i < Q.card + 2 → getFast st i = leafSlot env Q i) {stack : List State}
    {deps : List Key} (hg : GoodR (coreGeo env Q.card) (VM.run st st stack deps)) :
    CoreRefuted g ((Q.sort (· ≤ ·)).map (poolCell g)) :=
  coreRefuted_of_stEmpty hS hT hLe hQ hq0 hq hst (stEmpty_of_goodR hg)

/-- The same for the core box `leafState env Q` and a word list of the existing step function
run with the pair-bound record `coreGeo env Q.card`, without `DELEGATE`, `CONE`, `LOCAL`. -/
theorem coreRefuted_of_accepted {env : Env} {g : Grid} {k : ℕ} (hS : Scalars env g.U)
    (hT : RootTablesOK env g k) (hLe : ((env.geo.L : ℕ) : ℤ) ≤ g.L) {Q : Finset ℕ}
    (hQ : ∀ v ∈ Q, v < (pool g).length) (hq0 : 0 < Q.card) (hq : Q.card ≤ 14)
    {deps : List Key} {ws : List ℕ} (hops : ∀ w ∈ ws, RefOp (Nat.mod w 8))
    (h : vmAccepted (ws.foldl (vmStep env (coreGeo env Q.card))
      (VM.run (leafState env Q) (leafState env Q) [] deps)) = true) :
    CoreRefuted g ((Q.sort (· ≤ ·)).map (poolCell g)) :=
  coreRefuted_of_stEmpty hS hT hLe hQ hq0 hq
    (fun i hi => getFast_leafState env Q (by omega))
    (stEmpty_of_accepted (geo := coreGeo env Q.card) (by show Q.card + 2 ≤ 16; omega) env hops h)

/-- **A prefix that contains the image of a refuted core is closed.** `P` is a set of at most
`env.k` pool indices, `Q` a core whose body leaves no configuration in its core box, `g_t` the
identity or one of `poolMaps g`, and `g_t(Q) ⊆ P`; then the root box of the cells of `P` is
`BoxClosed`. -/
theorem rootBox_closed_of_core {env : Env} {g : Grid} (hg : g.WF) (hS : Scalars env g.U)
    (hT : RootTablesOK env g env.k) (hLe : ((env.geo.L : ℕ) : ℤ) ≤ g.L) {z : ℝ}
    (S : Fin (env.k + 2) → ℝ × ℝ) (hL : (g.L : ℝ) ≤ (g.U : ℝ) ^ 2 / z) {Q : Finset ℕ}
    (hQ : ∀ v ∈ Q, v < (pool g).length) (hq0 : 0 < Q.card) (hq : Q.card ≤ 14) {st : State}
    (hst : ∀ i, i < Q.card + 2 → getFast st i = leafSlot env Q i)
    (hempty : StEmpty (coreGeo env Q.card) st) {gt : ℕ → ℕ} (hgt : gt = id ∨ gt ∈ poolMaps g)
    {P : Finset ℕ} (hcard : P.card ≤ env.k) (hsub : Q.image gt ⊆ P) {C : List ℕ}
    (hC : C.Pairwise (· < ·)) (hCP : C.toFinset = P.image (poolCell g)) :
    BoxClosed g.U z S (rootBox g C) :=
  boxClosed_of_core_finset hg S hL hQ (coreRefuted_of_stEmpty hS hT hLe hQ hq0 hq hst hempty)
    hgt hcard hsub hC hCP

end N101213Sound
