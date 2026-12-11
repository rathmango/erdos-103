module

public import N101213CoreRootSound.Step

/-!
# `N101213CoreRootSound.Table`: a consumed word closes a prefix

The closure test `coreHit` of `N101213CoreVM.Table` at a reached child, read as a statement
about sets of pool indices. Nothing here refers to the search.

* `treeRefuted_get`: every core that `CoreTree.get` returns from a refuted table satisfies
  `coreOK`. The index of the core in the file plays no role, and the stored sizes of the tree
  are not used.
* `coreOK_mem_pool`: every cell of a core with `coreOK` is a record of the pool, so by
  `RootTablesOK.idx_eq` it is the record `cellAt env u` of its own `idx = u < m`.
* `mem_of_revCode_digit`: the digit `2^(m-1-j)` of the reversed code `Σ_{c ∈ A} 2^(m-1-c)` is
  odd only if `j ∈ A`.
* `coreHit_closed`: if `coreHit` returns `closed` on the reversed code of a set `A` of pool
  indices, then `ClosedBy env g A`: some core with `coreOK` has the image of its indices,
  under the identity or one of `poolMaps g`, inside `A`.

The selector `(pk / 32) % 4` of the word is below `4`; `imgSel` sends every value other than
`0, 1, 2` to `g3`, so no bound on it is needed. The `mask` field (`coreMatch`) only decides
whether a word is consumed and is not used.
-/

@[expose] public section

namespace N101213CoreRootSound

open N101213VM N101213CoreVM N101213RootSound N101213Core

/-! ### Booleans -/

theorem band_true {a b : Bool} (h : band a b = true) : a = true ∧ b = true := by
  cases a
  · exact Bool.noConfusion (show false = true from h)
  · exact ⟨rfl, h⟩

/-! ### The table -/

theorem get_leaf (c : Core) (id : ℕ) :
    (CoreTree.leaf c).get id = bsel (Nat.beq id 0) (some c) none := rfl

theorem get_node (sz : ℕ) (a b : CoreTree) (id : ℕ) :
    (CoreTree.node sz a b).get id = bsel (Nat.ble sz id) (b.get (id - sz)) (a.get id) := rfl

theorem treeCoresOk_leaf (env : Env) (c : Core) :
    treeCoresOk env (CoreTree.leaf c) = coreOK env c := rfl

theorem treeCoresOk_node (env : Env) (sz : ℕ) (a b : CoreTree) :
    treeCoresOk env (CoreTree.node sz a b) =
      bsel (treeCoresOk env a) (treeCoresOk env b) false := rfl

/-- Every core of a table that passes `treeCoresOk` satisfies `coreOK`. -/
theorem treeCoresOk_get {env : Env} (t : CoreTree) : treeCoresOk env t = true →
    ∀ (id : ℕ) (core : Core), t.get id = some core → coreOK env core = true := by
  induction t with
  | leaf c =>
    intro h id core hget
    rw [get_leaf] at hget
    cases hb : Nat.beq id 0
    · rw [hb, bsel_false] at hget
      cases hget
    · rw [hb, bsel_true] at hget
      injection hget with e
      subst e
      exact h
  | node sz a b iha ihb =>
    intro h id core hget
    rw [treeCoresOk_node] at h
    cases ha : treeCoresOk env a
    · rw [ha, bsel_false] at h
      exact Bool.noConfusion h
    · rw [ha, bsel_true] at h
      rw [get_node] at hget
      cases hb : Nat.ble sz id
      · rw [hb, bsel_false] at hget
        exact iha ha id core hget
      · rw [hb, bsel_true] at hget
        exact ihb h _ core hget

/-- **Every core of a refuted table is refuted**: whatever `CoreTree.get` returns satisfies
`coreOK`. -/
theorem treeRefuted_get {env : Env} {t : CoreTree} (h : TreeRefuted env t) :
    ∀ (id : ℕ) (core : Core), t.get id = some core → coreOK env core = true := by
  induction h with
  | eval t h_ok =>
    exact treeCoresOk_get t
      (band_true (show band (treeSized t) (treeCoresOk env t) = true from h_ok)).2
  | node sz a b h_sz h_a h_b iha ihb =>
    intro id core hget
    rw [get_node] at hget
    cases hb : Nat.ble sz id
    · rw [hb, bsel_false] at hget
      exact iha id core hget
    · rw [hb, bsel_true] at hget
      exact ihb _ core hget

/-! ### The cells of a core are pool records -/

theorem box2Eq_eq {a b : Box2} (h : box2Eq a b = true) : a = b := by
  obtain ⟨ax0, ax1, ay0, ay1⟩ := a
  obtain ⟨bx0, bx1, by0, by1⟩ := b
  obtain ⟨h0, h⟩ := band_true h
  obtain ⟨h1, h⟩ := band_true h
  obtain ⟨h2, h3⟩ := band_true h
  have e0 := Nat.eq_of_beq_eq_true h0
  have e1 := Nat.eq_of_beq_eq_true h1
  have e2 := Nat.eq_of_beq_eq_true h2
  have e3 := Nat.eq_of_beq_eq_true h3
  subst e0 e1 e2 e3
  rfl

theorem cellEq_eq {a b : Cell} (h : cellEq a b = true) : a = b := by
  obtain ⟨abox, aidx, abit, arow, arev, aw, arb, a1, a2, a3⟩ := a
  obtain ⟨bbox, bidx, bbit, brow, brev, bw, brb, b1, b2, b3⟩ := b
  obtain ⟨h0, h⟩ := band_true h
  obtain ⟨h1, h⟩ := band_true h
  obtain ⟨h2, h⟩ := band_true h
  obtain ⟨h3, h⟩ := band_true h
  obtain ⟨h4, h⟩ := band_true h
  obtain ⟨h5, h⟩ := band_true h
  obtain ⟨h6, h⟩ := band_true h
  obtain ⟨h7, h⟩ := band_true h
  obtain ⟨h8, h9⟩ := band_true h
  have e0 := box2Eq_eq h0
  have e1 := Nat.eq_of_beq_eq_true h1
  have e2 := Nat.eq_of_beq_eq_true h2
  have e3 := Nat.eq_of_beq_eq_true h3
  have e4 := Nat.eq_of_beq_eq_true h4
  have e5 := Nat.eq_of_beq_eq_true h5
  have e6 := Nat.eq_of_beq_eq_true h6
  have e7 := Nat.eq_of_beq_eq_true h7
  have e8 := Nat.eq_of_beq_eq_true h8
  have e9 := Nat.eq_of_beq_eq_true h9
  subst e0 e1 e2 e3 e4 e5 e6 e7 e8 e9
  rfl

theorem cellsIn_nil_cons (c : Cell) (cs : List Cell) : cellsIn [] (c :: cs) = false := rfl

theorem cellsIn_cons_cons (u : Cell) (pl : List Cell) (c : Cell) (cs : List Cell) :
    cellsIn (u :: pl) (c :: cs) =
      bsel (Nat.beq c.idx u.idx) (band (cellEq u c) (cellsIn pl cs)) (cellsIn pl (c :: cs)) := by
  show (match Nat.beq c.idx u.idx with
    | true => band (cellEq u c) (cellsIn pl cs)
    | false => cellsIn pl (c :: cs)) = _
  cases Nat.beq c.idx u.idx <;> rfl

/-- `cellsIn pl cells`: every cell of `cells` is a record of `pl`. -/
theorem cellsIn_mem : ∀ (pl cells : List Cell), cellsIn pl cells = true → ∀ c ∈ cells, c ∈ pl
  | _, [], _, c, hc => absurd hc List.not_mem_nil
  | [], c0 :: cs, h, _, _ => by
    rw [cellsIn_nil_cons] at h
    exact Bool.noConfusion h
  | u :: pl, c0 :: cs, h, c, hc => by
    rw [cellsIn_cons_cons] at h
    cases hb : Nat.beq c0.idx u.idx
    · rw [hb, bsel_false] at h
      exact List.mem_cons_of_mem u (cellsIn_mem pl (c0 :: cs) h c hc)
    · rw [hb, bsel_true] at h
      obtain ⟨h1, h2⟩ := band_true h
      rcases List.mem_cons.1 hc with rfl | hc
      · rw [cellEq_eq h1]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem u (cellsIn_mem pl cs h2 c hc)

/-- Every cell of a refuted core is a record of the pool of `env`. -/
theorem coreOK_mem_pool {env : Env} {core : Core} (h : coreOK env core = true) :
    ∀ c ∈ core.cells, c ∈ env.pool := by
  have h1 : coreCellsOk env core.cells = true := (band_true h).1
  have h2 : cellsIn env.pool core.cells = true := (band_true (band_true h1).2).2
  exact cellsIn_mem env.pool core.cells h2

/-- A record of the pool is the record `cellAt env u` of an index `u` in range. -/
theorem mem_pool_cellAt {env : Env} {g : Grid} {k : ℕ} (hT : RootTablesOK env g k) {c : Cell}
    (hc : c ∈ env.pool) : ∃ u, u < (pool g).length ∧ c = cellAt env u := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.1 hc
  refine ⟨i, hT.pool_length ▸ hi, ?_⟩
  rw [← e]
  exact (List.getD_eq_getElem _ _ hi).symm

/-! ### The image test -/

theorem imgSel_eq (t : ℕ) : imgSel t =
    bsel (Nat.beq t 0) Cell.rbit (bsel (Nat.beq t 1) Cell.g1 (bsel (Nat.beq t 2) Cell.g2 Cell.g3)) :=
  rfl

theorem imgSel_cases (t : ℕ) :
    imgSel t = Cell.rbit ∨ imgSel t = Cell.g1 ∨ imgSel t = Cell.g2 ∨ imgSel t = Cell.g3 := by
  rw [imgSel_eq]
  cases Nat.beq t 0
  · cases Nat.beq t 1
    · cases Nat.beq t 2
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl

theorem imgIn_cons (sel : Cell → ℕ) (mrev : ℕ) (c : Cell) (cs : List Cell) :
    imgIn sel mrev (c :: cs) =
      bsel (Nat.beq (mrev / sel c % 2) 1) (imgIn sel mrev cs) false := rfl

/-- `imgIn`: the digit of every selected constant in `mrev` is `1`. -/
theorem imgIn_mem {sel : Cell → ℕ} {mrev : ℕ} : ∀ {cells : List Cell},
    imgIn sel mrev cells = true → ∀ c ∈ cells, mrev / sel c % 2 = 1
  | [], _, c, hc => absurd hc List.not_mem_nil
  | c0 :: cs, h, c, hc => by
    rw [imgIn_cons] at h
    cases hb : Nat.beq (mrev / sel c0 % 2) 1
    · rw [hb, bsel_false] at h
      exact Bool.noConfusion h
    · rw [hb, bsel_true] at h
      rcases List.mem_cons.1 hc with rfl | hc
      · exact Nat.eq_of_beq_eq_true hb
      · exact imgIn_mem h c hc

/-- **Digits of a reversed code.** If the digit `2^(m-1-j)` of `Σ_{c ∈ A} 2^(m-1-c)` is odd
(`A` a set of indices below `m`, `j < m`), then `j ∈ A`. -/
theorem mem_of_revCode_digit {m j : ℕ} {A : Finset ℕ} (hA : ∀ c ∈ A, c < m) (hj : j < m)
    (h : revCode m A / 2 ^ (m - 1 - j) % 2 = 1) : j ∈ A := by
  by_contra hjA
  have hlow : revCode m (A.filter fun c => ¬ c < j) < 2 ^ (m - 1 - j) := by
    refine revCode_lt fun c hc => ?_
    obtain ⟨hcA, hcj⟩ := Finset.mem_filter.1 hc
    have hcm := hA c hcA
    have hne : c ≠ j := fun e => hjA (e ▸ hcA)
    omega
  have hhigh : 2 ^ (m - 1 - j + 1) ∣ revCode m (A.filter fun c => c < j) := by
    unfold revCode
    refine Finset.dvd_sum fun c hc => ?_
    obtain ⟨hcA, hcj⟩ := Finset.mem_filter.1 hc
    exact pow_dvd_pow 2 (by omega)
  obtain ⟨q, hq⟩ := hhigh
  rw [revCode_split m A fun c => c < j, hq, pow_succ, Nat.mul_assoc,
    Nat.mul_add_div (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlow] at h
  omega

/-! ### A consumed word -/

/-- `A` contains the image, under the identity or one of the maps `poolMaps g`, of the cell
indices of a core that satisfies `coreOK`. -/
def ClosedBy (env : Env) (g : Grid) (A : Finset ℕ) : Prop :=
  ∃ (core : Core) (gt : ℕ → ℕ), coreOK env core = true ∧ (gt = id ∨ gt ∈ poolMaps g) ∧
    (core.cells.map Cell.idx).toFinset.image gt ⊆ A

theorem ClosedBy.mono {env : Env} {g : Grid} {A B : Finset ℕ} (h : ClosedBy env g A)
    (hAB : A ⊆ B) : ClosedBy env g B := by
  obtain ⟨core, gt, h1, h2, h3⟩ := h
  exact ⟨core, gt, h1, h2, h3.trans hAB⟩

section Tables

variable {env : Env} {g : Grid} {k : ℕ}

/-- One selector: if `sel` of the record of `u` is `2^(m-1-gt u)` and the digit of `sel c` in
the reversed code of `A` is odd for every cell `c` of a list of pool records, then `A`
contains the image under `gt` of the indices of the list. -/
theorem img_subset (hT : RootTablesOK env g k) {cells : List Cell}
    (hin : ∀ c ∈ cells, c ∈ env.pool) {A : Finset ℕ} (hA : ∀ c ∈ A, c < (pool g).length)
    {sel : Cell → ℕ} {gt : ℕ → ℕ} (hgt : ∀ u, u < (pool g).length → gt u < (pool g).length)
    (hsel : ∀ u, u < (pool g).length → sel (cellAt env u) = 2 ^ ((pool g).length - 1 - gt u))
    (himg : ∀ c ∈ cells, revCode (pool g).length A / sel c % 2 = 1) :
    (cells.map Cell.idx).toFinset.image gt ⊆ A := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
  obtain ⟨u, hu, rfl⟩ := mem_pool_cellAt hT (hin c hc)
  have h := himg _ hc
  rw [hsel u hu] at h
  rw [hT.idx_eq u hu]
  exact mem_of_revCode_digit hA (hgt u hu) h

theorem coreHit_eq (tree : CoreTree) (pk M mrev : ℕ) : coreHit tree pk M mrev =
    bsel (coreMatch pk M) (bsel (coreClose tree pk mrev) Hit.closed Hit.bad) Hit.miss := rfl

theorem coreClose_eq (tree : CoreTree) (pk mrev : ℕ) : coreClose tree pk mrev =
    @Option.rec Core (fun _ => Bool) false
      (fun core => imgIn (imgSel (pk / 32 % 4)) mrev core.cells)
      (tree.get (pk / 128 % 1048576)) := rfl

/-- **A consumed word closes the set.** If the table is refuted and `coreHit` returns `closed`
on the reversed code of a set `A` of pool indices, then `A` contains the image `g_t(C)` of the
cell indices of a refuted core `C`. -/
theorem coreHit_closed (hg : g.WF) (hT : RootTablesOK env g k) {tree : CoreTree}
    (hR : TreeRefuted env tree) {pk M : ℕ} {A : Finset ℕ} (hA : ∀ c ∈ A, c < (pool g).length)
    (h : coreHit tree pk M (revCode (pool g).length A) = Hit.closed) : ClosedBy env g A := by
  rw [coreHit_eq] at h
  cases hm : coreMatch pk M
  · rw [hm, bsel_false] at h
    exact Hit.noConfusion h
  rw [hm, bsel_true] at h
  cases hc : coreClose tree pk (revCode (pool g).length A)
  · rw [hc, bsel_false] at h
    exact Hit.noConfusion h
  rw [coreClose_eq] at hc
  cases hget : tree.get (pk / 128 % 1048576) with
  | none =>
    rw [hget] at hc
    exact Bool.noConfusion (show false = true from hc)
  | some core =>
    rw [hget] at hc
    have himg : imgIn (imgSel (pk / 32 % 4)) (revCode (pool g).length A) core.cells = true := hc
    have hok := treeRefuted_get hR _ core hget
    have hin := coreOK_mem_pool hok
    have hmem := imgIn_mem himg
    have hρ : ∀ ρ ∈ rhoList g.ny, ∀ u, u < (pool g).length →
        poolMap g ρ u < (pool g).length :=
      fun ρ hρ u hu => poolMaps_lt hg (List.mem_map_of_mem hρ) hu
    rcases imgSel_cases (pk / 32 % 4) with e | e | e | e
    · rw [e] at hmem
      exact ⟨core, id, hok, Or.inl rfl,
        img_subset hT hin hA (fun u hu => hu) (fun u hu => hT.rbit_eq u hu) hmem⟩
    · rw [e] at hmem
      have hr : rho1 g.ny ∈ rhoList g.ny := by simp [rhoList]
      exact ⟨core, poolMap g (rho1 g.ny), hok, Or.inr (List.mem_map_of_mem hr),
        img_subset hT hin hA (hρ _ hr) hT.g1_eq hmem⟩
    · rw [e] at hmem
      have hr : rho2 g.ny ∈ rhoList g.ny := by simp [rhoList]
      exact ⟨core, poolMap g (rho2 g.ny), hok, Or.inr (List.mem_map_of_mem hr),
        img_subset hT hin hA (hρ _ hr) hT.g2_eq hmem⟩
    · rw [e] at hmem
      have hr : rho3 g.ny ∈ rhoList g.ny := by simp [rhoList]
      exact ⟨core, poolMap g (rho3 g.ny), hok, Or.inr (List.mem_map_of_mem hr),
        img_subset hT hin hA (hρ _ hr) hT.g3_eq hmem⟩

end Tables

end N101213CoreRootSound
