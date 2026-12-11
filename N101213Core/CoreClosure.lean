module

public import N101213Core.RootCover

/-!
# `n = 10, 12, 13` core (M5c-pre): refuted cores close root boxes

Generic mathematics behind the core-table root layer (`gen_n10_12_13/ISA.md`, sections 4.10 and
6.5, facts "core: restriction" and "core: transport" of section 7). Not imported by the root
module `N101213Core`; import this file directly.

A **core** is a list `C` of cell ids (in the applications strictly increasing and valid). Its
**core box** `coreBox g C` has `C.length + 2` points: the two anchor point-boxes and the cell
boxes of `C`; it is `rootBox g C` at `k = C.length`.

* `CoreRefuted g C` — no configuration of `C.length + 2` points that is `Admissible g.U s`
  with `g.L ≤ s` lies in the core box.
* `Admissible.restrict` — **restriction**: an admissible configuration of `k + 2` points,
  restricted to the anchors and an injective selection of `q` free points, is admissible.
* `exists_core_restriction` — a configuration in the root box of a list `D` restricts to a
  configuration in the core box of any duplicate-free list `C` whose members are in `D`.
* `CoreRefuted.boxClosed`, `CoreRefuted.boxClosed_of_subset` — **closure**: if a refuted core
  is contained in `D`, the root box of `D` contains no admissible configuration with
  `U² / z ≤ s` (given `g.L ≤ U² / z`), hence is `BoxClosed`.
* `CoreRefuted.mono` — a list containing a refuted core is refuted (in particular the order of
  the cells does not matter).
* `CoreRefuted.map_rho1`, `map_rho2`, `map_rho3`, `map_rho`, `sort_image` — **transport**: the
  image of a refuted core under a `V₄` map is refuted (the reflections `x ↦ U - x` with anchor
  swap and `y ↦ -y` preserve admissibility and map cell boxes onto cell boxes).
* `boxClosed_of_core`, `boxClosed_of_core_finset` — **the combination, in pool-index form**:
  if a set `P` of at most `k` pool indices contains `g_t(Q)` for a core `Q` of pool indices
  whose cells are refuted, where `g_t` is the identity or one of `poolMaps g`, then the root
  box of the increasing list of the cells of `P` is `BoxClosed`. The conclusion has the shape
  of the hypothesis of `boxCover_of_visit`.
-/

@[expose] public section

namespace N101213Core

/-! ### Restriction to a selection of free points -/

/-- The index map of a selection: anchors to anchors, free point `t` to free point `sel t`. -/
def liftSel {q k : ℕ} (sel : Fin q → Fin k) (i : Fin (q + 2)) : Fin (k + 2) :=
  if h : i.val < 2 then ⟨i.val, by omega⟩ else freeIdx (sel ⟨i.val - 2, by omega⟩)

theorem liftSel_zero {q k : ℕ} (sel : Fin q → Fin k) : liftSel sel 0 = 0 := by
  apply Fin.ext
  simp [liftSel]

theorem liftSel_one {q k : ℕ} (sel : Fin q → Fin k) : liftSel sel 1 = 1 := by
  apply Fin.ext
  simp [liftSel]

theorem liftSel_freeIdx {q k : ℕ} (sel : Fin q → Fin k) (t : Fin q) :
    liftSel sel (freeIdx t) = freeIdx (sel t) := by
  have h : ¬ (freeIdx t).val < 2 := by
    rw [freeIdx_val]
    omega
  unfold liftSel
  simp only [h, ↓reduceDIte]
  congr 2

theorem liftSel_injective {q k : ℕ} {sel : Fin q → Fin k} (hsel : Function.Injective sel) :
    Function.Injective (liftSel sel) := by
  intro i j hij
  by_cases hi0 : i = 0
  · by_cases hj0 : j = 0
    · rw [hi0, hj0]
    · by_cases hj1 : j = 1
      · rw [hi0, hj1, liftSel_zero, liftSel_one] at hij
        exact absurd hij (zero_ne_one_fin k)
      · obtain ⟨u, rfl⟩ := exists_freeIdx hj0 hj1
        rw [hi0, liftSel_zero, liftSel_freeIdx] at hij
        exact absurd hij.symm (freeIdx_ne_zero _)
  · by_cases hi1 : i = 1
    · by_cases hj0 : j = 0
      · rw [hi1, hj0, liftSel_zero, liftSel_one] at hij
        exact absurd hij.symm (zero_ne_one_fin k)
      · by_cases hj1 : j = 1
        · rw [hi1, hj1]
        · obtain ⟨u, rfl⟩ := exists_freeIdx hj0 hj1
          rw [hi1, liftSel_one, liftSel_freeIdx] at hij
          exact absurd hij.symm (freeIdx_ne_one _)
    · obtain ⟨t, rfl⟩ := exists_freeIdx hi0 hi1
      by_cases hj0 : j = 0
      · rw [hj0, liftSel_zero, liftSel_freeIdx] at hij
        exact absurd hij (freeIdx_ne_zero _)
      · by_cases hj1 : j = 1
        · rw [hj1, liftSel_one, liftSel_freeIdx] at hij
          exact absurd hij (freeIdx_ne_one _)
        · obtain ⟨u, rfl⟩ := exists_freeIdx hj0 hj1
          rw [liftSel_freeIdx, liftSel_freeIdx] at hij
          rw [hsel (freeIdx_injective hij)]

/-- **Restriction.** An admissible configuration of `k + 2` points, restricted to the two
anchors and an injective selection of `q` of its free points, is an admissible configuration
of `q + 2` points with the same scale. -/
theorem Admissible.restrict {k q : ℕ} {U : Int} {s : ℝ} {X : Fin (k + 2) → ℝ × ℝ}
    (h : Admissible U s X) {sel : Fin q → Fin k} (hsel : Function.Injective sel) :
    Admissible (k := q) U s (X ∘ liftSel sel) where
  anchor0 := by
    show X (liftSel sel 0) = (0, 0)
    rw [liftSel_zero]
    exact h.anchor0
  anchor1 := by
    show X (liftSel sel 1) = ((U : ℝ), 0)
    rw [liftSel_one]
    exact h.anchor1
  lower := fun i j hij => h.lower _ _ ((liftSel_injective hsel).ne hij)
  upper := fun _ _ => h.upper _ _

/-! ### Refuted cores -/

/-- The core box of a cell list: the two anchor point-boxes and the cell boxes of `C`
(`C.length + 2` points). -/
def coreBox (g : Grid) (C : List ℕ) : Fin (C.length + 2) → IntBox := rootBox g C

/-- `CoreRefuted g C`: no admissible configuration of `C.length + 2` points with scale
`s ≥ g.L` lies in the core box of `C`. -/
def CoreRefuted (g : Grid) (C : List ℕ) : Prop :=
  ∀ (s : ℝ) (Y : Fin (C.length + 2) → ℝ × ℝ), (g.L : ℝ) ≤ s → Admissible g.U s Y →
    ¬ InBoxes (coreBox g C) Y

/-- `CoreRefuted` with the number of points named. -/
theorem coreRefuted_iff {g : Grid} {C : List ℕ} {q : ℕ} (hq : C.length = q) :
    CoreRefuted g C ↔ ∀ (s : ℝ) (Y : Fin (q + 2) → ℝ × ℝ), (g.L : ℝ) ≤ s →
      Admissible g.U s Y → ¬ InBoxes (rootBox g C) Y := by
  subst hq
  rfl

/-- A configuration in the root box of `D` restricts to a configuration in the core box of
every duplicate-free list `C` whose members are members of `D`. -/
theorem exists_core_restriction {g : Grid} {k q : ℕ} {C D : List ℕ} (hq : C.length = q)
    (hnd : C.Nodup) (hsub : ∀ c ∈ C, c ∈ D) (hD : D.length ≤ k) {s : ℝ}
    {X : Fin (k + 2) → ℝ × ℝ} (hX : Admissible g.U s X) (hB : InBoxes (rootBox g D) X) :
    ∃ Y : Fin (q + 2) → ℝ × ℝ, Admissible g.U s Y ∧ InBoxes (rootBox g C) Y := by
  subst hq
  have hidx : ∀ t : Fin C.length, D.idxOf C[t] < D.length := fun t =>
    List.idxOf_lt_length_of_mem (hsub _ (List.getElem_mem t.isLt))
  let sel : Fin C.length → Fin k := fun t => ⟨D.idxOf C[t], lt_of_lt_of_le (hidx t) hD⟩
  have hDsel : ∀ t : Fin C.length, D.getD (sel t).val 0 = C[t] := by
    intro t
    show D.getD (D.idxOf C[t]) 0 = C[t]
    rw [List.getD_eq_getElem _ _ (hidx t)]
    exact List.getElem_idxOf (hidx t)
  have hinj : Function.Injective sel := by
    intro t u htu
    have h1 := hDsel t
    rw [htu, hDsel u] at h1
    exact Fin.ext ((hnd.getElem_inj_iff).mp h1.symm)
  refine ⟨X ∘ liftSel sel, hX.restrict hinj, fun i => ?_⟩
  show InBox (rootBox g C i) (X (liftSel sel i))
  by_cases h0 : i = 0
  · rw [h0, liftSel_zero, rootBox_zero]
    exact inBox_anchor0 hX
  · by_cases h1 : i = 1
    · rw [h1, liftSel_one, rootBox_one]
      exact inBox_anchor1 hX
    · obtain ⟨t, rfl⟩ := exists_freeIdx h0 h1
      have hb := hB (freeIdx (sel t))
      rw [rootBox_freeIdx, hDsel t] at hb
      rw [liftSel_freeIdx, rootBox_freeIdx, List.getD_eq_getElem _ _ t.isLt]
      exact hb

/-- **Closure.** If the members of a refuted, duplicate-free core `C` are members of a list
`D` of at most `k` cells, no admissible configuration with `U² / z ≤ s` lies in the root box
of `D`; in particular that box is `BoxClosed`. -/
theorem CoreRefuted.boxClosed {g : Grid} {C D : List ℕ} {k : ℕ} (h : CoreRefuted g C)
    (hnd : C.Nodup) (hsub : ∀ c ∈ C, c ∈ D) (hD : D.length ≤ k) {z : ℝ}
    (S : Fin (k + 2) → ℝ × ℝ) (hL : (g.L : ℝ) ≤ (g.U : ℝ) ^ 2 / z) :
    BoxClosed g.U z S (rootBox g D) :=
  boxClosed_of_empty fun s X hs hX hB => by
    obtain ⟨Y, hY, hYB⟩ := exists_core_restriction rfl hnd hsub hD hX hB
    exact h s Y (hL.trans hs) hY hYB

/-- **Closure**, set form: a strictly increasing refuted core `C` with
`C.toFinset ⊆ D.toFinset` closes the root box of every list `D` of `k` cells. -/
theorem CoreRefuted.boxClosed_of_subset {g : Grid} {C D : List ℕ} {k : ℕ}
    (h : CoreRefuted g C) (hC : C.Pairwise (· < ·)) (hsub : C.toFinset ⊆ D.toFinset)
    (hD : D.length = k) {z : ℝ} (S : Fin (k + 2) → ℝ × ℝ)
    (hL : (g.L : ℝ) ≤ (g.U : ℝ) ^ 2 / z) : BoxClosed g.U z S (rootBox g D) :=
  h.boxClosed (hC.imp ne_of_lt)
    (fun _ hc => List.mem_toFinset.1 (hsub (List.mem_toFinset.2 hc))) hD.le S hL

/-- A list that contains a refuted, duplicate-free core is refuted. -/
theorem CoreRefuted.mono {g : Grid} {C D : List ℕ} (h : CoreRefuted g C) (hnd : C.Nodup)
    (hsub : ∀ c ∈ C, c ∈ D) : CoreRefuted g D := fun s X hs hX hB => by
  obtain ⟨Y, hY, hYB⟩ := exists_core_restriction rfl hnd hsub le_rfl hX hB
  exact h s Y hs hY hYB

/-! ### Transport along the `V₄` maps -/

theorem flipY_freeIdx {k : ℕ} (X : Fin (k + 2) → ℝ × ℝ) (t : Fin k) :
    flipY X (freeIdx t) = ((X (freeIdx t)).1, -(X (freeIdx t)).2) := rfl

/-- **Transport** along `ρ1` (`x ↦ U - x`, anchors swapped). -/
theorem CoreRefuted.map_rho1 {g : Grid} (hg : g.WF) {C : List ℕ} (h : CoreRefuted g C)
    (hC : ∀ c ∈ C, c < 4 * g.ny) : CoreRefuted g (C.map (rho1 g.ny)) := by
  rw [coreRefuted_iff (List.length_map (rho1 g.ny))]
  intro s Y hs hY hB
  refine h s (flipX g.U Y) hs hY.flipX fun i => ?_
  show InBox (rootBox g C i) (flipX g.U Y i)
  by_cases h0 : i = 0
  · rw [h0, rootBox_zero]
    exact inBox_anchor0 hY.flipX
  · by_cases h1 : i = 1
    · rw [h1, rootBox_one]
      exact inBox_anchor1 hY.flipX
    · obtain ⟨t, rfl⟩ := exists_freeIdx h0 h1
      have hb := hB (freeIdx t)
      have hlen : t.val < (C.map (rho1 g.ny)).length := by
        rw [List.length_map]
        exact t.isLt
      rw [rootBox_freeIdx, List.getD_eq_getElem _ _ hlen, List.getElem_map] at hb
      have hc := hC _ (List.getElem_mem t.isLt)
      have hf := inBox_flipX (U := g.U) hb
      rw [← cellBox_rho1 hg (rho1_lt hg.ny_pos), rho1_rho1 hg.ny_pos hc] at hf
      rw [rootBox_freeIdx, List.getD_eq_getElem _ _ t.isLt, flipX_freeIdx]
      exact hf

/-- **Transport** along `ρ2` (`y ↦ -y`). -/
theorem CoreRefuted.map_rho2 {g : Grid} (hg : g.WF) {C : List ℕ} (h : CoreRefuted g C) :
    CoreRefuted g (C.map (rho2 g.ny)) := by
  rw [coreRefuted_iff (List.length_map (rho2 g.ny))]
  intro s Y hs hY hB
  refine h s (flipY Y) hs hY.flipY fun i => ?_
  show InBox (rootBox g C i) (flipY Y i)
  by_cases h0 : i = 0
  · rw [h0, rootBox_zero]
    exact inBox_anchor0 hY.flipY
  · by_cases h1 : i = 1
    · rw [h1, rootBox_one]
      exact inBox_anchor1 hY.flipY
    · obtain ⟨t, rfl⟩ := exists_freeIdx h0 h1
      have hb := hB (freeIdx t)
      have hlen : t.val < (C.map (rho2 g.ny)).length := by
        rw [List.length_map]
        exact t.isLt
      rw [rootBox_freeIdx, List.getD_eq_getElem _ _ hlen, List.getElem_map] at hb
      have hf := inBox_flipY hb
      rw [← cellBox_rho2 hg, rho2_rho2 hg.ny_pos] at hf
      rw [rootBox_freeIdx, List.getD_eq_getElem _ _ t.isLt, flipY_freeIdx]
      exact hf

/-- **Transport** along `ρ3 = ρ1 ∘ ρ2` (`(x, y) ↦ (U - x, -y)`). -/
theorem CoreRefuted.map_rho3 {g : Grid} (hg : g.WF) {C : List ℕ} (h : CoreRefuted g C)
    (hC : ∀ c ∈ C, c < 4 * g.ny) : CoreRefuted g (C.map (rho3 g.ny)) := by
  have e : C.map (rho3 g.ny) = (C.map (rho2 g.ny)).map (rho1 g.ny) := by
    rw [List.map_map]
    rfl
  rw [e]
  refine (h.map_rho2 hg).map_rho1 hg fun c hc => ?_
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
  exact rho2_lt hg.ny_pos (hC a ha)

/-- **Transport** along any of the three `V₄` maps. -/
theorem CoreRefuted.map_rho {g : Grid} (hg : g.WF) {C : List ℕ} (h : CoreRefuted g C)
    (hC : ∀ c ∈ C, c < 4 * g.ny) {ρ : ℕ → ℕ} (hρ : ρ ∈ rhoList g.ny) :
    CoreRefuted g (C.map ρ) := by
  unfold rhoList at hρ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
  rcases hρ with rfl | rfl | rfl
  · exact h.map_rho1 hg hC
  · exact h.map_rho2 hg
  · exact h.map_rho3 hg hC

theorem nodup_map_rho {ny : ℕ} (hny : 0 < ny) {C : List ℕ} (hnd : C.Nodup)
    (hC : ∀ c ∈ C, c < 4 * ny) {ρ : ℕ → ℕ} (hρ : ρ ∈ rhoList ny) : (C.map ρ).Nodup :=
  hnd.map_on fun a ha b hb hab => inj_of_mem_rhoList hny hρ (hC a ha) (hC b hb) hab

/-- **Transport**, sorted form: the increasing list of the image of a refuted core under a
`V₄` map is refuted. -/
theorem CoreRefuted.sort_image {g : Grid} (hg : g.WF) {C : List ℕ} (h : CoreRefuted g C)
    (hnd : C.Nodup) (hC : ∀ c ∈ C, c < 4 * g.ny) {ρ : ℕ → ℕ} (hρ : ρ ∈ rhoList g.ny) :
    CoreRefuted g ((C.toFinset.image ρ).sort (· ≤ ·)) :=
  (h.map_rho hg hC hρ).mono (nodup_map_rho hg.ny_pos hnd hC hρ) fun c hc => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    exact (Finset.mem_sort _).2 (Finset.mem_image_of_mem ρ (List.mem_toFinset.2 ha))

/-! ### The combination, in pool-index form -/

/-- The cells of a strictly increasing list of pool indices in range are distinct. -/
theorem nodup_map_poolCell {g : Grid} {Q : List ℕ} (hQ : Q.Nodup)
    (hlt : ∀ v ∈ Q, v < (pool g).length) : (Q.map (poolCell g)).Nodup :=
  hQ.map_on fun a ha b hb hab => poolCell_injOn (hlt a ha) (hlt b hb) hab

/-- The increasing list `C` of the cells of a set `P` of at most `k` pool indices has at most
`k` members. -/
theorem length_le_of_toFinset_eq_image {g : Grid} {P : Finset ℕ} {k : ℕ} (hcard : P.card ≤ k)
    {C : List ℕ} (hC : C.Pairwise (· < ·)) (hCP : C.toFinset = P.image (poolCell g)) :
    C.length ≤ k := by
  rw [← List.toFinset_card_of_nodup (hC.imp ne_of_lt), hCP]
  exact Finset.card_image_le.trans hcard

/-- **Closed prefixes are sound.** Let `Q` be a duplicate-free list of pool indices in range
whose cell list is a refuted core, let `g_t` be the identity or one of the three maps
`poolMaps g`, and let `P` be a set of at most `k` pool indices with `g_t(Q) ⊆ P`. Then the root
box of the increasing list `C` of the cells of `P` is `BoxClosed` (it contains no admissible
configuration). -/
theorem boxClosed_of_core {g : Grid} (hg : g.WF) {k : ℕ} {z : ℝ} (S : Fin (k + 2) → ℝ × ℝ)
    (hL : (g.L : ℝ) ≤ (g.U : ℝ) ^ 2 / z) {Q : List ℕ} (hQ : Q.Nodup)
    (hlt : ∀ v ∈ Q, v < (pool g).length) (href : CoreRefuted g (Q.map (poolCell g)))
    {gt : ℕ → ℕ} (hgt : gt = id ∨ gt ∈ poolMaps g) {P : Finset ℕ} (hcard : P.card ≤ k)
    (hsub : ∀ v ∈ Q, gt v ∈ P) {C : List ℕ} (hC : C.Pairwise (· < ·))
    (hCP : C.toFinset = P.image (poolCell g)) : BoxClosed g.U z S (rootBox g C) := by
  have hlen := length_le_of_toFinset_eq_image hcard hC hCP
  have hmem : ∀ v ∈ P, poolCell g v ∈ C := fun v hv =>
    List.mem_toFinset.1 (hCP ▸ Finset.mem_image_of_mem _ hv)
  have hnd := nodup_map_poolCell hQ hlt
  rcases hgt with rfl | hgt
  · refine href.boxClosed hnd (fun c hc => ?_) hlen S hL
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hc
    exact hmem v (hsub v hv)
  · unfold poolMaps at hgt
    obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.1 hgt
    have hvalid : ∀ c ∈ Q.map (poolCell g), c < 4 * g.ny := by
      intro c hc
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hc
      exact (validCell_poolCell (hlt v hv)).lt
    refine (href.map_rho hg hvalid hρ).boxClosed (nodup_map_rho hg.ny_pos hnd hvalid hρ)
      (fun c hc => ?_) hlen S hL
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 ha
    have h1 := hmem _ (hsub v hv)
    have h2 : poolCell g (poolMap g ρ v) = ρ (poolCell g v) :=
      poolCell_poolIdx (validCell_of_mem_rhoList hg hρ (validCell_poolCell (hlt v hv)))
    rw [h2] at h1
    exact h1

/-- `boxClosed_of_core` for a core given as a set `Q` of pool indices (its cell list is the
list of the cells of the increasing list of `Q`), with `g_t(Q) ⊆ P` as `Q.image g_t ⊆ P`. -/
theorem boxClosed_of_core_finset {g : Grid} (hg : g.WF) {k : ℕ} {z : ℝ}
    (S : Fin (k + 2) → ℝ × ℝ) (hL : (g.L : ℝ) ≤ (g.U : ℝ) ^ 2 / z) {Q : Finset ℕ}
    (hlt : ∀ v ∈ Q, v < (pool g).length)
    (href : CoreRefuted g ((Q.sort (· ≤ ·)).map (poolCell g))) {gt : ℕ → ℕ}
    (hgt : gt = id ∨ gt ∈ poolMaps g) {P : Finset ℕ} (hcard : P.card ≤ k)
    (hsub : Q.image gt ⊆ P) {C : List ℕ} (hC : C.Pairwise (· < ·))
    (hCP : C.toFinset = P.image (poolCell g)) : BoxClosed g.U z S (rootBox g C) :=
  boxClosed_of_core hg S hL (Finset.sort_nodup _ _)
    (fun v hv => hlt v ((Finset.mem_sort _).1 hv)) href hgt hcard
    (fun _ hv => hsub (Finset.mem_image_of_mem gt ((Finset.mem_sort _).1 hv))) hC hCP

end N101213Core
