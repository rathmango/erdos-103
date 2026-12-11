module

public import N101213Sound.Tables

/-!
# `N101213Sound.Local`: the `LOCAL` word (ISA 4.8)

* List helpers of the VM read as mathematics: `nth_eq` (`nth l i = l[i]?`), `piList_length`,
  `allLt_iff`, `allDistinct_iff` (`List.Nodup`), `boxIn_iff`, `localContain_spec`,
  `frameTab_eq` (`frameTab fr sx sy` is one of the four tables `tabOf fr bx bz`).
* `localOk_spec`: the content of `localOk`: a frame `fr = env.frames[f]`, a list `pl` of
  `env.k` distinct numbers below `env.k`, and for every `s < env.k` a table entry
  `t = T[pl[s]]` containing the box of point `2 + s`.
* `localOk_sound`: with a frame certificate `F` whose table check passed (`frameCheck`) and
  whose real-number facts hold (`FrameSem`), the box of `cur` is `BoxClosed`: the assignment
  `τ` sends the grid anchors to the frame anchors (swapped when `sx = 1`) and point `2 + s` to
  the moving vertex number `pl[s]`; integer containment in the table entry implies the
  rational containment of `N101213Core.localCheck`, and `boxClosed_local` (Lemma 3.1(b))
  closes the box.
* `execLocal_word`: the word.
-/

@[expose] public section

namespace N101213Sound

open N101213Core N101213VM

/-! ### List helpers -/

theorem nth_eq {α : Type} (l : List α) (i : ℕ) : nth l i = l[i]? := by
  induction l generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ j =>
      rw [List.getElem?_cons_succ]
      exact ih j

theorem piList_length (k r : ℕ) : (piList k r).length = k := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ (ih (Nat.div r 16))

theorem allLt_iff {k : ℕ} {l : List ℕ} : allLt k l = true ↔ ∀ x ∈ l, x < k := by
  induction l with
  | nil => exact ⟨fun _ x hx => absurd hx List.not_mem_nil, fun _ => rfl⟩
  | cons x xs ih =>
    have e : allLt k (x :: xs) = band (nlt x k) (allLt k xs) := rfl
    rw [e, band_iff, nlt_iff, ih]
    exact ⟨fun h y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact h.1
      · exact h.2 y hy, fun h => ⟨h x List.mem_cons_self, fun y hy => h y (List.mem_cons_of_mem _ hy)⟩⟩

theorem notIn_iff {x : ℕ} {l : List ℕ} : notIn x l = true ↔ x ∉ l := by
  induction l with
  | nil => exact ⟨fun _ => List.not_mem_nil, fun _ => rfl⟩
  | cons y ys ih =>
    have e : notIn x (y :: ys) = band (bnot (Nat.beq x y)) (notIn x ys) := rfl
    rw [e, band_iff, bnot_iff, ih, List.mem_cons, not_or]
    refine and_congr_left fun _ => ⟨Nat.ne_of_beq_eq_false, fun hne => ?_⟩
    cases hc : Nat.beq x y
    · rfl
    · exact absurd (beq_iff.mp hc) hne

theorem allDistinct_iff {l : List ℕ} : allDistinct l = true ↔ l.Nodup := by
  induction l with
  | nil => exact ⟨fun _ => List.nodup_nil, fun _ => rfl⟩
  | cons x xs ih =>
    have e : allDistinct (x :: xs) = band (notIn x xs) (allDistinct xs) := rfl
    rw [e, band_iff, notIn_iff, ih, List.nodup_cons]

theorem boxIn_iff {b t : Box2} :
    boxIn b t = true ↔ t.x0 ≤ b.x0 ∧ b.x1 ≤ t.x1 ∧ t.y0 ≤ b.y0 ∧ b.y1 ≤ t.y1 := by
  obtain ⟨x0, x1, y0, y1⟩ := b
  obtain ⟨xlo, xhi, ylo, yhi⟩ := t
  simp only [boxIn, band_iff, ble_iff]

theorem localContain_spec {cur : State} {tab : List Box2} :
    ∀ {pis : List ℕ} {slot : ℕ}, localContain cur tab pis slot = true →
      ∀ (s : ℕ) (hs : s < pis.length),
        ∃ t, tab[pis[s]]? = some t ∧ boxIn (getFast cur (slot + s)) t = true
  | [], _, _, s, hs => absurd hs (Nat.not_lt_zero s)
  | p :: ps, slot, h, s, hs => by
    have e : localContain cur tab (p :: ps) slot =
        (match nth tab p with
          | none => false
          | some t => band (boxIn (getFast cur slot) t) (localContain cur tab ps (slot + 1))) := rfl
    rw [e] at h
    split at h
    · cases h
    · rename_i t ht
      obtain ⟨h1, h2⟩ := band_iff.mp h
      cases s with
      | zero => exact ⟨t, (nth_eq tab p) ▸ ht, h1⟩
      | succ s =>
        obtain ⟨t', ht', hb'⟩ := localContain_spec h2 s (Nat.lt_of_succ_lt_succ hs)
        refine ⟨t', ht', ?_⟩
        rw [show slot + (s + 1) = slot + 1 + s by omega]
        exact hb'

theorem frameTab_eq (fr : LocalFrame) (sx sy : ℕ) :
    ∃ bx bz : Bool, frameTab fr sx sy = tabOf fr bx bz := by
  unfold frameTab
  split
  · exact ⟨false, false, rfl⟩
  · exact ⟨false, true, rfl⟩
  · exact ⟨true, false, rfl⟩
  · exact ⟨true, true, rfl⟩

/-- The content of `localOk`. -/
theorem localOk_spec {env : Env} {cur : State} {f sx sy pis : ℕ}
    (h : localOk env cur f sx sy pis = true) :
    ∃ (fr : LocalFrame) (bx bz : Bool) (pl : List ℕ), env.frames[f]? = some fr ∧
      pl.length = env.k ∧ (∀ x ∈ pl, x < env.k) ∧ pl.Nodup ∧
      ∀ (s : ℕ) (hs : s < pl.length),
        ∃ t, (tabOf fr bx bz)[pl[s]]? = some t ∧ boxIn (getFast cur (2 + s)) t = true := by
  unfold localOk at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i fr hfr
      dsimp only at h
      obtain ⟨-, h2⟩ := band_iff.mp h
      obtain ⟨hlt, h3⟩ := band_iff.mp h2
      obtain ⟨hd, hc⟩ := band_iff.mp h3
      obtain ⟨bx, bz, htab⟩ := frameTab_eq fr sx sy
      rw [htab] at hc
      exact ⟨fr, bx, bz, piList env.k pis, (nth_eq env.frames f) ▸ hfr, piList_length _ _,
        allLt_iff.mp hlt, allDistinct_iff.mp hd, localContain_spec hc⟩

/-! ### The leaf -/

/-- **Local leaf.** If `localOk` passes on `cur` and the frame it names has a frame certificate
with a passed table check and the real-number facts, the box of `cur` is closed. -/
theorem localOk_sound {env : Env} {U : ℤ} {z : ℝ} {S : Fin (env.k + 2) → ℝ × ℝ} (hU : 0 < U)
    (hz : 0 < z) {cur : State} {f sx sy pis : ℕ} (h : localOk env cur f sx sy pis = true)
    (hfr : ∀ fr : LocalFrame, env.frames[f]? = some fr →
      ∃ F : Frame31 (env.k + 2), frameCheck F U env.S fr = true ∧ FrameSem z S F) :
    BoxClosed U z S (stateBox env cur) := by
  obtain ⟨fr, bx, bz, pl, hf, hlen, hlt, hnd, hcont⟩ := localOk_spec h
  obtain ⟨F, hFc, hFcheck, qs, hQ, hqa, hqb, hunit, hdiam, hframe⟩ := hfr fr hf
  obtain ⟨hab, htabs⟩ := frameCheck_spec hFc
  have htab := htabs bx bz
  -- the frame vertex and the table entry of every free point
  have hex : ∀ s : ℕ, ∃ m : Fin (env.k + 2), ∀ hs : s < pl.length,
      (movers F)[pl[s]]? = some m ∧ ∃ t : Box2, boxIn (getFast cur (2 + s)) t = true ∧
        entryCheck F U env.S bx bz t m = true := by
    intro s
    by_cases hs : s < pl.length
    · obtain ⟨t, ht, hb⟩ := hcont s hs
      obtain ⟨m, hm, he⟩ := tabCheck_getElem htab _ t ht
      exact ⟨m, fun _ => ⟨hm, t, hb, he⟩⟩
    · exact ⟨0, fun hs' => absurd hs' hs⟩
  choose g hg using hex
  have hginj : ∀ s s' : ℕ, s < pl.length → s' < pl.length → g s = g s' → s = s' := by
    intro s s' hs hs' he
    have h1 := (hg s hs).1
    have h2 := (hg s' hs').1
    rw [he, ← h2] at h1
    have hlt1 : pl[s] < (movers F).length := by
      have := (hg s hs).1
      exact (List.getElem?_eq_some_iff.mp this).1
    have hidx := (List.Nodup.getElem?_inj hlt1 (movers_nodup F)).mp h1
    exact (hnd.getElem_inj_iff).mp hidx
  have hgmov : ∀ s : ℕ, s < pl.length → g s ≠ F.a ∧ g s ≠ F.b := fun s hs =>
    ne_of_mem_movers (List.mem_of_getElem? (hg s hs).1)
  have h10 : (1 : Fin (env.k + 2)) ≠ 0 := (zero_ne_one_fin env.k).symm
  let τ : Fin (env.k + 2) → Fin (env.k + 2) := fun i =>
    if i = 0 then (if bx = true then F.b else F.a)
    else if i = 1 then (if bx = true then F.a else F.b) else g (i.val - 2)
  have hτ0 : τ 0 = if bx = true then F.b else F.a := by simp only [τ, ↓reduceIte]
  have hτ1 : τ 1 = if bx = true then F.a else F.b := by simp only [τ, h10, ↓reduceIte]
  have hτf : ∀ i : Fin (env.k + 2), i ≠ 0 → i ≠ 1 → τ i = g (i.val - 2) := by
    intro i h0 h1
    simp only [τ, h0, h1, ↓reduceIte]
  have hfree : ∀ i : Fin (env.k + 2), i ≠ 0 → i ≠ 1 → 2 ≤ i.val ∧ i.val - 2 < pl.length := by
    intro i h0 h1
    have h0' : i.val ≠ 0 := fun he => h0 (Fin.ext he)
    have h1' : i.val ≠ 1 := fun he => h1 (Fin.ext he)
    have := i.isLt
    omega
  have hinj : Function.Injective τ := by
    intro i j hij
    by_cases hi0 : i = 0
    · by_cases hj0 : j = 0
      · rw [hi0, hj0]
      · by_cases hj1 : j = 1
        · rw [hi0, hj1, hτ0, hτ1] at hij
          cases bx
          · exact absurd hij hab
          · exact absurd hij.symm hab
        · rw [hi0, hτ0, hτf j hj0 hj1] at hij
          have := hgmov _ (hfree j hj0 hj1).2
          cases bx
          · exact absurd hij.symm this.1
          · exact absurd hij.symm this.2
    · by_cases hi1 : i = 1
      · by_cases hj0 : j = 0
        · rw [hi1, hj0, hτ0, hτ1] at hij
          cases bx
          · exact absurd hij.symm hab
          · exact absurd hij hab
        · by_cases hj1 : j = 1
          · rw [hi1, hj1]
          · rw [hi1, hτ1, hτf j hj0 hj1] at hij
            have := hgmov _ (hfree j hj0 hj1).2
            cases bx
            · exact absurd hij.symm this.2
            · exact absurd hij.symm this.1
      · have hgi := hgmov _ (hfree i hi0 hi1).2
        by_cases hj0 : j = 0
        · rw [hj0, hτ0, hτf i hi0 hi1] at hij
          cases bx
          · exact absurd hij hgi.1
          · exact absurd hij hgi.2
        · by_cases hj1 : j = 1
          · rw [hj1, hτ1, hτf i hi0 hi1] at hij
            cases bx
            · exact absurd hij hgi.2
            · exact absurd hij hgi.1
          · rw [hτf i hi0 hi1, hτf j hj0 hj1] at hij
            have := hginj _ _ (hfree i hi0 hi1).2 (hfree j hj0 hj1).2 hij
            have := (hfree i hi0 hi1).1
            have := (hfree j hj0 hj1).1
            exact Fin.ext (by omega)
  have hUQ : (0 : ℚ) ≤ (U : ℚ) := by exact_mod_cast le_of_lt hU
  have hchk : localCheck F U (stateBox env cur) bx bz τ = true := by
    unfold localCheck
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
      true_implies, Bool.or_eq_true]
    refine ⟨⟨⟨⟨hU, hτ0⟩, hτ1⟩, List.nodup_ofFn.mpr hinj⟩, fun i => ?_⟩
    by_cases hi0 : i = 0
    · exact Or.inl (Or.inl hi0)
    · by_cases hi1 : i = 1
      · exact Or.inl (Or.inr hi1)
      · right
        obtain ⟨h2, hs⟩ := hfree i hi0 hi1
        obtain ⟨-, t, hb, he⟩ := hg _ hs
        rw [show 2 + (i.val - 2) = i.val by omega] at hb
        obtain ⟨b1, b2, b3, b4⟩ := boxIn_iff.mp hb
        unfold entryCheck at he
        simp only [Bool.and_eq_true, decide_eq_true_eq] at he
        obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := he
        rw [hτf i hi0 hi1]
        have c1 : (((getFast cur i.val).x1 : ℤ) - env.S : ℤ) ≤ ((t.x1 : ℤ) - env.S : ℤ) := by omega
        have c2 : ((t.x0 : ℤ) - env.S : ℤ) ≤ (((getFast cur i.val).x0 : ℤ) - env.S : ℤ) := by omega
        have c3 : (((getFast cur i.val).y1 : ℤ) - env.S : ℤ) ≤ ((t.y1 : ℤ) - env.S : ℤ) := by omega
        have c4 : ((t.y0 : ℤ) - env.S : ℤ) ≤ (((getFast cur i.val).y0 : ℤ) - env.S : ℤ) := by omega
        have m1 := div_le_div_of_nonneg_right (Int.cast_le (R := ℚ).mpr c1) hUQ
        have m2 := div_le_div_of_nonneg_right (Int.cast_le (R := ℚ).mpr c2) hUQ
        have m3 := div_le_div_of_nonneg_right (Int.cast_le (R := ℚ).mpr c3) hUQ
        have m4 := div_le_div_of_nonneg_right (Int.cast_le (R := ℚ).mpr c4) hUQ
        exact ⟨⟨⟨le_trans (sub_le_sub_right m1 _) e1, le_trans (sub_le_sub_left m2 _) e2⟩,
          le_trans (sub_le_sub_right m3 _) e3⟩, le_trans (sub_le_sub_left m4 _) e4⟩
  exact boxClosed_local hz F hFcheck hQ hqa hqb hunit hdiam hframe hchk

/-- Outcome of a `LOCAL` word. -/
def LocalWord (env : Env) (cur : State) (stack : List State) (deps : List Key) (v : VM) : Prop :=
  v = VM.fail ∨ (v = closeLeaf stack deps ∧ ∃ f sx sy pis : ℕ,
    localOk env cur f sx sy pis = true)

theorem execLocal_word (env : Env) (cur : State) (stack : List State) (deps : List Key)
    (r : ℕ) : LocalWord env cur stack deps (execLocal env cur stack deps r) := by
  unfold execLocal
  dsimp only
  split
  · rename_i hb
    exact Or.inr ⟨rfl, _, _, _, _, hb⟩
  · exact Or.inl rfl

end N101213Sound
