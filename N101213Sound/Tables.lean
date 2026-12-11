module

public import N101213Sound.Basic

/-!
# `N101213Sound.Tables`: the table facts the chunk checks rely on

`ChunkTablesOK env U z S` collects everything the per-word soundness proofs use about the
environment `env` of the replay VM, for a grid scale `U : ℤ`, a squared diameter `z : ℝ` and a
labelled candidate `S : Fin (env.k + 2) → ℝ × ℝ`:

* `z_pos`: `0 < z`;
* `cutoff`: `env.geo.L ≤ U² / z` as real numbers (the integer cutoff of every lower pair bound);
* `tables`: a list `Fs` of Lemma 3.1 frame certificates, one per local frame of `env`, such that
  the Boolean check `chunkTablesCheck env U Fs` passes and every `F ∈ Fs` satisfies `FrameSem z S F`.

`chunkTablesCheck env U Fs` is a kernel-evaluable Boolean:

* `env.wfScalars`: `U2 = U · U`, `S = 2 U`, `SU = S + U` (the anchors `(S, S)`, `(SU, S)` and
  the constants `U2`, `S`, `SU` of the cone test), `k + 2 = n`, `n ≤ 16`, `m ≤ 31`;
* `env.U = U` and `0 < U`;
* `framesCheck U env.S env.frames Fs`: the lists have the same length and, frame by frame,
  `frameCheck F U S fr`: the anchors of `F` are distinct and each of the four tables
  `T[sx][sy]` of `fr` has one entry per moving vertex of `F` (in increasing vertex order,
  `movers F`), each entry `t = ⟨x_lo, x_hi, y_lo, y_hi⟩` satisfying the outward containment
  `(x_hi - S) / U - q̃.x.lo ≤ R`, `q̃.x.hi - (x_lo - S) / U ≤ R` (and the same on `y`) against
  the transformed enclosure `q̃ = reflQ sx sy (F.Q m)` (`entryCheck`, ISA section 2).

`FrameSem z S F` is the real-number content: `F.check = true` and an exact realization `qs`
inside the enclosures with the anchors at `(0, 0)`, `(1, 0)`, unit edges of squared length
`1 / z`, diameter edges of squared length `1`, and `‖qs v - qs w‖² = ‖S v - S w‖² / z`.

`Scalars env U` is the arithmetic content of the scalar checks; `vadm_cfg` turns an admissible
configuration into the pair bounds `L ≤ ‖Y_i - Y_j‖² ≤ U2` of its shifted configuration.
-/

@[expose] public section

namespace N101213Sound

open N101213Core N101213VM

/-! ### Scalars -/

/-- The arithmetic content of `env.wfScalars` and `env.U = U`. -/
structure Scalars (env : Env) (U : ℤ) : Prop where
  n_eq : env.geo.n = env.k + 2
  n_le : env.k + 2 ≤ 16
  U2_eq : env.geo.U2 = env.U * env.U
  S_eq : env.S = 2 * env.U
  SU_eq : env.SU = env.S + env.U
  U_eq : (env.U : ℤ) = U

theorem scalars_of_wf {env : Env} {U : ℤ} (h : env.wfScalars = true) (hU : (env.U : ℤ) = U) :
    Scalars env U := by
  unfold Env.wfScalars at h
  simp only [band_iff, beq_iff, ble_iff] at h
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h
  have h4' : env.k + 2 = env.geo.n := h4
  exact ⟨h4'.symm, h4' ▸ h5, h1, h2, h3, hU⟩

theorem Scalars.U_real {env : Env} {U : ℤ} (hS : Scalars env U) : (U : ℝ) = (env.U : ℝ) := by
  rw [← hS.U_eq]
  simp

theorem Scalars.U2_real {env : Env} {U : ℤ} (hS : Scalars env U) :
    ((env.geo.U2 : ℕ) : ℝ) = (U : ℝ) ^ 2 := by
  rw [hS.U2_eq, hS.U_real]
  push_cast
  ring

/-- The shifted configuration of an admissible configuration satisfies the pair bounds of the
VM: `L ≤ ‖Y_i - Y_j‖² ≤ U2`. -/
theorem vadm_cfg {env : Env} {U : ℤ} (hS : Scalars env U) {s : ℝ}
    {X : Fin (env.k + 2) → ℝ × ℝ} (hX : Admissible U s X) (hL : ((env.geo.L : ℕ) : ℝ) ≤ s) :
    VAdm (env.k + 2) env.geo.U2 env.geo.L (cfg env X) := by
  constructor
  · intro i j hi hj hij
    rw [cfg_of_lt env X hi, cfg_of_lt env X hj, distSq_shift]
    exact hL.trans (hX.lower ⟨i, hi⟩ ⟨j, hj⟩ fun h => hij (congrArg Fin.val h))
  · intro i j hi hj
    rw [cfg_of_lt env X hi, cfg_of_lt env X hj, distSq_shift, hS.U2_real]
    exact hX.upper ⟨i, hi⟩ ⟨j, hj⟩

/-! ### Local-frame tables -/

/-- The moving vertices of a frame, in increasing vertex order. -/
def movers {n : ℕ} (F : Frame31 n) : List (Fin n) :=
  (List.finRange n).filter fun m => decide (m ≠ F.a) && decide (m ≠ F.b)

theorem movers_nodup {n : ℕ} (F : Frame31 n) : (movers F).Nodup :=
  (List.nodup_finRange n).filter _

theorem ne_of_mem_movers {n : ℕ} {F : Frame31 n} {m : Fin n} (h : m ∈ movers F) :
    m ≠ F.a ∧ m ≠ F.b := by
  unfold movers at h
  simpa using (List.mem_filter.mp h).2

/-- Table `T[sx][sy]` of a local frame. -/
def tabOf (fr : LocalFrame) (sx sy : Bool) : List Box2 :=
  match sx, sy with
  | false, false => fr.t00
  | false, true => fr.t01
  | true, false => fr.t10
  | true, true => fr.t11

/-- One table entry against one frame vertex: the outward containment of ISA section 2. -/
def entryCheck {n : ℕ} (F : Frame31 n) (U : ℤ) (S : ℕ) (sx sy : Bool) (t : Box2) (m : Fin n) :
    Bool :=
  decide ((((t.x1 : ℤ) - S : ℤ) : ℚ) / (U : ℚ) - (reflQ sx sy (F.Q m)).1.lo ≤ F.R) &&
    decide ((reflQ sx sy (F.Q m)).1.hi - (((t.x0 : ℤ) - S : ℤ) : ℚ) / (U : ℚ) ≤ F.R) &&
    decide ((((t.y1 : ℤ) - S : ℤ) : ℚ) / (U : ℚ) - (reflQ sx sy (F.Q m)).2.lo ≤ F.R) &&
    decide ((reflQ sx sy (F.Q m)).2.hi - (((t.y0 : ℤ) - S : ℤ) : ℚ) / (U : ℚ) ≤ F.R)

/-- A table against the list of moving vertices: same length, entrywise `entryCheck`. -/
def tabCheck {n : ℕ} (F : Frame31 n) (U : ℤ) (S : ℕ) (sx sy : Bool) :
    List Box2 → List (Fin n) → Bool
  | [], [] => true
  | t :: ts, m :: ms => entryCheck F U S sx sy t m && tabCheck F U S sx sy ts ms
  | _, _ => false

/-- One local frame of the environment against one frame certificate. -/
def frameCheck {n : ℕ} (F : Frame31 n) (U : ℤ) (S : ℕ) (fr : LocalFrame) : Bool :=
  decide (F.a ≠ F.b) && tabCheck F U S false false fr.t00 (movers F) &&
    tabCheck F U S false true fr.t01 (movers F) && tabCheck F U S true false fr.t10 (movers F) &&
    tabCheck F U S true true fr.t11 (movers F)

/-- The local frames of the environment against a list of frame certificates. -/
def framesCheck {n : ℕ} (U : ℤ) (S : ℕ) : List LocalFrame → List (Frame31 n) → Bool
  | [], [] => true
  | fr :: frs, F :: Fs => frameCheck F U S fr && framesCheck U S frs Fs
  | _, _ => false

/-- **The Boolean table check** (kernel-evaluable). -/
def chunkTablesCheck (env : Env) (U : ℤ) (Fs : List (Frame31 (env.k + 2))) : Bool :=
  env.wfScalars && decide ((env.U : ℤ) = U) && decide (0 < U) &&
    framesCheck U env.S env.frames Fs

theorem tabCheck_getElem {n : ℕ} {F : Frame31 n} {U : ℤ} {S : ℕ} {sx sy : Bool} :
    ∀ {tab : List Box2} {mov : List (Fin n)}, tabCheck F U S sx sy tab mov = true →
      ∀ (p : ℕ) (t : Box2), tab[p]? = some t →
        ∃ m, mov[p]? = some m ∧ entryCheck F U S sx sy t m = true
  | [], [], _, p, t, ht => by simp at ht
  | [], _ :: _, h, _, _, _ => by simp [tabCheck] at h
  | _ :: _, [], h, _, _, _ => by simp [tabCheck] at h
  | t0 :: ts, m0 :: ms, h, p, t, ht => by
    simp only [tabCheck, Bool.and_eq_true] at h
    cases p with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ht
      subst ht
      exact ⟨m0, by simp, h.1⟩
    | succ p =>
      simp only [List.getElem?_cons_succ] at ht ⊢
      exact tabCheck_getElem h.2 p t ht

theorem frameCheck_spec {n : ℕ} {F : Frame31 n} {U : ℤ} {S : ℕ} {fr : LocalFrame}
    (h : frameCheck F U S fr = true) :
    F.a ≠ F.b ∧ ∀ sx sy : Bool, tabCheck F U S sx sy (tabOf fr sx sy) (movers F) = true := by
  unfold frameCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hab, h00⟩, h01⟩, h10⟩, h11⟩ := h
  refine ⟨hab, fun sx sy => ?_⟩
  cases sx <;> cases sy <;> assumption

theorem framesCheck_getElem {n : ℕ} {U : ℤ} {S : ℕ} :
    ∀ {frs : List LocalFrame} {Fs : List (Frame31 n)}, framesCheck U S frs Fs = true →
      ∀ (f : ℕ) (fr : LocalFrame), frs[f]? = some fr → ∃ F ∈ Fs, frameCheck F U S fr = true
  | [], [], _, f, fr, hf => by simp at hf
  | [], _ :: _, h, _, _, _ => by simp [framesCheck] at h
  | _ :: _, [], h, _, _, _ => by simp [framesCheck] at h
  | fr0 :: frs, F0 :: Fs, h, f, fr, hf => by
    simp only [framesCheck, Bool.and_eq_true] at h
    cases f with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hf
      subst hf
      exact ⟨F0, List.mem_cons_self, h.1⟩
    | succ f =>
      simp only [List.getElem?_cons_succ] at hf
      obtain ⟨F, hF, hc⟩ := framesCheck_getElem h.2 f fr hf
      exact ⟨F, List.mem_cons_of_mem _ hF, hc⟩

/-! ### The table predicate -/

/-- Real-number content of a frame certificate for the candidate `S` with squared diameter
`z`: the hypotheses of `N101213Core.boxClosed_local`. -/
def FrameSem {k : ℕ} (z : ℝ) (S : Fin (k + 2) → ℝ × ℝ) (F : Frame31 (k + 2)) : Prop :=
  F.check = true ∧ ∃ qs : Fin (k + 2) → ℝ × ℝ, (∀ m, InQBox (F.Q m) (qs m)) ∧
    qs F.a = (0, 0) ∧ qs F.b = (1, 0) ∧
    (∀ e ∈ F.edges, e.diam = false → distSq (qs e.i) (qs e.j) = 1 / z) ∧
    (∀ e ∈ F.edges, e.diam = true → distSq (qs e.i) (qs e.j) = 1) ∧
    ∀ v w, distSq (qs v) (qs w) = distSq (S v) (S w) / z

/-- **`ChunkTablesOK env U z S`**: every table fact the chunk checks rely on (file header). -/
structure ChunkTablesOK (env : Env) (U : ℤ) (z : ℝ) (S : Fin (env.k + 2) → ℝ × ℝ) : Prop where
  z_pos : 0 < z
  cutoff : ((env.geo.L : ℕ) : ℝ) ≤ (U : ℝ) ^ 2 / z
  tables : ∃ Fs : List (Frame31 (env.k + 2)),
    chunkTablesCheck env U Fs = true ∧ ∀ F ∈ Fs, FrameSem z S F

section

variable {env : Env} {U : ℤ} {z : ℝ} {S : Fin (env.k + 2) → ℝ × ℝ}

theorem ChunkTablesOK.scalars (T : ChunkTablesOK env U z S) : Scalars env U := by
  obtain ⟨Fs, hc, -⟩ := T.tables
  unfold chunkTablesCheck at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact scalars_of_wf hc.1.1.1 hc.1.1.2

theorem ChunkTablesOK.U_pos (T : ChunkTablesOK env U z S) : 0 < U := by
  obtain ⟨Fs, hc, -⟩ := T.tables
  unfold chunkTablesCheck at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  exact hc.1.2

/-- Every local frame of the environment has a frame certificate with a passed table check
and the real-number facts. -/
theorem ChunkTablesOK.frame (T : ChunkTablesOK env U z S) {f : ℕ} {fr : LocalFrame}
    (hf : env.frames[f]? = some fr) :
    ∃ F : Frame31 (env.k + 2), frameCheck F U env.S fr = true ∧ FrameSem z S F := by
  obtain ⟨Fs, hc, hsem⟩ := T.tables
  unfold chunkTablesCheck at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨F, hF, hfc⟩ := framesCheck_getElem hc.2 f fr hf
  exact ⟨F, hfc, hsem F hF⟩

/-- The pair bounds of the shifted configuration, from the table facts. -/
theorem ChunkTablesOK.vadm (T : ChunkTablesOK env U z S) {s : ℝ} {X : Fin (env.k + 2) → ℝ × ℝ}
    (hs : (U : ℝ) ^ 2 / z ≤ s) (hX : Admissible U s X) :
    VAdm (env.k + 2) env.geo.U2 env.geo.L (cfg env X) :=
  vadm_cfg T.scalars hX (T.cutoff.trans hs)

end

end N101213Sound
