import N13Bridge.Tables13
import N101213RootSound.Inst13
import N13Replay.Tab

/-! L3 auditor adversarial cases on env13 / frames / cutoff / bracket / core-tree sizes.
Each case is stated as `P` (`_isTrue`) and as `¬P` (`_isFalse`), both by `decide +kernel`;
exactly one of the two must elaborate. -/

namespace L3AdvEnv
open N101213VM N101213Core N101213Sound N101213RootSound N101213CoreVM N13Cert N13Bridge

def modAt {α : Type} : List α → Nat → (α → α) → List α
  | [], _, _ => []
  | a :: l, 0, f => f a :: l
  | a :: l, n+1, f => a :: modAt l n f

def U1 : Nat := env13.U + 1
def envU : Env := ⟨⟨env13.geo.n, U1 * U1, env13.geo.L⟩, U1, 2 * U1, 3 * U1, env13.k, env13.frames,
  env13.m, env13.bm, env13.pool⟩
def g1mut (c : Cell) : Cell := { c with g1 := 2 * c.g1 }
def envG1 : Env := { env13 with pool := modAt env13.pool 5 g1mut }
def box5 : Box2 := (env13.pool.getD 5 default).box
def box6 : Box2 := (env13.pool.getD 6 default).box
def setBox (b : Box2) (c : Cell) : Cell := { c with box := b }
def envBox : Env := { env13 with pool := modAt (modAt env13.pool 5 (setBox box6)) 6 (setBox box5) }
def frMut (f : Box2 → Box2) (fr : LocalFrame) : LocalFrame := { fr with t11 := modAt fr.t11 7 f }
def envFr (f : Box2 → Box2) : Env := { env13 with frames := modAt env13.frames 3 (frMut f) }
def envL : Env := { env13 with geo := ⟨env13.geo.n, env13.geo.U2, env13.geo.L - 1⟩ }

theorem E0_ctrl_U_isTrue : ((env13.U : Nat) : Int) = grid13.U := by decide +kernel
theorem E0_ctrl_U_isFalse : ¬ (((env13.U : Nat) : Int) = grid13.U) := by decide +kernel
theorem E0_ctrl_g1_isTrue : ∀ v, v < (pool grid13).length → (env13.pool.getD v default).g1 = 2 ^ ((pool grid13).length - 1 - poolMap grid13 (rho1 grid13.ny) v) := by decide +kernel
theorem E0_ctrl_g1_isFalse : ¬ (∀ v, v < (pool grid13).length → (env13.pool.getD v default).g1 = 2 ^ ((pool grid13).length - 1 - poolMap grid13 (rho1 grid13.ny) v)) := by decide +kernel
theorem E0_ctrl_box_isTrue : ∀ v, v < (pool grid13).length → boxInt env13.S (env13.pool.getD v default).box = cellBox grid13 (poolCell grid13 v) := by decide +kernel
theorem E0_ctrl_box_isFalse : ¬ (∀ v, v < (pool grid13).length → boxInt env13.S (env13.pool.getD v default).box = cellBox grid13 (poolCell grid13 v)) := by decide +kernel
theorem E1_wf_isTrue : envU.wfScalars = true := by decide +kernel
theorem E1_wf_isFalse : ¬ (envU.wfScalars = true) := by decide +kernel
theorem E1_U_isTrue : ((envU.U : Nat) : Int) = grid13.U := by decide +kernel
theorem E1_U_isFalse : ¬ (((envU.U : Nat) : Int) = grid13.U) := by decide +kernel
theorem E1_chunk_isTrue : chunkTablesCheck envU U13 Fs13 = true := by decide +kernel
theorem E1_chunk_isFalse : ¬ (chunkTablesCheck envU U13 Fs13 = true) := by decide +kernel
theorem E2_g1_isTrue : ∀ v, v < (pool grid13).length → (envG1.pool.getD v default).g1 = 2 ^ ((pool grid13).length - 1 - poolMap grid13 (rho1 grid13.ny) v) := by decide +kernel
theorem E2_g1_isFalse : ¬ (∀ v, v < (pool grid13).length → (envG1.pool.getD v default).g1 = 2 ^ ((pool grid13).length - 1 - poolMap grid13 (rho1 grid13.ny) v)) := by decide +kernel
theorem E3_box_isTrue : ∀ v, v < (pool grid13).length → boxInt envBox.S (envBox.pool.getD v default).box = cellBox grid13 (poolCell grid13 v) := by decide +kernel
theorem E3_box_isFalse : ¬ (∀ v, v < (pool grid13).length → boxInt envBox.S (envBox.pool.getD v default).box = cellBox grid13 (poolCell grid13 v)) := by decide +kernel
theorem F0_ctrl_isTrue : chunkTablesCheck env13 U13 Fs13 = true := by decide +kernel
theorem F0_ctrl_isFalse : ¬ (chunkTablesCheck env13 U13 Fs13 = true) := by decide +kernel
theorem F1_y0_out1_isTrue : chunkTablesCheck (envFr fun b => ⟨b.x0, b.x1, b.y0 - 1, b.y1⟩) U13 Fs13 = true := by decide +kernel
theorem F1_y0_out1_isFalse : ¬ (chunkTablesCheck (envFr fun b => ⟨b.x0, b.x1, b.y0 - 1, b.y1⟩) U13 Fs13 = true) := by decide +kernel
theorem F2_y0_outBig_isTrue : chunkTablesCheck (envFr fun b => ⟨b.x0, b.x1, b.y0 - 3019898, b.y1⟩) U13 Fs13 = true := by decide +kernel
theorem F2_y0_outBig_isFalse : ¬ (chunkTablesCheck (envFr fun b => ⟨b.x0, b.x1, b.y0 - 3019898, b.y1⟩) U13 Fs13 = true) := by decide +kernel
theorem F3_y0_in1_ctrl_isTrue : chunkTablesCheck (envFr fun b => ⟨b.x0, b.x1, b.y0 + 1, b.y1⟩) U13 Fs13 = true := by decide +kernel
theorem F3_y0_in1_ctrl_isFalse : ¬ (chunkTablesCheck (envFr fun b => ⟨b.x0, b.x1, b.y0 + 1, b.y1⟩) U13 Fs13 = true) := by decide +kernel
theorem F4_x1_out1_isTrue : chunkTablesCheck (envFr fun b => ⟨b.x0, b.x1 + 1, b.y0, b.y1⟩) U13 Fs13 = true := by decide +kernel
theorem F4_x1_out1_isFalse : ¬ (chunkTablesCheck (envFr fun b => ⟨b.x0, b.x1 + 1, b.y0, b.y1⟩) U13 Fs13 = true) := by decide +kernel
theorem F5_frames_dropped_isTrue : chunkTablesCheck { env13 with frames := env13.frames.take 5 } U13 Fs13 = true := by decide +kernel
theorem F5_frames_dropped_isFalse : ¬ (chunkTablesCheck { env13 with frames := env13.frames.take 5 } U13 Fs13 = true) := by decide +kernel
theorem C0_ctrl_isTrue : (L13 : ℚ) * zCertHi ≤ (U13 : ℚ) ^ 2 := by decide +kernel
theorem C0_ctrl_isFalse : ¬ ((L13 : ℚ) * zCertHi ≤ (U13 : ℚ) ^ 2) := by decide +kernel
theorem C1_L1_hi_isTrue : ((L13 + 1 : Int) : ℚ) * zCertHi ≤ (U13 : ℚ) ^ 2 := by decide +kernel
theorem C1_L1_hi_isFalse : ¬ (((L13 + 1 : Int) : ℚ) * zCertHi ≤ (U13 : ℚ) ^ 2) := by decide +kernel
theorem C1_L1_lo_isTrue : ((L13 + 1 : Int) : ℚ) * zCertLo ≤ (U13 : ℚ) ^ 2 := by decide +kernel
theorem C1_L1_lo_isFalse : ¬ (((L13 + 1 : Int) : ℚ) * zCertLo ≤ (U13 : ℚ) ^ 2) := by decide +kernel
theorem C2_envL_isTrue : ((envL.geo.L : ℕ) : ℤ) = L13 := by decide +kernel
theorem C2_envL_isFalse : ¬ (((envL.geo.L : ℕ) : ℤ) = L13) := by decide +kernel
theorem B0_ctrl_isTrue : Bracket13 zSealLo zSealHi := by decide +kernel
theorem B0_ctrl_isFalse : ¬ (Bracket13 zSealLo zSealHi) := by decide +kernel
theorem B1_lo_above_root_isTrue : Bracket13 (9935 / 1000) (994 / 100) := by decide +kernel
theorem B1_lo_above_root_isFalse : ¬ (Bracket13 (9935 / 1000) (994 / 100)) := by decide +kernel
theorem B2_hi_below_root_isTrue : Bracket13 (993 / 100) (99300357 / 10000000) := by decide +kernel
theorem B2_hi_below_root_isFalse : ¬ (Bracket13 (993 / 100) (99300357 / 10000000)) := by decide +kernel
theorem B3_lo_outside_isTrue : Bracket13 (992 / 100) (994 / 100) := by decide +kernel
theorem B3_lo_outside_isFalse : ¬ (Bracket13 (992 / 100) (994 / 100)) := by decide +kernel
theorem B4_tight_ctrl_isTrue : Bracket13 (99300357 / 10000000) (99300358 / 10000000) := by decide +kernel
theorem B4_tight_ctrl_isFalse : ¬ (Bracket13 (99300357 / 10000000) (99300358 / 10000000)) := by decide +kernel
theorem T0_ctrl_isTrue : Nat.beq 16 N13Replay.cr0_15.size = true := by decide +kernel
theorem T0_ctrl_isFalse : ¬ (Nat.beq 16 N13Replay.cr0_15.size = true) := by decide +kernel
theorem T1_size17_isTrue : treeSized (CoreTree.node 17 N13Replay.cr0_15 N13Replay.cr16_32) = true := by decide +kernel
theorem T1_size17_isFalse : ¬ (treeSized (CoreTree.node 17 N13Replay.cr0_15 N13Replay.cr16_32) = true) := by decide +kernel
theorem T2_beq17_isTrue : Nat.beq 17 N13Replay.cr0_15.size = true := by decide +kernel
theorem T2_beq17_isFalse : ¬ (Nat.beq 17 N13Replay.cr0_15.size = true) := by decide +kernel

end L3AdvEnv
