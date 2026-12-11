# Generates AdvEnv.lean: each case stated as P (isTrue) and as ¬P (isFalse), both by decide +kernel.
cases = [
 ("E0_ctrl_U", "((env13.U : Nat) : Int) = grid13.U"),
 ("E0_ctrl_g1", "∀ v, v < (pool grid13).length → (env13.pool.getD v default).g1 = 2 ^ ((pool grid13).length - 1 - poolMap grid13 (rho1 grid13.ny) v)"),
 ("E0_ctrl_box", "∀ v, v < (pool grid13).length → boxInt env13.S (env13.pool.getD v default).box = cellBox grid13 (poolCell grid13 v)"),
 ("E1_wf", "envU.wfScalars = true"),
 ("E1_U", "((envU.U : Nat) : Int) = grid13.U"),
 ("E1_chunk", "chunkTablesCheck envU U13 Fs13 = true"),
 ("E2_g1", "∀ v, v < (pool grid13).length → (envG1.pool.getD v default).g1 = 2 ^ ((pool grid13).length - 1 - poolMap grid13 (rho1 grid13.ny) v)"),
 ("E3_box", "∀ v, v < (pool grid13).length → boxInt envBox.S (envBox.pool.getD v default).box = cellBox grid13 (poolCell grid13 v)"),
 ("F0_ctrl", "chunkTablesCheck env13 U13 Fs13 = true"),
 ("F1_y0_out1", "chunkTablesCheck (envFr fun b => ⟨b.x0, b.x1, b.y0 - 1, b.y1⟩) U13 Fs13 = true"),
 ("F2_y0_outBig", "chunkTablesCheck (envFr fun b => ⟨b.x0, b.x1, b.y0 - 3019898, b.y1⟩) U13 Fs13 = true"),
 ("F3_y0_in1_ctrl", "chunkTablesCheck (envFr fun b => ⟨b.x0, b.x1, b.y0 + 1, b.y1⟩) U13 Fs13 = true"),
 ("F4_x1_out1", "chunkTablesCheck (envFr fun b => ⟨b.x0, b.x1 + 1, b.y0, b.y1⟩) U13 Fs13 = true"),
 ("F5_frames_dropped", "chunkTablesCheck { env13 with frames := env13.frames.take 5 } U13 Fs13 = true"),
 ("C0_ctrl", "(L13 : ℚ) * zCertHi ≤ (U13 : ℚ) ^ 2"),
 ("C1_L1_hi", "((L13 + 1 : Int) : ℚ) * zCertHi ≤ (U13 : ℚ) ^ 2"),
 ("C1_L1_lo", "((L13 + 1 : Int) : ℚ) * zCertLo ≤ (U13 : ℚ) ^ 2"),
 ("C2_envL", "((envL.geo.L : ℕ) : ℤ) = L13"),
 ("B0_ctrl", "Bracket13 zSealLo zSealHi"),
 ("B1_lo_above_root", "Bracket13 (9935 / 1000) (994 / 100)"),
 ("B2_hi_below_root", "Bracket13 (993 / 100) (99300357 / 10000000)"),
 ("B3_lo_outside", "Bracket13 (992 / 100) (994 / 100)"),
 ("B4_tight_ctrl", "Bracket13 (99300357 / 10000000) (99300358 / 10000000)"),
 ("T0_ctrl", "Nat.beq 16 N13Replay.cr0_15.size = true"),
 ("T1_size17", "treeSized (CoreTree.node 17 N13Replay.cr0_15 N13Replay.cr16_32) = true"),
 ("T2_beq17", "Nat.beq 17 N13Replay.cr0_15.size = true"),
]
hdr = '''import N13Bridge.Tables13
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

'''
out = [hdr]
for name, p in cases:
    out.append(f"theorem {name}_isTrue : {p} := by decide +kernel\n")
    out.append(f"theorem {name}_isFalse : ¬ ({p}) := by decide +kernel\n")
out.append("\nend L3AdvEnv\n")
open('<l3-packet>/l3_scratch/adv/AdvEnv.lean', 'w').write(''.join(out))
