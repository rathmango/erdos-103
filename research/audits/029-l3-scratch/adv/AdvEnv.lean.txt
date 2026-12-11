import N101213Sound
import N101213RootSound

/-! L3 auditor: tampered copies of `env12` (structure updates of single entries). -/

open N101213VM N101213Core N101213Sound N101213RootSound N12Cert

namespace L3AdvEnv

/-! ### A3: local-frame enclosures (outward = must be rejected, inward = sound, accepted) -/

def fr (f : Nat) : LocalFrame := env12.frames.getD f ⟨[], [], [], []⟩

def setFr (f : Nat) (g : LocalFrame → LocalFrame) : Env :=
  { env12 with frames := env12.frames.set f (g (fr f)) }

def modBox (l : List Box2) (i : Nat) (h : Box2 → Box2) : List Box2 := l.set i (h (l.getD i Box2.zero))

-- frame 2, table T[1][0], vertex entry 5: x_lo - 1 (outward)
def eF2out : Env := setFr 2 fun r => { r with t10 := modBox r.t10 5 fun b => ⟨b.x0 - 1, b.x1, b.y0, b.y1⟩ }
-- same entry, x_lo + 1 (inward)
def eF2in : Env := setFr 2 fun r => { r with t10 := modBox r.t10 5 fun b => ⟨b.x0 + 1, b.x1, b.y0, b.y1⟩ }
-- frame 5, table T[1][1], entry 9: y_hi + 1 (outward)
def eF5out : Env := setFr 5 fun r => { r with t11 := modBox r.t11 9 fun b => ⟨b.x0, b.x1, b.y0, b.y1 + 1⟩ }
-- frame 3, table T[0][1], entry 7: x_hi + 1 (outward)
def eF3out : Env := setFr 3 fun r => { r with t01 := modBox r.t01 7 fun b => ⟨b.x0, b.x1 + 1, b.y0, b.y1⟩ }
-- frame 0, table T[0][0], entry 3 and entry 4 exchanged (vertex order permuted)
def eF0swap : Env := setFr 0 fun r =>
  { r with t00 := (r.t00.set 3 (r.t00.getD 4 Box2.zero)).set 4 (r.t00.getD 3 Box2.zero) }
-- a frame dropped (5 frames instead of 6)
def eDrop : Env := { env12 with frames := env12.frames.take 5 }

theorem a3_F2out : chunkTablesCheck eF2out U12 Fs12 = false := by decide +kernel
theorem a3_F2in : chunkTablesCheck eF2in U12 Fs12 = true := by decide +kernel
theorem a3_F5out : chunkTablesCheck eF5out U12 Fs12 = false := by decide +kernel
theorem a3_F3out : chunkTablesCheck eF3out U12 Fs12 = false := by decide +kernel
theorem a3_F0swap : chunkTablesCheck eF0swap U12 Fs12 = false := by decide +kernel
theorem a3_drop : chunkTablesCheck eDrop U12 Fs12 = false := by decide +kernel
theorem a3_ctl : chunkTablesCheck env12 U12 Fs12 = true := by decide +kernel

/-! ### A4: root tables (compatibility digit, count digit, V4 map, cell box) -/

def cell (v : Nat) : Cell := env12.pool.getD v default

def setCell (v : Nat) (g : Cell → Cell) : Env := { env12 with pool := env12.pool.set v (g (cell v)) }

-- pool cell 3: the compatibility digit for w = 20 of `row` flipped
def eRow : Env := setCell 3 fun c =>
  { c with row := if c.row / 32 ^ 20 % 2 = 1 then c.row - 32 ^ 20 else c.row + 32 ^ 20 }
-- pool cell 20: the count digit for w = 3 of `rowRev` flipped
def eRowRev : Env := setCell 20 fun c =>
  { c with rowRev := if c.rowRev / 32 ^ (28 - 1 - 3) % 32 = 1 then c.rowRev - 32 ^ 24
                     else c.rowRev + 32 ^ 24 }
-- pool cell 0: g3 doubled
def eG3 : Env := setCell 0 fun c => { c with g3 := 2 * c.g3 }
-- pool cell 11: cell box moved by one grid unit in y
def eBox : Env := setCell 11 fun c => { c with box := ⟨c.box.x0, c.box.x1, c.box.y0 + 1, c.box.y1 + 1⟩ }

theorem a4_row : ¬ RootTablesOK eRow grid12 10 := fun h =>
  absurd (h.row_iff 3 (by decide +kernel) 20 (by decide +kernel)) (by decide +kernel)
theorem a4_rowRev : ¬ RootTablesOK eRowRev grid12 10 := fun h =>
  absurd (h.rowRev_digit 20 (by decide +kernel) 3 (by decide +kernel)) (by decide +kernel)
theorem a4_g3 : ¬ RootTablesOK eG3 grid12 10 := fun h =>
  absurd (h.g3_eq 0 (by decide +kernel)) (by decide +kernel)
theorem a4_box : ¬ RootTablesOK eBox grid12 10 := fun h =>
  absurd (h.box_eq 11 (by decide +kernel)) (by decide +kernel)

/-- The flipped compatibility digit of `eRow` is a real compatibility (so the tampered table
would prune a genuine branch of the search): -/
theorem a4_row_genuine : (env12.pool.getD 3 default).row / 32 ^ 20 % 2 = 1 ∧ PoolCompat grid12 3 20 :=
  by decide +kernel

/-! ### A5: scalars -/

def eN : Env := { env12 with geo := ⟨13, env12.geo.U2, env12.geo.L⟩ }
def eK : Env := { env12 with k := 11 }
def eU : Env := { env12 with U := env12.U + 1 }

theorem a5_n : ∀ (z : ℝ) (S : Fin (eN.k + 2) → ℝ × ℝ), ¬ ChunkTablesOK eN U12 z S :=
  fun _ _ T => absurd T.scalars.n_eq (by decide +kernel)
theorem a5_k : eK.wfScalars = false := by decide +kernel
theorem a5_U : ∀ (z : ℝ) (S : Fin (eU.k + 2) → ℝ × ℝ), ¬ ChunkTablesOK eU U12 z S :=
  fun _ _ T => absurd T.scalars.U_eq (by decide +kernel)
theorem a5_U_root : ¬ RootTablesOK eU grid12 10 := fun h => absurd h.U_eq (by decide +kernel)

end L3AdvEnv
