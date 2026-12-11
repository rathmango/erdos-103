import N101213RootSound.Inst10

open N101213VM N101213Core N101213RootSound N10Cert

/-! L3 tamper `T13_cell_box_moved` (expected: FAIL). env10 pool cell 3: x_hi + 1 of its cell box. -/

def envP (v : Nat) (g : Cell → Cell) : Env :=
  { env10 with pool := env10.pool.set v (g (env10.pool.getD v default)) }

theorem t : ∀ v, v < (pool grid10).length →
    boxInt env10.S ((envP 3 fun c => { c with box := { c.box with x1 := c.box.x1 + 1 } }).pool.getD v default).box =
      cellBox grid10 (poolCell grid10 v) := by decide +kernel
