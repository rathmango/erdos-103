import N101213RootSound.Inst10

open N101213VM N101213Core N101213RootSound N10Cert

/-! L3 tamper `T12_row_digit_flip` (expected: FAIL). env10 pool cell 5: compatibility digit 32^9 of row flipped. -/

def envP (v : Nat) (g : Cell → Cell) : Env :=
  { env10 with pool := env10.pool.set v (g (env10.pool.getD v default)) }

theorem t : ∀ v, v < (pool grid10).length → ∀ w, w < (pool grid10).length →
    (((envP 5 fun c => { c with row := c.row + 32 ^ 9 }).pool.getD v default).row / 32 ^ w % 2 = 1 ↔
      PoolCompat grid10 v w) := by decide +kernel
