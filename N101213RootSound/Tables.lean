module

public import N101213RootSound.LeafState
public import N101213Core.RootCover

/-!
# `N101213RootSound.Tables`: the table predicate `RootTablesOK`

`RootTablesOK env g k` says that the generated constants of the VM environment `env` (pool cell
records of `N101213VM.Env`, the scalars `k`, `m`, `bm`, `U`, `S`, `SU`) encode the root grid `g`
of `N101213Core.Cells` with `k` free points. Every clause is a finite check over pool indices
`v, w < m = (pool g).length`; the instances (`N101213RootSound.Instances`) are proved by
`decide +kernel`, clause by clause.

Nothing here refers to the search; the search proof (`N101213RootSound.Search`) uses only this
predicate, and the chunk side uses `RootTablesOK.box_eq`, `anchor0_eq`, `anchor1_eq`, `U_eq`.
-/

@[expose] public section

namespace N101213RootSound

open N101213VM N101213Core

/-- The VM box `b` (naturals shifted by `S`) as an unshifted integer box. -/
abbrev boxInt (S : ℕ) (b : Box2) : IntBox :=
  ⟨(b.x0 : Int) - (S : Int), (b.x1 : Int) - (S : Int), (b.y0 : Int) - (S : Int),
    (b.y1 : Int) - (S : Int)⟩

/-- **The tables of `env` encode the root grid `g` with `k` free points.**
With `m = (pool g).length` and `c v = env.pool.getD v default` the record of pool cell `v`:

* scalars: `env.k = k`, `1 ≤ k ≤ 14` (16 slots), `env.m = m ≤ 31` (digits of base `32`), the
  pool has `m` records, `env.bm = 32^(m-1)`, `env.U = g.U`, `env.SU = env.S + env.U`;
* `idx = v`, `bitB = 32^v`, `w = 2^(m-v)`, `rbit = 2^(m-1-v)` as documented in `Env.lean`;
* `row`: the digit `32^w` of `(c v).row` is odd iff `PoolCompat g v w`;
* `rowRev`: the digit `32^(m-1-w)` of `(c v).rowRev` is `1` if `PoolCompat g v w`, else `0`;
* `g1, g2, g3`: `(c v).g_t = 2^(m-1-poolMap g ρ_t v)` for `ρ_t = rho1, rho2, rho3`;
* box: the box of `c v`, minus the shift `env.S`, is `cellBox g (poolCell g v)`. -/
structure RootTablesOK (env : Env) (g : Grid) (k : ℕ) : Prop where
  k_eq : env.k = k
  k_pos : 0 < k
  k_le : k ≤ 14
  m_eq : env.m = (pool g).length
  m_le : (pool g).length ≤ 31
  pool_length : env.pool.length = (pool g).length
  bm_eq : env.bm = 32 ^ ((pool g).length - 1)
  U_eq : (env.U : Int) = g.U
  SU_eq : env.SU = env.S + env.U
  idx_eq : ∀ v, v < (pool g).length → (env.pool.getD v default).idx = v
  bitB_eq : ∀ v, v < (pool g).length → (env.pool.getD v default).bitB = 32 ^ v
  w_eq : ∀ v, v < (pool g).length → (env.pool.getD v default).w = 2 ^ ((pool g).length - v)
  rbit_eq : ∀ v, v < (pool g).length →
    (env.pool.getD v default).rbit = 2 ^ ((pool g).length - 1 - v)
  row_iff : ∀ v, v < (pool g).length → ∀ w, w < (pool g).length →
    ((env.pool.getD v default).row / 32 ^ w % 2 = 1 ↔ PoolCompat g v w)
  rowRev_digit : ∀ v, v < (pool g).length → ∀ w, w < (pool g).length →
    (env.pool.getD v default).rowRev / 32 ^ ((pool g).length - 1 - w) % 32 =
      if PoolCompat g v w then 1 else 0
  g1_eq : ∀ v, v < (pool g).length →
    (env.pool.getD v default).g1 = 2 ^ ((pool g).length - 1 - poolMap g (rho1 g.ny) v)
  g2_eq : ∀ v, v < (pool g).length →
    (env.pool.getD v default).g2 = 2 ^ ((pool g).length - 1 - poolMap g (rho2 g.ny) v)
  g3_eq : ∀ v, v < (pool g).length →
    (env.pool.getD v default).g3 = 2 ^ ((pool g).length - 1 - poolMap g (rho3 g.ny) v)
  box_eq : ∀ v, v < (pool g).length →
    boxInt env.S (env.pool.getD v default).box = cellBox g (poolCell g v)

namespace RootTablesOK

variable {env : Env} {g : Grid} {k : ℕ}

/-- The first anchor, minus the shift, is the point box `(0, 0)` (true for every `env`). -/
theorem anchor0_eq (_h : RootTablesOK env g k) :
    boxInt env.S env.anchor0 = IntBox.point 0 0 := by
  simp [boxInt, Env.anchor0, IntBox.point]

/-- The second anchor, minus the shift, is the point box `(U, 0)`. -/
theorem anchor1_eq (h : RootTablesOK env g k) :
    boxInt env.S env.anchor1 = IntBox.point g.U 0 := by
  have hU := h.U_eq
  have hSU : (env.SU : Int) = (env.S : Int) + (env.U : Int) := by
    rw [h.SU_eq]
    exact Int.natCast_add _ _
  simp only [boxInt, Env.anchor1, IntBox.point, IntBox.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- The four coordinates of the VM box of pool cell `v`, minus the shift. -/
theorem box_coords (h : RootTablesOK env g k) {v : ℕ} (hv : v < (pool g).length) :
    ((env.pool.getD v default).box.x0 : Int) - (env.S : Int) = (cellBox g (poolCell g v)).xLo ∧
    ((env.pool.getD v default).box.x1 : Int) - (env.S : Int) = (cellBox g (poolCell g v)).xHi ∧
    ((env.pool.getD v default).box.y0 : Int) - (env.S : Int) = (cellBox g (poolCell g v)).yLo ∧
    ((env.pool.getD v default).box.y1 : Int) - (env.S : Int) = (cellBox g (poolCell g v)).yHi := by
  have hb := h.box_eq v hv
  rw [← hb]
  exact ⟨rfl, rfl, rfl, rfl⟩

end RootTablesOK

end N101213RootSound
