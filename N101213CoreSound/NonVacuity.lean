module

public import N101213CoreSound.Inst13

/-!
# `N101213CoreSound.NonVacuity`: the hypothesis of the soundness theorem is satisfiable

Not imported by `N101213CoreSound` (not part of the library's default build); build it with
`lake build N101213CoreSound.NonVacuity`.

`core0` is a literal copy of core number `0` of the `n = 13` core table (`N13Replay.cr0_15`,
first leaf: the cells `pl1`, `pl2` of `N13Replay.Pool` and a body of one packed word); the
library `N13Replay` is not imported. The kernel evaluates `coreOK env13 core0 = true`, so
`coreRefuted13_of_coreOK` applies to it: the core of the pool cells `1`, `2` is refuted.

Three corrupted copies are rejected by the same test:

| copy | change | result |
|------|--------|--------|
| `core0_tBody` | the body is empty | `coreOK = false` |
| `core0_tBox` | cell `1`: `box.x0 + 1` (not a pool record) | `coreOK = false` |
| `core0_tOrder` | the two cells in decreasing order | `coreOK = false` |
-/

@[expose] public section

namespace N101213CoreSound

open N101213Core N101213VM N101213CoreVM N101213Sound N101213RootSound N13Cert N13Bridge

/-- Pool cell `1` of `env13` (copy of `N13Replay.pl1`). -/
def cell1 : Cell :=
  ⟨⟨(nat_lit 603979776), (nat_lit 679477248), (nat_lit 457179136), (nat_lit 515899392)⟩, (nat_lit 1),
   (nat_lit 32),
   (nat_lit 46040248110266782585214474760449420862456833),
   (nat_lit 44646451576896993507147113396652867828352033),
   (nat_lit 536870912), (nat_lit 268435456), (nat_lit 16), (nat_lit 33554432), (nat_lit 2)⟩

/-- Pool cell `2` of `env13` (copy of `N13Replay.pl2`). -/
def cell2 : Cell :=
  ⟨⟨(nat_lit 603979776), (nat_lit 679477248), (nat_lit 515899392), (nat_lit 574619648)⟩, (nat_lit 2),
   (nat_lit 1024),
   (nat_lit 46040248151805157453493095788693391496216609),
   (nat_lit 45996692008839277330169783838942125165151265),
   (nat_lit 268435456), (nat_lit 134217728), (nat_lit 8), (nat_lit 67108864), (nat_lit 4)⟩

/-- The body of core `0` of the `n = 13` core table. -/
def body0 : Code :=
  .lit1 (hex_pack!["12300009a310ef8c880000512ca668c880001145bff304880002122a26e048800007095bc18c880000495f6548c",
    "8800007095bc", "180c800004805f8ec0c8"])

/-- Core `0` of the `n = 13` core table. -/
def core0 : Core := ⟨[cell1, cell2], body0⟩

/-- The kernel accepts core `0`. -/
theorem core0_ok : coreOK env13 core0 = true := by decide +kernel

theorem core0_idx : (core0.cells.map Cell.idx).toFinset = {1, 2} := by decide

/-- **Non-vacuity**: the soundness theorem applies to core `0`; the pool cells `1`, `2` of
`grid13` form a refuted core. -/
theorem core0_refuted :
    CoreRefuted grid13 (((({1, 2} : Finset ℕ)).sort (· ≤ ·)).map (poolCell grid13)) := by
  have h := (coreRefuted13_of_coreOK core0_ok).2
  rwa [core0_idx] at h

/-! ### Corrupted copies -/

/-- Core `0` with an empty body. -/
def core0_tBody : Core := ⟨[cell1, cell2], Code.empty⟩

theorem core0_tBody_rejected : coreOK env13 core0_tBody = false := by decide +kernel

/-- Core `0` with `box.x0 + 1` in its first cell. -/
def core0_tBox : Core :=
  ⟨[{ cell1 with box := ⟨cell1.box.x0 + 1, cell1.box.x1, cell1.box.y0, cell1.box.y1⟩ }, cell2],
    body0⟩

theorem core0_tBox_rejected : coreOK env13 core0_tBox = false := by decide +kernel

/-- Core `0` with its cells in decreasing order. -/
def core0_tOrder : Core := ⟨[cell2, cell1], body0⟩

theorem core0_tOrder_rejected : coreOK env13 core0_tOrder = false := by decide +kernel

end N101213CoreSound
