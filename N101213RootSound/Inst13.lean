module

public import N101213RootSound.Main
public import N101213VM.Env13
public import N13Cert.RootCover

/-!
# `N101213RootSound.Inst13`: the tables of `env13`

`rootTablesOK13 : RootTablesOK env13 grid13 11`, every clause by `decide +kernel`. This checks
the generated `n = 13` environment against the root grid `grid13` (30 pool cells, `k = 11`).

The root layer of `n = 13` has `root_sweep = 1` (narrowing sequences, ISA 6.3); it is not the
search of `N101213VM.Root`, so no instance of `programAccepted_leaves` is stated for `n = 13`.
The table predicate, `availR`, `Valid`, `visit_valid`, `count_eq` and `sym_sound` do not
depend on the sweep and are meant to be reused by the `n = 13` bridge (see
`README_M3c_root.md`).
-/

@[expose] public section

namespace N101213RootSound

open N101213VM N101213Core N13Cert

/-- The tables of `env13` encode the root grid `grid13` with `11` free points. -/
theorem rootTablesOK13 : RootTablesOK env13 grid13 11 where
  k_eq := by decide +kernel
  k_pos := by decide
  k_le := by decide
  m_eq := by decide +kernel
  m_le := by decide +kernel
  pool_length := by decide +kernel
  bm_eq := by decide +kernel
  U_eq := by decide +kernel
  SU_eq := by decide +kernel
  idx_eq := by decide +kernel
  bitB_eq := by decide +kernel
  w_eq := by decide +kernel
  rbit_eq := by decide +kernel
  row_iff := by decide +kernel
  rowRev_digit := by decide +kernel
  g1_eq := by decide +kernel
  g2_eq := by decide +kernel
  g3_eq := by decide +kernel
  box_eq := by decide +kernel

end N101213RootSound
