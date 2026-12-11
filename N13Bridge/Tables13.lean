module

public import N101213Sound.Tables
public import N101213VM.Env13
public import N13Cert.Frames

/-!
# `N13Bridge.Tables13`: the chunk tables of `n = 13`

Milestone M5c-pre, the analogue of `N101213Sound.Tables12` / `Tables10`.

`chunkTables13 : ChunkTablesOK env13 U13 z13 S13`: the VM environment `env13` agrees with the
`N13Cert` certificate data.

* `Fs13` is the list of the six rational frame certificates `F13 0, …, F13 5`.
* `chunkTablesCheck13` (kernel evaluation): the scalars of `env13` are well formed
  (`n = k + 2 ≤ 16`, `U2 = U²`, `S = 2U`, `SU = S + U`), `env13.U = U13 > 0`, and every one of
  the `6 · 4 · 11` local-table boxes of `env13.frames` lies in the `R`-neighbourhood of the
  reflected enclosure of its frame vertex (`entryCheck`).
* `env13_L` (kernel evaluation): `env13.geo.L = L13`, so the cutoff is `N13Cert.cutoff13`.
* `frameSem13`: the real-number facts of every frame are the `N13Cert` theorems `F13_check`,
  `qs13_inQBox`, `qs13_anchor0/1`, `qs13_unit`, `qs13_diam`, `qs13_frame`.
-/

@[expose] public section

namespace N13Bridge

open N101213Core N101213VM N101213Sound N13Cert

/-- The six frame certificates of `n = 13`, in frame order. -/
def Fs13 : List (Frame31 (env13.k + 2)) := [F13 0, F13 1, F13 2, F13 3, F13 4, F13 5]

/-- The table check of `env13` against the `N13Cert` frames. -/
theorem chunkTablesCheck13 : chunkTablesCheck env13 U13 Fs13 = true := by
  decide +kernel

theorem env13_L : ((env13.geo.L : ℕ) : ℤ) = L13 := by
  decide +kernel

theorem frameSem13 (f : Fin 6) : FrameSem (k := env13.k) z13 S13 (F13 f) :=
  ⟨F13_check f, qs13 f, qs13_inQBox f, qs13_anchor0 f, qs13_anchor1 f, qs13_unit f,
    qs13_diam f, qs13_frame f⟩

/-- **The chunk tables of `n = 13` are sound.** -/
theorem chunkTables13 : ChunkTablesOK env13 U13 z13 S13 where
  z_pos := z13_pos
  cutoff := by
    have h : ((env13.geo.L : ℕ) : ℝ) = ((L13 : ℤ) : ℝ) := by
      rw [← env13_L]
      simp
    rw [h]
    exact cutoff13
  tables := ⟨Fs13, chunkTablesCheck13,
    List.forall_mem_cons.mpr ⟨frameSem13 0, List.forall_mem_cons.mpr ⟨frameSem13 1,
      List.forall_mem_cons.mpr ⟨frameSem13 2, List.forall_mem_cons.mpr ⟨frameSem13 3,
        List.forall_mem_cons.mpr ⟨frameSem13 4, List.forall_mem_cons.mpr ⟨frameSem13 5,
          fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩

end N13Bridge
