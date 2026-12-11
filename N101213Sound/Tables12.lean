module

public import N101213Sound.Tables
public import N101213VM.Env12
public import N12Cert.Frames

/-!
# `N101213Sound.Tables12`: the chunk tables of `n = 12`

`chunkTables12 : ChunkTablesOK env12 U12 z12 S12`: the VM environment `env12` agrees with the
`N12Cert` certificate data.

* `Fs12` is the list of the six rational frame certificates `F12 0, …, F12 5`.
* `chunkTablesCheck12` (kernel evaluation): the scalars of `env12` are well formed
  (`n = k + 2 ≤ 16`, `U2 = U²`, `S = 2U`, `SU = S + U`), `env12.U = U12 > 0`, and every one of
  the `6 · 4 · 10` local-table boxes of `env12.frames` lies in the `R`-neighbourhood of the
  reflected enclosure of its frame vertex (`entryCheck`).
* `env12_L` (kernel evaluation): `env12.geo.L = L12`, so the cutoff is `N12Cert.cutoff12`.
* `frameSem12`: the real-number facts of every frame are the `N12Cert` theorems `F12_check`,
  `qs12_inQBox`, `qs12_anchor0/1`, `qs12_unit`, `qs12_diam`, `qs12_frame`.
-/

@[expose] public section

namespace N101213Sound

open N101213Core N101213VM N12Cert

/-- The six frame certificates of `n = 12`, in frame order. -/
def Fs12 : List (Frame31 (env12.k + 2)) := [F12 0, F12 1, F12 2, F12 3, F12 4, F12 5]

/-- The table check of `env12` against the `N12Cert` frames. -/
theorem chunkTablesCheck12 : chunkTablesCheck env12 U12 Fs12 = true := by
  decide +kernel

theorem env12_L : ((env12.geo.L : ℕ) : ℤ) = L12 := by
  decide +kernel

theorem frameSem12 (f : Fin 6) : FrameSem (k := env12.k) z12 S12 (F12 f) :=
  ⟨F12_check f, qs12 f, qs12_inQBox f, qs12_anchor0 f, qs12_anchor1 f, qs12_unit f,
    qs12_diam f, qs12_frame f⟩

/-- **The chunk tables of `n = 12` are sound.** -/
theorem chunkTables12 : ChunkTablesOK env12 U12 z12 S12 where
  z_pos := z12_pos
  cutoff := by
    have h : ((env12.geo.L : ℕ) : ℝ) = ((L12 : ℤ) : ℝ) := by
      rw [← env12_L]
      simp
    rw [h]
    exact cutoff12
  tables := ⟨Fs12, chunkTablesCheck12,
    List.forall_mem_cons.mpr ⟨frameSem12 0, List.forall_mem_cons.mpr ⟨frameSem12 1,
      List.forall_mem_cons.mpr ⟨frameSem12 2, List.forall_mem_cons.mpr ⟨frameSem12 3,
        List.forall_mem_cons.mpr ⟨frameSem12 4, List.forall_mem_cons.mpr ⟨frameSem12 5,
          fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩

end N101213Sound
