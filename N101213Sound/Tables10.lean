module

public import N101213Sound.Tables
public import N101213VM.Env10
public import N10Cert.Frames

/-!
# `N101213Sound.Tables10`: the chunk tables of `n = 10`

`chunkTables10 : ChunkTablesOK env10 U10 z10 S10`, the analogue of `chunkTables12` for the
environment `env10` (`k = 8`, five frames `F10 0, …, F10 4` with `R = 1/500`):

* `chunkTablesCheck10` (kernel evaluation): scalars of `env10`, `env10.U = U10 > 0`, and the
  `5 · 4 · 8` local-table boxes of `env10.frames` against the frame enclosures (`entryCheck`);
* `env10_L` (kernel evaluation): `env10.geo.L = L10`, so the cutoff is `N10Cert.cutoff10`;
* `frameSem10`: the real-number facts of every frame are the `N10Cert` theorems `F10_check`,
  `qs10_inQBox`, `qs10_anchor0/1`, `qs10_unit`, `qs10_diam`, `qs10_frame`.
-/

@[expose] public section

namespace N101213Sound

open N101213Core N101213VM N10Cert

/-- The five frame certificates of `n = 10`, in frame order. -/
def Fs10 : List (Frame31 (env10.k + 2)) := [F10 0, F10 1, F10 2, F10 3, F10 4]

/-- The table check of `env10` against the `N10Cert` frames. -/
theorem chunkTablesCheck10 : chunkTablesCheck env10 U10 Fs10 = true := by
  decide +kernel

theorem env10_L : ((env10.geo.L : ℕ) : ℤ) = L10 := by
  decide +kernel

theorem frameSem10 (f : Fin 5) : FrameSem (k := env10.k) z10 S10 (F10 f) :=
  ⟨F10_check f, qs10 f, qs10_inQBox f, qs10_anchor0 f, qs10_anchor1 f, qs10_unit f,
    qs10_diam f, qs10_frame f⟩

/-- **The chunk tables of `n = 10` are sound.** -/
theorem chunkTables10 : ChunkTablesOK env10 U10 z10 S10 where
  z_pos := z10_pos
  cutoff := by
    have h : ((env10.geo.L : ℕ) : ℝ) = ((L10 : ℤ) : ℝ) := by
      rw [← env10_L]
      simp
    rw [h]
    exact cutoff10
  tables := ⟨Fs10, chunkTablesCheck10,
    List.forall_mem_cons.mpr ⟨frameSem10 0, List.forall_mem_cons.mpr ⟨frameSem10 1,
      List.forall_mem_cons.mpr ⟨frameSem10 2, List.forall_mem_cons.mpr ⟨frameSem10 3,
        List.forall_mem_cons.mpr ⟨frameSem10 4, fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩

end N101213Sound
