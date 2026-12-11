module

public import N13Bridge.Tables13

/-!
# `N13Bridge.Tamper13`: the table check of `n = 13` rejects corrupted environments

Not imported by `N13Bridge` (not part of the library's default build); build it with
`lake build N13Bridge.Tamper13`.  Every environment below is a copy of `env13` with exactly
one entry changed.

| copy | change | result |
|------|--------|--------|
| `env13_tFlo` | frame 0, table `T[0][0]`, entry 0: `x_lo - 1` | `chunkTablesCheck = false` |
| `env13_tFhi` | frame 0, table `T[0][0]`, entry 0: `y_hi + 1` | `chunkTablesCheck = false` |
| `env13_tSU` | cone / anchor constant `SU + 1` | `chunkTablesCheck = false`, no `ChunkTablesOK` |
| `env13_tU2` | cone / narrowing constant `U2 + 1` | `chunkTablesCheck = false`, no `ChunkTablesOK` |
| `env13_tS` | shift `S + 1` | `chunkTablesCheck = false`, no `ChunkTablesOK` |
| `env13_tL` | lower cutoff `L + 1` | `env13_tL.geo.L ≠ L13` |

The first two show that the local tables are tight: moving one bound of one enclosure outward
by a single grid unit already leaves the `R`-neighbourhood of the frame enclosure.
-/

@[expose] public section

namespace N13Bridge

open N101213Core N101213VM N101213Sound N13Cert

/-- Replaces the first entry of table `T[0][0]` of the first frame. -/
def tamperFrame0 (g : Box2 → Box2) : List LocalFrame → List LocalFrame
  | ⟨t :: ts, t01, t10, t11⟩ :: frs => ⟨g t :: ts, t01, t10, t11⟩ :: frs
  | l => l

/-- `env13` with `x_lo - 1` in the first local-table entry. -/
def env13_tFlo : Env :=
  { env13 with frames := tamperFrame0 (fun b => ⟨b.x0 - 1, b.x1, b.y0, b.y1⟩) env13.frames }

/-- `env13` with `y_hi + 1` in the first local-table entry. -/
def env13_tFhi : Env :=
  { env13 with frames := tamperFrame0 (fun b => ⟨b.x0, b.x1, b.y0, b.y1 + 1⟩) env13.frames }

/-- `env13` with `SU + 1`. -/
def env13_tSU : Env := { env13 with SU := env13.SU + 1 }

/-- `env13` with `U2 + 1`. -/
def env13_tU2 : Env := { env13 with geo := ⟨env13.geo.n, env13.geo.U2 + 1, env13.geo.L⟩ }

/-- `env13` with `S + 1`. -/
def env13_tS : Env := { env13 with S := env13.S + 1 }

/-- `env13` with `L + 1`. -/
def env13_tL : Env := { env13 with geo := ⟨env13.geo.n, env13.geo.U2, env13.geo.L + 1⟩ }

/-- The changed entry (the genuine value is `618430683`). -/
theorem env13_tFlo_entry :
    (env13_tFlo.frames.head?.bind fun fr => fr.t00.head?.map fun b => b.x0) = some 618430682 := by
  decide +kernel

/-- The changed entry (the genuine value is `510115377`). -/
theorem env13_tFhi_entry :
    (env13_tFhi.frames.head?.bind fun fr => fr.t00.head?.map fun b => b.y1) = some 510115378 := by
  decide +kernel

theorem env13_tFlo_rejected : chunkTablesCheck env13_tFlo U13 Fs13 = false := by
  decide +kernel

theorem env13_tFhi_rejected : chunkTablesCheck env13_tFhi U13 Fs13 = false := by
  decide +kernel

theorem env13_tSU_rejected : chunkTablesCheck env13_tSU U13 Fs13 = false := by
  decide +kernel

theorem env13_tU2_rejected : chunkTablesCheck env13_tU2 U13 Fs13 = false := by
  decide +kernel

theorem env13_tS_rejected : chunkTablesCheck env13_tS U13 Fs13 = false := by
  decide +kernel

/-- No table certificate at all exists for the copy with `SU + 1`. -/
theorem env13_tSU_not_ok (z : ℝ) (S : Fin (env13_tSU.k + 2) → ℝ × ℝ) :
    ¬ ChunkTablesOK env13_tSU U13 z S := fun T =>
  absurd T.scalars.SU_eq (by decide +kernel)

/-- No table certificate at all exists for the copy with `U2 + 1`. -/
theorem env13_tU2_not_ok (z : ℝ) (S : Fin (env13_tU2.k + 2) → ℝ × ℝ) :
    ¬ ChunkTablesOK env13_tU2 U13 z S := fun T =>
  absurd T.scalars.U2_eq (by decide +kernel)

/-- No table certificate at all exists for the copy with `S + 1`. -/
theorem env13_tS_not_ok (z : ℝ) (S : Fin (env13_tS.k + 2) → ℝ × ℝ) :
    ¬ ChunkTablesOK env13_tS U13 z S := fun T =>
  absurd T.scalars.S_eq (by decide +kernel)

/-- The copy with `L + 1` no longer carries the certificate's cutoff. -/
theorem env13_tL_ne : ((env13_tL.geo.L : ℕ) : ℤ) ≠ L13 := by
  decide +kernel

end N13Bridge
