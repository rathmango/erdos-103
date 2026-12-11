module

public import N101213Sound.Tables12

/-!
# `N101213Sound.Tamper12`: the table check of `n = 12` rejects corrupted environments

Not imported by `N101213Sound` (not part of the library's default build); build it with
`lake build N101213Sound.Tamper12`.  Every environment below is a copy of `env12` with exactly
one entry changed.

| copy | change | result |
|------|--------|--------|
| `env12_tFlo` | frame 0, table `T[0][0]`, entry 0: `x_lo - 1` | `chunkTablesCheck = false` |
| `env12_tFhi` | frame 0, table `T[0][0]`, entry 0: `y_hi + 1` | `chunkTablesCheck = false` |
| `env12_tSU` | cone / anchor constant `SU + 1` | `chunkTablesCheck = false`, no `ChunkTablesOK` |
| `env12_tU2` | cone / narrowing constant `U2 + 1` | `chunkTablesCheck = false`, no `ChunkTablesOK` |
| `env12_tS` | shift `S + 1` | `chunkTablesCheck = false`, no `ChunkTablesOK` |
| `env12_tL` | lower cutoff `L + 1` | `env12_tL.geo.L ≠ L12` |

The first two show that the local tables are tight: moving one bound of one enclosure outward
by a single grid unit already leaves the `R`-neighbourhood of the frame enclosure.
-/

@[expose] public section

namespace N101213Sound

open N101213Core N101213VM N12Cert

/-- Replaces the first entry of table `T[0][0]` of the first frame. -/
def tamperFrame0 (g : Box2 → Box2) : List LocalFrame → List LocalFrame
  | ⟨t :: ts, t01, t10, t11⟩ :: frs => ⟨g t :: ts, t01, t10, t11⟩ :: frs
  | l => l

/-- `env12` with `x_lo - 1` in the first local-table entry. -/
def env12_tFlo : Env :=
  { env12 with frames := tamperFrame0 (fun b => ⟨b.x0 - 1, b.x1, b.y0, b.y1⟩) env12.frames }

/-- `env12` with `y_hi + 1` in the first local-table entry. -/
def env12_tFhi : Env :=
  { env12 with frames := tamperFrame0 (fun b => ⟨b.x0, b.x1, b.y0, b.y1 + 1⟩) env12.frames }

/-- `env12` with `SU + 1`. -/
def env12_tSU : Env := { env12 with SU := env12.SU + 1 }

/-- `env12` with `U2 + 1`. -/
def env12_tU2 : Env := { env12 with geo := ⟨env12.geo.n, env12.geo.U2 + 1, env12.geo.L⟩ }

/-- `env12` with `S + 1`. -/
def env12_tS : Env := { env12 with S := env12.S + 1 }

/-- `env12` with `L + 1`. -/
def env12_tL : Env := { env12 with geo := ⟨env12.geo.n, env12.geo.U2, env12.geo.L + 1⟩ }

/-- The changed entry (the genuine value is `82099493`). -/
theorem env12_tFlo_entry :
    (env12_tFlo.frames.head?.bind fun fr => fr.t00.head?.map fun b => b.x0) = some 82099492 := by
  decide +kernel

/-- The changed entry (the genuine value is `54631515`). -/
theorem env12_tFhi_entry :
    (env12_tFhi.frames.head?.bind fun fr => fr.t00.head?.map fun b => b.y1) = some 54631516 := by
  decide +kernel

theorem env12_tFlo_rejected : chunkTablesCheck env12_tFlo U12 Fs12 = false := by
  decide +kernel

theorem env12_tFhi_rejected : chunkTablesCheck env12_tFhi U12 Fs12 = false := by
  decide +kernel

theorem env12_tSU_rejected : chunkTablesCheck env12_tSU U12 Fs12 = false := by
  decide +kernel

theorem env12_tU2_rejected : chunkTablesCheck env12_tU2 U12 Fs12 = false := by
  decide +kernel

theorem env12_tS_rejected : chunkTablesCheck env12_tS U12 Fs12 = false := by
  decide +kernel

/-- No table certificate at all exists for the copy with `SU + 1`. -/
theorem env12_tSU_not_ok (z : ℝ) (S : Fin (env12_tSU.k + 2) → ℝ × ℝ) :
    ¬ ChunkTablesOK env12_tSU U12 z S := fun T =>
  absurd T.scalars.SU_eq (by decide +kernel)

/-- No table certificate at all exists for the copy with `U2 + 1`. -/
theorem env12_tU2_not_ok (z : ℝ) (S : Fin (env12_tU2.k + 2) → ℝ × ℝ) :
    ¬ ChunkTablesOK env12_tU2 U12 z S := fun T =>
  absurd T.scalars.U2_eq (by decide +kernel)

/-- No table certificate at all exists for the copy with `S + 1`. -/
theorem env12_tS_not_ok (z : ℝ) (S : Fin (env12_tS.k + 2) → ℝ × ℝ) :
    ¬ ChunkTablesOK env12_tS U12 z S := fun T =>
  absurd T.scalars.S_eq (by decide +kernel)

/-- The copy with `L + 1` no longer carries the certificate's cutoff. -/
theorem env12_tL_ne : ((env12_tL.geo.L : ℕ) : ℤ) ≠ L12 := by
  decide +kernel

end N101213Sound
