import N101213Sound.Tables10

open N101213Core N101213VM N101213Sound N10Cert

/-! L3 tamper `T09_frame_xhi_outward` (expected: PASS, the tampered check is proved false). env10 frame 0, T[0][0], vertex entry 0: x_hi + 1 (enclosure moved outward). -/

def bump (f : Box2 → Box2) : List Box2 → List Box2
  | [] => []
  | b :: bs => f b :: bs

def envF (fi : Nat) (g : LocalFrame → LocalFrame) : Env :=
  { env10 with frames := env10.frames.set fi (g (env10.frames.getD fi ⟨[], [], [], []⟩)) }

theorem t : chunkTablesCheck (envF 0 fun fr => { fr with t00 := bump (fun b => { b with x1 := b.x1 + 1 }) fr.t00 })
    U10 Fs10 = false := by decide +kernel
