import N101213Sound.Tables10

open N101213Core N101213VM N101213Sound N10Cert

/-! L3 tamper `T10_frame_ylo_outward` (expected: PASS, the tampered check is proved false). env10 frame 4, T[1][1], entry 0: y_lo - 1 (enclosure moved outward). -/

def bump (f : Box2 → Box2) : List Box2 → List Box2
  | [] => []
  | b :: bs => f b :: bs

def envF (fi : Nat) (g : LocalFrame → LocalFrame) : Env :=
  { env10 with frames := env10.frames.set fi (g (env10.frames.getD fi ⟨[], [], [], []⟩)) }

theorem t : chunkTablesCheck (envF 4 fun fr => { fr with t11 := bump (fun b => { b with y0 := b.y0 - 1 }) fr.t11 })
    U10 Fs10 = false := by decide +kernel
