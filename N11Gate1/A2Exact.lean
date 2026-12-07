module

public import N11Gate1.TreeVerifier

namespace N11Gate1

public section

/-- Residual-dirty-preserving A2 propagation loop: 100% bit-exact with Python `propagate`
even when sweep 5 terminates with residual dirty points. -/
@[expose] public def propLoopA2Res : Nat → State11 → Dirty11 → Option (State11 × Dirty11)
  | 0, st, dirty => some (st, dirty)
  | fuel + 1, st, dirty =>
    match propSweepRows (nat_lit 11) ⟨st, dirty, Dirty11.allFalse⟩ with
    | none => none
    | some ⟨st', _, nxtDirty⟩ =>
      match Dirty11.any nxtDirty with
      | true => propLoopA2Res fuel st' nxtDirty
      | false => some (st', Dirty11.allFalse)

@[expose] public def verifyNodeA2Exact (st : State11) (nd : ProofNodeA2) (dirty : Dirty11) : Bool :=
  match nd with
  | .interval =>
    match propLoopA2Res (nat_lit 5) st dirty with
    | none => true
    | some _ => false
  | .farkas t0 t1 t2 =>
    match checkFarkasInTree st t0 t1 t2 with
    | true => true
    | false =>
      match propLoopA2Res (nat_lit 5) st dirty with
      | none => true
      | some (st', _) => checkFarkasInTree st' t0 t1 t2
  | .cone a hxNeg hxAbs hyNeg hyAbs wi wj =>
    match checkConeWitness1 st a hxNeg hxAbs hyNeg hyAbs wi wj with
    | true => true
    | false =>
      match propLoopA2Res (nat_lit 5) st dirty with
      | none => true
      | some (st', _) => checkConeWitness1 st' a hxNeg hxAbs hyNeg hyAbs wi wj
  | .localRig fIdx sx sy labels40 =>
    match propLoopA2Res (nat_lit 5) st dirty with
    | none => true
    | some (st', _) => checkLocalRigidity st' fIdx sx sy labels40
  | .split idx axis cut left right =>
    match propLoopA2Res (nat_lit 5) st dirty with
    | none => true
    | some (st', residDirty) =>
      match splitState st' idx axis cut with
      | none => false
      | some (stL, stR) =>
        let childDirty := Dirty11.setTrue residDirty idx
        match verifyNodeA2Exact stL left childDirty with
        | false => false
        | true => verifyNodeA2Exact stR right childDirty

@[expose] public def verifyRootA2Exact (rp : RootProofA2) : Bool :=
  match rp with
  | ⟨blob, tree⟩ => verifyNodeA2Exact (unpackState972 blob) tree Dirty11.allTrue

end

end N11Gate1
