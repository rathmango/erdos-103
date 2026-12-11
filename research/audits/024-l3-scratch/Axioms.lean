import N101213Core

open N101213Core

#print axioms N101213Core.distSq_comm
#print axioms N101213Core.distSq_nonneg
#print axioms N101213Core.distSq_self
#print axioms N101213Core.eq_of_distSq_eq_zero
#print axioms N101213Core.distSq_smulPt
#print axioms N101213Core.inBox_point_iff
#print axioms N101213Core.Admissible.mono
#print axioms N101213Core.zero_ne_one_fin
#print axioms N101213Core.Admissible.distSq_anchors
#print axioms N101213Core.Admissible.le_sq
#print axioms N101213Core.ofPlane_toPlane
#print axioms N101213Core.toPlane_ofPlane
#print axioms N101213Core.dist_toPlane
#print axioms N101213Core.dist_toPlane_sq
#print axioms N101213Core.dist_sq_eq_distSq_ofPlane
#print axioms N101213Core.gap1_nonneg
#print axioms N101213Core.gap1_le_abs_sub
#print axioms N101213Core.abs_sub_le_reach1
#print axioms N101213Core.gap1_sq_le
#print axioms N101213Core.sq_le_reach1_sq
#print axioms N101213Core.reach1_nonneg_of_mem
#print axioms N101213Core.gapSq_le_distSq
#print axioms N101213Core.distSq_le_reachSq
#print axioms N101213Core.interval_leaf_gap
#print axioms N101213Core.interval_leaf_reach
#print axioms N101213Core.interval_leaf_empty_x
#print axioms N101213Core.interval_leaf_empty_y
#print axioms N101213Core.interval_leaf_reach1_x
#print axioms N101213Core.interval_leaf_reach1_y
#print axioms N101213Core.narrow_upper_1d
#print axioms N101213Core.narrow_lower_hi_1d
#print axioms N101213Core.narrow_lower_lo_1d
#print axioms N101213Core.narrow1_sound
#print axioms N101213Core.inBox_clampX
#print axioms N101213Core.inBox_clampY
#print axioms N101213Core.fbbt_narrowX_sound
#print axioms N101213Core.fbbt_narrowY_sound
#print axioms N101213Core.fbbt_stepX_sound
#print axioms N101213Core.fbbt_stepY_sound
#print axioms N101213Core.inBox_split_x
#print axioms N101213Core.inBox_split_y
#print axioms N101213Core.inBoxes_split_x
#print axioms N101213Core.inBoxes_split_y
#print axioms N101213Core.farkas_secant
#print axioms N101213Core.farkas_tangent
#print axioms N101213Core.FarkasEntry.valid
#print axioms N101213Core.boxMin_le
#print axioms N101213Core.sum_farkasCoef_mul
#print axioms N101213Core.cast_list_sum_map
#print axioms N101213Core.farkas_sound
#print axioms N101213Core.farkas_leaf
#print axioms N101213Core.sq_le_sq_of_abs_le
#print axioms N101213Core.sq_sub_le_of_abs_le
#print axioms N101213Core.Edge.dot_le
#print axioms N101213Core.sum_incidence_mul
#print axioms N101213Core.cast_nat_list_sum_map
#print axioms N101213Core.dir_bound
#print axioms N101213Core.lemma31_real
#print axioms N101213Core.qcoord_mem
#print axioms N101213Core.Edge.acoef_mem
#print axioms N101213Core.cast_rat_list_sum_map
#print axioms N101213Core.colSum_mem
#print axioms N101213Core.maxAbsQ_eq
#print axioms N101213Core.abs_le_maxAbsQ
#print axioms N101213Core.tgtQ_cast
#print axioms N101213Core.resL1_le_EvQ
#print axioms N101213Core.Frame31.check_spec
#print axioms N101213Core.Frame31.check_sound
#print axioms N101213Core.reflPt_reflPt
#print axioms N101213Core.distSq_reflPt
#print axioms N101213Core.reflQ_mem
#print axioms N101213Core.localCheck_spec
#print axioms N101213Core.abs_sub_le_of_outward
#print axioms N101213Core.local_leaf_sound
#print axioms N101213Core.cone_perturb
#print axioms N101213Core.le_foldl_min
#print axioms N101213Core.le_reachSq_of_admissible
#print axioms N101213Core.le_sMax
#print axioms N101213Core.corner_bounds
#print axioms N101213Core.coneCheckS_sound
#print axioms N101213Core.coneCheck_sound
#print axioms N101213Core.planeIso_toPlane
#print axioms N101213Core.exists_normalizing_map
#print axioms N101213Core.exists_isometryEquiv_of_distSq_eq
#print axioms N101213Core.exists_isometryEquiv_of_dist_eq
#print axioms N101213Core.congruent_image_of_dist_eq
#print axioms N101213Core.eq_of_sq_eq_sq_nonneg
#print axioms N101213Core.dist_le_diam_image
#print axioms N101213Core.diam_image_le
#print axioms N101213Core.mem_separatedSets_image
#print axioms N101213Core.one_le_minDiam
#print axioms N101213Core.z0_le_card
#print axioms N101213Core.z0_image_isometry
#print axioms N101213Core.z0_eq_of_congruent
#print axioms N101213Core.z0_image_univ
#print axioms N101213Core.exists_max_z0
#print axioms N101213Core.GridEquiv.refl
#print axioms N101213Core.GridEquiv.trans
#print axioms N101213Core.IsFrameOf.of_gridEquiv
#print axioms N101213Core.IsFrameOf.exists_isometry
#print axioms N101213Core.exists_dist_eq_diam_image
#print axioms N101213Core.exists_perm_zero_one
#print axioms N101213Core.exists_normalized_frame
#print axioms N101213Core.Admissible.of_gridEquiv
#print axioms N101213Core.gridEquiv_flipX
#print axioms N101213Core.gridEquiv_flipY
#print axioms N101213Core.gridEquiv_relabel
#print axioms N101213Core.Admissible.flipX
#print axioms N101213Core.Admissible.flipY
#print axioms N101213Core.Admissible.relabel
#print axioms N101213Core.inBoxes_flipX
#print axioms N101213Core.inBoxes_flipY
#print axioms N101213Core.inBoxes_relabel
#print axioms N101213Core.cone_step
#print axioms N101213Core.FrameIdentified.of_gridEquiv
#print axioms N101213Core.frame_step
#print axioms N101213Core.boxClosed_of_empty
#print axioms N101213Core.BoxClosed.of_imp
#print axioms N101213Core.boxClosed_interval_gap
#print axioms N101213Core.boxClosed_interval_reach
#print axioms N101213Core.boxClosed_empty_x
#print axioms N101213Core.boxClosed_empty_y
#print axioms N101213Core.boxClosed_farkas
#print axioms N101213Core.boxClosed_cone
#print axioms N101213Core.boxClosed_local
#print axioms N101213Core.boxClosed_split_x
#print axioms N101213Core.boxClosed_split_y
#print axioms N101213Core.boxClosed_narrowX
#print axioms N101213Core.boxClosed_narrowY
#print axioms N101213Core.candidateSet_mem
#print axioms N101213Core.global_soundness
#print axioms N101213Core.global_soundness_of_boxCover
#print axioms N101213Core.sanity_two

/-! Independent enumeration: every constant whose defining module is `N101213Core*`;
report any that depends on an axiom outside {propext, Classical.choice, Quot.sound}. -/
open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut nThm : Nat := 0
  let mut nDef : Nat := 0
  let mut nOther : Nat := 0
  let mut bad : Array (Name × List Name) := #[]
  let mut axs : Array Name := #[]
  for (c, ci) in env.constants.toList do
    match env.getModuleIdxFor? c with
    | none => pure ()
    | some idx =>
      let mod := env.header.moduleNames[idx.toNat]!
      if (`N101213Core).isPrefixOf mod then
        match ci with
        | .thmInfo _ => nThm := nThm + 1
        | .defnInfo _ => nDef := nDef + 1
        | .axiomInfo _ => axs := axs.push c
        | .opaqueInfo _ => axs := axs.push c
        | _ => nOther := nOther + 1
        let used ← liftCoreM <| Lean.collectAxioms c
        let extra := used.toList.filter (fun a => !allowed.contains a)
        if !extra.isEmpty then bad := bad.push (c, extra)
  logInfo m!"N101213Core constants: theorems={toString nThm} defs={toString nDef} other={toString nOther} axioms/opaques declared={axs}"
  logInfo m!"constants with non-standard axioms: {bad}"
