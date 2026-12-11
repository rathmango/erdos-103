module

public import N13Replay.Pool
public import N101213CoreVM

namespace L3Adv
open N101213VM N101213CoreVM N13Replay
public section

/-- control: core 39 re-encoded by the auditor -/
@[expose] public def ctrl_core39 : Core :=
  ⟨[pl3, pl12, pl15, pl20], (.lit1 (nat_lit 56177914964026965214074408241172413302008322511766402164766772693733248594680073701507347706323268563209833541004559452805332403928812033420267058852648227519311692263686602427153305309280580432796504735523882056617158927836562378997590306929069628352825635562033490874080870852342653942101243536278661742728))⟩
/-- core 39, word 0 (NARROW) bit 20 flipped -/
@[expose] public def A1_body_bitflip : Core :=
  ⟨[pl3, pl12, pl15, pl20], (.lit1 (nat_lit 56177914964026965214074408241172413302008322511766402164766772693733248594680073701507347706323268563209833541004559452805332403928812033420267058852648227519311692263686602427153305309280580432796504735523882056617158927836562378997590306929069628352825635562033490874080870852342653942101243536278662791304))⟩
/-- core 39, word 13 (FTERM) weight w+1 -/
@[expose] public def A1b_fterm_weight : Core :=
  ⟨[pl3, pl12, pl15, pl20], (.lit1 (nat_lit 56177914964026965214074408241172413302008322511766402164766772693733274641611452138438105830744326068123103637716755999321583951810889236690727283977927608113846346772634816997116560907876072185927966139293727225976738345141429938206885283548438624752379978585567588393675151659381644921585764928705580351624))⟩
/-- core 39, word 14 (FTERM) weight 2^27 -> 1 -/
@[expose] public def A1c_fterm_weight_1 : Core :=
  ⟨[pl3, pl12, pl15, pl20], (.lit1 (nat_lit 56177914964026965214074408241172413302008318481199025459106805561309002795437820163832903639690361877734684089623739959959547095811882473137447681795641460777070263343017246526342962930523384078527392431110373053193579693580678515470393450667145084639173276502156236006397904400405104030368830996114479104136))⟩
/-- core 39, word 2 (NARROW) witness k+1 -/
@[expose] public def A1d_narrow_k_plus1 : Core :=
  ⟨[pl3, pl12, pl15, pl20], (.lit1 (nat_lit 56177914964026965214074408241172413302008322511766402164766772693733248594680073701507347706323268563209833541004559452805332403928812033420267058852648227519311692263686602427153305309280580432796504735523882056617158927836562378997590306929069628352825635562033491048305442715863147235349042541343986008200))⟩
/-- core 39, cell 15 -> 16 (still sorted) -/
@[expose] public def A2_cell_replaced : Core :=
  ⟨[pl3, pl12, pl16, pl20], (.lit1 (nat_lit 56177914964026965214074408241172413302008322511766402164766772693733248594680073701507347706323268563209833541004559452805332403928812033420267058852648227519311692263686602427153305309280580432796504735523882056617158927836562378997590306929069628352825635562033490874080870852342653942101243536278661742728))⟩
/-- core 39, cells 3, 12 exchanged -/
@[expose] public def A3_cells_reordered : Core :=
  ⟨[pl12, pl3, pl15, pl20], (.lit1 (nat_lit 56177914964026965214074408241172413302008322511766402164766772693733248594680073701507347706323268563209833541004559452805332403928812033420267058852648227519311692263686602427153305309280580432796504735523882056617158927836562378997590306929069628352825635562033490874080870852342653942101243536278661742728))⟩
/-- core [1], body EMPTY gap i=0 j=3 (slot q+2, outside the core box) -/
@[expose] public def A4a_empty_slot_q2 : Core :=
  ⟨[pl1], (.lit1 (nat_lit 771))⟩
/-- core [1], body EMPTY gap i=0 j=2 (inside the box; must fail: cell 1 is feasible) -/
@[expose] public def A4a_ctrl_empty_in_box : Core :=
  ⟨[pl1], (.lit1 (nat_lit 515))⟩
/-- core [1], body FTERM upper i=0 j=3 w=1, FFIN -/
@[expose] public def A4b_fterm_slot_q2 : Core :=
  ⟨[pl1], (.lit1 (nat_lit 5764607523034239036))⟩
/-- core [1], body LOCAL word -/
@[expose] public def A4c_local_in_body : Core :=
  ⟨[pl1], (.lit1 (nat_lit 7))⟩
/-- core [1], body CONE word (fields 0) -/
@[expose] public def A4d_cone_in_body : Core :=
  ⟨[pl1], (.lit1 (nat_lit 70))⟩
/-- core [1], body CTRL/DELEGATE -/
@[expose] public def A4e_delegate_in_body : Core :=
  ⟨[pl1], (.lit1 (nat_lit 2))⟩
/-- 12 cells 0..11 (> k = 11) with the body of core 39 -/
@[expose] public def A4f_q_above_k : Core :=
  ⟨[pl0, pl1, pl2, pl3, pl4, pl5, pl6, pl7, pl8, pl9, pl10, pl11], (.lit1 (nat_lit 56177914964026965214074408241172413302008322511766402164766772693733248594680073701507347706323268563209833541004559452805332403928812033420267058852648227519311692263686602427153305309280580432796504735523882056617158927836562378997590306929069628352825635562033490874080870852342653942101243536278661742728))⟩
/-- no cells, body EMPTY gap i=0 j=1 -/
@[expose] public def A4g_empty_cells : Core :=
  ⟨[], (.lit1 (nat_lit 259))⟩

theorem ctrl_core39_isTrue : coreOK env13 ctrl_core39 = true := by decide +kernel
theorem A1_body_bitflip_isTrue : coreOK env13 A1_body_bitflip = true := by decide +kernel
theorem A1b_fterm_weight_isTrue : coreOK env13 A1b_fterm_weight = true := by decide +kernel
theorem A1c_fterm_weight_1_isTrue : coreOK env13 A1c_fterm_weight_1 = true := by decide +kernel
theorem A1d_narrow_k_plus1_isTrue : coreOK env13 A1d_narrow_k_plus1 = true := by decide +kernel
theorem A2_cell_replaced_isTrue : coreOK env13 A2_cell_replaced = true := by decide +kernel
theorem A3_cells_reordered_isTrue : coreOK env13 A3_cells_reordered = true := by decide +kernel
theorem A4a_empty_slot_q2_isTrue : coreOK env13 A4a_empty_slot_q2 = true := by decide +kernel
theorem A4a_ctrl_empty_in_box_isTrue : coreOK env13 A4a_ctrl_empty_in_box = true := by decide +kernel
theorem A4b_fterm_slot_q2_isTrue : coreOK env13 A4b_fterm_slot_q2 = true := by decide +kernel
theorem A4c_local_in_body_isTrue : coreOK env13 A4c_local_in_body = true := by decide +kernel
theorem A4d_cone_in_body_isTrue : coreOK env13 A4d_cone_in_body = true := by decide +kernel
theorem A4e_delegate_in_body_isTrue : coreOK env13 A4e_delegate_in_body = true := by decide +kernel
theorem A4f_q_above_k_isTrue : coreOK env13 A4f_q_above_k = true := by decide +kernel
theorem A4g_empty_cells_isTrue : coreOK env13 A4g_empty_cells = true := by decide +kernel
/-- the A4a body run with point bound n = 13 instead of q + 2 = 3 (expected: accepted) -/
theorem A4a_bound13_isTrue : vmAccepted (runCoreCode 13 ⟨13, env13.geo.U2, env13.geo.L⟩ (.lit1 (nat_lit 771))
  (VM.run (coreState env13 [pl1]) (coreState env13 [pl1]) [] [])) = true := by decide +kernel
/-- the A4b body run with point bound n = 13 instead of q + 2 = 3 (expected: accepted) -/
theorem A4b_bound13_isTrue : vmAccepted (runCoreCode 13 ⟨13, env13.geo.U2, env13.geo.L⟩ (.lit1 (nat_lit 5764607523034239036))
  (VM.run (coreState env13 [pl1]) (coreState env13 [pl1]) [] [])) = true := by decide +kernel
end
end L3Adv

