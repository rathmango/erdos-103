# Cycle 21 Track 2 — Spec v2 Re-Audit (`cycle21-u8-697-exact-stage2-v2`)

- **Target:** `docs/specs/cycle21_u8_697_exact_stage2_spec.md` at `research/cycle21` @ `af9301e2` (156 lines).
- **Scope:** the diff from `0183495` touches only this spec and the archived Phase 1 report, which is byte-identical to my original.
- **Role:** read-only verifier. No repository file was edited, nothing was run on `697 c2`, and N_confirm was not accessed.

## Verdict: **READY TO IMPLEMENT & SEAL**

- All five blockers (T2-B1 to T2-B5) and all six pins (P1 to P6) are resolved correctly.
- No new blocker was introduced. Two optional wording nits are listed at the end.

| Item | Status | Check |
|---|---|---|
| **T2-B1** sign | ✅ | G_unit := −M_unitᵀ. Strut rows give +⟨u_e, v_i − v_j⟩, cable rows give −⟨u_e, v_i − v_j⟩, matching C19's G = −neg_G (M_unitᵀ = neg_G). G_raw := −M_rawᵀ gives s_e⟨Δ_e, v_i − v_j⟩. The release is along +v. |
| **T2-B2** Gershgorin | ✅ | Uses the signed A_jj and ½Σ\|A_ij + A_ji\| (the tighter form). Columns of V are sign-normalised. The interval endpoints are chosen correctly: lower for A_jj, upper for the off-diagonal sum, lower for σ_low. α > 0 and σ_low > 0 are required. |
| **T2-B3 / P5** restricted matrix | ✅ | σ_low is no longer reused for M_sub. A Weyl-certified rank(M_sub) = 2k − 3 now routes to Outcome 5. A rank drop is confirmed numerically by a gap test, and the ω_sub / E⁺_cand analysis on a rank-deficient M_sub is downgraded to [E-hp] diagnostics. Routing errors can only produce [U], never a false positive. |
| **T2-B4** exact v_ℚ | ✅ | The row-wise exact inequality check is removed. Outcome 2 rests only on the exact nonlinear full-n all-pairs `Fraction` release along P_rat + εv_step, for k from 2 to 30. That release is robust: εv ≥ 10⁻³⁰ is much larger than the 10⁻⁷⁵ tightness slack. |
| **T2-B5** tag | ✅ | Outcome 1 is tagged [E-hp]. [V] is scoped to the rank and strictly-positive-stress certificates of the frozen tensegrity on P_rat. The spec explicitly forbids writing "[U] #8 closed [V]". |
| **P1** single realisation | ✅ | P_rat is the single canonical realisation, with a runtime assertion that `pts_hp_str` equals xs/10⁸⁵. |
| **P2** raw operator | ✅ | σ_r(M_raw) ≥ σ_low·d_min, by Horn applied to M_raw = M_unit·diag(d), with d_min a rigorous interval lower bound. The exact `Fraction` residual R² and a rigorous upper bound on its square root feed δ_cert,raw > 0. The projection is valid because rank(M_raw) = rank(M_unit) = 2k − 3. |
| **P3** limb split | ✅ | L = 3 for Û, V̂, M̂ (entries ≤ 2²⁶). L = 5 for B̂: the stated static bound 2k·2⁵² ≈ 2^62.4 < 2⁶⁵ holds, and the actual sparse bound is 4·2⁵². Runtime assertions cover max\|limb\| < 2¹³, d_in·2²⁶ < 2⁵³ (1724·2²⁶ ≈ 2^36.75), and integrality of every limb product. The random-probe check is gone. |
| **P4** routing | ✅ | δ_branch = 10⁻²⁵ and τ_λ = 10⁻¹⁸ are routing plumbing only. A Weyl failure or a Branch A failure goes straight to Outcome 5, with no pivot to Branch B. A wrong branch choice can only yield [U]. |
| **P6** exclusivity | ✅ | Everything is evaluated on one P_rat. Outcome 1 and a first-order flex are exclusive by Gordan. Branch A reaches only Outcome 1 or 5, so it never tests Outcome 2. Outcome 5 provides exhaustiveness. |

The sound core from Phase 1 is unchanged: cokernel se(2), the Weyl/Horn chain, u_max, Fan–Hoffman, and the projection bound. The `217 c0` feasibility test gave σ_low = 3.44388e-2 against float s_r = 3.44403e-2.

## Optional wording nits (non-blocking)

1. **Outcome 2 scope.** For symmetry with T2-B5, Outcome 2's "[V]" could likewise be scoped as: [V] = an exact release certificate on P_rat; its interpretation as "the idealised hp KKT point is not a strict local minimum" is [E-hp]. This follows the Cycle 19/20 convention, so it is optional.
2. **Branch B consistency-gate rationale.** "rules out any nonzero unilateral flex vanishing on E_sub" would read more precisely as "any non-trivial (non-se(2)) flex vanishing on E_sub". The routing to Outcome 5 is unaffected.

The co-seal requirements stand: the spec v2 and `experiments/audit_c21_u8_697_exact_stage2.py` go in the same seal commit, there are no pre-seal runs on `697 c2`, the smoke test runs on `217 c0` only, and `cycle19_witnesses_and_coords.json.gz` is never opened.
