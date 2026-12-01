# Cycle 18 Phase 1 — Spec v2 Re-Audit (`cycle18-h5-h4-v2`)

- **Role:** Independent Verifier, read-only. No tracked file was modified; `git status` shows only the pre-existing ` M docs/RESEARCH_PROTOCOL.md` plus untracked drafts and the archived audit.
- **Input:** `docs/specs/cycle18_h5_h4_spec.md`, sha256 `17f41a8bc9f55b40ec95daeec3420baa5c7e284e57a2b77286fee1f94049f101` (108 lines), on `research/cycle18` @ `0396912`.
- **as_of:** 2026-12-01 (UTC).
- **Reference:** Phase 1 audit, Audit-6 (`docs/verifications/cycle18_phase1_opus_audit.md`).

## Verdict: NOT YET SEAL-READY — 2 narrow blockers remain

Both blockers are one-line, in-place edits made before sealing (I4.a/I4.b). If they are applied exactly as described below, no further audit round is needed. Every other Audit-6 item is resolved.

### Narrow Blocker NB1 — B2 exposure disclosure still incomplete `[V]`
v2 states that N_gate and N_desc are "100% unexposed across ALL Cycles 1–18". That is false for one gate value and one descriptive value:

- **n = 109 (in N_gate).** `docs/verifications/cycle09_opus_audit.md` line 71 records an optimization run at n = 109: "A quick run found a valid unit-separated set with D² = 111.41076 < 112 … 9 of 48 trials beat 112". That implies c₁₀₉ ≈ 0.408.
  - The exposure is limited to the c_n of an unconverged 48-trial run; no rattler, E⁺ or jamming information was observed.
  - It is still a prior read of optimizer outcomes at a gate n (I5.c).
- **n = 85 (in N_desc).** `docs/debates/cycle09_abduction_debate.md` line 18 states "c₈₅ = 0.5161 at R² = 21" for the A₂ disk, which is what the `a2_disk_*` seeds start from. `experiments/probe_n91_adversarial.py` also builds the 85-point A₂ disk.
- **Clean values:** I found no exposure of 97, 103, 115, 121, 136, 63, 64, 67, 73 or 79 in any committed results JSON (`n` keys, point-array lengths, n-lists), any experiment script, or any doc/debate/verification/paper text.
- **Fix (choose one and state it in §0 and §2.1–2.3):**
  - **(a) Recommended:** move 109 to N_exp. N_gate becomes {97, 103, 115, 121}. Re-state the Death and Inconclusive thresholds; for example Death needs k ≥ 3 of 4 evaluable with 0 jammed, and Inconclusive covers everything else (see NB2).
  - **(b)** Keep 109 in N_gate under an explicit declared waiver: "prior exposure limited to D² = 111.41076 from a 48-trial Cycle 9 audit run; no jamming/rattler data observed."

  In either case, replace the n = 85 "100% unexposed" claim with an accurate disclosure (N_desc carries no gate, so the disclosure is all that is needed).

### Narrow Blocker NB2 — M7.d outcomes are mutually exclusive but not exhaustive `[V]`
- **Gap.** Take any case with ≥ 1 evaluable winner that is `completely_unilaterally_jammed`, where every such jammed winner is beaten by more than 10⁻⁴. Then:
  - H4-Null does not fire, because it requires "not beaten";
  - H4-Death does not fire, because it requires 0 jammed winners;
  - Inconclusive does not fire, because it requires 0 jammed winners.

  The outcome would be decided after the fact.
- **Fix:** define `Inconclusive := otherwise`, i.e. neither H4-Null nor H4-Death fires.
- **Optional:** report the jammed-but-beaten count as a descriptive field.

## Item-by-Item Status

| Item | Status | Evidence / residual note |
|---|---|---|
| **B1** 3-DOF gauge | **Resolved** | §1.3 uses a_a = (0,0) and ⟨a_b, J(p_b − p_a)⟩ = 0 with no length pin; the fallback for E_c(S₁)∖E⁺ = ∅ is defined. The 4-equation pin stays only in the first-order witness LP (§1.2.5), where it is valid (the anchor is tight for every unilateral flex). |
| **B2** exposure strata | **Partially resolved → NB1** | The N_gate / N_desc / N_exp / N_bridge_unexp structure is correct, and 91, 125, 126, 128, 130, 132 are disclosed. Missing: 109 (gate) and 85 (descriptive). |
| **B3** draft text / fork | **Resolved** | No "wait", TODO, "or scale" or uniform-M text remains; there is a single LP rattler-lift rule with ok / infeasible_all_solvers / solver_unknown outcomes. |
| **M1** LP outcomes and logging | **Resolved** | infeasible_all_solvers (all 3 solvers return status 2) vs solver_unknown is defined; solver, objective, max_norm, max_constraint_violation and sha256 are logged for both the witness LP and the lift LP. Nit: fix the sha256 serialization (e.g. `v.astype('<f8').tobytes()`). |
| **M2** scale-aware descent | **Resolved, with clarification C1** | The ≥ 2-consecutive-t rule, q-stability ≤ 2×, the threshold 10·max(1e-9, stress_inf_res), and the `sub_kkt_quadratic_scaling_detected` class are all present. |
| **M3** w-tight rows | **Resolved, with recommendation C2** | Includes E⁺ edges with \|(Gw)_e\| ≤ 1e-8. |
| **M4** 100-draw filter | **Resolved** | Exactly 100 draws, then filter; `n_cand_drawn` / `n_cand_admissible` recorded; the basis columns are filtered too. |
| **M5** lift norm vs t | **Resolved** | `max_v_lift_norm` is recorded and large-t failure is expected and noted. |
| **M6** Stage-1 against S_r | **Resolved** | "against all other active vertices in S_r (including same-round rattlers)". |
| **M7.a** naming | **Resolved** | Reuses C17's exact `completely_unilaterally_jammed` definition. |
| **M7.b** control exclusion | **Resolved** | `curved_hex_ctrl` is excluded from winner selection but included in the beat check. |
| **M7.c** beat-check scope | **Resolved** | All 6 strictly unit-separated runs at that n, including non-KKT runs. |
| **M7.d** outcomes | **Not resolved → NB2** | Not exhaustive. |
| **M7.e** seed portfolio | **Resolved** | "Fixed 6-Seed Structural Portfolio"; "exchangeable" is gone from the spec. |
| **M7.f** pinned code | **Resolved** | SLTP and seed generators are pinned inside the sealed script. |
| **M7.g** I5.d regression | **Resolved, with clarification C3** | Present, but its exception set is open-ended. |
| **M7.h** n_unknown | **Resolved** | Run-level accounting across all 108 runs. |
| **M8** exact-integer oracle and budget | **Resolved, with clarification C4** | The common-denominator integer oracle is correct (dyadic coordinates; the O(n) sqSum identity n·Σ‖X‖² − ‖ΣX‖² = Σ_{i<j}‖X_i − X_j‖² holds). The float64 pre-screen with a 1e-3 margin on d² is rigorous, since float64 error on d² for \|coords\| ≲ 40 is ≲ 1e-11, but the spec should say so. Brute-force cross-checks on the winners and on n ≤ 697 are present. |
| **m1** dyadic division | **Resolved** | Noted in §1.2.5–6. |
| **m2** found / not-found wording | **Resolved** | §0.1 and §1.3. |

## Non-Blocking Clarifications (recommended in the same edit)

- **C1 (M2 window).** Pin which t-window is evaluated. Suggested wording:
  - "The certificate holds iff some pair of consecutive ladder values t_k > t_{k+1} both satisfy (1), have q-ratio ≤ 2, and |Δρ²/ρ²|(t_k) ≥ 10·max(1e-9, stress_inf_res). Report the qualifying pair with the largest t_k."
  - Also state that (1)+(2) with |Δρ²/ρ²| < 1e-12 counts as `certificate_not_found`. That case is currently unassigned.
- **C2 (M3 bilateral rows).** Use E_s/c^{w-tight} := (E(S₁) ∖ E⁺) ∪ {e ∈ E⁺ : |(Gw)_e| ≤ 1e-8}. Reason: kernel vectors near the SVD rank cutoff (1e-8·σ_max ≈ 2.5e-8) can have bilateral residuals above 1e-8. Such edges would then lose their second-order rows; this is safe (false negatives only), but avoidable.
- **C3 (M7.g).** A regression discrepancy counts as "explained" only if v4's own log shows a status-2 retry event on that run and stage. Any unexplained discrepancy should set `oracle_regression_certified = False` and label Part 3A numbers `[E]` (I5.d).
- **C4 (M8 / M1 runtime).**
  - State that the "< 10 min" budget is a planning target, **not a stopping or truncation rule**. The C17 census took 10,546 s on 14 workers, mostly the 1000-direction Stage-3 sweep that v2 drops.
  - Pin a per-LP `time_limit` (C17 used 10 s). Timeouts become `solver_unknown` and are counted in n_unknown.
- **C5 (I7.b).** `docs/debates/cycle18_abduction_debate.md` line 63 still says "14 strictly unexposed n ∈ [63, 126]" and "exchangeable". When committing, append a superseding note that points to spec v2 and this re-audit, rather than leaving the contradiction in place.

## Bottom Line
Apply **NB1** (choose (a) or (b), and correct the n = 85 statement) and **NB2** (`Inconclusive := otherwise`). Ideally apply C1–C5 in the same edit. The spec can then be sealed with the script without another audit round.
