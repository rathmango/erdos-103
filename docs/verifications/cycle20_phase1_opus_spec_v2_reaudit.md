# Cycle 20 Track 2 — Spec v2 Re-Audit (`cycle20-u8-highprec-v2`)

- **Target:** `docs/specs/cycle20_u8_highprec_spec.md` at `research/cycle20` @ `b3d4a88` (105 lines).
- **Scope:** the diff from `51f6cdf` touches only this spec and the archived Phase 1 report.
- **Role:** read-only verifier. No repository file was modified, and I made no runs on 217 or 697. One read-only code check: I compared the spec's §2.2 references against the sealed C19 script.

## Verdict: **READY TO IMPLEMENT. Seal only after three one-line pins (R1–R3) go into the spec text as v2.1.**

- All 7 Phase 1 blockers and all 4 non-blocking items are resolved in substance.
- R1–R3 are residual defects. Each would very likely send Target 2 (697) to outcome 6, `inconclusive`, for purely technical reasons, so they must be pinned before the seal. Applied verbatim, they need no further audit round; a diff check is enough.
- R4 lists minor wording fixes.

## Blocker-by-Blocker Status

| Item | Status | Evidence in v2 |
|---|---|---|
| T2-B1: rattlers | ✅ | The rigid gauge isometry is applied to all n vertices (§1.2.1). Rattler re-centering is deterministic: ascending order, a 3-variable LP, halving backtracking (§1.2.3). The gap gate is core–core only, and rattlers need only strict feasibility > 1e-45 (§2.1.3). 217 is marked `H7: not_applicable`. |
| T2-B2: resolution gate | ✅ | Active ⇔ gap < 1e-60; inactive ⇔ gap > 1e-30; the band in between is forbidden. The H7 mapping (supported / refuted / inconclusive) is pre-registered. |
| T2-B3: KKT signs | ✅ | ω ≥ 0 on active edges; Σ_cables ω = 1; `min_omega_supp > 0`; residual < 1e-50; the Motzkin check is a qualification criterion; the C19 sign convention is cited. |
| T2-B4: candidates | ✅ | 217 has c0, c1, c2; 697 has c0–c3, each with its tolerance. Selection is by maximum c, ties broken by the lowest index. |
| T2-B5: solver | ✅ (one nit in R4) | Step B now branches on ‖F‖ ≥ 1e-60 versus < 1e-60, so no residual range is left uncovered. Violated pairs are added, opened edges dropped, the descent LP and line search are explicit, outer iterations are capped at 25, and termination is a KKT point. |
| T2-B6: Stage 2/3 | ⚠️ partially; see R1 and R3 | Box 1.0 decides and box 10.0 is descriptive. There is a rank threshold with a spectral gap, and the hp nullspace is verified. |
| T2-B7: tags | ✅ | Outcome 2 is [V] (exact release). Outcomes 3 and 4 are [E-hp]. Outcome 5 is [V] for the exact ladder and [E-hp] for κ\*. |
| Non-blocking items | ✅ | Dropping the 1e-8 floor is disclosed as post-hoc (§0.4). Pre-seal runs on the targets are banned, and smoke tests use only 127 `hop_b0_5` (§0.2). The wording fixes and the co-seal are in place. |

## Residual Must-Pins (before seal)

- **R1 — τ_σ sits below the solver's tolerance, so E⁺ can be spurious.**
  - §2.2 sets raw E⁺ at `tau_sigma = 1e-12` but solves the σ-capped LP with `primal_feasibility_tolerance = 1e-10`. Any σ_e in (1e-12, 1e-10) is solver noise, yet it would count as E⁺.
  - In that case outcome 2 needs an exact release certificate. If the certificate fails, the run falls into **outcome 6** and can never reach outcome 3 or 4. That gives a spurious [U], not a false [V], but it can waste the run.
  - This value came from my own Phase 1 suggestion (τ_σ = 1e-12). I withdraw it.
  - **Pin:** `tau_sigma = 1e-8` at box 1.0, i.e. 100 × the LP tolerance and still ≪ O(0.1–1) genuine slacks. Keep `primal_feasibility_tolerance = 1e-10`.
- **R2 — The C19 routines would rebuild the active set from float64 coordinates.**
  - Both `certify_kkt_c19(P, …, tol)` (used for the Motzkin check, §2.1.5) and `run_f3_second_order_audit(pts, tol=1e-9)` call `build_active_graph` on **float64** coordinates internally.
  - With tol = 1e-60 they would find almost no active edges. With tol = 1e-9 they would treat any genuine hp-inactive gap in (1e-30, 1e-9) as active.
  - So "the `1e-60`-active graph" the spec names would not be the graph actually evaluated.
  - **Pin:** every C19 float64 routine receives the hp-determined active strut and cable lists (and S₁) explicitly. Any routine that re-derives a graph is called at tol = 1e-9, and the script asserts the result is identical to the hp active set. On a mismatch the run goes to outcome 6, with reason `active_set_precision_mismatch`.
- **R3 — The κ\* definition conflicts with the box-1.0 rule.**
  - `run_f3_second_order_audit` (C19 lines 1872 ff.) internally does three things:
    - re-runs Stage 1;
    - runs Stage 2 at **box = 10.0, τ_σ = 1e-6, E⁺_robust**, returning `stage2_failed` if that fails;
    - takes the flex basis from E(S₁) \ E⁺_robust.
  - C19 shows box-10 Stage 2 returning `solver_unknown` at 697 (B2.2, t1e-05) and at 1057 (B3). So "κ\* defined verbatim by `run_f3_second_order_audit`" would push 697 to outcome 6 even when the deciding box-1.0 Stage 2 succeeded. It could also use a different flex basis from the one the §2.2 nullity counts.
  - **Pin:** reuse only run_f3's **second-order LP formulation**: bounded a ∈ [−2, 2], 3-DOF gauge on the canonical anchor, d_eff basis plus 100 draws from `default_rng(20261202)`, and the q / κ\*(1 + 1/D²) test. Feed it the §2.2 objects: the hp active graph, S₁^post, the box-1.0 raw E⁺, and B_flex from the §2.2 SVD. Do not call the function end to end.

## R4 — Minor Clarity Pins (non-blocking)

1. **Stage-2 requirement.** Add "Stage-2 `ok`" to outcomes 4 and 5, as outcome 3 already has. Without it, a Stage-2 failure with E⁺ undefined could reach outcome 4 or 5, which breaks mutual exclusivity.
2. **Spectral gap.** Apply the ≥ 1e6 spectral-gap requirement in **all** cases, including nullity = 0. Measure it between the smallest retained singular value and the largest discarded one, counting the 3 trivial-motion values if the matrix is not gauge-reduced. Outcome 3's "clean spectral gap" otherwise has no number attached.
3. **Gate thresholds.** Harmonise gate 1 (`|d − 1| < 1e-55`) with gate 2 (active ⇔ gap < 1e-60). As written, gate 2 silently overrides gate 1.
4. **Step B precedence.** "Largest LP slack (or largest positive residual)" should name a primary rule and a fallback.
5. **Unfinished candidates.** State that a candidate that never reaches Step C within 25 outer iterations is non-qualifying, or else that it is evaluated as-is against §2.1.
6. **H7 strut list.** Name the four 697 struts explicitly: (340, 392), (361, 411), (395, 439), (432, 470), verified in Phase 1. Record per-candidate H7 indicators descriptively, because c0 (tol 1e-9) and c1 (tol 1e-6) can reach different, equally valid KKT points, and then the c-maximal selection alone determines `H7_status`.
