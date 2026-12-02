# Cycle 23 Track 2 Spec v2: Delta Re-Audit (`cycle23-converged-kkt-arch-v2`)

- **Target:** `docs/specs/cycle23_converged_kkt_arch_spec.md` (192 lines) on `research/cycle23` @ `0d15bf9`.
- **Baseline:** this re-audit checks the spec against every item of the Phase 1 audit `docs/verifications/cycle23_phase1_opus_audit.md` (B-B1…B-B3, B-P1…B-P9, B-N1…B-N6).
- **Role:** independent, strictly read-only.
  - `git status --short` stayed empty.
  - `cycle19_witnesses_and_coords.json.gz` was never touched, and `confirm_peeks = 1`.
  - I read only the allowlisted `cycle22_vacancy_d6_cliff.json` and the C22 script.
- **Evidence:** toy checks in `<local-audit-dir>/c23_phase1_opus_scripts/spec_v2_checks.py`.

## Verdict: **READY TO SEAL**, with three required co-seal pins (R1–R3)

- All 3 blockers, 9 pins and 6 nits from Phase 1 are resolved.
- No gate logic needs redesign.
- R1–R3 are definitional gaps introduced or left open in v2. Each is a one-line clarification. Two of them (R1 and R2) could otherwise make gate outcomes unreachable. **They must be written into the co-sealed spec text and script.** No further Opus round is needed if they are adopted as written.

## Phase 1 items

| Item | Status | Verification |
|---|---|---|
| **B-B1** allowlist / seed 1 | ✅ (see N-a) | The draft aside is gone. The nested path `certificates["armB2_calib_n{506,697}_winner"]` is correct; I checked it against the archive's 26-key `certificates` dict. Regeneration is verbatim C22: `grid228_best(506) + default_rng(22701).normal(0, 0.02)`, then 35 SLTP + 60 L-BFGS-B. The match rule uses `0.315362564253094753117083493542` and `n_rat = 10`, both equal to the persisted run record (`stage1_status = ok`). Mismatch handling is defined: non-fatal, `c_seed = c_repro`, tag `C22-seed-1-like [E]`. |
| **B-B2** `rho_indiv` | ✅ (see R1) | **Escape direction:** `(θ_a + θ_b)/2 + π` is the midpoint of the arc that contains all the rays, so `⟨W, b⟩ ≥ 0` — **provided θ_b is unwrapped** (R1). The defaults are right: k = 0 gives `(1, 0)`; k = 1 gives `W = b`, which moves away from a strut and toward a cable. **Algebra, with u = p − q, A = W·W, B = u·W, C = u·u:** (1) **`t_strut`:** at t = 0, C − min ≥ 0. B ≥ 0 or Δ ≤ 0 means the constraint is never violated. Otherwise both roots are ≥ 0, because `√Δ ≤ |B|`, and the first entry is `(−B − √Δ)/A` ✓. (2) **`t_cable`:** the feasible set is an interval containing 0, with right end `(−B + √(B² + A(M − C)))/A ≥ 0` ✓. (3) **`t*`:** `clamp(−B/A, 0, T)` minimises the convex quadratic on [0, T] ✓. Cables are convex, so checking the endpoints suffices ✓. There is no bisection, and a wrong float T_raw can only lead to rejection (rho = 0), never to a false [V]. **Toys:** 2998 random integer configurations produced 0 brute-force violations inside certified segments and 0 spurious rejections. |
| **B-B3** clamp / Gate 2B | ✅ (see N-c) | **LP:** a consistent squared-distance LP: strut ≥ 1, cable ≤ D² + ΔD2, pull −, anti +. **Scaling:** `λ_clamp = 5D/max(1,\|R₀\|)` puts the pull term (about 19D) on the same scale as `D_ratio²`. **Acceptance:** an exact merit function J; the anti term's `max(0,·)` is redundant but harmless. **Diagnostics:** Phase 1 is certified, and `clamp_effective` is logged. **Selection:** Phase 2 uses locks, and the final choice never undoes a jam. **Gate 2B:** I derived the exact complement of rules 1–3 myself. It is "∃ n with no zero-rattler-robust Arm 2B run ∧ every zero-rattler-robust run has penalty ≥ 0.02", which is exactly `ClampIneffective`. So the 4-way gate is exhaustive and exclusive under first-match. `SUPPORT_H1` now needs a zero-rattler-robust run at *every* n, which removes the vacuous route. The boundaries (1e-4 goes to FALSIFY, 0.02 goes to SUPPORT) are consistent. |
| **B-P1** cable filter | ✅ | The threshold `‖P_i − μ‖ ≥ D − R_max − max(0.25, 4r)` provably contains both endpoints of every pair with d ≥ D − band. A step changes any pair distance by at most 2√2·r < 4r. |
| **B-P2** peeling | ✅ (see R3) | **Exact rule:** a half-plane comparator with dedup, peeling when `det2 < 0 ∨ (det2 = 0 ∧ dot < 0)`, i.e. gap ≥ π. **Toy check:** 0 mismatches against an exact closed-half-plane reference on 20000 random small-integer ray sets; an antipodal k = 2 pair peels ✓. **Cascade:** to a fixpoint ✓. **Ambiguity:** near-π vertices are counted as rattlers in every zero-rattler claim ✓. |
| **B-P3** Arm 2A GN | ✅ | Unknowns are `(P_core, D)` with min-norm steps; `active_set_stable` is logged at 1e-8, 1e-7 and 1e-6; rattlers are nudged by `min(1e-6, ½·rho)` along W. The 10^85 ratio is exact with no `min_d2 ≥ Q²` requirement. `sigma_low` is taken verbatim from `audit_c21_u8_697_exact_stage2.py`. Gates use the Q = 2^40 value. |
| **B-P4** Gate 2A | ✅ (see R2) | `c_ref(n)` is used in both `SUPPORT_H5` and `SUPPORT_H1`. Convergence is now `stop_reason ∈ {r_conv_tol, pred_tol}` plus no regression (−1e-9). `c_bare_core` is documented as possibly negative. |
| **B-P5** Gate 2B | ✅ | `c_best_all(n)` membership is enumerated, including the C22 winners and the 350-vs-250 budget note. Aggregation is ANY n for FALSIFY and ALL n for SUPPORT. |
| **B-P6** seeds | ✅ (see N-b) | `armchair`, `grid228` and D₆ generators are verbatim from C22; `radial_bow` uses the centroid μ and `r_max`; `d6_rad_0992` is quadratic with 0.008. The idx order is `[1165, 1261, 1483]` and the k-map is pinned, so RNG seeds 23500–23523 are distinct from every other arm's seeds. **All 7 `c_grid228` reference values match the persisted C22 JSON exactly:** 506/697 (calibration), 1165/1261/1483 (`arm_b1`), 1395/1573 (`arm_b2.cliff_summaries`). |
| **B-P7** 2C-B1 | ✅ | The sub-gate is scoped to peaks 1261 and 1483. 1165 is descriptive, with C22 control 0.262340171790641863, matching the persisted `…641862757` to 18 digits. The maxima are scoped to C23 Arm 2C-B1. |
| **B-P8** 2C-B2 | ✅ (see R2) | The gate is renamed `CLIFF_LIFT_ABOVE_023`, requires `stop_reason` + ≥ 2 cables, and reports [V] records regardless. |
| **B-P9** runtime | ✅ | Estimate ~12–20 min; per-run `elapsed_sec`; optional synthetic probe at n = 1501 (not a target, not in N_confirm). |
| **B-N1…N6** | ✅ | The `certificates[...]` path is used; the correct C21 file is cited; "first match wins" is stated; the < 0.25 s claim is dropped; the wording is "bulk of c_n"; the 1395/1573 provenance note is added. |

## Required co-seal pins

**R1 — unwrap θ_b in `θ_esc` (§2.4 step 1).**
- The text "(θ_b − θ_a ≥ π, modulo 2π)" invites using the *wrapped* atan2 value of θ_b. For the wrap-around gap, the cyclic gap from the last sorted ray back to the first, that gives `(θ_a + θ_b)/2 + π = θ_a + gap/2`. That is the gap bisector, which **reintroduces the v1 reversal**.
- In 20000 random half-plane ray sets, naive wrapping failed `⟨W,b⟩ > 0` in **17389** cases; unwrapping failed in **0**.
- The exact certification stays safe, since a wrong W only yields rho = 0. But `SUPPORT_H1` (`max rho ≥ 1e-6`) would fail spuriously.
- **Pin:** "θ_b := θ_a + gap (unwrapped), i.e. `θ_esc = θ_a + gap/2 + π`. Then assert the exact integer condition `min_b ⟨W, b⟩ ≥ 0`. If it fails, log it and use `W = (1, 0)`."
- The same rule covers k ≥ 2 rays that collapse to one direction after dedup (gap 2π).

**R2 — pin the `stop_reason` vocabulary (§3.1).**
- The gates in 2A(2) and 2C-B2 test `stop_reason ∈ {"r_conv_tol", "pred_tol"}`.
- The C22 engine (`run_sltp_unconstrained`) emits only `"max_iter"`, `"r_below_r_min"` and `"pred_zero_converged"`. The 506 seed-1 reproduction must reuse that engine verbatim, and §3.2 copies C22 code.
- If those strings leak into the C23 engine, `SUPPORT_H1`, `CLIFF_LIFT_ABOVE_023` and `PERSISTENT_DEEP_CLIFF_BELOW_023` become unreachable.
- The C22 engine also turns repeated LP failures (`n_lp_fail`, `r *= 0.5`) into radius collapse, which would be mislabelled as convergence.
- **Pin:**
  - `"r_conv_tol"` iff `r < 1e-10` at the loop head, and the last radius reduction came from a rejected or unproductive step, not an LP failure.
  - `"pred_tol"` iff the LP's predicted decrease is ≤ 1e-14 at `r ≤ 1e-9`.
  - `"lp_fail_collapse"` if the collapse was driven by LP failures. This is *not* a converged state.
  - Otherwise `"max_iter"`.
  - C22 strings appear only inside the verbatim seed-1 reproduction step.

**R3 — make `n_rat_strict` a strict cascade (§2.3).**
- `n_rat_strict := n_peeled − n_peeled_near_pi` removes the near-π vertices themselves. It still counts vertices that peeled in later rounds only *because* a near-π vertex was removed.
- That over-counts in the direction `SUPPORT_H1` (`n_rat_strict_1e7 ≥ 5`) claims is conservative.
- **Pin:** compute `n_rat_strict(tol)` with a second cascade that never peels a near-π vertex. It peels only on exact ≥ π with float `|max_gap − π| ≥ 1e-6`, or on 0–1 rays.

## Optional nits (non-blocking)

- **N-a:** Compute the B-B1 match on `n_rat_1e7_repro` with C22's verbatim `run_stage1_v4`, which is the source of the persisted 10. The C23 closed-half-plane rule can peel more and would mark a spurious mismatch. The C23 count can be logged alongside. In the reproduction step, also state the C22 engine defaults `r0 = 0.08`, `band = 0.08` (not the C23 values).
- **N-b:** Make the `c_grid228` assertion use the same C22 computation path, float vs exact, that produced the persisted values.
- **N-c:** Phase 2 locks. At `P_p1`, locked struts can have residual up to about 2e-6 against the `±1e-9` band, so Δ = 0 is infeasible and the first LP must close the gaps. This is feasible at `r0 = 0.06`, but state that an infeasible locked LP counts as a rejection (r ← r/2), and that Phase 2 then ends as `lp_fail_collapse` (R2). The final selection already falls back to `P_p1`, so this is safe.
- **N-d:** Count rays *after* dedup for the "0 or 1 rays" peel clause; the toy check shows that counting before dedup misclassifies a duplicated single direction. Also state the behaviour of `θ_esc` when a cascade rattler's rays against `A \ {p}` have max gap < π. It is safe either way, because the certificate yields rho = 0. Optionally retry `T_cert/2` a fixed number of times before reporting 0.
- **N-e:** For the `n_rat_upper(1e-7) == 0` shortcut and the choice of `R₀`, consider adding near-π survivors to `R₀`, so the clamp acts on them rather than leaving them ambiguous. In 2C-B1(1), say "the D₆ winner *at each peak*".
