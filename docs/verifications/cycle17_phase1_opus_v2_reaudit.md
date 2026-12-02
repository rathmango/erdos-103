# Cycle 17 — Focused Re-Audit of `cycle17-h4a-jamming-v2` (Opus)

- **as_of:** 2026-12-01 (UTC). Scope: `docs/specs/cycle17_h4a_jamming_spec.md` (v2, untracked working copy) only. Read-only: no repository file was modified.
- **Independence:** L3 Verifier. I am the same verifier as the Phase 1 audit, so I am anchored on my own F6.x findings.
- **Exposure note (I4.a / I5.c):** To test numerical feasibility I ran the v2 Stage-2 LP on 5 Tier-A winners. The `|E⁺|` values below therefore leak a pre-seal Stage-2 diagnostic. The census has no PASS/KILL gate, but the spec should record this exposure.
- **Scripts (Tier-3 scratch):** `<local-audit-dir>/c17_phase1_opus/v5_v2spec_checks.py`, `v6_robust_eplus.py`, `v7_eplus_ladder.py`, with outputs `v5_out.txt`, `v6_out.txt`, `v7_out.txt`.

## Verdict: **NOT READY TO SEAL — 3 narrow blockers (B1–B3)**

Most findings are cleanly fixed. The blocker is that the Stage-2 LP as written in v2 **does not solve on the archived data**. The remaining two blockers are spec-text defects.

| Finding | Status in v2 | Evidence / note |
|---|---|---|
| F6.1 Stage-1 strict max-min slack | **RESOLVED** | Same criterion I validated in Phase 1; it reproduces the archived round-1 counts exactly. Order-invariance claim is correct (monotone closure). |
| F6.2 gauge-dependent cluster rule | **PARTIAL → B1, B2** | The σ-capped `E⁺` concept is right, but the specified numerics fail (B1) and the extraction text is ambiguous and contradictory (B2). |
| F6.3 no greedy multi-body peeling | **RESOLVED** (wording) | Greedy peeling is removed and the order-invariance overclaim is gone. The replacement rule is covered by B2. |
| F6.4 zero-slack escapes | **RESOLVED** | Routed to Stage 3 via the tight-framework kernel. |
| F6.5 Stage-3 well-posedness | **PARTIAL → B3** | Relative SVD threshold, the N/A case, and the dropped fixed-stress claim are all fixed. The nullity formula, basis canonicity and the η-LP still need fixing. |
| F6.6 finite-move certificate | **RESOLVED** (+minor m1, m2) | Scale-free ρ², `sqSum/min_d²` non-congruence, strict-decrease flag, `eps_max`, and rattlers kept in the all-pairs check. |
| F6.7 schema/universe | **RESOLVED** [V] | All counts re-checked: 28 + 43 = 71; 4 runs with kkt=true and sep=false; 9 per-file winners; n=331 cross-file winner C15 `a2_disk_1` 0.34706. 902 `a2_reul3_09`: sep=true, `stress_ok=False` (`stress_inf_res = 1.91e-10`), `motzkin_ok=True`, `valid_converged=False`, stop reason `r_below_r_min`. Tier B: 12 / 14 (6 absent) / 8 / 12 / 10 with `slsqp_ok=False`. |
| F6.8 release-condition wording | **RESOLVED** | The cable condition `< 0 ∨ v p = v q` is stated exactly. |
| F6.9 normalisation and thresholds | **RESOLVED** (except the `v_bound_active` flag, see B1) | Unit rows and relative thresholds are in place. |
| F6.10 solver fallback, `n_unknown` | **PARTIAL → B1** | The ds→ipm fallback is specified, but **both methods fail** on the specified LP (below). |

### B1 (blocking) — Stage-2 LP as specified is numerically unworkable [V]

The bounded-slack LP with **v ∈ [−1e4, 1e4]**, primal/dual feasibility tolerance 1e-10, and highs-ds → highs-ipm was run on strict Stage-1 cores (`v5_out.txt`, `v6_out.txt`):

| Winner | box 1e4, tol 1e-10 (as specified) | box 1e4, default tol | box 10, default tol | box 1, default tol |
|---|---|---|---|---|
| 506 `a2_disk_06` | **ds FAIL, ipm FAIL** | both FAIL | ok, \|E⁺\|=19 (1 fractional σ) | ok, 18 (2 fractional) |
| 697 `a2_disk_02` | **both FAIL** | both FAIL | ok, 3 | ok, 3 |
| 902 `a2_disk_06` | **both FAIL** | ds ok, **10 (6 fractional σ)** | ok, 4 | ok, 4 |
| 1057 `a2_disk_04` | **both FAIL** | both FAIL | ok, 17 | ok, 17 (4 fractional) |
| 331 `a2_disk_04` | ipm ok, 0 | ok, 0 | ok, 0 | ok, 0 |

Consequences:
- As written, 4 of 5 C16 winners would be recorded as `solver_unknown`.
- The claim that "σ* ∈ {0, 1}, unique, canonical" does not hold numerically. Fractional σ values appear, and box 1e4 at n = 902 gives a different `E⁺` (10 vs 4).
- The `v_bound_active` rule (|v_i| ≥ 1e3) is gauge-dependent. Zero-cost se(2) and flex directions sit at simplex bounds: at n = 331, **628/628** v-coordinates are at ±1e4, so the flag fires on **314/314** vertices with `|E⁺| = 0`.
- `E⁺` is also threshold-sensitive (`v7_out.txt`, iterative completion with v ∈ [−1, 1]):

  | Winner | Slack threshold → \|E⁺\| |
  |---|---|
  | 697 | 1e-9 → 4; ≥ 1e-7 → 3 |
  | 902 | 4 at every threshold |
  | 1057 | 1e-9 → **237**; 1e-7 → 22; 1e-6 and 1e-5 → 19 (box-LP gives 17) |
  | 506 | iterative uncapped-slack LP FAILS; σ-capped box-1/10 LP solves |

**Minimal patch:**
1. Use v ∈ [−10, 10] (primary) with HiGHS **default** tolerances. Do not set 1e-10.
2. Keep the σ-capped objective.
3. **Completion loop:** re-solve with the σ-objective restricted to edges not yet in `E⁺` until no new edge exceeds the threshold. This makes `E⁺` the union independent of box effects.
4. Primary threshold 1e-6, which is above the 1e-7 feasibility tolerance. Report a ladder {1e-7, 1e-6, 1e-5} and box ∈ {1, 10} as `[E]` stability.
5. Replace `v_bound_active` with `n_fractional_sigma` (σ ∈ (1e-6, 1 − 1e-6)).
6. Fallback chain: highs-ds → highs-ipm → highs-ds with `presolve=False` → `n_unknown`.

### B2 (blocking for a pre-registration) — moving-set extraction text is not a single defined rule

- §3.4, "Canonical moving-set extraction", step 2 still contains drafting stream-of-consciousness: "(wait: iff …", "Wait: if E_c ∩ E⁺ = ∅ …", "even simpler … ? Better yet: …". It offers several competing definitions, so a sealed spec would not fix the procedure (I4.a).
- The pinning instruction is over-constrained and self-contradictory:
  - pinning a, b **and** c (6 constraints) can suppress genuine modes unless c is rigidly attached, and "rigid block" is undefined;
  - "‖v_c‖ = 0 on all of V_c" is infeasible whenever some cable is in `E⁺`.
- Connected components of `(S₁, E∖E⁺)` underdetect clusters that are attached through **sliding** tight contacts (zero slack, nonzero tangential Δv).

**Fix (one rule):**
- Primary gauge-invariant outputs: `|E⁺|`, `|V(E⁺)|`.
- `v_canon := argmin Σ_i ‖v_i‖₁` subject to the cone constraints `G v ≥ 0`, `(G v)_e ≥ 1` for e ∈ `E⁺`, and `v_a = v_b = 0`.
- (a, b) is the canonical anchor: the longest cable in `E_c∖E⁺`, ties broken by lexicographically smallest index pair. Pinning a tight cable's two endpoints is exactly a gauge fix. Do **not** pin a third vertex.
- If `E_c ⊆ E⁺`, flag a `kkt_anomaly` and skip the release certification.
- `|M_canon|` is a convention-dependent secondary descriptor (anchor + L1 tie-breaks); label it so.

### B3 (blocking, small) — Stage-3 definitions

1. **Nullity formula.** `#{σ_k < 1e-8 σ_max} − 3` undercounts when `R_norm` is wide: SVD returns only min(m, 2|C|) singular values. Specify `rank := #{σ_k ≥ 1e-8 σ_max}` and `nullity_bilateral := 2|C| − rank − 3`.
2. **Basis.** An orthonormal kernel basis is not canonical for d ≥ 2 (it is unique only up to rotation). Because the blocking stress is v-dependent, testing basis vectors does not cover combinations. Specify a deterministic direction set: the SVD basis plus a fixed-seed sample of ≥ 1000 unit directions in `ker ∩ se(2)^⊥`. Report min/max of the margin, and label the result `[E]` and incomplete. "All basis vectors blocked" must not be read as "all flexes blocked".
3. **η-LP.** η conflates the equilibrium residual (force units) with the quadratic-form inequality. Use two stages:
   - (i) require equilibrium with residual ≤ 1e-9, Σc = 2, and supports restricted to tight struts/cables of the Stage-3 framework (state the supports explicitly);
   - (ii) maximise the margin `Σ c‖Δw‖² − Σ s‖Δw‖²`.

   Also define the "quadratic-arc verification" that a candidate would trigger, or drop that sentence.

### Minor (non-blocking)
- **m1.** Specify the ε ladder as exact `Fraction(1, 10**k)` values, not floats.
- **m2.** Define the `[V]` certificate as **the same ε** satisfying both ρ²(ε) ≤ ρ²(0) and `non_congruent_certified`.
- **m3.** Stage-1 orientation: u = (p_i − p_j)/‖p_i − p_j‖ with i the tested vertex. This matters for edges stored as (i < j).
- **m4.** Record this re-audit's pre-seal exposure of Stage-2 `|E⁺|` on 5 Tier-A winners.

After B1–B3 (all text-level plus the solver settings above), I see no remaining obstacle to sealing.
