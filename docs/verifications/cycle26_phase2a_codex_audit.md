# Cycle 26 Phase 2A Independent Audit (Pre-Execution Seal)

**Branch:** `research/cycle26`  
**Verified Commits:**
- Initial audit (Part A PASS, Part B 5 blockers identified): `22db440175a375af198da8b990a8a40e3eca6760`
- Delta re-audit (Part B READY TO EXECUTE, Part A PASS carried forward): `c97475064a3442f170772718576ade89d411802c`
**Baseline:** `e7c36b6105aa24f94154033eb0f5fb4ac41b06e4`  
**Independent Verifier:** Codex `gpt-6.2-sol` (`xhigh`) — strictly read-only, zero holdout/experiment-data access, zero repository writes.

**Final Verdicts:**
- **Part A (Lean 4 Formalization):** **PASS**
- **Part B (Track 2 Pre-Execution Script):** **READY TO EXECUTE**

---

## 1. Initial Audit (`22db440`) — Part A PASS & Part B 5 Blockers

### Part A — Lean 4 (`PASS`)

The diff preserves all 49 pre-Cycle-26 modules and `Solution.lean`. `Erdos103.lean:52-54` appends strictly three `public import` lines. In an isolated build mirror, `lake build Erdos103 Solution` completed cleanly with 7,603 jobs, 0 errors, and 0 warnings; each of the three new files elaborated independently with 0 diagnostics.

| Module | Definitions | Theorems |
| --- | ---: | ---: |
| `Erdos103/SupportFourierAndConstantWidthObstruction.lean` | 1 | 6 |
| `Erdos103/HullStabilizerAndCrystalQuotient.lean` | 1 | 5 |
| `Erdos103/DegreeTwoContractionAndStressDuality.lean` | 4 | 3 |

- Independent Lean probes verified definitional equality for all 6 definitions and exact type agreement for all 14 theorems against `docs/specs/cycle26_lean_blueprint.md`.
- Every `#print axioms` output across all 14 theorems was strictly `[propext, Classical.choice, Quot.sound]`.
- Comment-stripped scan confirmed zero occurrences of `sorry`, `axiom`, `native_decide`, or `maxHeartbeats`.
- Proof review confirmed one-sided Fourier `HasSum` normalization, sign-independent third-harmonic bound, separation (`D >= 1`), triangle-set union grain cover + induced hull permutation group, and midpoint contraction (distinct surviving endpoints, fresh virtual chord, stress preservation, bilateral flex dimension reduction by 1, and bidirectional unilateral Stiemke equivalence).

### Part B Initial Audit (`22db440`) — 5 Blockers Identified

1. `exact_all_pairs_extrema_bigint`: float64 KD-tree second neighbor could return the query point itself under large translations (`(10**85 + i, 10**85)` for `i = 0..160`), seeding `s_cand = 0`.
2. Invalid production rows could raise `ZeroDivisionError` / `KeyError` / `TypeError` before reaching pre-registered gates (`d_min0 == 0` coincident start, detached-371 / Arm 26C nullable formatting, invalid `oracle85` in Arm 26B pocket/grain loop).
3. Arm 26A Step 3 invoked the `res1`-first prestress helper instead of Spec v4 line 62's equality-form IPM first (falling back to `res1` + slack IPM only upon infeasibility).
4. Arm 26C had two protocol divergences: invalid-pre/valid-post polish shortcut setting `polish_accepted_monotonic = True` without integer comparison, and Gate 26C Branch 1 subgroup straddle nested inside `iv_697.lo >= 0.295` instead of literal `iv_1573.lo >= 0.250`.
5. Saved certificates omitted independent replay inputs: Branch Ib labelled `struts_core`, `cables_core`, and rational `omega_rat_str`, plus Arm 26B baseline/qualifying-slot `Q = 2^40` coordinates and replayable Step-7 ray witnesses.

---

## 2. Script-Only Delta Re-Audit (`22db440..c974750`) — Part B `READY TO EXECUTE`

The delta `22db440..c974750` modifies strictly `experiments/audit_c26_stiemke_connelly_pockets.py` (Lean sources and specs untouched, so Part A PASS carries forward unchanged).

1. **Exact extrema (`[V]`):** Coordinates translated by first site and seeded with distinct indices `i0 != j0`; 58 brute-force cross-checks passed, including `(10**85 + i, 10**85)` -> `(1, 25600)`, 160/161 boundary, float64-collapsed clusters, and true duplicates.
2. **Invalid-row propagation (`[V]`):** Typed ineligible records returned before normalization for coincident/near-coincident/NaN/inf inputs, safe `NA` formatting on detached-371 and nullable Arm 26C Fourier telemetry, and invalid Arm 26A oracle rows propagate cleanly to Gate 26B Branch 1.
3. **Equality-first Step 3 (`[V]`):** `_solve_step3_equality_first_ipm` makes a single equality-form IPM call on success, stops immediately on non-infeasible failures, and triggers `res1` + slack IPM solely on infeasibility (`status == 2`); final-core prestress solver remains separate.
4. **Arm 26C polish and gate (`[V]`):** `polish_accepted_monotonic` requires both pre and post valid oracles plus exact cross-product comparison (`6` injected pairs verified); Gate 26C checks subgroup straddle whenever `iv_1573.lo >= 0.250` (`6` exact interval cases verified, including control `0.290`, bow `0.251`, micro `[0.251, 0.254]` -> Branch 1).
5. **Independent certificate replay (`[V]`):** Branch Ib payload saves `struts_core`, `cables_core`, and exact rational `omega_rat_str` (independent reconstruction on synthetic square verified extrema, residuals, exact rank 5, singular-value bound, and positive outward stress margin); Branch Ia retains candidate core edges; Arm 26B baseline, qualifying expulsion, and detached collectors save coordinates and replayable Step-7 witnesses passing strict JSON round-trips and independent `Fraction` ray replay.
6. **Execution boundary (`[V]`):** `experiments/.venv/bin/python -W error -u experiments/audit_c26_stiemke_connelly_pockets.py --smoke-test` exited 0 with all 7 groups passing, IPM `crossover_nit = 0`, 0 unexpected warnings, and 0 experiment-data reads/stats/writes under filesystem guards.
