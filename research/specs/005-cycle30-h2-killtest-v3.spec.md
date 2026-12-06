# Spec 005 v3: Cycle 30 `H2` (`n = 11`) Exact Deterministic Closure Test — Extremal Anchor Active-Cone Pruning + Core-Priority Rattler Freeze

- Version: v3 (supersedes: `research/specs/005-cycle30-h2-killtest-v2.spec.md`, preserved untouched; triggered by `L3` Audit 006 §8 and converged blind cross-family abduction `research/debates/004-cycle30-h2-repair-abduction.md` / `research/decisions/008-cycle30-h2-repair-decision.md`)
- Date (UTC): 2026-12-06T23:35Z
- Regime: `empirical` / exact deterministic branch-and-bound completeness & certificate feasibility test (`domains-math.md`, `I4.a`, `I5.c`)
- **Audit 006 Compliance Checklist (All §8 Requirements Addressed):**
  1. Proved sound rattler-aware closure rule (`Anchor Active-Cone Pruning` under extremal `m(A)`-minimality, omitting the degree-`< 3` shortcut) + soundness-neutral `Core-Priority Rattler Freeze`.
  2. Pre-registered deterministic descents on all `41` sampled `(p_11, v_4)` rattler-anchored arc placements + rigorous closed-arc bound `|c - p| <= 8/25`.
  3. Fixed `n = 11` figure nesting (`row["packing"]`, 3 unit contacts at `(1/2, sqrt(3)/2)`, 0 diameter contacts, `m = 6`).
  4. Corrected exact `n = 9` baseline (`27,126` leaves, zero Knuth random-walk dependency).
  5. Exact `n_unknown` defined strictly as the number of Grid B canonical roots (out of `75,790`) without an exact closed leaf count (`I6.c`).
- Inputs:
  - Sealed tracked inputs (`research/seals/005-cycle30-h2-killtest-v3.seal.json`): `research/specs/005-cycle30-h2-killtest-v3.spec.md`, `research/specs/005-cycle30-h2-killtest-v2.spec.md`, `research/specs/005-cycle30-h2-killtest.spec.md`, `Erdos103/Eleven.lean`.
  - External audited read-only input: `papers_local/huang_2026/zenodo_v1/ppl083_results.json` (SHA-256 `d4a1cf9ad9c1ffdcd9c5a215802b2261908f8799994d76d7afb9e03bc780eb8f`, `[V]` in `C029`).
- Splits & Holdout Firewall (`I5.c`): `N_DEV` only (`n ∈ {9, 11}`); `N_CONFIRM` strictly untouched (`confirm_peeks = 1/1`, `evaluated_confirm_sizes = []`; `explore_trials` incremented to `31` upon execution).
- Compute Budget Cap: Strictly `< 30 minutes` wall-clock time.

## Mathematical Soundness Specification (Refined `Card-1`)

1. **Extremal Diameter-Multiplicity WLOG Reduction:**
   - Let `D* := D(11)` and `Ω(D*)` be the non-empty compact set of 11-point unit-separated planar configurations of diameter `D*`. By well-ordering of `m(A) := |{{p,q} ⊂ A : ‖p-q‖ = D*}| ∈ {1..55}`, there exists `A* ∈ argmin_{A ∈ Ω(D*)} m(A)`.
   - Every global minimizer `A* ∈ Ω(D*)` attains `min_{p ≠ q} ‖p - q‖ = 1` strictly (otherwise uniform contraction lowers diameter).
   - Because `m(A)` is isometry-invariant, normalizing any diameter pair `{q_0, q_1}` of `A*` to `p_0 = (0,0)` and `p_1 = (U,0)` (`U = 2^25`, scale `λ = U / D*`, `s* := (U / D*)^2`) and applying Grid B's `y`-reflection (`>= 5` of `9` moving points in upper half-plane) and `x`-mirror lex-min is **zero-loss** for `D* <= sqrt(z_11*)`.
2. **Exact Integer Anchor Active-Cone Pruning Rule (Zero Floats in Verification, No Degree-`< 3` Shortcut):**
   - Given a contracted box `B = (B_0, ..., B_{10})` with `B_0 = {(0,0)}`, `B_1 = {(U,0)}`, define exact integer `S_max(B) := min_{0 <= i < j < 11} d_max^2(B_i, B_j)`. For any `A* ∈ B`, `s* <= S_max(B)`.
   - For an anchor `a ∈ {0, 1}`:
     - `Cand_U(a, B) := { j ≠ a : d_min^2(B_a, B_j) <= S_max(B) }` (exact integer superset of true unit neighbors of `p_a`),
     - `Cand_D(a, B) := { j ≠ a : d_max^2(B_a, B_j) >= U^2 }` (exact integer superset of true diameter neighbors of `p_a`; always contains `1 - a`).
   - **Exact Integer Prune Condition:** Prune `B` iff there exists an explicit integer vector `h = (h_x, h_y) ∈ Z^2 \ {(0,0)}` satisfying in exact integer arithmetic:
     - `∀ j ∈ Cand_U(a, B)`: `min_{q ∈ B_j} (p_a - q) · h > 0`, AND
     - `∀ j ∈ Cand_D(a, B)`: `max_{q ∈ B_j} (p_a - q) · h < 0`.
   - **Proof:** Perturbing `p_a -> p_a + ε h` for small `ε > 0` strictly increases squared distance to all true unit neighbors of `p_a`, strictly decreases squared distance to all true diameter neighbors of `p_a` (destroying at least `{p_0, p_1}`), and preserves all strict slacks, yielding either `diam(A') < D*` or `A' ∈ Ω(D*)` with `m(A') <= m(A*) - 1`, contradicting choice of `A*`.
3. **Core-Priority Rattler Freeze Branching (Soundness-Neutral):**
   - For each of the `24` core-anchored `B_10*` orientations `(R_eff, tpl)` (8 moving core points), define a coarse capture test: if `8` of the `9` moving boxes `B_2..B_{10}` injectively overlap `tpl` within `±(R_eff + 8 * R_eff)` (each box within `9 * R_eff` of a distinct template point, with at least one of those `8` boxes NOT yet inside `R_eff`), withhold splits on the 9th unmatched box and pick the widest coordinate strictly among the `8` matched core boxes. Otherwise fall back to standard widest-coordinate midpoint split across all `9` moving boxes.
4. **Core-Anchored Lemma 3.1 Terminal Leaves (Exact `1/z_11*` Discipline):**
   - Uses the exact `C032` / `Audit 006` interval-certified 6-frame `B_10*` radii (`[58086, 61482, 56019, 57745, 55355, 55646] <=` auditor rigorous `[58144, 61544, 56075, 57803, 55411, 55702]`, minus `1` for `<= 0.5` integer-center rounding slack). Applied strictly to exact feasible configurations (`d_min^2 >= 1 / z_11*`), certifying `D* >= diam(B_10) >= sqrt(z_11*)`.

## Pre-Registered Experimental Stages

### Stage 3A — 0-Budget Soundness & Arc-Coverage Prerequisites
1. **Closed-Arc Distance Bound (`Astra High` Phase-2 check):** Compute exact interval upper bound on `|c - p|` over the entire closed `0.106748 rad` `diam(4)` arc (`c = (451103/10^6, 950717/10^6)`), verifying `max |c - p| <= 8/25 = 0.32` (so `|c - p|^2 <= 0.1024 < (1 + 0.052310187)^2 - 1 = 0.107356`).
2. **41-Placement Rattler-Anchored Arc Descents:** Construct the `41` equally spaced points along the closed `0.106748 rad` `diam(4)` arc normalized at `(p_11, v_4) -> (0,0), (U,0)`:
   - Test uniform exact-integer Anchor Active-Cone Pruning on inflated boxes of widths `w ∈ {2^-8, 2^-7, 2^-6}` (normalized units);
   - Run full top-down deterministic descents from their canonical Grid B roots (`7` roots: `23791, 23817, 23840, 23909, 24347, 29776, 34045`) under the v3 engine, verifying `41/41` close cleanly by `cone` pruning (0 `w <= 1` unresolved boxes).
3. **`m = 6` Non-Exclusion Stress Tests (Zero False Exclusions Mandatory):**
   - `n = 9`: Run the v3 engine (with Anchor Active-Cone Pruning enabled) on all `15,873` `n = 9` roots (`baseline without cone = 27,126` exact `[V]`) AND verify `0` false exclusions of `S*` across all `12` canonical `(placement, root)` walks (`S*` must terminate ONLY in `local` leaves!).
   - `n = 11` `B_10* ∪ {p_11^cert}` (all `6 × 4` core-anchored placements -> `5` canonical roots) AND `n = 11` figure (`data["illustrated"][0]["packing"]`, `3` unit contacts at `(1/2, sqrt(3)/2)`, `0` diam contacts -> `5` canonical roots): run deterministic descents following the exact feasible point under the v3 engine, verifying **`0` false exclusions** (`100%` terminate in `local` core-rigidity leaves!).

### Stage 3B — Exact Deterministic Closure Test on ALL `37` Open Grid B Roots (Zero Knuth Guessing)
- Target exact set of `37` roots left open at `B_cap = 5,000` in `Audit 006` §4.2:
  `[7943, 7948, 23742, 23766, 23785, 23791, 23792, 23815, 23817, 23837, 23840, 23909, 23932, 24163, 24262, 24263, 24344, 24347, 24348, 25107, 27726, 27732, 28220, 29161, 29547, 29552, 29586, 29776, 29778, 33913, 33960, 34045, 67152, 67155, 67178, 67181, 68444]`.
- Run the v3 engine deterministically on ALL `37` roots with per-root budget **`B_cap = 50,000` leaves/root** (in parallel across local CPU cores), recording per-root exact leaf breakdown `(interval, dual, cone, local, split, max_depth, closed, hit_w1)`.
- **Unified Full-Forest Pass (if `37/37` close):** If all `37/37` roots close within `B_cap = 50,000` AND total estimated forest leaves `<= 10^7`, run ONE clean unified v3 pass across ALL `75,790` Grid B canonical roots to record the exact complete forest totals (`n_unknown == 0`) and optionally persist/verify exact cone+Farkas+rigidity certificate counts.
- **Diagnostic on Any Remaining Open Root (if `>= 1` of `37` stays open at `50,000`):** Record the deepest surviving box center, widths, min/max distance ratio, and active contact graph of every still-open root so competing basins vs `D(10)`-slack fragmentation are directly observed.

## Pre-Registered PASS / PARTIAL / KILL Gates

- **PASS (`COMPLETE_FINITE_CERTIFICATE_READY`):** Stage 3A passes with `0` false exclusions (`n = 9`, `B_10* ∪ {p_11^cert}`, `n = 11` figure) and `41/41` arc descents closed by `cone` pruning, AND **`37/37` open Grid B roots close completely (`n_unknown == 0`, `0` `w <= 1` unresolved boxes)** with unified `75,790`-root total leaves `<= 10^7`.
- **PARTIAL (`ARC_FIXED_RESIDUAL_OPEN`):** Stage 3A passes AND all `7/7` `(p_11, v_4)` arc roots (`23791, 23817, 23840, 23909, 24347, 29776, 34045`) close completely with `0` `w <= 1` boxes, while `k >= 1` non-arc roots exceed `B_cap = 50,000` (`n_unknown = k`, `EXACT_LB <= 10^7`).
- **KILL (`H2_EXTERNAL_KILL`):** Stage 3A fails (any false exclusion or arc descent unclosed) OR `>= 1` of the `7` arc roots hits `w <= 1` OR deterministic exact lower bound across all `75,790` roots exceeds `10^7` leaves.
- **Independent Verification (`I2`):** Output persisted to `experiments/results/cycle30_h2_v3_closure.json` (and script `experiments/cycle30_h2_v3_closure.py`) and audited by the unexposed `L3` Verifier (`Claude Code Opus xhigh`) before promoting any claim to `[V]`.
