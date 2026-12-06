# Spec 005 v2: Cycle 30 `H2` (`n = 11`) Diagnostic Kill-Test — Stratified Exact-Budget + Hard-Root Knuth Upgrade

- Version: v2 (supersedes: `research/specs/005-cycle30-h2-killtest.spec.md` v1, preserved untouched)
- Date (UTC): 2026-12-06T15:08Z
- Regime: `empirical` / computational feasibility kill-test (`domains-math.md`, `I4.a`, `I5.c`)
- **Reason for v2 amendment (`I4.a` full disclosure):**
  - Under Spec 005 v1 (`3c19749`), Gate 1A **PASSED** (`P_11(z) = 9z^4 - 90z^3 + 132z^2 - 6z + 19` exact irreducible quartic; `B_10*` `min R_10_cert = 0.001650 >= 1e-4` across all 6 frames; rattler open ball `eps_cert = 0.05231 >= 1e-3`; `n = 10, 12` both locally rigid), and Gate 1B.1 established exact canonical root counts (`Grid A 5x10`: `5,126,956`; `Grid B 4x8 rect dx=1/4, dy=7/32`: `75,790`).
  - However, v1 Gate 1B.2 (`n = 9` uniform-root Knuth calibration, `2,000` walks over `15,873` roots) **FAILED calibration** (`17,365.1` vs `27,132`, `-36.0%`, outside `±20%`) because `95.8%` of `n = 9` roots (`15,211 / 15,873`) close at depth 0, while `28` heavy-tail roots hold `7,284` leaves (`26.8%` of total). Running our exact engine over all `15,873` `n = 9` roots verified soundness (`27,005` total leaves vs Huang's `27,132`, exact `21,032` interval, exact `13` local, exact `max_d = 53`, `0` false exclusions of `S*`).
  - Therefore v2 replaces naive uniform-root Knuth with **exact depth-0 stratification + exact budgeted full-tree census (`B_cap = 500` leaves/root) + targeted Knuth estimation on the exact hard-root stratum `S_hard` + explicit `B_10* ∪ {p_11*}` root audit**. All pre-registered PASS / KILL thresholds (`10^5` Lean / `10^7` external) remain **100% UNCHANGED**.
- Inputs:
  - Sealed tracked input (`research/seals/005-cycle30-h2-killtest-v2.seal.json`): `Erdos103/Eleven.lean`, `research/specs/005-cycle30-h2-killtest.spec.md` (v1 preserved), `research/specs/005-cycle30-h2-killtest-v2.spec.md`.
  - External audited read-only input: `papers_local/huang_2026/zenodo_v1/ppl083_results.json` (SHA-256 `d4a1cf9ad9c1ffdcd9c5a215802b2261908f8799994d76d7afb9e03bc780eb8f`, `[V]` in `C029`).
- Splits & Holdout Firewall (`I5.c`): `N_DEV` only (`n ∈ {9, 10, 11, 12}`); `N_CONFIRM` untouched (`confirm_peeks = 1/1`, `evaluated_confirm_sizes = []`).
- Compute Budget Cap: Strictly `< 45 minutes` total wall-clock time (including v1 runtime already spent: `< 1 min`).

## Pre-Registered v2 Gate 1B Protocol (Gate 1A Already Executed & Preserved)

1. **1B-v2.1 (Exact Depth-0 Partition of All Roots):**
   - Partition 100% of canonical roots (`15,873` at `n = 9`; `75,790` at `n = 11` Grid B) deterministically into:
     - `N_d0_iv` (closed at root by `propagate_exact`),
     - `N_d0_rig` (closed at root by rigidity core match),
     - `N_d0_dual` (closed at root by exact integer Farkas cut),
     - `S_split` (exact set of roots requiring `>= 1` split).
2. **1B-v2.2 (Exact Budgeted Full-Tree Census across 100% of `S_split`, `B_cap = 500` leaves/root):**
   - For EVERY root `r ∈ S_split` (first calibrated on `n = 9`, then executed on `n = 11` Grid B), run the exact Huang-style B&B solver with a hard per-root leaf cap `B_cap = 500` (counting leaves generated; aborting a root as soon as active frontier + leaves exceeds `500`):
     - Roots closing with `<= 500` leaves enter `S_easy` with their **exact deterministic leaf count `L_exact(r)`**.
     - Roots exceeding `500` leaves enter the **exact hard-root stratum `S_hard`**.
   - Deterministic mathematical lower bound:
     `N_leaves_exact_LB := (N_d0_iv + N_d0_rig + N_d0_dual) + sum_{r ∈ S_easy} L_exact(r) + 501 * |S_hard|`.
   - Calibration check on `n = 9`: `N_d0 + L_exact(S_easy) + L_hat(S_hard)` (with `2,000` Knuth walks over `S_hard`, seed `30092`, `D_max = 60`) must fall within **`±10%`** of the exact `n = 9` engine total (`27,005`) AND `±10%` of Huang's `27,132`, with `n_depth_capped == 0`!
3. **1B-v2.3 (Targeted Hard-Root Knuth Estimation on `S_hard`, `N_hard_walks = 4,000`, `D_max = 60`, seed `30112`):**
   - If `|S_hard| == 0`, the **EXACT TOTAL LEAF COUNT** `N_leaves_exact(11)` of the entire `n = 11` B&B tree is ALREADY KNOWN DETERMINISTICALLY!
   - If `|S_hard| > 0`, run `4,000` seeded Knuth random walks uniformly over `S_hard` (`D_max = 60`, seed `30112`) to compute unbiased `L_hat(S_hard) = |S_hard| * mean(2^{d_i})` with bootstrap 95% CI, total estimate `N_leaves_est(11) = N_d0 + L_exact(S_easy) + L_hat(S_hard)`, and conservative median-depth lower bound `LB_hard_med = N_d0 + L_exact(S_easy) + |S_hard| * 0.5 * 2^{median_depth(S_hard)}`.
   - Note: if `|S_hard| <= 100` AND `N_leaves_est(11) <= 10^6`, optionally record how many of `S_hard` close at `B_cap = 5,000` as a secondary diagnostic (not altering the pre-registered kill decision).
4. **1B-v2.4 (Explicit `B_10* ∪ {p_11*}` & `n = 11 (figure)` Non-Exclusion + Cylinder Closure Audit):**
   - Enumerate every Grid B canonical root containing a valid normalized placement of `B_10* ∪ {p_11*}` (checking all `6 × 4 = 24` diameter-frame orientations of `B_10*` with `p_11*` at the certified Chebyshev center `p_11^cert`, PLUS the diameter-touching `n = 11 (figure)` placement from `ppl083_results.json` where `p_11` forms a diameter edge!).
   - Verify:
     1. **Soundness (Non-Exclusion):** Every such exact placement survives `propagate_exact` and `farkas_prunable_exact` at depth 0 and along targeted walks (0 false exclusions).
     2. **Rigidity-Cylinder Closure Behavior:** Measure whether those exact `B_10* ∪ {p_11*}` roots close via `matches_rigidity_core` (`B_{R_10}(B_10*) × R^2`) within reasonable depth or blow up on the rattler's 2D pocket / `n = 11 (figure)` diameter-anchored frames!

## Pre-Registered PASS / KILL Gates (Thresholds IDENTICAL to v1)

- **Calibration prerequisite:** `n = 9` v2 stratified estimate within `±10%` of both `27,005` and `27,132` with `n_depth_capped == 0`.
- **PASS (`H2` Lean 4 + External):** Gate 1A PASS AND `N_leaves_est(11) <= 10^5` AND `n_depth_capped == 0` AND all `B_10* ∪ {p_11*}` placements non-excluded.
- **PASS (`H2` External compiled C/Rust B&B only; Lean 4 KILLED):** Gate 1A PASS AND `10^5 < N_leaves_est(11) <= 10^7` AND `frac_depth_capped(S_hard) < 0.01` AND `N_leaves_exact_LB <= 10^7` AND all `B_10* ∪ {p_11*}` placements non-excluded.
- **HARD KILL (`H2` KILLED ENTIRELY — both Lean 4 and compiled external B&B):**
  - `N_leaves_exact_LB > 10^7`, **OR**
  - `N_leaves_est(11) > 10^7` with lower-bound confirmation (`boot_ci95_lo > 10^7`, OR `frac_depth_capped(S_hard) >= 0.01` with `|S_hard| > 0`, OR `LB_hard_med > 10^7`).
- **Verification (`I2`):** All Gate 1A and Gate 1B-v2 results persisted to `experiments/results/cycle30_h2_killtest.json` and audited independently by the unexposed `L3` Verifier (`Claude Code Opus xhigh`).
