# Cycle 18 — Phase 2 Part B: Independent Empirical Audit of the H5 + H4 Results

- **Role:** Independent Verifier, read-only. No repository file was modified (`git status` is clean).
- **Commits audited:** `f970933` (seal) → `dbd0855` (one-line fix) → `f3f46cb` (results JSON).
- **Results file:** `experiments/results/cycle18_h5_h4_audit.json`, sha256 `c41fefc76b3a1671a5bdcf872e3d8f9241a9de683e17d070256fd5ecc6561a0e`, identical to the copy committed in `f3f46cb`.
- **as_of:** 2026-12-01T22:39Z.
- **Verifier scripts** (in `c18_phase2_partB_opus/`):
  - Independent re-implementations written from the spec text, not imported from the sealed script: `mypipe.py`, `check_part3b.py`, `check_part3a.py`, `check_quadarc.py`, `diag_robust_eplus.py`.
  - Two scripts import the sealed script read-only, for **reproduction** only: `repro_sltp2_506.py` and the edge-identification part of `diag_eplus.py`.
  - Raw outputs: `*.out`, `part3*_independent.json`.
- **Independence:** a different model family from the proposer, in a fresh context. The same verifier did Phase 1 and Part A. Only the HiGHS solver (via scipy) is shared with the sealed pipeline.

## Verdict Summary

| # | Check | Verdict |
|---|---|---|
| 1 | Pre-execution seal integrity & SHA-256 | **PASS WITH NOTES** (effective seal is `dbd0855`; needs I4.b disclosure) |
| 2 | Part 3A regression oracle (I5.d, C3) & honest accounting | **PASS** |
| 3 | Part 3A independent exact re-verification | **PASS WITH NOTES** (all claims reproduced; important interpretive caveats) |
| 4 | Part 3B independent re-verification & N_gate verdict | **PASS** (`Gate H4-Death` reproduced independently) |
| 5 | Caveats / labeling / final-report checklist | §5 lists 12 required items |

**No blocking findings.** Every reported number I re-derived matches. The main corrections concern **interpretation and provenance**, not the numbers themselves.

---

## 1. Seal Integrity — PASS WITH NOTES `[V]`

- **`f970933` → `dbd0855`:** exactly one line changes, at script line 2421: `c17["tier_a"]["runs"]` becomes `c17["tier_a_runs"]`. No other file changes.
- **`dbd0855` → `f3f46cb`:** adds only `experiments/results/cycle18_h5_h4_audit.json`.
- **Hashes.** `metadata.spec_sha256 = 8bfb91fa…fc5b` matches `dbd0855:docs/specs/cycle18_h5_h4_spec.md` (unchanged from `f970933`). `metadata.script_sha256 = 845d4f52…35be` matches `dbd0855:experiments/audit_c18_rattler_lifted_and_crossover.py` bit-for-bit. The `f970933` script hash is `f2d1827b…b837`, which differs, as expected.
- **Timing.**
  - `timestamp_utc` (22:27:39Z) is set at the end of `main()`, line 2647.
  - With `elapsed_total_sec = 130.7` s, the run started at about 22:25:29Z. That is 9 s after `dbd0855` (07:25:20 +0900 = 22:25:20Z) and before `f3f46cb` (22:28:06Z).
  - The results therefore came from `dbd0855`.
- **Exposure of the first, crashed run.** The `KeyError` sits after `pool.map(_worker_tier_a, …)` (line 2413), so the 71 Tier-A audits had already been computed in memory. However, worker processes print nothing, and `main()` prints no Tier-A result before line 2418. No results were printed or written before the crash. `[V]` from code inspection; the claim that nobody looked at a debugger session is `[L]`.
- **Note N1-1 (I4.b).** The final report must state that the effective seal is `dbd0855` (spec hash unchanged, script changed by one non-computational line), and give the reason.

## 2. Regression Oracle & Accounting — PASS `[V]`

- **Independent comparison against Cycle 17.** I joined `cycle17_h4a_jamming_census.json["tier_a_runs"]` on `(source_file, run_idx)`.
  - 69 of 71 runs have identical Stage-1 `(status, n_stage1_rattlers)` and Stage-2 `(status, n_E_plus)`.
  - The only differences are the two documented runs C16 n = 1057 `a2_disk_00` (C17: `solver_unknown` → v4: ok, 25 rattlers) and `a2_disk_12` (→ ok, 31 rattlers). Both have `status2_retry_event = True`.
  - `oracle_regression_certified == True` is confirmed.
- **Nit.** On those two runs, Stage 2 is newly attempted in v4 (C17 never ran it) and returns `solver_unknown`. This downstream change is not listed separately in `explained_discrepancies`; add a sentence.
- **Summary counts, recounted from the per-run data, all match:**
  - n_stage1_ok = 71; n_stage1_zero_rattlers = 3; n_stage2_ok = 63 (8 `solver_unknown`, all HiGHS status 4, "numerical difficulties", not timeouts);
  - n_stage2_E_plus_positive = 39; witness outcomes 33 ok / 3 `infeasible_all_solvers` / 3 `solver_unknown` / 24 empty E⁺;
  - n_certified_full_n_release = 32 (33 ok minus C16 1057 `a2_disk_14`, whose exact ratio check fails because of one strut violation);
  - n_contact_monotone_robust_at_cert = 23; n_unknown_run_level = 11 (8 Stage-2 + 3 witness); n_completely_unilaterally_jammed = 3;
  - per-file winners: 6 with |E⁺| > 0, 5 certified.
  - The supplemental C16 902 `a2_reul3_09` row is kept separate (not among the 71); its Stage 2 is `solver_unknown`, as in C17.
- **Independent Stage-1 recomputation** with my own peeling LP agrees on the rattler count for all 71 runs.

## 3. Part 3A Independent Exact Re-Verification — PASS WITH NOTES

### 3(a) Certified per-file winners `[V]`
My own pipeline re-solved every step from the raw archives: active graph at tol 1e-9 → Stage-1 peeling → σ-capped E⁺ → exact-Fraction canonical anchor → full-n L1 witness LP (rattlers free, `v_a = v_b = 0`) → `v_rat = Fraction(float(v / max_norm))` → common-denominator exact integers, brute-forcing all n(n−1)/2 pairs at ε = 10⁻²…10⁻⁸.

| Winner | S₁ / E⁺ / anchor | Exact certificate (mine) | Reported |
|---|---|---|---|
| C15 217 `a2_reul3_1` | 208 / 4 / (182, 183) | ✓ ε_max = 10⁻³, contact-monotone ✓ | ✓ 10⁻³, ✓ |
| C15 331 `a2_disk_1` | 321 / 2 / (285, 308) | ✓ 10⁻², ✓ | ✓ 10⁻², ✓ |
| C16 697 `a2_disk_02` | 684 / 3 / (649, 682) | ✓ 10⁻⁴, ✓ | ✓ 10⁻⁴, ✓ |
| C16 902 `a2_disk_06` | 881 / 4 / (836, 848) | ✓ 10⁻³, ✓ | ✓ 10⁻³, ✓ |
| C16 1057 `a2_disk_04` | 1035 / 18 / (1003, 1020) | ✓ 10⁻⁷, ✗ (5 strut violations) | ✓ 10⁻⁷, ✗ |

All five certificates (ratio non-increase plus `sqSum` non-congruence) are **independently reproduced**, with identical ε_max and identical contact-monotonicity flags. None of them is a strict decrease.

**Why the C16 506 `a2_disk_06` witness LP returned `solver_unknown`.** I reproduce the same HiGHS statuses `[4, 2, 4]`. The root cause is a **spurious E⁺ edge**: strut (187, 218) has a maximum achievable slack on S₁ (box 10) of only **3.7e-6**, versus 17.3–20.0 for the other 18 E⁺ edges. It passes τ_σ = 1e-6 only because of LP tolerance, and requiring it to have slack ≥ 1 makes the witness LP numerically infeasible.

**Post-hoc diagnostic (verifier only; NOT a sealed result, so the sealed counts do not change).** Dropping E⁺ edges with maximum slack below 1e-3 and re-solving, I obtain exact certificates for 4 of the 6 uncertified E⁺-positive runs:

| Run | Spurious E⁺ edges dropped (slack) | Post-hoc exact certificate |
|---|---|---|
| **506 `a2_disk_06` (per-file winner)** | 1 (3.7e-6) | ε = 10⁻⁷ |
| 697 `a2_disk_00` (sealed: infeasible) | 3 (1.8–3.5e-6) | ε = 10⁻⁶ |
| 902 `a2_disk_10` (sealed: infeasible) | my E⁺ has 8 edges, all slack ≥ 17; the sealed E⁺ had 9 (one fractional σ) | ε = 10⁻⁴ |
| 902 `a2_reul3_11` (sealed: unknown) | 2 (9e-6, 4e-5) | ε = 10⁻³ |
| 1057 `a2_disk_06`, `a2_reul3_15` | my own Stage 2 also returns status 4 | `[U]` |

So the sealed figures (32/71 runs, 5/6 winners) are **conservative lower bounds**. The non-certified E⁺-positive outcomes are artifacts of a τ_σ threshold sitting below the LP noise floor, **not evidence of rigidity**.

**Stage-2 fragility `[V]`.** My independent Stage-2 implementation (same HiGHS, different matrix assembly, 60 s time limit) disagrees with the sealed outcome on 15 of 71 runs. All 15 are at n ≥ 506:
- 12 are status differences (one side `solver_unknown`, mostly status 4);
- 3 are ±1-edge E⁺ differences, all involving a fractional-σ or near-threshold edge.

E⁺ counts at n ≥ 506 should therefore be labeled `[E]`.

### 3(b) Quadratic arcs, C15 217 `a2_reul3_1` and C16 697 `a2_disk_02`
Method: my own Stage-3 kernel basis (d = 2), a 360-point scan over θ plus local refinement in the kernel circle, the 3-DOF-gauge descent LP with w-tight rows, the rattler-lift LP, and an exact-integer all-pairs ladder for t = 10⁻²…10⁻⁷.

| | κ* (mine) | κ* (sealed) | q(10⁻⁵) | q(10⁻⁶) | q(10⁻⁷) | κ(1 + 1/D²) | \|Δρ²/ρ²\| at the qualifying t_k |
|---|---|---|---|---|---|---|---|
| 217 | 0.0025234 | 0.0025234 | 0.0025382 (sealed: 0.0025382) | 0.0029097 (0.0029096) | 0.04006 | 0.0025345 | 2.54e-13 |
| 697 | **0.0017014** | 0.0015451 | ✗ (ρ² increases) | **0.00170361** | **0.00170361** | **0.00170361** | 1.70e-15 |

- **217** reproduces the sealed numbers to five or more digits (κ*, lift L1 = 29.3168, ‖v_lift‖ = 4.099, and the whole ladder).
- **697:** my finer direction scan finds a larger κ*. The sealed κ_best is a sampling lower bound from 102 random draws.
- **Classification `[V]`.** In both cases the qualifying consecutive pair has |Δρ²/ρ²| < 1e-12, far below thr_kkt = 1e-8, so the v2.1 rule gives **`certificate_not_found`**. That is correct as pre-registered.
- **Interpretation `[E]`; the final report must state this.**
  - The exact ladders show genuine second-order descent of the archived rational configurations. At n = 697, q(t) equals the model prediction κ*(1 + 1/D²) to **seven significant digits** at two consecutive t. That is quadratic scaling, not first-order artifact.
  - The magnitudes (~1e-13 to 1e-15) are, however, below the possible sub-optimality of the 1e-9-accurate KKT point. So this is **model-level evidence that the 217 and 697 winners are not second-order rigid**; it is not a `[V]` statement about the true nearby local optimum.
  - Opus `[U]` #8 stays formally open. Report it as a "pre-registered certificate not found; exact sub-threshold second-order scaling observed" near-miss.

### 3(c) SLTP2 polish at C16 n = 506
- **Not persisted.** The JSON stores only metrics (`kick_label`, `c_n_polished`, `delta_c_n`, `stop_reason`). **No polished coordinates are saved** (likewise no witness `v`, `w_best`, `a_best` or `v_lift`; only their sha256). As archived, the polish gain is `[L]`.
- **Reproduction** (with the sealed script's own `run_sltp` and its deterministic kick, imported read-only): kick_2 reproduces in 6 s with `stop_reason = r_below_r_min`.
- **Independent exact check `[V]`.** Full brute-force exact-integer c_n of the reproduced coordinates is **0.2484707762984886**. That matches the sealed 0.24847077629848968 to within 1e-15, and the configuration is strictly unit-separated. (The sealed oracle used the screened mode for n > 220; my full brute force confirms it on this instance.)
- **Saved copy.** I stored the reproduced coordinates in my scratch folder as `c16_506_kick2_polished.npy` and recommend archiving them.
- **Meaning `[E]`.** The archived 506 per-file winner is not basin-optimal: a 10⁻³ kick plus re-polish finds a better local optimum (+0.007746). Other winners gain ≤ 6e-6.

## 4. Part 3B (H4) — PASS `[V]`

Every check below was **independently recomputed for all 108 runs**:
- **Grid and seeds.** 18 values of n × 6 seeds, with identical seed labels at every n. `curved_hex_ctrl` has `is_control = True` at all 18 values.
- **Strata** match exactly: `N_gate = {97, 103, 115, 121}`, `N_desc = {63, 64, 67, 73, 79, 85}`, `N_exp = {91, 109, 125, 126, 128, 130, 132}`, `N_bridge_unexp = {136}`.
- **Exact dyadic-integer all-pairs:** 108/108 strictly unit-separated. One run sits at exactly min_d2 = 1.
- **c_n:** exact c_n agrees with the reported value to within 2.6e-15.
- **KKT:** my own minimum-residual stress LP gives an explicit equilibrium residual ≤ 2.2e-13; my own Motzkin LP gives δ* ≤ 3.2e-16. So **108/108 are KKT-certified**.
- **Stages:** my own Stage 1, Stage 2 and Stage 3 (rank threshold 1e-8·σ_max) agree on rattler count, E⁺, nullity and `completely_unilaterally_jammed` for **108/108 runs (0 mismatches)**.
- **Winners and beat checks.** My independent selection (non-control, KKT, separated, maximum c_n) picks the same winner at all 18 values of n, and no run beats any winner by more than 1e-4.
- **Gate.** The four `N_gate` winners are:
  - n = 97 `a2_reul3_wyckoff`, c = 0.427587, 8 rattlers
  - n = 103 `a2_reul3_wyckoff`, c = 0.434084, 3 rattlers
  - n = 115 `a2_reul3_origin`, c = 0.460146, 9 rattlers
  - n = 121 `a2_disk_origin`, c = 0.428267, 6 rattlers, E⁺ = 2, nullity 1

  None is jammed, and all 4 are evaluable, so **`Gate H4-Death` is reproduced independently (0 jammed among 4/4 evaluable, n_unknown = 0)**.
- **Run-level counts:** 4 zero-rattler runs, 4 jammed runs, 1 jammed control. The jammed runs are:
  - n = 73 `a2_reul3_origin` (c = 0.3237, not the winner);
  - **n = 91 `a2_disk_origin`, which is the N_exp winner** (c = 0.450306, matching Cycle 9's 30-gon value 0.4502);
  - n = 91 `curved_hex_ctrl` (same c_n, so very likely the same configuration);
  - **n = 97 `a2_reul3_origin`, a jammed *non-winner* in N_gate** (c = 0.2379). Report it as descriptive.

## 5. Mandatory Caveats & Final-Report Checklist

1. **Effective seal is `dbd0855` (I4.b).** Disclose the one-line key fix, the reason (`KeyError` after the Tier-A computation), and that nothing was printed or written before it. Quote both script hashes.
2. **Label scope.** `[V]` covers only the exact-integer certificates (32 releases, 23 contact-monotone) and the exact c_n / separation values. Stage-1/2/3 counts and E⁺ sizes are LP-tolerance-dependent `[E]`; at n ≥ 506, E⁺ is fragile at the ±1-edge level (§3a).
3. **The six uncertified E⁺-positive runs are numerical artifacts.** They come from near-threshold E⁺ edges (slack ~2–40e-6 against τ_σ = 1e-6), not from rigidity. Cite the post-hoc diagnostic (4 of 6 certifiable, including the 506 winner) **as a verifier diagnostic outside the sealed counts**. Recommend a robust E⁺ rule for Cycle 19 (per-edge max slack ≥ 1e-3, or a τ_σ scaled to the box).
4. **Do not count `infeasible_all_solvers` as determinate.** It is "infeasible under the pre-registered E⁺ rule", and it is excluded from n_unknown_run_level = 11, so report it next to that figure.
5. **[U] #8:** `certificate_not_found` (0/9) under the pre-registered v2.1 rule, plus the `[E]` near-miss described in §3b (q = κ(1 + 1/D²) to seven digits at n = 697). Say neither "closed" nor "refuted". Note that κ_best is a sampling lower bound.
6. **SLTP2 provenance.** Polished coordinates and certificate vectors (`v_rat`, `w_best`, `a_best`, `v_lift`) are not persisted. Commit the polished 506 coordinates, or a deterministic reproduction recipe plus hash. Keep the c_506 = 0.24847 claim `[V]` only for the reproduced coordinates. For future cycles, persist exact certificate vectors so certificates are self-contained.
7. **H4-Death is `[E]`.** It is a best-of-6 SLTP portfolio over only 4 gate values; the winners carry 3–9 rattlers and are not proven minimisers. Phrase it as "no recurring rigid jamming among best-of-6 KKT winners on N_gate". Do not write "post-crossover minimisers are unjammed".
8. **Report the descriptive jammed runs:** n = 91 (N_exp winner and control, the 30-gon/A₂ configuration), the n = 97 non-winner in N_gate, and the n = 73 non-winner.
9. **Exposure.** `N_gate` "100% unexposed" holds for all committed artifacts (my Phase-1 re-audit scan). Cycle 18 Stage-1 scratch exposure is `[L]` (disclosed 128–134 only).
10. **Part A notes to carry forward:**
    - the 2C.1 docstring over-claims "pairwise-incongruent equal-diameter continuum";
    - 2B.2 is not sharp at n = 2;
    - frozen `SecondOrderBounds` still says "sharp √3/2 deferred"; add a cross-reference elsewhere;
    - `status2_retry` is only logged for the first solver (conservative);
    - committed docs contain dispatch/session IDs and absolute `file:///Users/…` links. Run `assay lint` before any visibility change (I7.d).
11. **Oracle disclosure.** For n > 220 the exact c_n oracle used float pre-screening (rigorous, given its margin). My brute force re-verified the 5 certified winners, the reproduced 506 polish, and all 108 Part 3B runs (n ≤ 136, full brute force).
12. **Supplemental C16 902 `a2_reul3_09`:** correctly kept out of Tier A. Its Stage 2 is `solver_unknown`, as in C17; label it `[E]` (non-KKT).

### Open items (`[U]`)
- Stage 2 for C16 1057 `a2_disk_06` and `a2_reul3_15` (both implementations hit HiGHS status 4).
- Whether the true local optima behind the 217 and 697 winners admit second-order descent (model-level `[E]` only).
