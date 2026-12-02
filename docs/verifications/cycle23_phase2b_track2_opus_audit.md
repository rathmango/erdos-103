# Cycle 23 Phase 2B: Independent Track 2 Audit (`cycle23-converged-kkt-arch-v2`)

- **Target:** `research/cycle23` @ `1996de1`.
  - Spec v2: `docs/specs/cycle23_converged_kkt_arch_spec.md`, at `d06f333`.
  - Script: `experiments/audit_c23_converged_kkt_arch.py`, at `2424ba5`.
  - Results: `experiments/results/cycle23_converged_kkt_arch.json` and `…_coords.json.gz`, at `1996de1`.
- **Role:** independent, strictly read-only.
  - `git status --short` stayed empty.
  - The C23 script was **never imported**; all verification used my own code.
  - The C22 script was imported only for the independent seed-1 reproduction (§2.2).
  - `experiments/results/cycle19_witnesses_and_coords.json.gz` was never opened or probed, `confirm_peeks = 1`, and no N_confirm integer was touched.
- **Scripts:** `<local-audit-dir>/c23_phase2b_scripts/`:
  - `verify_certs.py`, `repro_c22_s1.py`, `stage1_indep.py`, `cascade_diag.py`, `tol_scan.py`;
  - `kkt_probe.py`, `stress_probe.py`, `rho_verify.py`, `eplus_probe.py`, `eplus_minus_npi.py`, `gates_recompute.py`.

## Verdict: **PASS WITH CAVEATS**

- **What holds:**
  - Provenance and seal are clean.
  - All 19 persisted certificates verify exactly.
  - The 3 new [V] lower-bound records are confirmed.
  - The seed-1 reproduction is bit-exact, re-derived with the sealed C22 code.
  - Stage-1 reproduces 57/57 (certificate × tolerance), and 15/15 top `rho_indiv` certificates hold exactly.
  - All 4 pre-registered gate verdicts recompute identically.
- **The caveats** (§6) concern how the gate verdicts should be *interpreted*, not their correctness. They should enter Cycle 24 Stage 1 as raw facts.

---

## 1. Seal and provenance integrity

| Check | Result |
|---|---|
| `2424ba5..1996de1` | Adds **only** `cycle23_converged_kkt_arch.json` and `…_coords.json.gz`. |
| `d06f333..2424ba5` | Only the 2-line C20 key-name fix in `load_c20_pts` (`xs_int` → `xs_int_str`, `ys_int` → `ys_int_str`). Spec, gates and parameters are untouched. |
| `meta.git_head_sha` | `2424ba55318d…` ✓ |
| `meta.spec_sha256` | `9f946318…` = live SHA-256 of the spec ✓ |
| `meta.script_sha256` | `5cb3183a…` = live SHA-256 of the script ✓ |
| `meta.start_utc` | `2026-12-02T13:37:20Z`, **11 s after** the `2424ba5` commit (13:37:09Z). End 13:40:40Z, elapsed 200.6 s, 8 workers. Results commit `1996de1` at 13:41:40Z. |
| `confirm_peeks` / holdout | `confirm_peeks = 1`. `n_confirm_forbidden` is the full N_confirm set. Every run's n ∈ {217, 506, 697, 1165, 1261, 1395, 1483, 1573}. |
| `opened_inputs` | Exactly the allowlist: C20 coords (2 keys), C22 coords (`certificates["armB2_calib_n506_winner"/"…n697_winner"]`) and C22 JSON (4 sub-keys). No cycle19 access. |
| Script source | `cycle19` appears only in the `open_tracked` assertion and the docstring. No `audit_c19` import. `assert_not_n_confirm(247)` appears only inside the smoke-test guard self-test, with no data access. |
| Pre-seal fix disclosure | The script changed after the `d06f333` co-seal commit. `load_c20_pts` runs at step 1 of `run_sealed`, **before** grid228 or any target computation. So any attempt at `d06f333` would have failed on a `KeyError` before touching a target. I confirmed the call order. There is no information exposure. |

**Co-seal pins and nits from my Spec v2 re-audit, checked in the script source:**

| Item | Status | Evidence |
|---|---|---|
| **R1** | ✅ | `theta_esc = best_a + 0.5*best_gap + π`, with θ_b unwrapped. The exact check `min⟨W,b⟩ < 0 → W=(1,0)` is present (`w_fallback_count` is 0, 2 and 3 in Arm 2A). For all 15 top certificates I verified independently that W is a valid escape direction. |
| **R2** | ✅ | Stop reasons are emitted as `r_conv_tol` (r < 1e-10 at the loop head), `pred_tol` (pred ≤ 1e-14 at r ≤ 1e-9), `lp_fail_collapse` and `max_iter`. Observed values: `r_conv_tol`, `pred_tol` and `lp_fail_collapse` only. C22 strings appear only inside the verbatim reproduction. |
| **R3** | ✅ | A separate strict cascade never peels near-π vertices; I reproduced it independently (§3). |
| **N-a** | ✅ | `_c22_run_stage1_v4_verbatim` gives `n_rat_1e7_repro_c22 = 10`; the C22 engine defaults are `r0 = 0.08`. |
| **N-b** | ✅ | 7/7 `c_grid228` asserts pass (`baselines.grid228_verified`). |
| **N-c** | ✅ | An infeasible locked LP counts as a rejection and ends in `lp_fail_collapse` (observed: `arm2b_clamp_n506_freshwin` Phase 2). |
| **N-d** | ✅ | Rays are counted after dedup. `T_cert` is halved up to 8 times. |
| **N-e** | ✅ | `R0` = peeled rattlers ∪ near-π survivors, and the gate code checks the D₆ winner per peak. |

## 2. Oracle re-verification

### 2.1 All 19 persisted Q = 2^40 certificates

My verifier (`verify_certs.py`) works as follows:
- a float64 prefilter with a rigorous window of 1e-12 relative, against an error of ≤ 4·2⁻⁵³;
- exact Python-int `min_d2` and `max_d2` over the candidate pairs;
- a duplicate-point check;
- `D = √(max/min)` and `c = √(2√3 n/π) − D` at 60-digit mpmath.

**Result:** all 19 certificates match `min_d2_int` and `max_d2_int` **exactly**. `|ΔD| ≤ 4.6e-29` and `|Δc| ≤ 3.4e-31` against the stored strings.

The 19 keys cover:
- 3 Arm 2A;
- 5 Arm 2B clamped;
- 3 Arm 2B fresh winners;
- 6 2C-B1 winners (D₆ + unconstrained × 3);
- 2 2C-B2 winners.

This is the full persistence set the spec requires. No Q = 10^85 certificates exist, because `hp_converged = False` everywhere (§4.3).

**New exact [V] lower-bound records** (confirmed; none of these n is in N_confirm):

| n | Certificate | c_n ≥ (verified) | Previous best (C22) | Gain |
|---|---|---|---|---|
| 506 | `arm2b_n506_fresh_winner_q40` (`s2_radial_bow`) | **0.3191379916362999569164** | 0.316918432796628762 | +0.0022196 |
| 1261 | `2C-B1-uncon_n1261_winner_q40` (`uncon_0995_1e-5`) | **0.2811934461037138946782** | 0.280860757377866300 (C22 D₆) | +0.0003327 |
| 1395 | `2C-B2_n1395_winner_q40` (`s1_rad_0995`) | **0.2551090623485550826105** | 0.253164952856682 | +0.0019441 |

### 2.2 `arm2a_n506_s1`: reproduction of C22 seed 1

- **Record:** `s1_repro_match = True`. `c_repro_str = 0.315362564253094753117083493542` is identical to the persisted C22 run string (all 30 digits). `n_rat_1e7_repro_c22 = 10` (the C23 closed-rule count is 12).
- **Independent re-derivation with the sealed C22 code itself** (`repro_c22_s1.py`):
  - C22 `compute_grid228_baseline([506])` gives 0.10490405193672434.
  - Then `default_rng(22701).normal(0, 0.02)`, C22 `run_sltp_unconstrained(35)` (29 accepted / 6 rejected, `max_iter`, matching C22), C22 `lbfgs_active_polish(60)` and the C22 oracle.
  - Result: `c_exact_str` = 0.315362564253094753117083493542 (**exact**), and C22 `run_stage1_v4` gives **10 rattlers**.
- The persisted C23 `arm2a_n506_s1` certificate has **identical** `min_d2_int` and `max_d2_int` to my reproduction. Coordinates differ by at most 1 Q-unit, from renormalisation rounding.
- Arm 2A then made **0 accepted** SLTP steps (30 rejections) on this point.

## 3. Exact integer Stage-1 peeling (B-P2, R3): independent re-implementation

`stage1_indep.py` is written differently from the script:
- active sets come from exact integer thresholds;
- the closed-half-plane test uses an exact **candidate-normal** check (∃ w ∈ {±b⊥, b} with ⟨w, b⟩ ≥ 0 ∀ b), not the sorted comparator;
- dedup and the float near-π window match the spec;
- it runs the synchronous closed cascade and a separate strict cascade.

**Result: 57/57 exact matches** (19 certificates × 3 tolerances) on `n_struts`, `n_cables`, `n_peeled`, `n_near_pi_ambig`, `n_rat_upper` and `n_rat_strict`. This includes the three Arm 2A certificates at all three tolerances:

| Run | n_peeled | near-π survivors | n_rat_upper | n_rat_strict |
|---|---|---|---|---|
| 506 c22win | 21 | 1 (vertex 254) | 22 | 21 |
| 506 s1 | 12 | 0 | 12 | 10 |
| 697 c22win | 16 | 1 (vertex 583) | 17 | 13 |

### Why 22 of 39 runs report `n_rat_upper == n`

Only 5 of 39 runs also have `n_rat_strict == n`: the 4 de-jammed clamp outputs (217 c0, 697 c2, 217 and 697 fresh-winner clamps) and the 1261 unconstrained winner. Across all 39 runs the minimum `n_rat_strict_1e7` is 6, so no run is zero-rattler even under the strict lower count.

I traced the cascades (`cascade_diag.py`, `tol_scan.py`, `stress_probe.py`).

**(a) Closed-half-plane near-π cascade.** This is the dominant cause.
- In `arm2b_n506_fresh_winner` (= `arm2b_n506_s2_radial_bow`), round 1 peels 13 strict rattlers plus **one exactly antipodal chain vertex** (exact `det2 = 0`).
  - Its removal unravels the whole stress network over 24 rounds: 88 near-π peels and 360 large-gap peels.
  - The strict cascade stops at **13**.
- The same mechanism appears in the 1395 winner (strict 28), the 1483 D₆ winner (strict 78) and the 1483 unconstrained winner (strict 27).
- The pattern is **tolerance-independent**. At tol = 1e-7, 1e-6, 3e-6, 1e-5, 3e-5 and 1e-4, the closed core is 0 for every one of these, while the strict core is stable (493 / 1367 / 1405 / 1456).
- It is therefore **not post-L-BFGS-B gap opening**. The minimum inactive strut gaps are 1.1e-6 (506), 5.4e-7 (1395) and 2.3e-7 (1483 D₆), and widening the tolerance changes nothing.

**(b) `2C-B1-uncon_n1261_winner`: even the strict cascade unravels (`n_rat_strict = 1261`).**
- Yet the trust-region LP's dual (`stress_probe.py`) gives a **KKT stress** on 2027 struts and 70 cables over **1172 vertices**:
  - all support contacts have gaps ≤ 1.7e-12 and are present in the 1e-7 active sets;
  - the equilibrium residual is ≤ 1.6e-7 relative.
- **The trigger is vertex 810**, peeled strictly in round 4:
  - it is a stressed straight-chain vertex (multiplier 0.0433 on each of 2 struts);
  - its two struts are at 58.9950° and −121.0037°, a deviation of **2.3e-5 rad** from antipodal;
  - that is just outside the 1e-6 near-π window;
  - its tiny third contact (multiplier 1e-6) had already been peeled.
- Once 810 is removed, the stressed network unravels.
- **Conclusion:** exact single-vertex peeling is **hypersensitive to nearly straight stressed chains** in near-crystalline configurations. For these runs, `n_rat_upper` (and at 1261 even `n_rat_strict`) are not reliable rattler measures. `zero_rattler_robust = False` is uninformative there. The gate outcome is unaffected (§5).

## 4. `rho_indiv` and the Stage-2 diagnostics

### 4.1 Exact `Fraction` re-verification of the pocket certificates

`rho_verify.py` checks the top-5 rattlers of each Arm 2A run against **all n − 1 points** over the **entire** segment `t ∈ [0, T_cert]` (with `T_cert = T_cert_num/T_cert_den` and the recorded integer `W`):
- cables: both endpoints are within `max_d2`, which suffices by convexity;
- struts: the value at the exact `t* = clamp(−B/A, 0, T)` is at least `min_d2`.

**15/15 are certified.** Further checks:
- Each recorded `rho_indiv` matches to 9 digits.
- Each W satisfies `⟨W, b⟩ ≥ 0` for all of the rattler's 1e-7 blocking rays (R1).
- My independently recomputed T_raw gives `T_cert/T_raw = 0.9999990`, so the certificates are maximal, as specified. Binding: strut for 14, cable for 1.

| Run | Top vertex | rho_indiv | W |
|---|---|---|---|
| 506 c22win | 314 | **0.228454921** | (509686, 860361) |
| 506 s1 | 388 | **0.265220347** | (−19332, 999813) |
| 697 c22win | 578 | **0.053183015** | (967166, −254147) |

### 4.2 Stage-2: `svd_full_rank` with a gap > 3e12, yet E+ ≠ ∅

I rebuilt the core rigidity matrix from the exact coordinates (`eplus_probe.py`).
- **Bilateral rank** is full at 2k − 3 for all three runs: σ₂ₖ₋₃ = 7.0e-3, 1.16e-2, 1.40e-2 and σ₂ₖ₋₂ ≈ 2e-15. So bilateral rigidity and E+ are not in conflict.
- **What E+ ≠ ∅ means:** some active contacts carry **zero stress in every self-stress**, and can be opened at first order by a collective unilateral motion.
- **506 c22win:** E+ = {(200,254), (223,254)}, ds = ipm = 2, matching the record.
- **697 c22win:** E+ = {(485,583), (529,583)}.
  - My LP finds a third edge (505,587) with s ≈ 4.0e-8 (int directions) or 4.6e-8 (float directions). That is just below the 1e-7 threshold; the record counts it (3). It is a **threshold-borderline degenerate edge**.
- **506 s1:** 17 E+ edges, matching the record. This is a more degenerate core with many degree-3 chain vertices.
- **Mechanism:**
  - Every robust E+ edge at 506 and 697 is incident to the **single near-π survivor** (254 or 583), with gap − π = −1.24e-12 or −7.95e-13. That is an exact-π straight-chain vertex whose antipodal struts are unstressed.
  - It is not a simple defect. Removing the vertex makes the closed cascade collapse the 506 core (485 → 0). The strict core (479 at 506, 683 at 697) has **60** and **7** E+ edges respectively.
  - The C22 calibration cores are degenerate: near-π chain vertices with zero-stress contacts, **not** first-order-rigid prestressed tensegrities.

### 4.3 `hp_stage2`: `n_inact_viol` = 7 / 3 / 7 despite `max_act_res ≈ 1e-70`

- The core GN on `(P_core, D)` converged to `max_act_res` of 2.7e-70, 1.4e-70 and 4.2e-70.
- The violations come from **rattlers**:
  - 19, 11 and 16 rattlers sit *in contact* with their cages: 46, 26 and 39 rattler-incident contacts with gap < 1e-9, all included as cables or struts at 1e-7;
  - their certified pockets can be as small as `rho_min` = 4.5e-13, 9.3e-13 and 5.7e-13.
- After the GN shift of the core and D, the spec's nudge `min(1e-6, ½·rho)` is too small for these wedged rattlers (18, 11 and 16 were nudged). The leftover 7, 3 and 7 pairs fail the `±1e-45` check.
- So `hp_converged = False` is a **rattler-placement artifact**, not a core-polish failure. No Q = 10^85 certificate or Weyl/Farkas step ran. The gate correctly fell back to float Stage-2, which reports E+ ≠ ∅ independently.

## 5. Independent re-evaluation of the 4 gates (Spec v2 §4)

`gates_recompute.py` reads the 39 run records plus the verified baselines and certificates. **All four verdicts match:**

**Gate 2A — `INCONCLUSIVE_Arm2A_MixedOrFlex [E]`** ✓
- (1) fails: no Arm 2A run is zero-rattler-robust.
- (2) fails only on the rigid-core conjunct, at both 506 (best run `c22win`) and 697. The other conjuncts pass:
  - `r_conv_tol` with no regression (697 is −1.8e-12, within the −1e-9 slack);
  - `n_rat_strict` = 21 / 13;
  - `max_rho` = 0.228 / 0.053;
  - `c_bare_core` = −0.178 / −0.017.

**Gate 2B — `INCONCLUSIVE_Arm2B_ClampIneffective [E]`** ✓
- `c_best_all`:
  - 217 = 0.36919551 (archived c0, not beaten);
  - 506 = 0.31913799 (C23 fresh);
  - 697 = 0.30287145 (C22 winner).
- No Arm 2B run is zero-rattler-robust. Even the strict lower count is ≥ 6, 10 and 15 per target, so the verdict is **robust** to the §3 artifacts.

**Gate 2C-B1 — `FALSIFY_D6_Advantage_SeedArtifact [E]`** ✓
- 1261: unconstrained 0.281193 vs D₆ 0.267614.
- 1483: unconstrained 0.304967 vs D₆ 0.297308.
- 1165 (descriptive): unconstrained 0.256203 vs D₆ −0.158734, against the C22 control 0.262340.

**Gate 2C-B2 — `PERSISTENT_DEEP_CLIFF_BELOW_023 [E]`** ✓
- 1395: 0.255109 (`r_conv_tol`, 81 cables).
- 1573: 0.187478 (`r_conv_tol`, 84 cables).
- The minimum is below 0.23.

## 6. Caveats, as verified raw facts for Cycle 24 Stage 1

1. **The SLTP stops are LP-level stationary, not premature.**
   - All SLTP-based runs end after about 30 consecutive rejections (radius 0.06 → < 1e-10). Iterations run were 25–72, against budgets of 120, 250 and 350. Total wall time was 200.6 s, against the non-binding estimate of 12–20 min.
   - My independent trust-region LP probe (`kkt_probe.py`, r = 1e-2…1e-5) covered 8 persisted winners: 506 ×2, 697 fresh, 1261, 1395, 1483 unconstrained, 1483 D₆ and 1573.
   - In every case, the best LP decrease in D² is a **constant 1–4e-9, independent of r**. That is micro-slack, not first-order descent. Exact re-certification of the stepped configurations moves c by at most 7e-12.
   - So these runs are approximate KKT points.
   - **Consequence:** the shortfalls against C22 are **different, worse local optima**, not unconverged stops. These are 1483 D₆ (0.297308 vs C22 D₆ 0.315810, from the same verbatim seed family; C22 used r0 = 0.08 and stopped at 35 iterations by `max_iter`) and 1573 (0.187478 vs C22 armchair 0.202144). Possible causes are path dependence on r0 = 0.06, the cKDTree/LP trajectory, and RNG seeds.
   - The `arm2b_clamp_n697_freshwin` Phase-2 rise from 0.2639 to 0.2738 likewise reflects basin-hopping after the Phase-1 deformation.
2. **`n_rat_upper == n` (22/39 runs; `n_rat_strict == n` in only 5) is a closed-half-plane near-π cascade artifact** (§3a). A single exact-antipodal chain vertex can unravel the whole stressed network, independently of tolerance.
   - **At 1261 the strict cascade also unravels** (§3b). The trigger is a stressed chain vertex 2.3e-5 rad from antipodal, despite an LP KKT stress on 1172 vertices.
   - Single-vertex exact peeling is therefore hypersensitive in near-crystalline configurations.
   - Recommendation for Cycle 24: a stress-based rattler definition (complement of the maximal LP/Stiemke stress support), or a near-π window of about 1e-4 rad with cascading only through first-order-free vertices.
3. **`cage_collapse_clamp` was ineffective in 5/5 runs.**
   - Phase 1 **de-jammed** every input: `phase1_n_rat_upper = n`, and strict = n for the 217 and 697 clamps. It also lowered c: 217 c0 went from 0.369196 to 0.367298, and 697 c2 from 0.289675 to 0.288651.
   - At 506, caveat 2 made `R0` = all 506 vertices. Phase 1 accepted 0 steps, and Phase 2 hit `lp_fail_collapse` with 1143 locked struts, so the output equals the input (a no-op).
   - `clamp_effective = False` throughout. The `ClampIneffective` label correctly reflects this.
4. **The Arm 2A rigid-core conjunct fails only through degenerate exact-π chain vertices** (§4.2).
   - E+ = 2 struts, both incident to vertex 254 (506) or 583 (697). The record's third E+ edge at 697 is threshold-borderline (s ≈ 4e-8 vs τ = 1e-7).
   - Every other H1 conjunct passes. The cores are bilaterally rigid with full rank, but they carry zero-stress contacts.
5. **`hp_converged = False` is a rattler-placement artifact** (§4.3). Wedged rattlers with pockets of about 1e-13, and the insufficient `min(1e-6, ½ρ)` nudge, mean no Q = 10^85 certificates were produced.
6. **2C-B1 at 1483:** FALSIFY holds within C23's matched runs. However, C22's D₆ record (0.315810) is **still the best known at 1483**: C23's best unconstrained run is 0.304967. The "seed artifact" reading is robust **only at 1261**, where C23's unconstrained 0.281193 beats C22's D₆ 0.280861.
7. **2C-B2 at 1573:** C23's best (0.187478) is below C22's (0.202144). Both are below 0.23, so PERSISTENT is robust against best-known values. 1395 sets a new record (0.255109).
8. **Seal timeline:** the script was modified after `d06f333` and before execution (`2424ba5`, 2 lines, key names only). This is disclosed above, and the run order shows no exposure.

## 7. Summary of counts

| Check | Result |
|---|---|
| Certificates re-verified | **19/19** (exact min/max d²; D and c to < 5e-29) |
| New [V] records | **3** (506, 1261, 1395) |
| Seed-1 reproduction | Exact, via the C22 code: c to 30 digits, 10 rattlers, identical min/max d² |
| Stage-1 multi-tolerance matches | **57/57** |
| `rho_indiv` segment certificates | **15/15** exact over the full interval |
| Stage-2 | E+ matches the record at 506 c22win (2) and 506 s1 (17). At 697 I get 2 robust edges vs the record's 3, the third being threshold-borderline. |
| Gate verdicts | **4/4** identical |

**Final verdict: PASS WITH CAVEATS.**
