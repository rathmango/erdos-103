# Cycle 17 — Phase 2 Part B Independent Audit (H4a v3.1 Census + Part A Doc Fixes) — Opus

- **Role:** Independent Verifier (assay I2). Read-only on tracked files; `git status` was clean before and after.
- **Target:** `research/cycle17` @ `05cb087`, sealed at `26ed972`.
- **as_of:** 2026-12-02 (UTC)
- **Independence:** L3 per brief. I am the same verifier as in Phase 1, the v2 re-audit and Part A.
- **My independent pipeline:** `<local-audit-dir>/c17_phase2_partB/indep_h4a.py`, plus probes `probe_unknowns.py`, `eq_diag.py`, `cert_robust*.py`, `second_order_arc*.py`, `ladders_tierb.py`.
  - Written from the v3.1 spec only; it imports nothing from `audit_c17_multibody_jamming.py`. I read that script only afterwards, to diagnose discrepancies.
  - Runtime: `/usr/bin/python3` 3.9.6, numpy 1.26.4, scipy 1.13.1, `OPENBLAS_NUM_THREADS=1` (the same interpreter the census used).
  - Exact checks are **full brute-force all-pairs integer arithmetic**, not float-banded.

## Verdict summary

| # | Item | Verdict |
|---|---|---|
| 1 | Sealing integrity and Part A remediation | **PASS WITH NOTES** |
| 2 | Independent exact re-verification of `[V]` witnesses and the strict-decrease anomaly | **PASS WITH NOTES** |
| 3 | Summary accounting and `n_unknown` decomposition | **PASS WITH NOTES** — two counting artifacts and one spec deviation **must be corrected or disclosed** |
| 4 | Stage-3 spot-check, N6.1/N6.2, sensitivity ladders | **PASS WITH NOTES** |
| 5 | Tier B and epistemic integrity | **PASS** |

---

## 1. Sealing integrity and Part A remediation — PASS WITH NOTES [V]

- **Seal diff.** `git diff --name-status 26ed972..05cb087` shows exactly `A experiments/results/cycle17_h4a_jamming_census.json`.
- **Hashes.** `meta.spec_sha256`, `meta.script_sha256` and all 7 `meta.input_sha256` entries match the files on disk **and** the files at `26ed972`, bit for bit.
- **Build.** `lake build Erdos103 Solution` succeeded (7331 jobs; no warnings replayed). Fresh `lake env lean` runs on `SecondOrderBounds.lean` and `Tensegrity2.lean` both exit 0 with **zero output**.
- **Part A notes, all resolved (`git diff cf11a38..26ed972`):**
  - N4.1: "packing inequality … together with the isodiametric and Barbier inequalities yields `limsup ≤ √3/2`".
  - N4.2: "period-4 (mod-4 doubling)".
  - N4.3: BHS 2014 is now cited in §5 and in the theorem docstring.
  - N5.1: "a v-dependent analogue of Connelly & Whiteley (1996, *Second-order rigidity and prestress stability for tensegrity frameworks*, SIAM J. Discrete Math. 9)".
  - S6.2: the addendum is relabelled "Lead Researcher Summary" with an authorship note; my v2 re-audit and Part A reports are archived verbatim as separate files.
- **v3.1 re-seal.** It is disclosed in spec §5 (Stage-3 tolerance/formulation fix, admissibility split, N6.2 note, parallelism) as made after an aborted run that produced no JSON. The script diff touches only Stage 3, the ladder refactor and `main()`; the Stage-1 and Stage-2 logic is unchanged. Acceptable under I4.b with that disclosure.
- **Note 1.1.** Part A **S6.1** is still open. `docs/RESEARCH_PROTOCOL.md` still carries dispatch and terminal IDs (one more was added in `26ed972`), plus the earlier local path, arXiv endorsement code and third-party email. Redact before any public push.

## 2. Independent exact re-verification — PASS WITH NOTES [V]

**Stage-1/2 and witness results versus the census** (all at tol 1e-9; ladder booleans compared for k = 2..8):

| Run | Rattlers | \|E⁺\| / \|V(E⁺)\| | Anchor | M_canon | Exact cert (my brute force) | Census | Robust? |
|---|---|---|---|---|---|---|---|
| C15 331 `a2_disk_1` (W) | 10 | 2/3 | (285,308) | [189] | ✓ ε = 1/10² | same | ✓ contacts open by **+ε²** |
| C16 697 `a2_disk_02` (W) | 13 | 3/4 | (627,693) | [390,465] | ✓ 1/10⁴ | same | ✓ min contact change +2.6e-9 |
| C16 902 `a2_disk_06` (W) | 21 | 4/6 | (836,848) | [483,539] | ✓ 1/10³ | same | ✓ +ε² |
| C16 902 `a2_reul3_07` | 19 | 10/15 | **(840,893)** vs census (885,893) | [18,567,601,679,703] | ✓ 1/10³, strict | same | ✓ +ε² |
| C15 129 `r3_ctrl_1` | 9 | 2/3 | (115,125) | [31] | ✓ 1/10² | same | ✓ +ε² |
| C16 506 `a2_disk_02` | 16 | 3/5 | (445,491) | [139,372] | ✓ 1/10⁸ | same | **✗ float-gap-dependent** |
| C15 127 / 217 / 331 `curved_hex_0` | 0 | 0 | — | — | jammed, nullity 0 | same | — |
| C15 217 `a2_reul3_1` (W) | 9 | 4/6 | (182,183) | [104,130] | ✗ none | same | blocked by rattler 92 |
| C16 506 `a2_disk_06` (W) | 15 | 19/25 | (459,469) | 10 vertices | ✗ | same | blocked by rattler 374 |
| C16 1057 `a2_disk_04` (W) | 22 | 18/25 | (1003,1020) | 15 vertices | ✗ | same | blocked by rattler 914 |

Additional robustness checks on certified runs with ε = 10⁻⁵ or 10⁻⁶ (C15 331 `rand_relax_0`; C16 697 `a2_disk_08`, `a2_reul3_09`; C16 1057 `a2_reul3_05`): all contacts open by about ε², so they are **robust**.

**The strict-decrease "anomaly" at C16 902 `a2_reul3_07` is a float-tie artifact, not a KKT anomaly** [V].
- The base exact global minimum d² = 1 + 9.1e-16 is attained uniquely by the pair (586, 679), and vertex 679 ∈ M_canon.
- Moving it lifts the global minimum to the next float-level pair (402, 442): min_d2(1/10³) = 1 + 2.0e-15, which is ≥ 1.
- max_d2 is unchanged. Hence Δρ²/ρ² = **−1.01×10⁻¹⁵** at every ε ∈ [10⁻⁸, 10⁻³].
- This is 6 orders of magnitude below the KKT tolerance (stress residual about 1e-10), so it does **not** contradict the archived KKT certificate. Report it as `strict_decrease_float_tie`, not as an optimality anomaly.

**Finding 2.1: the C16 506 `a2_disk_02` certificate is exact-valid but not robust.**
- At ε = 10⁻⁸, the active contact (133, 139) **decreases** by 1.48e-15 in d². It is still certified only because its original d² (1 + 4.3e-14) sits 4.1e-14 above the exact global minimum (1 + 2.1e-16).
- So the move exploits float-level gaps between stored near-tied contacts; it is not a genuine free motion.
- Cause: E⁺ contains an edge carrying about 1.9e-7 of the KKT stress (see 3.4). The witness LP's "opening" relies on 1e-7-level feasibility violations.
- C16 1057 `a2_disk_08` (also ε = 10⁻⁸) is **unverified**: my Stage-2 LP returns `solver_unknown` on it.
- **Recommendation:** add a robustness flag, `min_contact_d2_change(ε_cert) ≥ 0`. Report the 22 `[V]` as "exact-valid", and robust ones separately. I confirmed 10 robust, 1 non-robust and 1 unverified; the remaining ε ≥ 10⁻³ ones were not checked.

**Anchor sensitivity (Finding 2.2).** At 902 `a2_reul3_07` the two longest tight cables differ by **1 ulp** in float distance. The exact d² ordering is the reverse of the float ordering: (840,893) is longer by 1.97e-13. The census picked (885,893). M_canon and the certificate are unaffected, but the spec should define "longest" exactly (e.g. exact `Fraction` d²).

**`exact_min_max_d2` (float-banded) versus brute force.**
- The census stores only ladder booleans, so I compared those. My full brute-force integer results reproduce **every** `ratio_non_increasing`, `strict_diameter_decrease`, `non_congruent_certified` and `certified_both` flag on all ladders compared: 6 certified runs from the table plus C15 127 `rand_relax_0` (7 × 7 ε values each).
- I also reproduced the three uncertified winners as uncertified.
- The banded routine is provably exact: it screens the *perturbed* float configuration with band 10⁻³ ≫ float error and asserts strict interiority. I found no counterexample.

## 3. Summary accounting and `n_unknown` — PASS WITH NOTES (mandatory corrections) [V]

- **3.1** `tier_a_summary`, `tier_a_per_file_winners_summary` and `tier_b_summary` recompute **exactly** from the per-run arrays under the script's own counting rules.
- **3.2 Counting artifact A (confirmed).** C16 1057 `a2_disk_00` and `a2_disk_12` have `stage1.status == "solver_unknown"` with `n_stage1_rattlers = 0`. `run_stage1` breaks out of the loop but still reports `n_S1 = len(active)`, and `summarize_rows` counts these runs in `n_stage1_zero_rattlers`.
  - The honest Tier-A value is **3** (the three `curved_hex_0` runs), not 5.
  - In my spec-conformant pipeline these runs have **25 and 31 rattlers**.
- **3.3 Counting artifact B.** `n_stage2_E_plus_positive = 41` includes 2 Stage-2 `solver_unknown` runs with partial E⁺: C16 697 `a2_disk_04` (E⁺ = 3, V(E⁺) = 0) and C16 1057 `a2_reul3_01` (E⁺ = 17, V(E⁺) = 0). The value V(E⁺) = 0 is internally inconsistent. The honest value is **39 of the runs with Stage 2 OK**.
- **3.4 `n_unknown = 29` decomposition.**

  | Source | Runs |
  |---|---|
  | Stage-1 unknown (C16 1057 `a2_disk_00`, `a2_disk_12`) | 2 |
  | Stage-2 unknown (506 `reul3_01`, 697 `disk_04`, 902 `reul3_01`, 1057 `reul3_01`, `reul3_07`, `reul3_09`) | 6 |
  | Witness LP unknown (697 `disk_00`; 902 `reul3_11`; 1057 `disk_06`) | 3 |
  | Stage-3 `audited_partial_unknown` (1–118 of about 1002 directions unsolved per run) | 18 |
  | **Total** | **29** |

  Recommend splitting "run-level unknown" (11) from "direction-level partial" (18) in the final report.
- **3.5 Stage-1 unknowns come from a spec deviation plus a HiGHS false-infeasible** [V].
  - In both runs, one vertex's trivially feasible 3-variable LP (v = 0, δ = 0 is feasible) is declared **"infeasible" (status 2)** by highs-ds and by highs-ipm: vertex 630 (4 struts) in `a2_disk_00`, vertex 320 (4 struts) in `a2_disk_12`.
  - `solve_lp_fallback` returns immediately on a first-attempt status 2/3 (`allow_status2_fallback=False` for Stages 1 and 2). It therefore never tries step 3 (presolve off), which solves it.
  - This deviates from the sealed spec §3.2: "If all three steps fail, record `solver_unknown`".
  - **Disclose it as a spec deviation in the final report.** Fixing it would require a new spec version (I4.b).
- **3.6 Stage-3 `eq_infeasible_gt_1e9`: 7 Tier-A runs, not summarised anywhere.** Four of them have `overall_solver_unknown = False`. These are an **E⁺-fragility diagnostic**:
  - The full active graph is in equilibrium to about 2e-13 in every run I checked, matching the archived KKT residuals.
  - **902 `a2_disk_10`:** the census E⁺ has 9 edges and is equilibrium-infeasible (residual 1.3e-4). My E⁺ has 8 edges and is feasible (2.1e-13). The census E⁺ evidently admitted a stressed edge.
  - **506 `a2_disk_02`:** both pipelines put an edge with about 1.9e-7 stress into E⁺, giving residual 9.3e-8 (matches the census).
  - In exact arithmetic, complementary slackness forbids stressed edges in E⁺. Their presence means τ_σ = 10⁻⁶ sits only 10× above the HiGHS feasibility tolerance (10⁻⁷).
  - Add `n_stage3_eq_infeasible` to the summary and footnote this mechanism.
- **3.7 Supplemental row.** C16 902 `a2_reul3_09` is **not** in `tier_a_runs` or in any Tier-A denominator ✓. Its Stage-2 `solver_unknown` reproduces independently: HiGHS status 4 (numerical difficulties) on all three methods, in both my redundant-row formulation and the census's compact formulation.
- **3.8 Implementation dependence of `n_unknown`.** My independent pipeline gets Stage-2 `solver_unknown` on C16 1057 `a2_disk_08`, which the census solved and certified at 1e-8. It also gets Stage-2 unknown on 1057 `a2_disk_00` and `a2_disk_12`, where the census failed at Stage 1. The unknown *set* therefore depends on LP row ordering and formulation. Report `n_unknown` as solver-path-dependent `[E]`.

## 4. Stage 3, N6.1/N6.2 and sensitivity ladders — PASS WITH NOTES [V]

**Stage-3 SVD and equilibrium (step i), compared with the census:**

| Run | m_tight / rank / nullity | eq_res_min (mine vs census) |
|---|---|---|
| C15 217 `a2_reul3_1` | 477 / 411 / 2 ✓ | 3.23e-14 vs 3.22e-14 |
| C16 506 `a2_disk_06` | 1198 / 970 / 9 ✓ | 4.755e-14 vs 4.756e-14 |
| C16 697 `a2_disk_02` | 1726 / 1363 / 2 ✓ | 7.2012e-11 vs 7.2013e-11 |
| C16 1057 `a2_disk_04` | 2693 / 2057 / 10 ✓ | 1.56197760e-7 (9-digit match; both `eq_infeasible`) |

- The C15 331, C15 129 and C16 902 Stage-3 values also match.
- **μ*(w):** sign patterns and admissibility splits are consistent (697: all negative; 506: almost all inadmissible; 902 `disk_06` and `reul3_07`: μ ≈ 0). Basis-level values are **not** bit-comparable for d ≥ 2: an orthonormal kernel basis is unique only up to rotation, and my edge ordering differs. For d = 1, μ matches at about 0 (C15 331, C15 129).
- **N6.2** is recorded in metadata ✓.

**Sensitivity ladders:**
- tol ladder (1e-11..1e-7): **exact match** on C15 331 `a2_disk_1`, C16 331 `a2_disk_04`, C16 697 `a2_disk_02` and C16 1057 `a2_disk_04` (struts, cables, rattlers, \|E⁺\|, \|V(E⁺)\|, nullity).
- (B, τ_σ) grid: exact on both 331 winners.
- 697: one cell differs. At (B = 10, τ = 1e-7), mine gives E⁺ = 4 versus 3 in the census; τ = 1e-7 equals the HiGHS feasibility tolerance.
- 1057: the **grid is solver-path-dependent**. The census has all B = 1 cells `solver_unknown`, where mine gives 18/18/17. At (10, 1e-7) the census gives 20 versus my 18. At (10, 1e-5), mine is unknown versus 18 in the census. The primary cell (10, 1e-6) matches (18/25).
- Report the grid as `[E]` fragile.

**N6.1: admissible directions with μ < 0 (C15 217 `a2_reul3_1`, C16 697 `a2_disk_02`).**
- Reproduced independently, so this is **not a Stage-3 coding bug**.
- At 697 the kernel consists of two single "slider" vertices (465 and 390, |w| ≈ 0.995 each). Each slides tangentially between tight contacts, and μ < 0 means those contacts carry stress.
- The LP dual holds: the primal second-order LP on the S₁ tight framework is feasible with κ ≈ 2.7e-3 (697) and 2.5e-3 (217) > 0. So *within the Stage-3 model* a second-order diameter-decreasing arc exists.
- My exact quadratic-arc tests on the full packing did **not** certify a strict decrease. At larger t they are blocked by **Stage-1 rattlers** (697: rattlers 381/680; 217: rattler 195), which the Stage-3 model omits. At t ≤ 10⁻⁶ the only "decreases" are again 1e-15 float ties.
- So "genuine SLTP second-order sub-optimality" remains **[U]**. A rattler-inclusive second-order LP plus an exact arc certificate would settle it (Cycle 18).
- My earlier arc scripts had two bugs of my own (a gauge-subtraction aliasing error and a non-LCM common denominator), found and fixed before these conclusions. The census code is not implicated.

## 5. Tier B and epistemic integrity — PASS [V]

- **Counts:** 56 = 12 + 14 + 8 + 12 + 10.
  - `cycle05`: 14 present; [24, 30, 31, 32, 37, 38] absent (`n_absent_c05 = 6`).
  - `cycle14`: all 10 have `slsqp_ok == False`, and `overlaps_tier_a_n` is True exactly for n = 127 and 129.
- **Labels and pooling:** all 56 are labelled `[E] exploratory_slsqp_tol`. None is in `tier_a_runs`; Tier-A n_total = 71.
- **Spot checks:** an exact match on active struts, cables, rattlers, rounds, E⁺ and nullity for all four.

  | Packing | Struts / cables | Rattlers | E⁺ | Nullity | Result |
  |---|---|---|---|---|---|
  | `cycle02` n = 9 | 11 / 5 | 0 | 0 | 0 | jammed |
  | `cycle05` n = 22 | 32 / 10 | 0 | 0 | 0 | jammed |
  | `cycle08` n = 61 | 120 / 12 | 0 | 0 | 0 | jammed |
  | `cycle14` n = 127 | 256 / 15 | 9 (rounds [9]) | 0 | 0 | not jammed |

## Required caveats for an honest final Cycle 17 report

1. Correct `n_stage1_zero_rattlers` from 5 to **3**, and `n_stage2_E_plus_positive` from 41 to **39** (status-OK runs only). Fix the partial-result `n_V_E_plus = 0` inconsistency.
2. Disclose the Stage-1/2 **early-return-on-status-2** deviation from the sealed 3-step fallback chain. It caused 2 Stage-1 unknowns that presolve-off solves.
3. Reframe 902 `a2_reul3_07` `strict_diameter_decrease` as a **1.0e-15 float-tie artifact**, not a KKT anomaly.
4. Flag the 506 `a2_disk_02` `[V]` certificate as **exact-valid but float-gap-dependent** (non-robust). Mark 1057 `a2_disk_08` (also ε = 10⁻⁸) as unverified-robustness. Add a contact-monotonicity robustness check for all 22 certificates.
5. Report the 7 `eq_infeasible` runs as an E⁺-fragility diagnostic. τ_σ = 10⁻⁶ is only 10× above the 10⁻⁷ solver tolerance; 902 `a2_disk_10`'s infeasibility does not reproduce with an 8-edge E⁺.
6. `n_unknown`, the (B, τ) grid at 1057, and the τ = 10⁻⁷ cells are **solver-path-dependent `[E]`**.
7. "Uncertified" ≠ "jammed": all three uncertified E⁺ > 0 winners are blocked only by **pinned Stage-1 rattlers**.
8. Stage-3 admissible μ < 0 is a model-level second-order descent (κ > 0 on S₁). Full-packing sub-optimality is **[U]**.
9. Define the anchor's "longest" exactly; float 1-ulp ties flipped it at 902 `a2_reul3_07`, though harmlessly here.
10. Part A S6.1: redact `RESEARCH_PROTOCOL.md` identifiers before any public push.
