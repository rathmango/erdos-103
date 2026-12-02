# Cycle 22 Phase 2B: Independent Track 2 Empirical and Certificate Audit (`cycle22-vacancy-d6-cliff-v2`)

- **Target:** branch `research/cycle22` at HEAD `1bd0590` (results), sealed at `e772ada`. The sealed spec is `docs/specs/cycle22_vacancy_d6_cliff_spec.md` (v2 + R1 + R-N1–R-N6).
- **Role:** independent, read-only verifier.
  - No repository file was modified; `git status --short` is empty.
  - `experiments/results/cycle19_witnesses_and_coords.json.gz` was not opened.
  - No optimization was run.
  - The audited script was **not imported**. Every check below uses my own code in `<local-audit-dir>/c22_phase2b_opus_scripts/`:

| Script | Purpose |
|---|---|
| `verify_certs.py` | exact Python-int all-pairs check of all 26 certificates, with `mpmath` at 60 digits |
| `verify_anatomy.py` | Stage-1 peeling via an angular-gap (Gordan) test instead of an LP, plus O(2) symmetry order |
| `probe_1429.py` | locates the one near-threshold peeling discrepancy |
| `verify_baselines_pool.py` | exact Q = 10⁸⁵ hull partitions and the D₆ pool / B1 selection |
| `verify_grid228.py` | exact grid228 keys, hulls and diameter-peel at 6 integers |
| `verify_gates.py` | all gate verdicts from the raw run arrays |

## Verdict: **PASS WITH CAVEATS**

**Everything the sealed pipeline reports checks out exactly:**
- the seal, provenance and holdout hygiene;
- all **26/26** certificates, re-checked over every one of the n(n−1)/2 pairs;
- the baseline regressions, the D₆ pool, B1/B2 target selection and the grid228 values;
- the rattler and symmetry anatomy, with one degenerate ±1 exception;
- **every pre-registered gate verdict**.

**The caveats are scientific and interpretive, not about integrity.** The three arms end in KILL (no improvement found) or INCONCLUSIVE, largely because a 35–60-iteration SLTP budget does not converge at n ≈ 700–1600:
- **C1:** Arm A at n = 697 is uninformative.
- **C2:** B1 is driven by asymmetric seed families.
- **C3:** B2 winners have not converged.

**Two notable new [V] by-products (C4):**
- certified finite witnesses give **c₅₀₆ ≥ 0.316918…** (previous archived best 0.248471) and **c₆₉₇ ≥ 0.302871…** (previous 0.289675);
- the second one shows that Cycle 20/21's `697 c2` (first-order rigid core, [E-hp]) is **not** globally optimal.

---

## 1. Seal, provenance and holdout hygiene ✅

**Commit and file integrity.**
- `git diff --name-status e772ada 1bd0590` adds only `experiments/results/cycle22_vacancy_d6_cliff.json` and `…_coords.json.gz`.
- The spec and script are byte-identical between `e772ada` and HEAD.
- `meta.git_head_sha` = `e772adae…` (the seal commit).
- `meta.spec_sha256` = `692d6ad6…`, matching the live spec.
- `meta.script_sha256` = `bb5cc266…`, matching the live script.

**Timing.**
- The seal commit is at `2026-12-02T20:09:22+09:00` (11:09:22Z).
- `meta.start_utc` = `11:09:34.45Z`, **12.5 s after the seal**.
- `end_utc` = `11:19:07.7Z` (elapsed 573 s on 8 workers), and the results commit is at 11:19:56Z.

**Inputs and holdout.**
- `meta.opened_inputs` lists exactly one file: `experiments/results/cycle20_u8_highprec_coords.json.gz` (sha `daceac01…`, which matches the live file), with `keys_accessed` = `[C15_n217_a2_reul3_1, C16_n697_a2_disk_02]`.
- `meta.confirm_peeks = 1`.
- `meta.calibration_constants` hard-codes c_ref(506) = 0.24847077629849 and c_ref(697) = 0.2896749534139193, as R1 required.
- Every integer in the results JSON is in {217, 506, 697, 1102, 1165, 1261, 1315, 1395, 1429, 1483, 1573}. **There is no N_confirm overlap**, and no coordinates key refers to any N_confirm integer.

**Script hygiene.**
- **Allowlist:** `open_tracked` enforces a basename allowlist (sealed mode: only the cycle20 archive; smoke mode: only the cycle15 pilot). It also asserts that "cycle19" is absent, restricts which C20 keys may be read, and checks every key for N_confirm.
- **Holdout guards:** `assert_not_n_confirm` is called at every entry point (baselines, Arm A, B1, B-unconstrained, the [1100, 1600] range, calibration).
- **Threads:** BLAS/OMP threads are pinned before numpy is imported, and HiGHS runs with `threads = 1`.
- **Iteration limits:** `simplex_iteration_limit = 50000` and `ipm_iteration_limit = 500`, both logged in `meta`, with no wall-clock truncation.
- **Exact oracle:** squared distances never use `int64`. The oracle uses a uint64 base-2²⁰ limb split from int64 coordinates bounded below 2⁵¹, with assertions.
- **Fraction cross-checks:** `frac_checks_passed = 200` on all **120/120** runs. Each of those pairs asserts exact `Fraction` equality and min ≤ d² ≤ max.

## 2. Exact re-verification of all 26 certificates ✅

- For every certificate (P_int, Q = 2⁴⁰, min_d2_int, max_d2_int), I recomputed the exact minimum and maximum squared distance over **all** n(n−1)/2 pairs with Python integers.
  - All points are distinct.
  - Both extremes were cross-checked with `Fraction` at the argmin and argmax pairs.
- I then evaluated D_ratio = √(max/min) and c = √((2√3/π)n) − D_ratio at 60 digits.
- **26/26 match.** Every stored min and max equals my all-pairs value, so no shorter strut or longer chord was missed. Every c agrees with the JSON `c_exact_str` to better than 10⁻²⁵ (30 significant digits), and D_ratio agrees where stored.

| Certificate | n | c_exact (independent) |
|---|---|---|
| armA_n217_surg_08 (Arm A best) | 217 | 0.369023306299640189481795043929 |
| armB1_n1483_d6_winner / unc_winner | 1483 | 0.315809934212012646296256070172 / 0.288399639936992125187068602441 |
| armB1_n1261_d6_winner / unc_winner | 1261 | 0.280860757377866299910938123608 / 0.248239659446927695726596219339 |
| armB1_n1165_d6_winner / unc_winner | 1165 | −0.158734309012314574744382373325 / 0.262340171790641862757217511237 |
| armB1_n1429_d6_winner / unc_winner | 1429 | 0.082243281776001548759793341301 / 0.231626012916533252868579428355 |
| armB2_cliff_n1573 / n1102 / n1315 / n1395 | — | 0.202144264866549366… / 0.246954044867009812… / 0.209885088445400146… / 0.253164952856682029… |
| **armB2_calib_n506_winner** | 506 | **0.316918432796628761690255748486** |
| **armB2_calib_n697_winner** | 697 | **0.302871454675194008632785093515** |

The remaining Arm A certificates (surg 01/05/12, ctrl 0/1 at 217; surg 03/06/08/14, ctrl 0/1 at 697) also match. That includes the diverged runs: surg_12 (c = −17.08) and n697 surg_14 (c = −445.6) are valid certificates of poor configurations.

## 3. Baselines, Stage-1, hull partitions and symmetry ✅

**Baseline partitions (exact Q = 10⁸⁵ integer hulls).**

| Baseline | Rattlers | Strict extreme | Frontier | Interior | Strict hull size |
|---|---|---|---|---|---|
| 217 c0 | {126, 130, 131, 186, 188, 190, 195, 196, 197} | {186, 188, 190, 195, 196, 197} | none | {126, 130, 131} | 37 |
| 697 c2 | 13 | {680} | none | the other 12 | 70 |

- Both rows match the JSON. Both baselines reproduce |S₁| = 208 and 684 and their c_exact strings.

**Stage-1 peeling (independent method).**
- My test peels a vertex exactly when its blocking normals fit in an open half-plane: angular gap > π. Struts use p − q, cables use q − p, and the active set is taken at d ≤ min + tol and d ≥ max − tol on P_int/√min_d2.
- It reproduces the claimed rattler counts at tol = 1e-8, 1e-7 and 1e-6 on 14 of 15 key winners:

| Winner | Rattlers (1e-8, 1e-7, 1e-6) |
|---|---|
| Arm A n217_surg_08 | 8 (at 1e-7) |
| B1 D₆, n = 1483 | 24 / 24 / 24 |
| B1 D₆, n = 1261 | 42 / 42 / 42 |
| B1 D₆, n = 1165 | 138 / 138 / 138 |
| B1 D₆, n = 1429 | 30 / 30 / 30 |
| B1 unconstrained, n = 1483 / 1261 / 1165 | 42, 24, 24 |
| B2, n = 1102 | 19 / 19 / 19 |
| B2, n = 1315 | 26 / 26 / 26 |
| B2, n = 1395 | 20 / 20 / 19 |
| B2, n = 1573 | 1573 / 1573 / 1573 |
| calibration n = 506 | 21 |
| calibration n = 697 | 13 |

- **Exception (C5):** the B1 1429 unconstrained winner gives 26 vs 25 claimed.
  - Vertex 1223 has an angular gap of π + 4.4·10⁻⁹. A strict escape exists mathematically, but its margin (~2·10⁻⁹) is below the HiGHS feasibility tolerance, so the LP returns δ\* = 0.
  - This is a degenerate near-threshold contact, and the [E] count carries ±1 there. No gate is affected.
- `zero_rattler_robust` is False for every audited winner, consistent with the counts.

**Approximate O(2) symmetry order** (my own centroid-shell candidate-map test with a k-d tree at 1e-5) reproduces every claim:
- |G| = 12 on all 4 B1 D₆ winners;
- |G| = 12 on the B1 *peak* unconstrained winners (1483, 1261), which are untouched lattice cuts (see C2);
- |G| = 1 on the B1 cliff unconstrained winners (1165, 1429), all 4 B2 cliff winners, and both calibration winners.

**697 calibration witness.** It is a genuine, exactly certified unit-separated 697-point set with D_ratio = 27.41990763…, below 697 c2's 27.43310413…. So c rises by **+0.013196501261274…** (0.302871454675… vs 0.289674953413…). It carries 13 rattlers at 1e-7 (12 at 1e-6).

## 4. B1 pool, B2 grid228 and gate re-derivation ✅

**D₆-reachable pool (exact).**
- I classified orbits independently using integer `rot60` and `refl` maps.
- **45** integers in [1100, 1600] are reachable (claimed 45).
- Greedy selection, peaks first then cliffs, with spacing ≥ 50 across all four:

| Role | n | c_d6_origin |
|---|---|---|
| peak | 1483 | 0.288400 |
| peak | 1261 | 0.248240 |
| cliff | 1165 | −0.158734 |
| cliff | 1429 | −0.154655 |

- The c_d6_origin values match exactly (maximum difference 0).

**grid228 spot-check (exact).** I recomputed keys K = (60a + 30b − 2U − V)² + 3(30b − V)², exact lattice-norm hull diameters, and the documented ≤ 10-step peel over all 228 centres:

| n | q_best | c_grid228 |
|---|---|---|
| 1573 | 1729 | 0.065851425143870 |
| 1102 | 1209 | 0.088021548495675 |
| 1315 | 1443 | 0.091959983413780 |
| 1395 | 1531 | 0.091994940459045 |
| 506 | 553 | 0.104904051936724 |
| 697 | 763 | 0.100324451535292 |

- All six match the claimed values to 15 digits.
- At 506 and 697 these equal the strongest archived Cycle 16 pure-A₂ baseline (disks, peel and Reuleaux cuts; `cycle16_a2_baselines.json`: q = 553 and 763). So the grid228 baseline is not weaker than the Cycle 16 method there.
- The peel never improved the best centre at these six integers.

**Gates** (re-derived by my own code from the raw arrays):

| Gate | Re-derived inputs | Verdict (claimed = mine) |
|---|---|---|
| Arm A pooled (headline; 32 surgical runs, 4 controls excluded) | 0 runs ≥ +1e-5; max Δc = −1.722·10⁻⁴ (n217_surg_08) | `KILL_H_C22_7_NoImprovementFound [E]` ✅ |
| Arm A per-target | 217: best Δc = −1.72·10⁻⁴; 697: best Δc = −0.1133 | both `KILL_H_C22_7_NoImprovementFound [E]` ✅ |
| Arm B1 | gaps −0.0274, −0.0326 (peaks), +0.4211, +0.1494 (cliffs); peak D₆ winners carry 24/42 rattlers, so zrr = False | `INCONCLUSIVE_D6_RattlerOrTie [E]` ✅ (FALSIFY fails at the peaks; SUPPORT fails on rattlers) |
| Arm B2 | c_best = 0.202144 / 0.246954 / 0.209885 / 0.253165; c̄ = 0.228037, c_min = 0.202144 | `INCONCLUSIVE_IntermediateBand [E]` ✅ |
| Calibration | shortfall −0.068448 (506) and −0.013197 (697) | as claimed ✅ |

## 5. Caveats (interpretive; carry into the Cycle 22 summary)

- **C1 — Arm A at n = 697 is budget-limited.**
  - All 16 surgical runs at 697 end far below baseline: the best Δc is −0.113, and some runs diverge (c down to −1178).
  - 40 SLTP iterations are not enough to re-converge after surgery, so "no improvement found" at 697 carries little information.
  - At 217 the best run (surg_08) comes within 1.7·10⁻⁴ of the baseline and keeps 8 rattlers.
  - The KILL verdict is correctly phrased as [E] "no improvement found".
- **C2 — B1 is driven by seed families and budget, not by D₆ physics.**
  - At both peaks, the best unconstrained run is the *untouched* grid228/origin lattice cut: 0 accepted SLTP steps, `r_below_r_min`. SLTP stalls on the exact lattice cut, while the σ = 0.02/0.05 symmetry-breaking kicks diverge within 35 iterations (c as low as −4.13).
  - The D₆ arm's winners at 1483, 1261 and 1429 come from the `radial_compress_0995` seed, which has no unconstrained counterpart. At the 1165 cliff, the D₆ winner is the unchanged origin shell (D_ratio = 36.0000000000112).
  - So the negative peak gaps do not show that D₆ is superior, and INCONCLUSIVE is the honest outcome.
- **C3 — B2 winners have not converged.**
  - Most winners stop at the 35-iteration cap.
  - The n = 1573 winner has only one active cable at 1e-7, and every vertex peels, so it is not a KKT point and its Stage-1 anatomy is meaningless.
  - The c_best values remain valid **[V] lower bounds** on c_n, but c_min = 0.2021 is budget-limited, and the band verdict says nothing about the true c_n.
- **C4 — The calibration "negative shortfall" means the references were weak.**
  - The 6-seed × 35-iteration budget beat both archived references. That shows the references were weak; it does not calibrate the budget against the true c_n.
  - Valuable by-product [V]: the exact witnesses certify **c₅₀₆ ≥ 0.316918432796628761…** (+0.068448 over the archived best) and **c₆₉₇ ≥ 0.302871454675194008…** (+0.013197).
  - The 697 result shows `697 c2` is not the global minimiser. Its Cycle 21 classification (first-order rigid core H3a, [E-hp]) remains a correct *local* statement, but downstream text must not imply c2 is optimal.
- **C5 — One degenerate contact in the Stage-1 counts.**
  - The [E] rattler counts depend on an LP tolerance at nearly degenerate contacts. At 1429 (unconstrained), vertex 1223 gives ±1.
  - Gates are unaffected, because every affected count is ≥ 1 either way.

## 6. Reproduction (read-only)

```
git diff --name-status e772ada 1bd0590 ; shasum -a 256 <spec> <script> <cycle20 coords>
python3 verify_certs.py <repo> certs_out.json        # 26/26 exact all-pairs certificates
python3 verify_anatomy.py <repo> anatomy_out.json    # Stage-1 (angular gap) at 1e-8/1e-7/1e-6 + O(2) order
python3 probe_1429.py <repo>                         # near-threshold vertex 1223 (gap - pi = 4.4e-9)
python3 verify_baselines_pool.py <repo>              # Q=10^85 hull partitions, D6 pool (45), B1 targets
python3 verify_grid228.py <repo>                     # grid228 exact q_best at 1573/1102/1315/1395/506/697
python3 verify_gates.py <repo>                       # Arm A / B1 / B2 / calibration verdicts from raw arrays
```
