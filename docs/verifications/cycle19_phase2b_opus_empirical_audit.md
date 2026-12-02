# Cycle 19 Phase 2B: Empirical Verification Audit (Track 2)

- **Target:** `research/cycle19` @ `99196a8c7af924888cc050969579fd4df6dfb3c6`, results of the spec `cycle19-peak-cliff-jamming-u8-v2.1`.
- **Role:** independent, read-only verifier.
  - No tracked repository file was modified. `git status` shows only the pre-existing untracked Phase 2A report.
  - All verification code is my own, in `<local-audit-dir>/c19_phase2b_opus_scripts/`.
  - Exact checks use my own dyadic-integer arithmetic (`float.as_integer_ratio`, common power-of-two denominator, Python big ints, full all-pairs brute force). They do **not** call the sealed script's oracle or certificate code.
  - The sealed script was imported in exactly two places:
    - the provenance check, which regenerates `pts_init` with the sealed `generate_seed`;
    - the B3 witness regeneration, which runs the sealed Stage-1/2 functions on exposed C16 coordinates.
- **Read-once rule:** I ran **no new optimisation** on any `N_confirm` integer. Regenerating seeds is a deterministic replication of inputs, with no selection effect.
- **Housekeeping:** importing the Cycle-16 baseline module refreshed one *git-ignored* bytecode file under `experiments/__pycache__/`. No tracked file was affected.

## Verdict: **PASS WITH CAVEATS**

**What reproduces exactly:**
- Every number that feeds a pre-registered gate, using my own code:
  - 168/168 exact oracles;
  - 271/271 Part A/C release certificates;
  - 125/125 B1 certificates;
  - both B2.1 ladders, with zero relative error;
  - both B3 collective certificates (regenerated; SHA-256 matches).
- Both verdicts follow the ordered spec rules: **Gate A-ShellPersist** and **Gate C-H4-Penalty**.
- The seal and provenance chain is intact.

**The caveats are about interpretation and disclosure, not arithmetic:**
- The A2 baseline behind the C1 sensitivity ratio does not match the spec's own §1 numbers. A stronger pure-A2 baseline makes the "cliffs" much shallower (K1).
- The T1 seed generator's tie-break is effectively inert, because it uses float keys (K2). Gate A sits only **0.0021** below the H2-CliffBreak threshold (K3).
- ShellPersist is carried entirely by lattice-seeded (T1) winners (K4).
- Gate C's penalty clause is satisfied vacuously (K5).
- B3 and B2.2 have reporting and tagging nits (K6, K7).

---

## 1. Seal and git provenance (assay I4.a) ✅

**Diff `08a5730..99196a8`.** Exactly two files are added and nothing else changes:

```
A experiments/results/cycle19_peak_cliff_jamming_u8.json
A experiments/results/cycle19_witnesses_and_coords.json.gz
```

- The spec and the script have zero edits after the seal. Their blobs at `08a5730` and `99196a8` are byte-identical.
- `git log --all -- 'experiments/results/cycle19_*'` lists only `99196a8`, so no earlier result file exists on any branch.

**Hashes.** Each metadata hash equals the SHA-256 of the committed blob, bit for bit:

| Field | Value |
|---|---|
| `spec_sha256` | `2ec9c9ec…4717982b` |
| `script_sha256` | `74e24ce0…bdf4b48f6` |
| `archive_sha256` | `35735b16…4bd3ac20e9` (working tree and `git show 99196a8:` agree) |
| `spec_id` | `cycle19-peak-cliff-jamming-u8-v2.1` |

**`confirm_peeks == 1`** ✅, with one nuance (see K8): it is a **hard-coded constant** in the script (`"confirm_peeks": 1`), not a measured counter. The timing evidence is consistent with exactly one run after the seal:

| Event | Time (UTC) |
|---|---|
| Seal commit | 02:38:42 |
| Run start (= end − 350 s elapsed) | ≈ 02:39:01 |
| `timestamp_utc` (run end) | 02:44:51 |
| Results commit | 02:46:32 |

- The smoke test touches only toy n = 19.
- A pilot run before the seal cannot be ruled out from git alone.

**Seed provenance:**
- I regenerated **all 168 `pts_init`** (160 `N_confirm` + 8 exposed) with the sealed `generate_seed`. All 168 are **bitwise identical** to the archive.
- My exact oracles on the archived `pts_final` reproduce every JSON `exact_oracle` field bit for bit. That ties the archive to the JSON.

## 2. Part A and Gate A ✅ (caveats K1–K4)

**Exact oracle (all 160 runs, full all-pairs brute force, including the 90 non-winners at n > 400 that the script screened):**

- `min_d2_exact_float`, `max_d2_exact_float`, `strictly_unit_separated_exact` and `D_ratio_exact_str` (18 digits) match on 160/160.
- `c_n_ratio_exact` matches to ≤ 1e-12 on 160/160.
- All 10 winners re-verify (the script had also brute-forced them, `brute_force_verified = True`).
- All 10 no-T1 winners and all 10 seed-0 A2 baselines re-verify (oracle on `pts_init`).

**Independent KKT check (my own stress and Motzkin LPs, active tolerance 1e-9):**
- My results agree with the JSON `kkt_certified` flag on **167/168** runs, and the active strut/cable counts are identical on every run.
- The one disagreement is n = 384 `t1_a2_edge_mid`: the script's `highs-ds` gives 1.24e-10 (fail), my IPM gives 2.7e-14 (pass). c = 0.3066 is below the 384 winner, so there is no gate impact.

**Gate A, recomputed from my exact c values:**

| Statistic | My value | JSON |
|---|---|---|
| `c_bar_cliff_hi` | 0.277906 | 0.2779059 |
| `c_bar_hi` | 0.300608 | 0.3006076 |
| `delta_c_pair` | +0.067315 | +0.0673152 |
| `delta_c_pair_no_T1` | +0.025619 | +0.0256191 |

- Ordered §3.2 rules: 0.2779 < 0.28 (not H2), then 0.0673 ≥ 0.06 → **Gate A-ShellPersist** ✅.
- The verdict is unchanged with the JSON KKT flags, with my KKT flags, and with **all** runs regardless of KKT status. The winners are identical in every case, and no non-KKT run beats its n's winner.
- **Margins:** 0.0021 below the H2 threshold (C̄_cliff,hi); 0.0073 above the ShellPersist threshold (Δ̄_pair).

**Winners per n:**

| n | Winner (c) |
|---|---|
| 247 | t1_a2_origin 0.409749 |
| 264 | t2_belt_hole_h52 0.342269 |
| 384 | t1_a2_deep_hole 0.392937 |
| 364 | t1_a2_reul3_origin 0.353934 |
| 499 | t1_a2_origin 0.391777 |
| 517 | t1_a2_edge_mid 0.303322 |
| 690 | t1_a2_deep_hole 0.375547 |
| 704 | t1_a2_deep_hole 0.266820 |
| 913 | t1_a2_origin 0.296487 |
| 928 | t3_vac3_origin 0.263576 |

The C1 A2 sensitivity is treated in K1.

## 3. Part C and Gate C ✅ (caveat K5)

**Release certificates (my exact all-pairs + O(n) sqSum checker):**
- I checked **every** archived witness payload: 100 collective + 159 Round-0 for `N_confirm`, plus 12 for the exposed runs, **271/271** in total. Each was checked at its claimed ε = 10⁻ᵏ: ratio not increased, non-congruent, `min_e > 0`.
- The SHA-256 of `v_norm` matches the payload and the JSON in every case.
- Every collective anchor is pinned at zero.
- Payload presence matches the JSON `certified_*` flags on 168/168.

**Winner accounting:**
- 10/10 winners have `certified_any_full_n_release`.
- 7 winners are collective-certified (247, 264, 384, 499, 517, 704, 913).
- 9 winners are Round-0-certified (all except 499).

**Stage accounting:**

| Item | Value |
|---|---|
| Stage 1 ok | **160/160** |
| `n_stage1_rattlers ≥ 1` | **159/160** |
| Runs with Stage-2 or robust status ≠ ok | **21** (19 = `solver_unknown`/`not_run`; 2 = `ok`/`solver_unknown`) |

- All 21 problem runs have ≥ 15 rattlers and ≥ 14 Round-0 rattlers, and each has an exactly verified Round-0 single-vertex release.
- The only zero-rattler run is **n = 499 `t1_a2_origin`**:
  - Stage-2 status ok, robust status ok, |E⁺_raw| = |E⁺_robust| = 144, nullity 72;
  - collective release exactly verified at ε = 10⁻².
- So **0/160 jammed**, raw and robust, is backed by exact certificates on **all 160** runs. It does not depend on any Stage-2 `solver_unknown`.
- Recomputing `jammed_raw` and `jammed_robust` from the stage fields gives 0 and 0.

**Gate C:**
- 0 H1 alerts, 10/10 winners certified, and the 0.08 clause holds vacuously → **Gate C-H4-Penalty** ✅.

**Exposed descriptive stratum (8 runs, not pooled):**
- All 8 oracles and all 12 certificates verify.
- **n = 103 `t1_a2_reul3_origin`** (c = 0.294313 exact) is **genuinely KKT-certified and unilaterally jammed**. My independent check found:
  - Stress residual 6.0e-14; Motzkin δ = 0.
  - A clean active set: 205 struts and 18 cables with gaps < 1e-12; the next gap is > 1e-3.
  - Minimum degree 3, so no rattlers.
  - Rigidity rank 203 = 2n − 3, with smallest non-trivial singular value 0.022, so nullity 0.
  - A **strictly positive** self-stress on all 223 edges (min 7.3e-4), so E⁺ = ∅.
  - Cone-LP maximum first-order slack 1.4e-10, i.e. numerically zero.
  - JSON `jammed_robust = jammed_raw = True` is confirmed.
- It trails the archived best at n = 103 (C18 Part-3B `a2_reul3_wyckoff`, c = 0.434084) by **0.140**. That is descriptively consistent with H4, and the run is exposed.

## 4. Part B ✅ (caveats K6, K7)

**B1 (pre-documented replication).**
- My own selection from the committed archives reproduces exactly the 90 keys:
  - 71 Tier-A (c15 + c16 with `kkt_certified ∧ strictly_unit_separated`);
  - the 9 winners per (source, n);
  - the 506 `kick_2` polished run;
  - the 18 Part-3B winners.
- All 90 exact oracles match, and 125/125 certificates verify.

| Group | Result |
|---|---|
| Tier-A | **68/71** certified |
| Tier-A winners | **9/9** |
| 506 `kick_2` | **1/1** (collective + Round-0) |
| Part-3B, non-91 | **17/17** |
| Part-3B, n = 91 | only one jammed |

- The 3 uncertified Tier-A runs are the `curved_hex_0` constructions at n = 127, 217 and 331 (c = 0.360, 0.179, −0.003).
- For those three and for n = 91 (c = 0.4503), I independently confirmed jamming:
  - full rank 2n − 3;
  - strictly positive self-stress (min 0.067 / 0.056 / 0.042 / 0.033);
  - minimum degree 4.

**B2.1 (pre-documented replication).**
- `v_lift` and `a_lift` SHA-256 values match.
- My exact brute-force ladders for x(t) = x + t·v + (t²/2)·a, t = 10⁻², …, 10⁻⁷, match the JSON with **zero relative error**, including contact monotonicity: 0 strut and 0 cable violations.

| Case | Behaviour along the arc | Curvature q vs. LP prediction q_exp = κ*(1 + 1/D²) |
|---|---|---|
| **217** | Strict ρ² decrease from t = 10⁻³ (Δρ²/ρ² = −2.5337e-9); increase at 10⁻² | q = 0.0025337 → 0.0025345, against q_exp = 0.0025344 |
| **697** | Increase (collision) for t ≥ 10⁻⁵; strict decrease at 10⁻⁶ and 10⁻⁷ | q = 0.00150953, equal to q_exp |

- No pair qualifies under §4.3.3, solely because |Δρ²/ρ²| < 1e-8. This matches spec §0.1.

**B2.2 (unobserved).**
- My recomputed gap counts and my own stress LPs, under both HiGHS methods, agree with the JSON.

| Case | Attempt | Stress residual (ds / IPM) | Gaps in (1e-10, 1e-6) | Reason it fails |
|---|---|---|---|---|
| 217 | t = 1e-3 | 4.9e-13 / 4.4e-13 | 0 | stress |
| 217 | t = 2e-3 | 4.3e-13 / 3.7e-13 | 0 | stress |
| 217 | t = 5e-3 | 1.1e-14 / 2.2e-14 | **3** (6.3e-7, 6.9e-7, 9.99e-7) | gaps |
| 697 | t = 0 | 2.2e-13 / 3.5e-13 | 4 (the 4.44e-8 struts, not closed: SLTP `ratio_init == ratio_final`) | stress + gaps |
| 697 | t = 1e-5 | 3.9e-12 | 8 | stress + gaps |

- Both cases → `polish_failed_target`. This is correct under the ordered rules, and robust to the solver used.
- **217 t = 0.005 diagnostic, confirmed independently:**
  - A maximum-support non-negative stress gives a core of 208 vertices, i.e. 9 rattlers.
  - No unstressed edge lies inside the core, so E⁺ = ∅.
  - Core rigidity rank 413 = 2·208 − 3, so nullity 0 (smallest non-trivial singular value 0.036), hence κ* = 0.
- The c drift from polishing:
  - 217: 0.36919540 → 0.36919551 (+1.1e-7);
  - 697: unchanged at t = 0; +7.4e-9 at t = 1e-5.

**B3 (unobserved).**
- The box = 1.0 collective witnesses are **not in the archive**. I regenerated them deterministically from the exposed C16 coordinates with the sealed Stage-1/2 and witness functions. The regenerated v_norm SHA-256 values **match the JSON** (`c2caf6be…` for `disk_06`, `6cc29f17…` for `reul3_15`).
- My exact certificates pass: ε = 10⁻⁵ (`disk_06`) and 10⁻² (`reul3_15`); the ratio does not increase and the result is non-congruent.
- Box 1.0 gives Stage-2 status ok and robust status ok for both runs (|E⁺_robust| = 4 and 2).
- In my rerun at box 10.0, the **robust** status is `solver_unknown` for both, matching the B1 rows. So **box = 1.0 does resolve both** (see K6).
- The Round-0 certificates are identical to the B1 ones (same SHA-256) and verified.

## 5. Caveats and findings

- **K1 — The A2 baseline for the C1 ratio does not match the spec (disclosure; no gate impact).**
  - The script computes Δ̄_A2 = **0.1803** (ratio 0.373) from **seed-0 `t1_a2_origin`**, origin-centred and with float keys.
  - The spec §1 prose values give Δ̄_A2 = **0.3233** (ratio **0.208**).
  - The §1 values are reproduced by "maximum over the three Wyckoff centres of T(n) − diam(smallest full-shell disk with ≥ n points)" for 9/10 integers. The exception is 247: spec 0.4097, which is the origin value with a partial shell; the full-disk value is 0.1325.
  - A **stronger, exact pure-A2 baseline** (the project's own sealed Cycle-16 method: 196 shifted disks + peel + Reuleaux) gives these cliff values, which I verified with my own exact subsets:

    | n | c_n(A2) | D² |
    |---|---|---|
    | 264 | 0.2391 | 283 |
    | 364 | 0.3364 | 388 |
    | 517 | 0.2330 | 559 |
    | 704 | 0.2392 | 763 |
    | 928 | 0.2395 | 1008 |

  - On that baseline Δ̄_A2 = **0.1052** and the ratio is **0.640**. Pair 2 (384/364, Δ = 0.017) and pair 5 (913/928, Δ = 0.057) are barely cliffs at all.
  - Gate A's rules do not use Δ_A2, so the verdict stands. But the report should list all three baselines and say that the "Loeschian cliff" premise depends on how the baseline is defined.
- **K2 — The T1 tie-break is inert (spec-fidelity note).**
  - `generate_seed` sorts by `(float r², atan2, x, y)`. Points on the same exact shell get float keys that differ at about 1e-14, so the atan2 tie-break almost never fires. Partial-shell subsets are therefore chosen by rounding noise.
  - Example, n = 364 origin: the script picks {−120°, −60°, +60°}, which contains an antipodal pair, so D = 20 and c = 0.034. The exact tie-break rule would pick {−120°, −60°, 0°}, giving c = 0.336.
  - Example, n = 928 origin: −0.011 versus 0.240.
  - The script is declared authoritative for seed details (spec line 5) and is bitwise reproducible, so the run is valid as pre-registered. The prose rule and the implementation still differ, and that should be disclosed.
- **K3 — Thin margin to H2-CliffBreak; untested sensitivity [U].**
  - C̄_cliff,hi = 0.277906 is **0.0021** below 0.28. A single cliff winner higher by +0.0063 would flip the outcome to Gate A-H2-CliffBreak.
  - The 928 winner (T3, 0.2636) sits only +0.024 above the *unoptimised* best-found A2 value (0.2395). The spec-faithful origin seed at 928 would *start* at 0.2395, against −0.011 for the script's seed.
  - Whether that would cross 0.2699 after SLTP is **unknown**. I deliberately did not test it, because doing so would be a second peek at `N_confirm` (I5.c). The write-up should state the margin and this open sensitivity.
- **K4 — ShellPersist is carried by T1 winners (interpretation).**
  - 8 of 10 winners are T1.
  - 3 peak winners (247, 499, 913) are the **unoptimised** A2 origin disks (0 accepted SLTP steps).
  - The no-T1 sensitivity is Δ̄ = +0.0256, with C̄_cliff,hi(no-T1) = 0.2599 and C̄_hi(no-T1) = 0.2516. These would satisfy the **H3** conditions under the same ordered rules (descriptive only).
  - The spec's ShellPersist wording ("without by itself proving non-T1 optimizer escape") anticipates this. The report should make it prominent.
- **K5 — The Gate C penalty clause is vacuous (interpretation).**
  - H4-Penalty holds because zero jammed runs exist, so the ≥ 0.08 trailing clause is vacuous. No jamming penalty was *measured* on `N_confirm`.
  - Because the SLTP outputs carry rattlers in 159/160 runs, "no jammed packings" may reflect what this optimiser produces rather than what is optimal.
  - Suggested phrasing: "0/160 jammed (exact-certified); penalty magnitude unmeasured on `N_confirm`; exposed n = 103 jammed run trails the archived best by 0.140 [E]".
- **K6 — B3 reporting (disclosure).**
  - The B3 `matrix` tests only the initial σ-capped LP. That LP returns status 0 at **every** box, including 10.0, so the matrix does not distinguish the boxes.
  - The LP that actually failed at box 10 is the robust s_max LP. The evidence that box 1 resolves it is the comparison with the B1 rows, which my rerun reproduces.
  - Raw |E⁺| depends on the box (`disk_06`: 5 vs 8; `reul3_15`: 2 vs 4). Robust |E⁺| does not (4, 2).
  - The robust threshold was applied to s_max at box 1, whereas §2.4 defines s_max at box 10. This is acceptable for a diagnostic and should be disclosed.
  - **C9 gap:** the B3 collective witness payloads are not persisted in the archive. They are regenerable, as shown above. Add them in an addendum or disclose the gap.
- **K7 — B2.2 epistemic tag.**
  - The label `"[V]/[E] unobserved_confirmatory…"` is a fixed string. Both outcomes are `polish_failed_target`, so the correct statement is **"[U] #8 remains open"**.
  - The stress < 1e-13 target sits at the LP's floating-point noise floor (the failures are 4–5 × 1e-13).
  - One of the 217 t = 0.005 gaps (9.99e-7) lies just inside the 1e-6 bound; the other two are clearly inside.
  - The diagnostic (core nullity 0, κ* = 0) is exploratory [E].
- **K8 — Minor items.**
  - (a) `confirm_peeks` is a constant, not a counter (see §1).
  - (b) 8 of the 14 non-KKT runs fail **only** exact unit separation: min_d² − 1 ranges from −7.6e-17 to −7.8e-16, a rescaling omission. Their scale-invariant c values are unaffected and none exceeds its n's winner.
  - (c) Three KKT-certified non-winner runs carry exactly verified **strict** ratio-decreasing certificates, so they are certified saddles, not local minima: 704 `t1_a2_edge_mid` (ε = 10⁻⁴), 364 `t2_belt_hole_h52` (10⁻³) and 264 `t4_wedge3_10deg` (10⁻²). This illustrates that `kkt_certified` does not imply a local minimum. No winner carries such a certificate.
  - (d) The KKT outcome depends on the solver near 1e-10 (n = 384 `edge_mid`, §2).
  - (e) The 350 s runtime is below the 12–25 min planning figure, which is allowed (the figure is not a stopping rule).

## 6. Reproduction

All scripts are in `<local-audit-dir>/c19_phase2b_opus_scripts/` and are read-only on the repo. Run them with system Python 3.9 and NumPy/SciPy, using `PYTHONDONTWRITEBYTECODE=1` and single-threaded BLAS.

| Script | Checks |
|---|---|
| `verify_ac.py <repo> out.json` | 168 exact oracles, 271 certificates, own KKT LPs (≈ 10 s) |
| `gate_a.py <repo>` (cwd containing `out.json`) | Gate A, the three A2 baselines, margins |
| `verify_b1.py` | B1 selection, 90 oracles, 125 certificates, jamming checks |
| `verify_b2b3.py` | B2.1 ladders, B2.2 gaps/stress/core, B3 regeneration and certificates |
| `regen_init.py` | 168/168 bitwise `pts_init` |
| `jam103.py` | n = 103 jamming |
| `a2_baselines.py`, `a2_fulldisk.py`, `a2_shifted_verify.py`, `tiebreak.py` | K1/K2 |
